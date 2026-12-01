/* tcalc_showcase.c: Live 12-showcase suite (E1-E10 + S11 Worker + S12 Full Core),
 * stdin differential oracle (matching ocaml/tcalc_spec.ml --oracle), and C11 vs x86-64
 * microbenchmark over real Transform Calculus workloads.
 *
 * Works identically across TR_BACKEND_C, TR_BACKEND_X86, and TR_BACKEND_CHECKED.
 */
#include "tcalc_engine.h"

#include <ctype.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static int g_passed = 0, g_failed = 0;

static void check_cond(bool cond, const char *msg) {
  if (!cond) {
    fprintf(stderr, "  [FAIL] %s\n", msg);
    g_failed++;
  }
}

static tr_occ add_row(tr_state *s, uint32_t space, uint32_t schema_locals, tr_term label) {
  tr_make mk = {label, 0, schema_locals};
  uint32_t sp = space;
  tr_firing f = {0, 0, NULL, 0, NULL, 0, &mk, 1, NULL, 0, NULL, 0, NULL, 0};
  tr_firing_ext ext = {&sp, NULL, TR_ASK_AFTER_TELLS, NULL, NULL, false, 0, 1.0, false, NULL, NULL};
  tr_occ id = 0;
  tr_result r = {0};
  r.made = &id;
  if (tr_fire_ext(s, &f, &ext, &r) != TR_ADMITTED) {
    fprintf(stderr, "add_row failed unexpectedly\n");
    abort();
  }
  return id;
}

static uint32_t intro_var(tr_state *s, tr_ctx *c, const char *tag) {
  uint32_t before = tr_vars(s);
  tr_term loc = tr_local(c, 0);
  tr_term lbl = tr_app(c, tr_symbol(c, tag, 1), &loc);
  tr_make mk = {lbl, 0, 0};
  tr_firing f = {1, 0, NULL, 0, NULL, 0, &mk, 1, NULL, 0, NULL, 0, NULL, 0};
  if (tr_fire(s, &f, NULL) != TR_ADMITTED) abort();
  return before;
}

static bool has_label(const tr_state *s, tr_term target) {
  for (tr_occ o = tr_next_present(s, 0, NULL); o; o = tr_next_present(s, o, NULL)) {
    tr_term l = TR_NONE;
    if (tr_present(s, o, &l) && l == target) return true;
  }
  return false;
}

/* ---- Showcase callbacks (Rho theory, Worker region/score, Aggregate region) ---- */

static tr_term alias_normalize(tr_ctx *c, tr_term term, void *env) {
  (void)c;
  const tr_term *alias = env;
  return term == alias[0] ? alias[1] : term;
}

static tr_term rho_normalize(tr_ctx *c, tr_term t, void *env) {
  (void)env;
  if (tr_term_kind(c, t) == TR_LAM) {
    tr_term b = tr_term_arg(c, t, 0);
    tr_term b2 = rho_normalize(c, b, env);
    return b2 == b ? t : tr_lam(c, b2);
  }
  if (tr_term_kind(c, t) != TR_APP) return t;
  uint32_t n = tr_term_arity(c, t);
  uint32_t sym = tr_term_symbol(c, t);
  const char *nm = tr_symbol_name(c, sym);
  tr_term args[8];
  bool changed = false;
  for (uint32_t i = 0; i < n && i < 8; i++) {
    tr_term a = tr_term_arg(c, t, i);
    args[i] = rho_normalize(c, a, env);
    changed |= args[i] != a;
  }
  tr_term cur = changed ? tr_app(c, sym, args) : t;
  /* drop(quote(P)) -> P */
  if (strcmp(nm, "drop") == 0 && n == 1) {
    tr_term inner = tr_term_arg(c, cur, 0);
    if (tr_term_kind(c, inner) == TR_APP && tr_term_arity(c, inner) == 1 &&
        strcmp(tr_symbol_name(c, tr_term_symbol(c, inner)), "quote") == 0)
      return rho_normalize(c, tr_term_arg(c, inner, 0), env);
  }
  /* quote(drop(quote(P))) -> quote(P) (handled via drop above, kept explicit) */
  return cur;
}

static tr_member idle_worker_region(tr_view *v, tr_term lbl, void *env) {
  (void)env;
  tr_ctx *c = tr_view_ctx(v);
  if (tr_term_kind(c, lbl) == TR_APP && tr_term_arity(c, lbl) == 2 &&
      strcmp(tr_symbol_name(c, tr_term_symbol(c, lbl)), "idle") == 0 &&
      tr_term_kind(c, tr_term_arg(c, lbl, 1)) == TR_CODE)
    return TR_IN;
  return TR_OUT;
}

static bool idle_worker_score(tr_view *v, tr_term lbl, int64_t *out, void *env) {
  (void)env;
  tr_ctx *c = tr_view_ctx(v);
  if (tr_term_kind(c, lbl) != TR_APP || tr_term_arity(c, lbl) != 2) return false;
  return tr_view_code(v, tr_term_arg(c, lbl, 1), out);
}

static tr_member w_region(tr_view *v, tr_term lbl, void *env) {
  (void)env;
  tr_ctx *c = tr_view_ctx(v);
  if (tr_term_kind(c, lbl) == TR_APP && tr_term_arity(c, lbl) == 1 &&
      strcmp(tr_symbol_name(c, tr_term_symbol(c, lbl)), "w") == 0 &&
      tr_term_kind(c, tr_term_arg(c, lbl, 0)) == TR_CODE)
    return TR_IN;
  return TR_OUT;
}

static bool w_score(tr_view *v, tr_term lbl, int64_t *out, void *env) {
  (void)env;
  tr_ctx *c = tr_view_ctx(v);
  if (tr_term_kind(c, lbl) != TR_APP || tr_term_arity(c, lbl) != 1) return false;
  return tr_view_code(v, tr_term_arg(c, lbl, 0), out);
}

static tr_perm no_recv_space7(uint32_t sp, void *env) {
  (void)env;
  tr_perm p = tr_perm_all();
  if (sp == 7) p.receive = false;
  return p;
}

static tr_perm one_ticket_all(uint32_t sp, void *env) {
  (void)sp;
  (void)env;
  tr_perm p = tr_perm_all();
  p.has_tickets = true;
  p.tickets = 1;
  return p;
}

static void run_showcase_suite(tr_backend backend, bool verbose) {
  tr_ctx *c = tr_ctx_new();
  const char *bname = backend == TR_BACKEND_C ? "C11"
                    : backend == TR_BACKEND_X86 ? "x86-64" : "CHECKED(C11+x86-64)";
  int before_fail = g_failed;

  /* E1: Open Unification */
  {
    tr_state *s = tr_state_new(c);
    tr_state_set_backend(s, backend);
    tr_occ o0 = add_row(s, 0, 0, tc_parse_sexpr(c, "(p 1)"));
    tr_occ o1 = add_row(s, 0, 0, tc_parse_sexpr(c, "(p 2)"));
    uint32_t v0 = intro_var(s, c, "hold");
    (void)v0;
    tr_use r0 = {tc_parse_sexpr(c, "(p ?0)"), o0};
    tr_use r1 = {tc_parse_sexpr(c, "(p ?0)"), o1};
    tr_firing f0 = {0, 0, NULL, 0, &r0, 1, NULL, 0, NULL, 0, NULL, 0, NULL, 0};
    tr_firing f1 = {0, 0, NULL, 0, &r1, 1, NULL, 0, NULL, 0, NULL, 0, NULL, 0};
    tr_state *s1 = tr_state_clone(s);
    check_cond(tr_fire(s, &f0, NULL) == TR_ADMITTED, "E1 first read admitted");
    check_cond(tr_fire(s, &f1, NULL) == TR_REFUSED, "E1 shared second read refused");
    tr_use rf = {tc_parse_sexpr(c, "(p $0)"), o1};
    tr_firing ff = {1, 0, NULL, 0, &rf, 1, NULL, 0, NULL, 0, NULL, 0, NULL, 0};
    check_cond(tr_fire(s, &ff, NULL) == TR_ADMITTED, "E1 fresh second read admitted");
    tr_eq t1 = {tr_var(c, 0), tr_code(c, 1)}, t2 = {tr_var(c, 0), tr_code(c, 2)};
    tr_firing ft1 = {0, 0, NULL, 0, NULL, 0, NULL, 0, &t1, 1, NULL, 0, NULL, 0};
    tr_firing ft2 = {0, 0, NULL, 0, NULL, 0, NULL, 0, &t2, 1, NULL, 0, NULL, 0};
    check_cond(tr_fire(s1, &ft1, NULL) == TR_ADMITTED && tr_fire(s1, &ft2, NULL) == TR_REFUSED,
               "E1 conflicting tells refused");
    tr_state_free(s);
    tr_state_free(s1);
    if (verbose) printf("  [PASS] E1  Open unification (%s)\n", bname);
    g_passed++;
  }

  /* E2: Absence (none) under open knowledge */
  {
    tr_state *s = tr_state_new(c);
    tr_state_set_backend(s, backend);
    add_row(s, 0, 0, tc_parse_sexpr(c, "(cancel 0)"));
    tr_occ req1 = add_row(s, 0, 0, tc_parse_sexpr(c, "req1"));
    tr_occ req2 = add_row(s, 0, 0, tc_parse_sexpr(c, "req2"));
    intro_var(s, c, "u");
    tr_use tk1 = {tc_parse_sexpr(c, "req1"), req1};
    tr_guard g_none = {TR_G_NONE, tc_parse_sexpr(c, "(cancel ?0)"), 0, 0, NULL, NULL, 0, NULL, NULL};
    tr_make mk = {tc_parse_sexpr(c, "r3"), 0, 0};
    tr_firing ask = {0, 0, &tk1, 1, NULL, 0, &mk, 1, NULL, 0, NULL, 0, &g_none, 1};
    check_cond(tr_admits(s, &ask, NULL) == TR_REFUSED, "E2 ask refused while ?0 unknown");
    tr_state *s1 = tr_state_clone(s), *s0 = tr_state_clone(s);
    tr_use tk2 = {tc_parse_sexpr(c, "req2"), req2};
    tr_eq b1 = {tr_var(c, 0), tr_code(c, 1)}, b0 = {tr_var(c, 0), tr_code(c, 0)};
    tr_firing fb1 = {0, 0, &tk2, 1, NULL, 0, NULL, 0, &b1, 1, NULL, 0, NULL, 0};
    tr_firing fb0 = {0, 0, &tk2, 1, NULL, 0, NULL, 0, &b0, 1, NULL, 0, NULL, 0};
    check_cond(tr_fire(s1, &fb1, NULL) == TR_ADMITTED && tr_admits(s1, &ask, NULL) == TR_ADMITTED,
               "E2 bind 1; ask admitted");
    check_cond(tr_fire(s0, &fb0, NULL) == TR_ADMITTED && tr_admits(s0, &ask, NULL) == TR_REFUSED,
               "E2 bind 0; ask refused");
    tr_state *s1_c1 = tr_state_clone(s1), *s1_c2 = tr_state_clone(s1);
    add_row(s1_c1, 0, 0, tc_parse_sexpr(c, "(cancel 1)"));
    add_row(s1_c2, 0, 0, tc_parse_sexpr(c, "(cancel 2)"));
    check_cond(tr_admits(s1_c1, &ask, NULL) == TR_REFUSED, "E2 relevant cancel(1) refuses");
    check_cond(tr_admits(s1_c2, &ask, NULL) == TR_ADMITTED, "E2 unrelated cancel(2) keeps");
    tr_state_free(s); tr_state_free(s1); tr_state_free(s0); tr_state_free(s1_c1); tr_state_free(s1_c2);
    if (verbose) printf("  [PASS] E2  Predicate query (none) under open knowledge (%s)\n", bname);
    g_passed++;
  }

  /* E3: Tell-before-guard asymmetry & Hollow Cube */
  {
    tr_state *s = tr_state_new(c);
    tr_state_set_backend(s, backend);
    intro_var(s, c, "vx");
    intro_var(s, c, "vy");
    tr_eq ex1 = {tr_var(c, 0), tr_code(c, 1)};
    tr_eq ey2 = {tr_var(c, 1), tr_code(c, 2)};
    tr_eq exy = {tr_var(c, 0), tr_var(c, 1)};
    tr_guard gx1 = {TR_G_EQUAL, tr_var(c, 0), tr_code(c, 1), 0, NULL, NULL, 0, NULL, NULL};
    tr_firing teller = {0, 0, NULL, 0, NULL, 0, NULL, 0, &ex1, 1, NULL, 0, NULL, 0};
    tr_firing asker = {0, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0, &gx1, 1};
    tr_firing seq_ta[2] = {teller, asker}, seq_at[2] = {asker, teller};
    check_cond(tc_run_seq_cloned(s, seq_ta, 2), "E3 teller; asker runs");
    check_cond(!tc_run_seq_cloned(s, seq_at, 2), "E3 asker; teller refused");
    tr_firing cube[3] = {
        {0, 0, NULL, 0, NULL, 0, NULL, 0, &exy, 1, NULL, 0, NULL, 0},
        {0, 0, NULL, 0, NULL, 0, NULL, 0, &ex1, 1, NULL, 0, NULL, 0},
        {0, 0, NULL, 0, NULL, 0, NULL, 0, &ey2, 1, NULL, 0, NULL, 0}};
    check_cond(tc_pairwise_consistent(s, &cube[0], &cube[1]) &&
               tc_pairwise_consistent(s, &cube[0], &cube[2]) &&
               tc_pairwise_consistent(s, &cube[1], &cube[2]), "E3 all three 2-cells close");
    check_cond(!tc_all_permutations_run(s, cube, 3), "E3 hollow cube has no 3-cell");
    tr_state_free(s);
    if (verbose) printf("  [PASS] E3  Tell-before-guard asymmetry & Hollow Cube (%s)\n", bname);
    g_passed++;
  }

  /* E4: Linear Resources & Occurrence Identities */
  {
    tr_state *s = tr_state_new(c);
    tr_state_set_backend(s, backend);
    tr_term ct = tc_parse_sexpr(c, "c");
    tr_occ o0 = add_row(s, 0, 0, ct);
    tr_occ o1 = add_row(s, 0, 0, ct);
    tr_use t_pair[2] = {{ct, o0}, {ct, o1}};
    tr_use t_dup[2] = {{ct, o0}, {ct, o0}};
    tr_firing f_pair = {0, 0, t_pair, 2, NULL, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0};
    tr_firing f_dup = {0, 0, t_dup, 2, NULL, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0};
    tr_firing f_rdup = {0, 0, NULL, 0, t_dup, 2, NULL, 0, NULL, 0, NULL, 0, NULL, 0};
    check_cond(tr_admits(s, &f_pair, NULL) == TR_ADMITTED, "E4 take [o0,o1] admitted");
    check_cond(tr_admits(s, &f_dup, NULL) == TR_REFUSED, "E4 take [o0,o0] refused");
    check_cond(tr_admits(s, &f_rdup, NULL) == TR_ADMITTED, "E4 aliased read [o0,o0] admitted");
    tr_firing seq_rt[2] = {
        {0, 0, NULL, 0, &t_pair[0], 1, NULL, 0, NULL, 0, NULL, 0, NULL, 0},
        {0, 0, &t_pair[0], 1, NULL, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0}};
    tr_firing seq_tr[2] = {seq_rt[1], seq_rt[0]};
    check_cond(tc_run_seq_cloned(s, seq_rt, 2) && !tc_run_seq_cloned(s, seq_tr, 2),
               "E4 read;take runs, take;read refused");
    tr_state_free(s);
    if (verbose) printf("  [PASS] E4  Linear resources & occurrence identities (%s)\n", bname);
    g_passed++;
  }

  /* E5: Unmatched call returns itself (HE none-query) */
  {
    tr_state *s = tr_state_new(c);
    tr_state_set_backend(s, backend);
    add_row(s, 0, 0, tc_parse_sexpr(c, "(eq (g a) b)"));
    tr_occ cg = add_row(s, 0, 0, tc_parse_sexpr(c, "(eval (g c))"));
    tr_use tk = {tc_parse_sexpr(c, "(eval $0)"), cg};
    tr_guard gn = {TR_G_NONE, tc_parse_sexpr(c, "(eq $0 $1)"), 0, 0, NULL, NULL, 0, NULL, NULL};
    tr_make mk = {tc_parse_sexpr(c, "(val $0)"), 0, 0};
    tr_firing fb = {2, 0, &tk, 1, NULL, 0, &mk, 1, NULL, 0, NULL, 0, &gn, 1};
    tr_occ out_id = 0;
    tr_result res = {0};
    res.made = &out_id;
    check_cond(tr_fire(s, &fb, &res) == TR_ADMITTED, "E5 fallback admitted");
    tr_term out_lbl = TR_NONE;
    check_cond(tr_present(s, out_id, &out_lbl) && out_lbl == tc_parse_sexpr(c, "(val (g c))"),
               "E5 unmatched (g c) returns (val (g c))");
    tr_state_free(s);
    if (verbose) printf("  [PASS] E5  Unmatched call returns itself via none-guard (%s)\n", bname);
    g_passed++;
  }

  /* E6: Inhibition forces a stochastic race */
  {
    tr_state *s = tr_state_new(c);
    tr_state_set_backend(s, backend);
    add_row(s, 0, 0, tc_parse_sexpr(c, "a"));
    tc_pat ta = {0, tc_parse_sexpr(c, "a")};
    tc_make_pat mo = {0, tc_parse_sexpr(c, "out"), 0};
    tr_guard gp = {TR_G_NONE, tc_parse_sexpr(c, "p"), 0, 0, NULL, NULL, 0, NULL, NULL};
    tc_rule rules[2] = {
        {"racer", 0, 0, &ta, 1, NULL, 0, &mo, 1, NULL, 0, NULL, 0, NULL, NULL, 0, TR_ASK_AFTER_TELLS, 2.0, 1.0, 1},
        {"vetoed", 0, 0, &ta, 1, NULL, 0, &mo, 1, NULL, 0, NULL, 0, &gp, NULL, 1, TR_ASK_AFTER_TELLS, 3.0, 1.0, 1}};
    tc_program prog = {rules, 2};
    tc_match_list ml0 = {0}, ml1 = {0};
    tc_compute_race(s, &prog, &ml0);
    check_cond(ml0.count == 2 && fabs(ml0.items[0].prob - 0.4) < 1e-9, "E6 initial Pr(racer)=0.4");
    add_row(s, 0, 0, tc_parse_sexpr(c, "p"));
    tc_compute_race(s, &prog, &ml1);
    check_cond(ml1.count == 1 && ml1.items[0].rule_idx == 0 && fabs(ml1.items[0].prob - 1.0) < 1e-9,
               "E6 after p arrives Pr(racer)=1.0");
    tc_match_list_free(&ml0);
    tc_match_list_free(&ml1);
    tr_state_free(s);
    if (verbose) printf("  [PASS] E6  Inhibition forces a stochastic race (%s)\n", bname);
    g_passed++;
  }

  /* E7: Take race vs Read race */
  {
    tr_state *s = tr_state_new(c);
    tr_state_set_backend(s, backend);
    tr_occ g = add_row(s, 0, 0, tc_parse_sexpr(c, "goal"));
    tr_use ug = {tc_parse_sexpr(c, "goal"), g};
    tr_make md = {tc_parse_sexpr(c, "dead"), 0, 0};
    tr_make mp = {tc_parse_sexpr(c, "proof"), 0, 0};
    tr_firing td = {0, 0, &ug, 1, NULL, 0, &md, 1, NULL, 0, NULL, 0, NULL, 0};
    tr_firing tp = {0, 0, &ug, 1, NULL, 0, &mp, 1, NULL, 0, NULL, 0, NULL, 0};
    tr_firing rd = {0, 0, NULL, 0, &ug, 1, &md, 1, NULL, 0, NULL, 0, NULL, 0};
    tr_state *s1 = tr_state_clone(s), *s2 = tr_state_clone(s);
    check_cond(tr_fire(s1, &td, NULL) == TR_ADMITTED && tr_admits(s1, &tp, NULL) == TR_REFUSED,
               "E7 take_dead kills proof");
    check_cond(tr_fire(s2, &rd, NULL) == TR_ADMITTED && tr_admits(s2, &tp, NULL) == TR_ADMITTED,
               "E7 read_dead preserves proof");
    tr_state_free(s); tr_state_free(s1); tr_state_free(s2);
    if (verbose) printf("  [PASS] E7  Take race vs read race (%s)\n", bname);
    g_passed++;
  }

  /* E8: Second-order Miller pattern under binder + negative scope-escape control */
  {
    tr_state *s = tr_state_new(c);
    tr_state_set_backend(s, backend);
    tr_term beta_schema = tc_parse_sexpr(c, "(eq (app (lam (@apply $0 ^0)) $1) (@apply $0 $1))");
    tr_occ eq_occ = add_row(s, 0, 2, beta_schema);
    tr_occ o1 = add_row(s, 0, 0, tc_parse_sexpr(c, "(call (app (lam (s ^0)) zero))"));
    tr_occ o2 = add_row(s, 0, 0, tc_parse_sexpr(c, "(call (app (lam (pair ^0 ^0)) one))"));
    tr_occ onf = add_row(s, 0, 0, tc_parse_sexpr(c, "(call (pair one one))"));
    tr_use rd = {tc_parse_sexpr(c, "(eq $0 $1)"), eq_occ};
    tr_make mk = {tc_parse_sexpr(c, "(ans $1)"), 0, 0};
    tr_use tk1 = {tc_parse_sexpr(c, "(call $0)"), o1};
    tr_firing f1 = {2, 0, &tk1, 1, &rd, 1, &mk, 1, NULL, 0, NULL, 0, NULL, 0};
    tr_occ m1 = 0, m2 = 0;
    tr_result r1 = {0}, r2 = {0};
    r1.made = &m1; r2.made = &m2;
    check_cond(tr_fire(s, &f1, &r1) == TR_ADMITTED, "E8 beta 1 admitted");
    tr_term l1 = TR_NONE, l2 = TR_NONE;
    check_cond(tr_present(s, m1, &l1) && l1 == tc_parse_sexpr(c, "(ans (s zero))"), "E8 beta 1 => (ans (s zero))");
    tr_use tk2 = {tc_parse_sexpr(c, "(call $0)"), o2};
    tr_firing f2 = {2, 0, &tk2, 1, &rd, 1, &mk, 1, NULL, 0, NULL, 0, NULL, 0};
    check_cond(tr_fire(s, &f2, &r2) == TR_ADMITTED, "E8 beta 2 admitted");
    check_cond(tr_present(s, m2, &l2) && l2 == tc_parse_sexpr(c, "(ans (pair one one))"),
               "E8 beta 2 => (ans (pair one one))");
    tr_use tknf = {tc_parse_sexpr(c, "(call $0)"), onf};
    tr_firing fnf = {2, 0, &tknf, 1, &rd, 1, &mk, 1, NULL, 0, NULL, 0, NULL, 0};
    check_cond(tr_admits(s, &fnf, NULL) == TR_REFUSED, "E8 normal form refused");
    /* Negative Miller scope escape: (lam (lam (@apply $0 ^1))) = (lam (lam ^0)) MUST refuse */
    tr_eq esc = {tc_parse_sexpr(c, "(lam (lam (@apply $0 ^1)))"), tc_parse_sexpr(c, "(lam (lam ^0))")};
    tr_firing fesc = {1, 0, NULL, 0, NULL, 0, NULL, 0, &esc, 1, NULL, 0, NULL, 0};
    check_cond(tr_admits(s, &fesc, NULL) == TR_REFUSED, "E8 Miller scope escape refused");
    tr_state_free(s);
    if (verbose) printf("  [PASS] E8  Second-order Miller pattern under binder (%s)\n", bname);
    g_passed++;
  }

  /* E9: Reflective rho-calculus with semantic channel quotient */
  {
    tr_state *s = tr_state_new(c);
    tr_state_set_backend(s, backend);
    tr_state_set_theory(s, rho_normalize, NULL);
    tr_occ o_recv = add_row(s, 0, 0, tc_parse_sexpr(c, "(for (quote (drop (quote zero))) (lam (drop ^0)))"));
    tr_occ o_send = add_row(s, 0, 0, tc_parse_sexpr(c, "(send (quote zero) (send (quote zero) zero))"));
    tr_use tks[2] = {{tc_parse_sexpr(c, "(for $0 $1)"), o_recv}, {tc_parse_sexpr(c, "(send $0 $2)"), o_send}};
    tr_make mk = {tc_parse_sexpr(c, "(@apply $1 (quote $2))"), 0, 0};
    tr_firing comm = {3, 0, tks, 2, NULL, 0, &mk, 1, NULL, 0, NULL, 0, NULL, 0};
    tr_occ out_id = 0;
    tr_result r = {0};
    r.made = &out_id;
    check_cond(tr_fire(s, &comm, &r) == TR_ADMITTED, "E9 semantic rho comm admitted");
    tr_term lbl = TR_NONE;
    check_cond(tr_present(s, out_id, &lbl) && lbl == tc_parse_sexpr(c, "(send (quote zero) zero)"),
               "E9 semantic substitution yields @0!(0)");
    tr_state_free(s);
    if (verbose) printf("  [PASS] E9  Reflective rho-calculus semantic comm (%s)\n", bname);
    g_passed++;
  }

  /* E10: Multiplicity & Constrained Answer Bag Reflection */
  {
    tr_state *s = tr_state_new(c);
    tr_state_set_backend(s, backend);
    intro_var(s, c, "query"); /* ?0 */
    add_row(s, 0, 2, tc_parse_sexpr(c, "(clause $0 $1)"));
    add_row(s, 0, 2, tc_parse_sexpr(c, "(clause $0 $1)"));
    add_row(s, 0, 0, tc_parse_sexpr(c, "(edge a b)"));
    add_row(s, 0, 0, tc_parse_sexpr(c, "(edge a b)"));
    tc_pat rds[2] = {{0, tc_parse_sexpr(c, "(clause ?0 $0)")}, {0, tc_parse_sexpr(c, "(edge ?0 $0)")}};
    tc_make_pat mk = {0, tc_parse_sexpr(c, "(ans $0)"), 0};
    tc_rule qrule = {"q_step", 1, 0, NULL, 0, rds, 2, &mk, 1, NULL, 0, NULL, 0, NULL, NULL, 0,
                     TR_ASK_AFTER_TELLS, 1.0, 1.0, 1};
    tc_answer_bag bag = {0};
    tc_collect_answers(s, &qrule, tc_parse_sexpr(c, "$0"), &bag);
    check_cond(bag.count == 4, "E10 2 clauses x 2 edges = 4 constrained answers");
    /* Caller constrains ?0 = ?1 and ?1 != a */
    tr_state *caller = tr_state_clone(s);
    tr_eq t_eq = {tr_var(c, 0), tr_local(c, 0)};
    tr_eq t_ap = {tr_local(c, 0), tc_parse_sexpr(c, "a")};
    tr_firing fc = {1, 0, NULL, 0, NULL, 0, NULL, 0, &t_eq, 1, &t_ap, 1, NULL, 0};
    check_cond(tr_fire(caller, &fc, NULL) == TR_ADMITTED, "E10 caller x=z!=a admitted");
    size_t surv = tc_reflect_bag(caller, 0, &bag, NULL);
    check_cond(surv == 0, "E10 reflecting bag into caller with x=z!=a yields 0 answers");
    tc_answer_bag_free(&bag);
    tr_state_free(caller);
    tr_state_free(s);
    if (verbose) printf("  [PASS] E10 Multiplicity (4) & constrained bag reflection (0) (%s)\n", bname);
    g_passed++;
  }

  /* S11: Worker Example — All 5 Rows (Eligible vs Maximal vs Exact Ranking) */
  {
    tr_state *s0 = tr_state_new(c);
    tr_state_set_backend(s0, backend);
    tr_occ o_job = add_row(s0, 0, 0, tc_parse_sexpr(c, "(job 1)"));
    tr_occ o_a = add_row(s0, 0, 0, tc_parse_sexpr(c, "(idle a 5)"));
    tc_snapshot *snap = tc_snapshot_take(s0, 0, idle_worker_region, NULL);
    tr_use tks[2] = {{tc_parse_sexpr(c, "(job 1)"), o_job}, {tc_parse_sexpr(c, "(idle a 5)"), o_a}};
    tr_make mk = {tc_parse_sexpr(c, "(assigned a)"), 0, 0};
    tc_proposal prop = {
        .takes = tks, .ntakes = 2, .makes = &mk, .nmakes = 1, .space = 0,
        .candidate_occ = o_a, .region = idle_worker_region, .score = idle_worker_score};

    /* Row 1: idle b (9) arrives -> yes / no / no */
    tr_state *sb = tr_state_clone(s0);
    add_row(sb, 0, 0, tc_parse_sexpr(c, "(idle b 9)"));
    check_cond(tc_commit_proposal(sb, snap, &prop, TC_CONTRACT_ELIGIBLE, false) == TR_ADMITTED &&
               tc_commit_proposal(sb, snap, &prop, TC_CONTRACT_MAXIMAL, false) == TR_REFUSED &&
               tc_commit_proposal(sb, snap, &prop, TC_CONTRACT_EXACT_RANKING, false) == TR_REFUSED,
               "S11 Row 1 (b=9): yes / no / no");
    /* Row 2: idle c (1) arrives -> yes / yes / no */
    tr_state *sc = tr_state_clone(s0);
    add_row(sc, 0, 0, tc_parse_sexpr(c, "(idle c 1)"));
    check_cond(tc_commit_proposal(sc, snap, &prop, TC_CONTRACT_ELIGIBLE, false) == TR_ADMITTED &&
               tc_commit_proposal(sc, snap, &prop, TC_CONTRACT_MAXIMAL, false) == TR_ADMITTED &&
               tc_commit_proposal(sc, snap, &prop, TC_CONTRACT_EXACT_RANKING, false) == TR_REFUSED,
               "S11 Row 2 (c=1): yes / yes / no");
    /* Row 3: idle d (5) arrives -> yes / yes / no */
    tr_state *sd = tr_state_clone(s0);
    add_row(sd, 0, 0, tc_parse_sexpr(c, "(idle d 5)"));
    check_cond(tc_commit_proposal(sd, snap, &prop, TC_CONTRACT_ELIGIBLE, false) == TR_ADMITTED &&
               tc_commit_proposal(sd, snap, &prop, TC_CONTRACT_MAXIMAL, false) == TR_ADMITTED &&
               tc_commit_proposal(sd, snap, &prop, TC_CONTRACT_EXACT_RANKING, false) == TR_REFUSED,
               "S11 Row 3 (d=5): yes / yes / no");
    /* Row 4: unrelated record arrives -> yes / yes / yes */
    tr_state *su = tr_state_clone(s0);
    add_row(su, 0, 0, tc_parse_sexpr(c, "(log \"heartbeat\")"));
    check_cond(tc_commit_proposal(su, snap, &prop, TC_CONTRACT_ELIGIBLE, false) == TR_ADMITTED &&
               tc_commit_proposal(su, snap, &prop, TC_CONTRACT_MAXIMAL, false) == TR_ADMITTED &&
               tc_commit_proposal(su, snap, &prop, TC_CONTRACT_EXACT_RANKING, false) == TR_ADMITTED,
               "S11 Row 4 (unrelated): yes / yes / yes");
    /* Row 5: a is spent -> no / no / no */
    tr_state *ss = tr_state_clone(s0);
    tr_firing spend = {0, 0, &tks[1], 1, NULL, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0};
    check_cond(tr_fire(ss, &spend, NULL) == TR_ADMITTED, "S11 spend a");
    check_cond(tc_commit_proposal(ss, snap, &prop, TC_CONTRACT_ELIGIBLE, false) == TR_REFUSED &&
               tc_commit_proposal(ss, snap, &prop, TC_CONTRACT_MAXIMAL, false) == TR_REFUSED &&
               tc_commit_proposal(ss, snap, &prop, TC_CONTRACT_EXACT_RANKING, false) == TR_REFUSED,
               "S11 Row 5 (a spent): no / no / no");
    tc_snapshot_free(snap);
    tr_state_free(s0); tr_state_free(sb); tr_state_free(sc); tr_state_free(sd); tr_state_free(su); tr_state_free(ss);
    if (verbose) printf("  [PASS] S11 Worker snapshot contracts (5 rows) (%s)\n", bname);
    g_passed++;
  }

  /* S12: Names, Born Ledger, Spaces/Tickets, Budget, Cuts, Arith, Any/Collect/Aggregate, Draws, Disciplines */
  {
    tr_state *s = tr_state_new(c);
    tr_state_set_backend(s, backend);
    /* Mint fresh name #0; verify Code 0 != Name 0 */
    tr_make mk_n = {tc_parse_sexpr(c, "(tok #0)"), 0, 0};
    tr_firing fn = {0, 1, NULL, 0, NULL, 0, &mk_n, 1, NULL, 0, NULL, 0, NULL, 0};
    tr_occ nid = 0;
    tr_result rn = {0};
    rn.made = &nid;
    check_cond(tr_fire(s, &fn, &rn) == TR_ADMITTED && rn.first_name == 0, "S12 mint #0");
    tr_guard gdiff = {TR_G_DIFFERENT, tr_code(c, 0), tr_name(c, 0), 0, NULL, NULL, 0, NULL, NULL};
    tr_firing fdiff = {0, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0, &gdiff, 1};
    check_cond(tr_admits(s, &fdiff, NULL) == TR_ADMITTED, "S12 Code 0 != Name 0");
    /* Born ledger forbids recycling spent id */
    tr_use tn = {tc_parse_sexpr(c, "(tok @0)"), nid};
    tr_firing take_n = {0, 0, &tn, 1, NULL, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0};
    check_cond(tr_fire(s, &take_n, NULL) == TR_ADMITTED, "S12 take tok");
    tr_make m_reuse = {tc_parse_sexpr(c, "forged"), nid, 0};
    tr_firing f_reuse = {0, 0, NULL, 0, NULL, 0, &m_reuse, 1, NULL, 0, NULL, 0, NULL, 0};
    check_cond(tr_admits(s, &f_reuse, NULL) == TR_REFUSED, "S12 born ledger forbids recycling spent id");
    /* Named spaces & permissions + write tickets */
    tr_occ priv = add_row(s, 7, 0, tc_parse_sexpr(c, "(secret \"key\")"));
    tr_use tp = {tc_parse_sexpr(c, "(secret \"key\")"), priv};
    tr_firing fp = {0, 0, &tp, 1, NULL, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0};
    tr_firing_ext ep = {NULL, NULL, TR_ASK_AFTER_TELLS, no_recv_space7, NULL, false, 0, 1.0, false, NULL, NULL};
    tr_result rp = {0};
    check_cond(tr_admits_ext(s, &fp, &ep, &rp) == TR_REFUSED && rp.reason == TR_PERMISSIONS,
               "S12 receive permission enforced");
    tr_make two_m[2] = {{tc_parse_sexpr(c, "x"), 0, 0}, {tc_parse_sexpr(c, "y"), 0, 0}};
    tr_firing f2m = {0, 0, NULL, 0, NULL, 0, two_m, 2, NULL, 0, NULL, 0, NULL, 0};
    tr_firing_ext e1t = {NULL, NULL, TR_ASK_AFTER_TELLS, one_ticket_all, NULL, false, 0, 1.0, false, NULL, NULL};
    check_cond(tr_admits_ext(s, &f2m, &e1t, &rp) == TR_REFUSED && rp.reason == TR_PERMISSIONS,
               "S12 ticket bound enforced");
    /* Budget exhaustion distinct from refusal */
    tr_guard geq = {TR_G_EQUAL, tc_parse_sexpr(c, "a"), tc_parse_sexpr(c, "a"), 0, NULL, NULL, 0, NULL, NULL};
    tr_firing feq = {0, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0, &geq, 1};
    tr_firing_ext e0b = {NULL, NULL, TR_ASK_AFTER_TELLS, NULL, NULL, true, 0, 1.0, false, NULL, NULL};
    check_cond(tr_admits_ext(s, &feq, &e0b, &rp) == TR_BUDGET_EXHAUSTED && rp.reason == TR_BUDGET,
               "S12 zero budget yields TR_BUDGET_EXHAUSTED");
    /* AfterTells vs BeforeTells */
    uint32_t vk = intro_var(s, c, "k");
    tr_eq tk7 = {tr_var(c, vk), tr_code(c, 7)};
    tr_guard gk7 = {TR_G_EQUAL, tr_var(c, vk), tr_code(c, 7), 0, NULL, NULL, 0, NULL, NULL};
    tr_firing fta = {0, 0, NULL, 0, NULL, 0, NULL, 0, &tk7, 1, NULL, 0, &gk7, 1};
    tr_firing_ext ea = {NULL, NULL, TR_ASK_AFTER_TELLS, NULL, NULL, false, 0, 1.0, false, NULL, NULL};
    tr_firing_ext eb = {NULL, NULL, TR_ASK_BEFORE_TELLS, NULL, NULL, false, 0, 1.0, false, NULL, NULL};
    check_cond(tr_admits_ext(s, &fta, &ea, NULL) == TR_ADMITTED &&
               tr_admits_ext(s, &fta, &eb, NULL) == TR_REFUSED,
               "S12 AfterTells admits, BeforeTells refuses");
    /* Arithmetic guards (< and <= with rule-level +) + ANY + COLLECT + AGGREGATE */
    tr_guard glt1 = {TR_G_LESS, tc_parse_sexpr(c, "(+ 3 4)"), tr_code(c, 8), 0, NULL, NULL, 0, NULL, NULL};
    tr_guard glt2 = {TR_G_LESS, tc_parse_sexpr(c, "(+ 3 5)"), tr_code(c, 8), 0, NULL, NULL, 0, NULL, NULL};
    tr_guard gle1 = {TR_G_LE, tc_parse_sexpr(c, "(+ 3 5)"), tr_code(c, 8), 0, NULL, NULL, 0, NULL, NULL};
    tr_guard glt_u = {TR_G_LESS, tr_var(c, vk), tr_code(c, 10), 0, NULL, NULL, 0, NULL, NULL};
    tr_firing flt1 = {0, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0, &glt1, 1};
    tr_firing flt2 = {0, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0, &glt2, 1};
    tr_firing fle1 = {0, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0, &gle1, 1};
    tr_firing fltu = {0, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0, &glt_u, 1};
    check_cond(tr_admits(s, &flt1, NULL) == TR_ADMITTED && tr_admits(s, &flt2, NULL) == TR_REFUSED &&
               tr_admits(s, &fle1, NULL) == TR_ADMITTED && tr_admits(s, &fltu, NULL) == TR_REFUSED,
               "S12 arithmetic guards (<, <=, + sum, unbound refused)");
    tr_occ ow1 = add_row(s, 0, 0, tc_parse_sexpr(c, "(w 4)"));
    add_row(s, 0, 0, tc_parse_sexpr(c, "(w 6)"));
    tr_guard gany = {TR_G_ANY, tc_parse_sexpr(c, "(w 4)"), 0, 0, NULL, NULL, 0, NULL, NULL};
    tr_guard gcol = {TR_G_COLLECT, tc_parse_sexpr(c, "(w 4)"), 0, 0, NULL, &ow1, 1, NULL, NULL};
    tr_guard gsum = {TR_G_AGGREGATE, 0, 0, 0, w_region, NULL, 0, NULL, NULL};
    tr_guard_ext gx_sum = {0, TR_AGG_SUM, 10, NULL, 0, w_score, 0, false, false, 0};
    tr_guard_ext gx_max = {0, TR_AGG_MAX, 6, NULL, 0, w_score, 0, false, false, 0};
    tr_guard_ext gx_bad = {0, TR_AGG_SUM, 9, NULL, 0, w_score, 0, false, false, 0};
    tr_firing fany = {0, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0, &gany, 1};
    tr_firing fcol = {0, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0, &gcol, 1};
    tr_firing fagg = {0, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0, &gsum, 1};
    tr_firing_ext e_sum = {NULL, &gx_sum, TR_ASK_AFTER_TELLS, NULL, NULL, false, 0, 1.0, false, NULL, NULL};
    tr_firing_ext e_max = {NULL, &gx_max, TR_ASK_AFTER_TELLS, NULL, NULL, false, 0, 1.0, false, NULL, NULL};
    tr_firing_ext e_bad = {NULL, &gx_bad, TR_ASK_AFTER_TELLS, NULL, NULL, false, 0, 1.0, false, NULL, NULL};
    check_cond(tr_admits(s, &fany, NULL) == TR_ADMITTED && tr_admits(s, &fcol, NULL) == TR_ADMITTED &&
               tr_admits_ext(s, &fagg, &e_sum, NULL) == TR_ADMITTED &&
               tr_admits_ext(s, &fagg, &e_max, NULL) == TR_ADMITTED &&
               tr_admits_ext(s, &fagg, &e_bad, NULL) == TR_REFUSED,
               "S12 ANY, COLLECT, AGGREGATE(SUM/MAX/refusal)");
    /* Shared vs independent draws */
    tc_draw_ledger dl = {0};
    int64_t d1 = tc_draw_source(&dl, 1, 0), d2 = tc_draw_source(&dl, 1, 1), d3 = tc_draw_source(&dl, 2, 1);
    check_cond(d1 == d2 && d1 != d3, "S12 shared draw agrees, independent draw differs");
    tc_draw_ledger_free(&dl);
    /* Metered run purse */
    uint64_t spent = 0;
    tr_firing noop = {0};
    uint64_t costs[2] = {3, 4};
    tr_firing pair[2] = {noop, noop};
    check_cond(tc_metered_run(s, pair, costs, 2, 7, &spent) && spent == 7 &&
               !tc_metered_run(s, pair, costs, 2, 6, &spent),
               "S12 metered purse accepts <=7 and rejects >6");
    tr_state_free(s);
    if (verbose) printf("  [PASS] S12 Names, born identities, spaces, tickets, budget, cuts, arith, agg, draws (%s)\n", bname);
    g_passed++;
  }

  /* ---- S13: All 7 Step Disciplines (ONE..UNIQUE) & MULTISET vs SET ---- */
  {
    tr_state *s0 = tr_state_new(c);
    tr_state_set_backend(s0, backend);
    add_row(s0, 0, 0, tc_parse_sexpr(c, "a"));
    add_row(s0, 0, 0, tc_parse_sexpr(c, "a"));
    tc_pat tk = {0, tc_parse_sexpr(c, "a")};
    tc_make_pat mk = {0, tc_parse_sexpr(c, "b"), 0};
    tc_rule r = {"a->b", 0, 0, &tk, 1, NULL, 0, &mk, 1, NULL, 0, NULL, 0, NULL, NULL, 0,
                 TR_ASK_AFTER_TELLS, 1.0, 1.0, 0};
    tc_program prog = {&r, 1};

    tr_state *s_one = tr_state_clone(s0);
    check_cond(tc_step_program(s_one, &prog, TC_STEP_ONE, TC_STORE_MULTISET) &&
                   tr_present_count(s_one) == 2,
               "S13 ONE fires 1 of 2 a's -> {a, b}");
    tr_state *s_uniq_amb = tr_state_clone(s0);
    check_cond(!tc_step_program(s_uniq_amb, &prog, TC_STEP_UNIQUE, TC_STORE_MULTISET),
               "S13 UNIQUE refuses when 2 matches exist");
    tr_state *s_uniq_ok = tr_state_clone(s_one);
    check_cond(tc_step_program(s_uniq_ok, &prog, TC_STEP_UNIQUE, TC_STORE_MULTISET) &&
                   tr_present_count(s_uniq_ok) == 2,
               "S13 UNIQUE fires when exactly 1 match exists -> {b, b}");
    tr_state_free(s_one);
    tr_state_free(s_uniq_amb);
    tr_state_free(s_uniq_ok);

    tc_step_discipline batch_discs[5] = {
        TC_STEP_ROUND, TC_STEP_SYNCHRONOUS, TC_STEP_BAG, TC_STEP_EVERY, TC_STEP_MAXIMAL};
    for (int i = 0; i < 5; i++) {
      tr_state *sm = tr_state_clone(s0);
      tr_state *ss = tr_state_clone(s0);
      bool ok_m = tc_step_program(sm, &prog, batch_discs[i], TC_STORE_MULTISET);
      bool ok_s = tc_step_program(ss, &prog, batch_discs[i], TC_STORE_SET);
      check_cond(ok_m && tr_present_count(sm) == 2 && ok_s && tr_present_count(ss) == 1,
                 "S13 batch discipline preserves 2 b's in MULTISET and deduplicates to 1 in SET");
      tr_state_free(sm);
      tr_state_free(ss);
    }
    tr_state_free(s0);

    /* Witness B (Lean SynchronousUpdate): addUnless 1 2 + addUnless 2 1 from empty state */
    {
      tr_guard g_no2 = {TR_G_NONE, tr_code(c, 2), 0, 0, NULL, NULL, 0, NULL, NULL};
      tr_guard g_no1 = {TR_G_NONE, tr_code(c, 1), 0, 0, NULL, NULL, 0, NULL, NULL};
      tc_make_pat mk1 = {0, tr_code(c, 1), 0}, mk2 = {0, tr_code(c, 2), 0};
      tc_rule rs[2] = {
          {"add1", 0, 0, NULL, 0, NULL, 0, &mk1, 1, NULL, 0, NULL, 0, &g_no2, NULL, 1, TR_ASK_AFTER_TELLS, 1.0, 1.0, 0},
          {"add2", 0, 0, NULL, 0, NULL, 0, &mk2, 1, NULL, 0, NULL, 0, &g_no1, NULL, 1, TR_ASK_AFTER_TELLS, 1.0, 1.0, 0}};
      tc_program p = {rs, 2};
      tr_state *sr = tr_state_new(c); tr_state_set_backend(sr, backend);
      tr_state *sb = tr_state_new(c); tr_state_set_backend(sb, backend);
      tr_state *smx = tr_state_new(c); tr_state_set_backend(smx, backend);
      tr_state *ssy = tr_state_new(c); tr_state_set_backend(ssy, backend);
      check_cond(tc_step_program(sr, &p, TC_STEP_ROUND, TC_STORE_MULTISET) && tr_present_count(sr) == 1,
                 "S13 ROUND serializable: addUnless 1 2 + addUnless 2 1 fires only 1");
      check_cond(tc_step_program(sb, &p, TC_STEP_BAG, TC_STORE_MULTISET) && tr_present_count(sb) == 2 &&
                 tc_step_program(smx, &p, TC_STEP_MAXIMAL, TC_STORE_MULTISET) && tr_present_count(smx) == 2 &&
                 tc_step_program(ssy, &p, TC_STEP_SYNCHRONOUS, TC_STORE_MULTISET) && tr_present_count(ssy) == 2,
                 "S13 BAG/MAXIMAL/SYNCHRONOUS judge absence at entry snapshot -> {1, 2}");
      tr_state_free(sr); tr_state_free(sb); tr_state_free(smx); tr_state_free(ssy);
    }

    /* Witness C (Lean Bag.AdmitsSnapshot): read-while-take {a} with take a->b and read a->c */
    {
      tc_pat ta = {0, tc_parse_sexpr(c, "a")};
      tc_make_pat mb = {0, tc_parse_sexpr(c, "b"), 0}, mc = {0, tc_parse_sexpr(c, "c"), 0};
      tc_rule rs[2] = {
          {"tk_a", 0, 0, &ta, 1, NULL, 0, &mb, 1, NULL, 0, NULL, 0, NULL, NULL, 0, TR_ASK_AFTER_TELLS, 1.0, 1.0, 0},
          {"rd_a", 0, 0, NULL, 0, &ta, 1, &mc, 1, NULL, 0, NULL, 0, NULL, NULL, 0, TR_ASK_AFTER_TELLS, 1.0, 1.0, 0}};
      tc_program p = {rs, 2};
      tr_state *sb = tr_state_new(c); tr_state_set_backend(sb, backend); add_row(sb, 0, 0, tc_parse_sexpr(c, "a"));
      tr_state *ssy = tr_state_clone(sb);
      check_cond(tc_step_program(sb, &p, TC_STEP_BAG, TC_STORE_MULTISET) && tr_present_count(sb) == 1,
                 "S13 BAG forbids read-of-taken -> {b} only");
      check_cond(tc_step_program(ssy, &p, TC_STEP_SYNCHRONOUS, TC_STORE_MULTISET) && tr_present_count(ssy) == 2,
                 "S13 SYNCHRONOUS allows snapshot read-of-taken -> {b, c}");
      tr_state_free(sb); tr_state_free(ssy);
    }

    /* Witness D (Non-commuting order): {a, b}, R0: take b; none p; make q, R1: take a; make p */
    {
      tc_pat tb = {0, tc_parse_sexpr(c, "b")}, ta = {0, tc_parse_sexpr(c, "a")};
      tc_make_pat mq = {0, tc_parse_sexpr(c, "q"), 0}, mp = {0, tc_parse_sexpr(c, "p"), 0};
      tr_guard gnp = {TR_G_NONE, tc_parse_sexpr(c, "p"), 0, 0, NULL, NULL, 0, NULL, NULL};
      tc_rule rs[2] = {
          {"r0", 0, 0, &tb, 1, NULL, 0, &mq, 1, NULL, 0, NULL, 0, &gnp, NULL, 1, TR_ASK_AFTER_TELLS, 1.0, 1.0, 0},
          {"r1", 0, 0, &ta, 1, NULL, 0, &mp, 1, NULL, 0, NULL, 0, NULL, NULL, 0, TR_ASK_AFTER_TELLS, 1.0, 1.0, 0}};
      tc_program p = {rs, 2};
      tr_state *sr = tr_state_new(c); tr_state_set_backend(sr, backend);
      add_row(sr, 0, 0, tc_parse_sexpr(c, "a")); add_row(sr, 0, 0, tc_parse_sexpr(c, "b"));
      tr_state *sb = tr_state_clone(sr);
      check_cond(tc_step_program(sr, &p, TC_STEP_ROUND, TC_STORE_MULTISET) &&
                 has_label(sr, tc_parse_sexpr(c, "a")) && has_label(sr, tc_parse_sexpr(c, "q")) &&
                 !has_label(sr, tc_parse_sexpr(c, "p")),
                 "S13 ROUND excludes write-into-none-guard neighbour -> {a, q}");
      check_cond(tc_step_program(sb, &p, TC_STEP_BAG, TC_STORE_MULTISET) &&
                 has_label(sb, tc_parse_sexpr(c, "p")) && has_label(sb, tc_parse_sexpr(c, "q")),
                 "S13 BAG fires both at snapshot -> {p, q}");
      tr_state_free(sr); tr_state_free(sb);
    }

    /* Witness E (Lean Every): {a, x, y} with take a; read $0; make (p $0) clashes -> EVERY refuses */
    {
      tc_pat ta = {0, tc_parse_sexpr(c, "a")}, rx = {0, tr_local(c, 0)};
      tc_make_pat mp = {0, tc_parse_sexpr(c, "(p $0)"), 0};
      tc_rule r_clash = {"clash", 1, 0, &ta, 1, &rx, 1, &mp, 1, NULL, 0, NULL, 0, NULL, NULL, 0, TR_ASK_AFTER_TELLS, 1.0, 1.0, 0};
      tc_program p = {&r_clash, 1};
      tr_state *se = tr_state_new(c); tr_state_set_backend(se, backend);
      add_row(se, 0, 0, tc_parse_sexpr(c, "a"));
      add_row(se, 0, 0, tc_parse_sexpr(c, "x"));
      add_row(se, 0, 0, tc_parse_sexpr(c, "y"));
      tr_state *sr = tr_state_clone(se);
      check_cond(!tc_step_program(se, &p, TC_STEP_EVERY, TC_STORE_MULTISET) && tr_present_count(se) == 3,
                 "S13 EVERY refuses clashing rule instead of committing partial subset");
      check_cond(tc_step_program(sr, &p, TC_STEP_ROUND, TC_STORE_MULTISET) && tr_present_count(sr) == 3,
                 "S13 ROUND picks 1 maximal non-clashing match");
      tr_state_free(se); tr_state_free(sr);
    }

    /* Witness F (Lean Bag.AdmitsOwn vs Bag.AdmitsMaximal): joint-tell guard unlocking */
    {
      tr_state *s_init = tr_state_new(c); tr_state_set_backend(s_init, backend);
      uint32_t vx = intro_var(s_init, c, "env");
      add_row(s_init, 0, 0, tc_parse_sexpr(c, "(p ?0)"));
      add_row(s_init, 0, 0, tc_parse_sexpr(c, "(q ?0)"));
      (void)vx;
      tc_pat tp = {0, tc_parse_sexpr(c, "(p ?0)")}, tq = {0, tc_parse_sexpr(c, "(q ?0)")};
      tc_make_pat md1 = {0, tc_parse_sexpr(c, "d1"), 0}, md2 = {0, tc_parse_sexpr(c, "d2"), 0};
      tr_eq t_eq = {tr_var(c, 0), tr_code(c, 1)};
      tr_guard g_eq = {TR_G_EQUAL, tr_var(c, 0), tr_code(c, 1), 0, NULL, NULL, 0, NULL, NULL};
      tc_rule rs[2] = {
          {"teller", 0, 0, &tp, 1, NULL, 0, &md1, 1, &t_eq, 1, NULL, 0, NULL, NULL, 0, TR_ASK_AFTER_TELLS, 1.0, 1.0, 0},
          {"asker",  0, 0, &tq, 1, NULL, 0, &md2, 1, NULL, 0, NULL, 0, &g_eq, NULL, 1, TR_ASK_AFTER_TELLS, 1.0, 1.0, 0}};
      tc_program p = {rs, 2};
      tr_state *sbag = tr_state_clone(s_init);
      tr_state *smax = tr_state_clone(s_init);
      check_cond(tc_step_program(sbag, &p, TC_STEP_BAG, TC_STORE_MULTISET) &&
                 has_label(sbag, tc_parse_sexpr(c, "d1")) && !has_label(sbag, tc_parse_sexpr(c, "d2")),
                 "S13 BAG (AdmitsOwn) fires only teller -> d1");
      check_cond(tc_step_program(smax, &p, TC_STEP_MAXIMAL, TC_STORE_MULTISET) &&
                 has_label(smax, tc_parse_sexpr(c, "d1")) && has_label(smax, tc_parse_sexpr(c, "d2")),
                 "S13 MAXIMAL (Bag.AdmitsMaximal) unlocks asker via joint tell -> {d1, d2}");
      tr_state_free(s_init); tr_state_free(sbag); tr_state_free(smax);
    }

    /* Witness G (Lean Hollow Cube / Round.joint): X=Y, X=1, Y=2 pairwise ok, jointly inconsistent */
    {
      tr_state *sc = tr_state_new(c); tr_state_set_backend(sc, backend);
      intro_var(sc, c, "hx");
      intro_var(sc, c, "hy");
      add_row(sc, 0, 0, tc_parse_sexpr(c, "w"));
      tc_pat rw = {0, tc_parse_sexpr(c, "w")};
      tc_make_pat mm0 = {0, tc_parse_sexpr(c, "m0"), 0}, mm1 = {0, tc_parse_sexpr(c, "m1"), 0}, mm2 = {0, tc_parse_sexpr(c, "m2"), 0};
      tr_eq e0 = {tr_var(c, 0), tr_var(c, 1)};
      tr_eq e1 = {tr_var(c, 0), tr_code(c, 1)};
      tr_eq e2 = {tr_var(c, 1), tr_code(c, 2)};
      tc_rule rs[3] = {
          {"c0", 0, 0, NULL, 0, &rw, 1, &mm0, 1, &e0, 1, NULL, 0, NULL, NULL, 0, TR_ASK_AFTER_TELLS, 1.0, 1.0, 0},
          {"c1", 0, 0, NULL, 0, &rw, 1, &mm1, 1, &e1, 1, NULL, 0, NULL, NULL, 0, TR_ASK_AFTER_TELLS, 1.0, 1.0, 0},
          {"c2", 0, 0, NULL, 0, &rw, 1, &mm2, 1, &e2, 1, NULL, 0, NULL, NULL, 0, TR_ASK_AFTER_TELLS, 1.0, 1.0, 0}};
      tc_program p = {rs, 3};
      check_cond(tc_step_program(sc, &p, TC_STEP_ROUND, TC_STORE_MULTISET) &&
                 has_label(sc, tc_parse_sexpr(c, "m0")) && has_label(sc, tc_parse_sexpr(c, "m1")) &&
                 !has_label(sc, tc_parse_sexpr(c, "m2")),
                 "S13 ROUND enforces joint consistency (Hollow Cube fires 2 of 3)");
      tr_state_free(sc);
    }

    if (verbose) printf("  [PASS] S13 All 7 step disciplines (ONE..UNIQUE) + paper/Lean separating witnesses (%s)\n", bname);
    g_passed++;
  }

  /* ---- S14: Stored-Schema Rules in W with Captured Caller Variable (viewAt transport) ---- */
  {
    tr_state *s = tr_state_new(c);
    tr_state_set_backend(s, backend);
    /* Introduce caller frame variable ?0, then store schema p($0, $0, ?0) with 1 schema local */
    tr_make m_env = {tc_parse_sexpr(c, "(env $0)"), 0, 0};
    tr_firing f_intro = {1, 0, NULL, 0, NULL, 0, &m_env, 1, NULL, 0, NULL, 0, NULL, 0};
    check_cond(tr_fire(s, &f_intro, NULL) == TR_ADMITTED, "S14 introduce caller ?0");
    tr_occ o_schema = add_row(s, 0, 1, tc_parse_sexpr(c, "(p $0 $0 ?0)"));

    /* First read binds private schema local x_1 = 1 AND captured caller variable ?0 = c */
    tr_use rd1 = {tc_parse_sexpr(c, "(p 1 1 c)"), o_schema};
    tr_firing f1 = {0, 0, NULL, 0, &rd1, 1, NULL, 0, NULL, 0, NULL, 0, NULL, 0};
    check_cond(tr_fire(s, &f1, NULL) == TR_ADMITTED &&
                   tr_resolve(s, tr_var(c, 0)) == tc_parse_sexpr(c, "c"),
               "S14 first schema read binds ?0 = c");

    /* Second read uses fresh schema local x_2 = 2 != 1 while sharing caller ?0 = c */
    tr_use rd2 = {tc_parse_sexpr(c, "(p 2 2 c)"), o_schema};
    tr_firing f2 = {0, 0, NULL, 0, &rd2, 1, NULL, 0, NULL, 0, NULL, 0, NULL, 0};
    check_cond(tr_admits(s, &f2, NULL) == TR_ADMITTED,
               "S14 second schema read uses fresh x_2=2 while sharing ?0=c");

    /* Negative controls: non-linear schema mismatch p(1,2,c) & captured caller conflict p(2,2,d) */
    tr_use rd_bad1 = {tc_parse_sexpr(c, "(p 1 2 c)"), o_schema};
    tr_use rd_bad2 = {tc_parse_sexpr(c, "(p 2 2 d)"), o_schema};
    tr_firing fb1 = {0, 0, NULL, 0, &rd_bad1, 1, NULL, 0, NULL, 0, NULL, 0, NULL, 0};
    tr_firing fb2 = {0, 0, NULL, 0, &rd_bad2, 1, NULL, 0, NULL, 0, NULL, 0, NULL, 0};
    tr_result r1 = {0}, r2 = {0};
    check_cond(tr_admits(s, &fb1, &r1) == TR_REFUSED && r1.reason == TR_UNSOLVABLE &&
                   tr_admits(s, &fb2, &r2) == TR_REFUSED && r2.reason == TR_UNSOLVABLE,
               "S14 refuses non-linear schema mismatch and captured caller conflict");
    tr_state_free(s);
    if (verbose) printf("  [PASS] S14 Stored-schema rules in W with captured caller variable (%s)\n", bname);
    g_passed++;
  }

  /* ---- S15: Native x86-64 Deep DAG Pair-Memo, Trail-Grow (>64), dif/2 & Exact Fuel Boundaries ---- */
  {
    tr_state *s = tr_state_new(c);
    tr_state_set_backend(s, backend);
    uint32_t sym_pair = tr_symbol(c, "dagpair", 2);
    uint32_t sym_cell = tr_symbol(c, "cell", 1);
    /* Create 80 frame variables (?0..?79) with 20 watched disequations (?k != ?(k+1)) */
    tr_make m_vars[80];
    for (uint32_t i = 0; i < 80; i++) {
      tr_term a = tr_local(c, i);
      m_vars[i] = (tr_make){tr_app(c, sym_cell, &a), 0, 0};
    }
    tr_eq ap_init[20];
    for (uint32_t i = 0; i < 20; i++) ap_init[i] = (tr_eq){tr_local(c, i), tr_local(c, i + 40)};
    tr_firing f_init = {80, 0, NULL, 0, NULL, 0, m_vars, 80, NULL, 0, ap_init, 20, NULL, 0};
    check_cond(tr_fire(s, &f_init, NULL) == TR_ADMITTED && tr_vars(s) == 80 && tr_apart_count(s) == 20,
               "S15 setup 80 vars + 20 watched disequations");

    /* Bind all 80 vars in one firing (>64 triggers TC_X86_NEED_TRAIL!) respecting ?k != ?(k+40) */
    tr_eq bind80[80];
    for (uint32_t i = 0; i < 80; i++) bind80[i] = (tr_eq){tr_var(c, i), tr_code(c, (int64_t)(100 + i))};
    tr_firing f_bind80 = {0, 0, NULL, 0, NULL, 0, NULL, 0, bind80, 80, NULL, 0, NULL, 0};
    check_cond(tr_admits(s, &f_bind80, NULL) == TR_ADMITTED,
               "S15 80-binding trail growth + 20 watched dif/2 admitted");

    /* Build a 22-level shared binary DAG (2^22 = 4,194,304 paths, 22 nodes!) */
    tr_term d_a = tr_var(c, 0), d_b = tr_var(c, 1);
    for (int lvl = 0; lvl < 22; lvl++) {
      tr_term pa[2] = {d_a, d_a};
      tr_term pb[2] = {d_b, d_b};
      d_a = tr_app(c, sym_pair, pa);
      d_b = tr_app(c, sym_pair, pb);
    }
    tr_eq dag_eq = {d_a, d_b};
    tr_firing f_dag = {0, 0, NULL, 0, NULL, 0, NULL, 0, &dag_eq, 1, NULL, 0, NULL, 0};
    tr_firing_ext ext_f0 = {NULL, NULL, TR_ASK_AFTER_TELLS, NULL, NULL, true, 0, 1.0, false, NULL, NULL};
    tr_firing_ext ext_f5 = {NULL, NULL, TR_ASK_AFTER_TELLS, NULL, NULL, true, 5, 1.0, false, NULL, NULL};
    tr_firing_ext ext_f500 = {NULL, NULL, TR_ASK_AFTER_TELLS, NULL, NULL, true, 500, 1.0, false, NULL, NULL};
    tr_result rb0 = {0}, rb5 = {0}, rb500 = {0};
    check_cond(tr_admits_ext(s, &f_dag, &ext_f0, &rb0) == TR_BUDGET_EXHAUSTED &&
                   tr_admits_ext(s, &f_dag, &ext_f5, &rb5) == TR_BUDGET_EXHAUSTED &&
                   tr_admits_ext(s, &f_dag, &ext_f500, &rb500) == TR_ADMITTED,
               "S15 22-level shared DAG exhausts fuel=0,5 and solves cleanly in <=500 via pair-memo");
    tr_state_free(s);
    if (verbose) printf("  [PASS] S15 Deep 22-level DAG pair-memo, >64 trail growth & exact fuel boundaries (%s)\n", bname);
    g_passed++;
  }

  /* ---- S16: Multi-Argument Sideways Join & Incremental tc_session Lockstep (All 7 Disciplines) ---- */
  {
    /* Part A: 200-edge 2-hop sideways join over 100 steps via tc_session_run */
    tr_state *s_inc = tr_state_new(c);
    tr_state_set_backend(s_inc, backend);
    uint32_t sym_edge = tr_symbol(c, "s16_edge", 2);
    uint32_t sym_tok = tr_symbol(c, "s16_tok", 1);
    for (int i = 0; i < 200; i++) {
      tr_term ea[2] = {tr_code(c, i), tr_code(c, i + 1)};
      add_row(s_inc, 0, 0, tr_app(c, sym_edge, ea));
    }
    tr_term t0 = tr_code(c, 0);
    add_row(s_inc, 0, 0, tr_app(c, sym_tok, &t0));
    tr_state *s_fresh = tr_state_clone(s_inc);

    tr_term l0 = tr_local(c, 0), l1 = tr_local(c, 1), l2 = tr_local(c, 2);
    tr_term e01_a[2] = {l0, l1}, e12_a[2] = {l1, l2};
    tc_pat tk_tok = {0, tr_app(c, sym_tok, &l0)};
    tc_pat rd_edges[2] = {{0, tr_app(c, sym_edge, e01_a)}, {0, tr_app(c, sym_edge, e12_a)}};
    tc_make_pat mk_tok = {0, tr_app(c, sym_tok, &l2), 0};
    tc_rule hop_rule = {"hop2", 3, 0, &tk_tok, 1, rd_edges, 2, &mk_tok, 1, NULL, 0, NULL, 0,
                        NULL, NULL, 0, TR_ASK_AFTER_TELLS, 1.0, 1.0, 0};
    tc_program hop_prog = {&hop_rule, 1};

    tc_session *sess = tc_session_new(s_inc, &hop_prog);
    size_t steps_inc = tc_session_run(sess, TC_STEP_ONE, TC_STORE_MULTISET, 200);
    tc_session_free(sess);
    size_t steps_fresh = 0;
    while (steps_fresh < 200 && tc_step_program(s_fresh, &hop_prog, TC_STEP_ONE, TC_STORE_MULTISET))
      steps_fresh++;
    tr_term t200 = tr_code(c, 200);
    tr_term goal_tok = tr_app(c, sym_tok, &t200);
    check_cond(steps_inc == 100 && steps_fresh == 100 && has_label(s_inc, goal_tok) &&
                   tr_state_equal(s_inc, s_fresh),
               "S16 200-edge 2-hop join: 100 incremental steps == fresh steps -> (s16_tok 200)");
    tr_state_free(s_inc);
    tr_state_free(s_fresh);

    /* Part B: Exact lockstep tc_session_step == tc_step_program across all 7 disciplines x (MULTISET, SET)
     * with space guards (NONE), frame variables, tells, and external-mutation resync! */
    tc_step_discipline discs[7] = {
        TC_STEP_ONE, TC_STEP_ROUND, TC_STEP_SYNCHRONOUS,
        TC_STEP_BAG, TC_STEP_EVERY, TC_STEP_MAXIMAL, TC_STEP_UNIQUE};
    tc_store_mode smodes[2] = {TC_STORE_MULTISET, TC_STORE_SET};
    bool all_disc_ok = true;
    for (int di = 0; di < 7; di++) {
      for (int si = 0; si < 2; si++) {
        tr_state *sf = tr_state_new(c);
        tr_state_set_backend(sf, backend);
        tr_make mv = {tc_parse_sexpr(c, "(holder $0)"), 0, 0};
        tr_firing fin = {1, 0, NULL, 0, NULL, 0, &mv, 1, NULL, 0, NULL, 0, NULL, 0};
        tr_fire(sf, &fin, NULL);
        add_row(sf, 0, 0, tc_parse_sexpr(c, "(job 1)"));
        add_row(sf, 0, 0, tc_parse_sexpr(c, "(job 2)"));
        add_row(sf, 0, 0, tc_parse_sexpr(c, "(pipe 1 3)"));
        add_row(sf, 0, 0, tc_parse_sexpr(c, "(pipe 2 4)"));
        tr_state *si_st = tr_state_clone(sf);

        tc_pat r0_tk = {0, tc_parse_sexpr(c, "(job $0)")};
        tc_pat r0_rd = {0, tc_parse_sexpr(c, "(pipe $0 $1)")};
        tc_make_pat r0_mk = {0, tc_parse_sexpr(c, "(done $1)"), 0};
        tr_guard r0_g = {TR_G_NONE, tc_parse_sexpr(c, "(stop $0)"), 0, 0, NULL, NULL, 0, NULL, NULL};

        tc_pat r1_rd = {0, tc_parse_sexpr(c, "(done 3)")};
        tc_make_pat r1_mk = {0, tc_parse_sexpr(c, "(stop 2)"), 0};
        tr_eq r1_tl = {tr_var(c, 0), tr_code(c, 77)};
        tr_guard r1_g = {TR_G_NONE, tc_parse_sexpr(c, "(stop 2)"), 0, 0, NULL, NULL, 0, NULL, NULL};

        tc_pat r2_tk = {0, tc_parse_sexpr(c, "(done $0)")};
        tc_make_pat r2_mk = {0, tc_parse_sexpr(c, "(fin $0)"), 0};
        tr_guard r2_g = {TR_G_EQUAL, tr_var(c, 0), tr_code(c, 77), 0, NULL, NULL, 0, NULL, NULL};

        tc_rule rs[3] = {
            {"step_job", 2, 0, &r0_tk, 1, &r0_rd, 1, &r0_mk, 1, NULL, 0, NULL, 0,
             &r0_g, NULL, 1, TR_ASK_AFTER_TELLS, 1.0, 1.0, 0},
            {"gate_stop", 0, 0, NULL, 0, &r1_rd, 1, &r1_mk, 1, &r1_tl, 1, NULL, 0,
             &r1_g, NULL, 1, TR_ASK_AFTER_TELLS, 1.0, 1.0, 0},
            {"finish", 1, 0, &r2_tk, 1, NULL, 0, &r2_mk, 1, NULL, 0, NULL, 0,
             &r2_g, NULL, 1, TR_ASK_AFTER_TELLS, 1.0, 1.0, 0}};
        tc_program pr = {rs, 3};
        tc_session *se = tc_session_new(si_st, &pr);
        for (int step = 0; step < 6; step++) {
          if (step == 3) {
            /* External state mutation control: both states receive an extra row directly. */
            add_row(sf, 0, 0, tc_parse_sexpr(c, "(job 1)"));
            add_row(si_st, 0, 0, tc_parse_sexpr(c, "(job 1)"));
          }
          bool pf = tc_step_program(sf, &pr, discs[di], smodes[si]);
          bool pi = tc_session_step(se, discs[di], smodes[si]);
          if (pf != pi || !tr_state_equal(sf, si_st)) {
            all_disc_ok = false;
            break;
          }
        }
        tc_session_free(se);
        tr_state_free(sf);
        tr_state_free(si_st);
      }
    }
    check_cond(all_disc_ok,
               "S16 tc_session_step == tc_step_program across all 7 disciplines x (MULTISET, SET) + external resync");

    /* A closed shared DAG is an exact key. A shared DAG containing a
       variable still enters the open bucket and may match that key. */
    tr_state *deep = tr_state_new(c);
    tr_state_set_backend(deep, backend);
    uint32_t pair = tr_symbol(c, "s16_pair", 2);
    uint32_t entry = tr_symbol(c, "s16_entry", 1);
    tr_term terms[] = {tr_code(c, 1), tr_code(c, 2), tr_local(c, 0)};
    for (size_t depth = 0; depth < 20; ++depth)
      for (size_t i = 0; i < 3; ++i)
        terms[i] = tr_app(c, pair, (tr_term[]){terms[i], terms[i]});
    tr_make rows[3];
    for (size_t i = 0; i < 3; ++i)
      rows[i] = (tr_make){.label = tr_app(c, entry, &terms[i]), .id = i + 1};
    tr_firing seed = {.locals = 1, .makes = rows, .nmakes = 3};
    check_cond(tr_fire(deep, &seed, NULL) == TR_ADMITTED, "S16 seed deep indexed terms");
    tc_pat take = {0, rows[0].label};
    tc_rule consume = {.name = "deep", .takes = &take, .ntakes = 1};
    tc_program deep_prog = {&consume, 1};
    check_cond(tc_step_program(deep, &deep_prog, TC_STEP_ONE, TC_STORE_MULTISET) &&
                   tc_step_program(deep, &deep_prog, TC_STEP_ONE, TC_STORE_MULTISET) &&
                   !tc_step_program(deep, &deep_prog, TC_STEP_ONE, TC_STORE_MULTISET) &&
                   tr_present_count(deep) == 1 && tr_present(deep, 2, NULL),
               "S16 exact and open DAG rows match; the other closed row stays");
    tr_state_free(deep);

    tr_term alias[] = {tc_parse_sexpr(c, "Cold"), tc_parse_sexpr(c, "Warm")};
    tc_pat cold = {0, alias[0]};
    tc_rule match_cold = {.name = "match-cold", .takes = &cold, .ntakes = 1};
    tc_program conversion = {&match_cold, 1};
    tr_state *regional = tr_state_new(c);
    tr_state_set_backend(regional, backend);
    tr_occ warm = add_row(regional, 0, 0, alias[1]);
    tc_session *conversion_session = tc_session_new(regional, &conversion);
    check_cond(!tc_session_step(conversion_session, TC_STEP_ONE, TC_STORE_MULTISET),
               "S16 the raw mismatch is real outside conversion");
    tr_state_set_theory(regional, alias_normalize, alias);
    tr_use use = {alias[0], warm};
    tr_firing chosen = {.takes = &use, .ntakes = 1};
    tr_state *rebuilt = tr_state_clone(regional);
    check_cond(tr_admits(regional, &chosen, NULL) == TR_ADMITTED &&
                   tc_step_program(rebuilt, &conversion, TC_STEP_ONE, TC_STORE_MULTISET) &&
                   tc_session_step(conversion_session, TC_STEP_ONE, TC_STORE_MULTISET) &&
                   tr_state_equal(regional, rebuilt) && tr_present_count(regional) == 0,
               "S16 fresh enumeration and an existing session both find the conversion match");
    tc_session_free(conversion_session);
    tr_state_free(rebuilt);
    tr_state_free(regional);

    regional = tr_state_new(c);
    tr_state_set_backend(regional, backend);
    tr_state_set_theory(regional, alias_normalize, alias);
    tr_term trigger = tc_parse_sexpr(c, "trigger");
    add_row(regional, 0, 0, trigger);
    tc_pat listen = {0, trigger};
    tc_make_pat publish = {0, alias[1], 0};
    tc_rule rules[] = {
        {.name = "emit-warm", .takes = &listen, .ntakes = 1, .makes = &publish, .nmakes = 1},
        match_cold};
    tc_program wake = {rules, 2};
    conversion_session = tc_session_new(regional, &wake);
    check_cond(tc_session_step(conversion_session, TC_STEP_ONE, TC_STORE_MULTISET) &&
                   has_label(regional, alias[1]) &&
                   tc_session_step(conversion_session, TC_STEP_ONE, TC_STORE_MULTISET) &&
                   tr_present_count(regional) == 0,
               "S16 a newly published conversion match wakes the incremental session");
    tc_session_free(conversion_session);
    tr_state_free(regional);

    /* In this cycle every proper nonempty group leaves a guard unsupported. */
    tr_state *cycle_start = tr_state_new(c);
    tr_state_set_backend(cycle_start, backend);
    tr_make links[] = {
        {.label = tc_parse_sexpr(c, "(cycle $0 $1)")},
        {.label = tc_parse_sexpr(c, "(cycle $1 $2)")},
        {.label = tc_parse_sexpr(c, "(cycle $2 $0)")},
    };
    tr_firing place_cycle = {.locals = 3, .makes = links, .nmakes = 3};
    check_cond(tr_fire(cycle_start, &place_cycle, NULL) == TR_ADMITTED,
               "S16 seed the joint-only cycle");
    tc_pat take_link = {0, links[0].label};
    tr_term finished = tc_parse_sexpr(c, "cycle-complete");
    tc_make_pat emit = {0, finished, 0};
    tr_eq put_one = {tr_local(c, 0), tr_code(c, 1)};
    tr_guard ask_one = {.kind = TR_G_EQUAL, .a = tr_local(c, 1), .b = tr_code(c, 1)};
    tc_rule step = {.name = "cycle", .locals = 2, .takes = &take_link, .ntakes = 1,
                    .makes = &emit, .nmakes = 1, .tells = &put_one, .ntells = 1,
                    .guards = &ask_one, .nguards = 1};
    tc_program cycle = {&step, 1};
    tc_step_discipline joint_modes[] = {TC_STEP_MAXIMAL, TC_STEP_SYNCHRONOUS};
    for (size_t i = 0; i < sizeof joint_modes / sizeof *joint_modes; i++) {
      tr_state *fresh = tr_state_clone(cycle_start);
      tr_state *incremental = tr_state_clone(cycle_start);
      tc_session *session = tc_session_new(incremental, &cycle);
      check_cond(tc_step_program(fresh, &cycle, joint_modes[i], TC_STORE_MULTISET) &&
                     tc_session_step(session, joint_modes[i], TC_STORE_MULTISET) &&
                     tr_state_equal(fresh, incremental) &&
                     tr_present_count(incremental) == 3 && has_label(incremental, finished) &&
                     !tc_session_step(session, joint_modes[i], TC_STORE_MULTISET),
                 "S16 both schedulers find the whole guard cycle and consume its edges");
      tc_session_free(session);
      tr_state_free(incremental);
      tr_state_free(fresh);
    }
    tr_state_free(cycle_start);
    if (verbose) printf("  [PASS] S16 Multi-argument sideways join & incremental tc_session lockstep (%s)\n", bname);
    g_passed++;
  }

  /* ---- S17: Four First-Order Witness Families (Snapshot-Read Cut, All-Maximal Antichain, 17-Ring, Live Veto) ---- */
  {
    /* Family 1: Snapshot-read cut (SYNCHRONOUS + BeforeTells vs AfterTells, zero tells) */
    tr_term row7 = tc_parse_sexpr(c, "(row 7)");
    tr_term rowY = tc_parse_sexpr(c, "(row $0)");
    tr_term gone = tc_parse_sexpr(c, "(gone)");
    tr_term seen = tc_parse_sexpr(c, "(seen)");
    tc_pat tk_row7 = {0, row7};
    tc_pat rd_rowY = {0, rowY};
    tc_make_pat mk_gone = {0, gone, 0};
    tc_make_pat mk_seen = {0, seen, 0};
    tr_guard g_y7 = {.kind = TR_G_EQUAL, .a = tr_local(c, 0), .b = tr_code(c, 7)};
    for (int ci = 0; ci < 2; ci++) {
      tr_ask_cut cut = (ci == 0) ? TR_ASK_BEFORE_TELLS : TR_ASK_AFTER_TELLS;
      tc_rule rs[2] = {
          {.name = "take_row", .locals = 0, .takes = &tk_row7, .ntakes = 1,
           .makes = &mk_gone, .nmakes = 1, .ask_cut = cut},
          {.name = "read_row", .locals = 1, .reads = &rd_rowY, .nreads = 1,
           .makes = &mk_seen, .nmakes = 1, .guards = &g_y7, .nguards = 1, .ask_cut = cut}};
      tc_program pr = {rs, 2};
      tr_state *ss = tr_state_new(c);
      tr_state_set_backend(ss, backend);
      add_row(ss, 0, 0, row7);
      check_cond(tc_step_program(ss, &pr, TC_STEP_SYNCHRONOUS, TC_STORE_MULTISET) &&
                     tr_present_count(ss) == 2 && has_label(ss, gone) && has_label(ss, seen),
                 "S17 Family 1: SYNCHRONOUS snapshot-read emits both (gone) and (seen) under both cuts");
      tr_state_free(ss);

      /* Strict MAXIMAL exclusion cannot take and read the same occurrence together. */
      tr_state *sm = tr_state_new(c);
      tr_state_set_backend(sm, backend);
      add_row(sm, 0, 0, row7);
      tc_outcome_list mouts = {0};
      tc_enumerate_maximal(sm, &pr, false, TC_STORE_MULTISET, NULL, &mouts);
      check_cond(mouts.finished && mouts.count == 2,
                 "S17 Family 1: strict MAXIMAL yields two incompatible singleton groups (take vs read)");
      tc_outcome_list_free(&mouts);
      tr_state_free(sm);
    }

    /* Family 2: Hollow cube (X=Y, X=1, Y=2) admits all 3 pairs, refuses triple */
    {
      tr_state *sh = tr_state_new(c);
      tr_state_set_backend(sh, backend);
      uint32_t vx = intro_var(sh, c, "hx");
      uint32_t vy = intro_var(sh, c, "hy");
      tr_term tx = tr_var(c, vx), ty = tr_var(c, vy);
      add_row(sh, 0, 0, tc_parse_sexpr(c, "(hc 1)"));
      add_row(sh, 0, 0, tc_parse_sexpr(c, "(hc 2)"));
      add_row(sh, 0, 0, tc_parse_sexpr(c, "(hc 3)"));
      tc_pat p1 = {0, tc_parse_sexpr(c, "(hc 1)")};
      tc_pat p2 = {0, tc_parse_sexpr(c, "(hc 2)")};
      tc_pat p3 = {0, tc_parse_sexpr(c, "(hc 3)")};
      tc_make_pat m1 = {0, tc_parse_sexpr(c, "(hd 1)"), 0};
      tc_make_pat m2 = {0, tc_parse_sexpr(c, "(hd 2)"), 0};
      tc_make_pat m3 = {0, tc_parse_sexpr(c, "(hd 3)"), 0};
      tr_eq e1 = {tx, ty}, e2 = {tx, tr_code(c, 1)}, e3 = {ty, tr_code(c, 2)};
      tc_rule hr[3] = {
          {.name = "h1", .takes = &p1, .ntakes = 1, .makes = &m1, .nmakes = 1, .tells = &e1, .ntells = 1},
          {.name = "h2", .takes = &p2, .ntakes = 1, .makes = &m2, .nmakes = 1, .tells = &e2, .ntells = 1},
          {.name = "h3", .takes = &p3, .ntakes = 1, .makes = &m3, .nmakes = 1, .tells = &e3, .ntells = 1}};
      tc_program hp = {hr, 3};
      tc_outcome_list houts = {0};
      tc_enumerate_maximal(sh, &hp, false, TC_STORE_MULTISET, NULL, &houts);
      check_cond(houts.finished && houts.count == 3,
                 "S17 Family 2: hollow cube maximal enumeration returns all 3 two-member successors");
      tc_outcome_list_free(&houts);
      tr_state_free(sh);
    }

    /* Family 3a: 17-member cycle + 1 independent seed under BeforeTells + budget exhaustion */
    {
      tr_state *s17 = tr_state_new(c);
      tr_state_set_backend(s17, backend);
      tr_make init_m[18];
      for (int i = 0; i < 17; i++) {
        char buf[64];
        snprintf(buf, sizeof buf, "(ring17 %d $%d $%d)", i, i, (i + 1) % 17);
        init_m[i] = (tr_make){tc_parse_sexpr(c, buf), 0, 0};
      }
      init_m[17] = (tr_make){tc_parse_sexpr(c, "(seed17)"), 0, 0};
      tr_firing finit = {.locals = 17, .makes = init_m, .nmakes = 18};
      check_cond(tr_fire(s17, &finit, NULL) == TR_ADMITTED, "S17 seed 17-member ring + indep");

      tc_pat r_pat[17];
      tc_make_pat r_mk[17];
      tr_guard r_grd[17];
      tc_rule rules18[18];
      char rnames[18][16];
      tr_term l0 = tr_local(c, 0), l1 = tr_local(c, 1);
      tr_term one = tr_code(c, 1);
      for (int i = 0; i < 17; i++) {
        char buf[64];
        snprintf(rnames[i], sizeof rnames[i], "ring%d", i);
        snprintf(buf, sizeof buf, "(ring17 %d $0 $1)", i);
        r_pat[i] = (tc_pat){0, tc_parse_sexpr(c, buf)};
        snprintf(buf, sizeof buf, "(done17 %d)", i);
        r_mk[i] = (tc_make_pat){0, tc_parse_sexpr(c, buf), 0};
        /* Matching binds $0 = 1 via pattern when paired with (ring17 i 1 $1) — use explicit match-supported chain:
         * Each member matches (ring17 i $0 $1) and binds $0 to 1 via matching an auxiliary (one 1) read?
         * Even simpler: match (ring17 i 1 $1) so matching itself equates v_i = 1, and ask $1 = 1! */
        snprintf(buf, sizeof buf, "(ring17 %d 1 $0)", i);
        r_pat[i] = (tc_pat){0, tc_parse_sexpr(c, buf)};
        r_grd[i] = (tr_guard){.kind = TR_G_EQUAL, .a = l0, .b = one};
        rules18[i] = (tc_rule){
            .name = rnames[i], .locals = 1, .takes = &r_pat[i], .ntakes = 1,
            .makes = &r_mk[i], .nmakes = 1, .guards = &r_grd[i], .nguards = 1,
            .ask_cut = TR_ASK_BEFORE_TELLS};
      }
      (void)l1;
      tc_pat p_seed = {0, tc_parse_sexpr(c, "(seed17)")};
      tc_make_pat m_seed = {0, tc_parse_sexpr(c, "(indep17)"), 0};
      rules18[17] = (tc_rule){
          .name = "indep17", .takes = &p_seed, .ntakes = 1, .makes = &m_seed, .nmakes = 1,
          .ask_cut = TR_ASK_BEFORE_TELLS};
      tc_program prog18 = {rules18, 18};

      tc_outcome_list o18 = {0};
      tc_enumerate_maximal(s17, &prog18, false, TC_STORE_MULTISET, NULL, &o18);
      check_cond(o18.finished && o18.count == 1 && tr_present_count(o18.states[0]) == 18 &&
                     has_label(o18.states[0], tc_parse_sexpr(c, "(indep17)")) &&
                     has_label(o18.states[0], tc_parse_sexpr(c, "(done17 16)")),
                 "S17 Family 3a: 17-member BeforeTells cycle + indep fires all 18 in one maximal group");
      tc_outcome_list_free(&o18);

      /* Tight fuel budget reports finished = false distinctly from empty search. */
      tc_search_budget tight = {.has_budget = true, .budget = 1};
      tc_outcome_list o18_b = {0};
      tc_enumerate_maximal(s17, &prog18, false, TC_STORE_MULTISET, &tight, &o18_b);
      check_cond(!o18_b.finished,
                 "S17 Family 3a: tight budget=1 on 17-ring reports finished=false");
      tc_outcome_list_free(&o18_b);
      tr_state_free(s17);
    }

    /* Family 3b: 3-member ring + competing skip + independent seed -> BOTH maximal groups (sizes 2 & 4) */
    {
      tr_state *sc = tr_state_new(c);
      tr_state_set_backend(sc, backend);
      tr_make init_c[4] = {
          {.label = tc_parse_sexpr(c, "(c3 0 $0 $1)")},
          {.label = tc_parse_sexpr(c, "(c3 1 $1 $2)")},
          {.label = tc_parse_sexpr(c, "(c3 2 $2 $0)")},
          {.label = tc_parse_sexpr(c, "(c3_seed)")}};
      tr_firing fc = {.locals = 3, .makes = init_c, .nmakes = 4};
      check_cond(tr_fire(sc, &fc, NULL) == TR_ADMITTED, "S17 seed competing-take 3-ring");
      tc_pat p_seed = {0, tc_parse_sexpr(c, "(c3_seed)")};
      tc_make_pat m_seed = {0, tc_parse_sexpr(c, "(c3_indep)"), 0};
      tc_pat p_skip = {0, tc_parse_sexpr(c, "(c3 0 $0 $1)")};
      tc_make_pat m_skip = {0, tc_parse_sexpr(c, "(c3_skip)"), 0};
      tc_pat pr0 = {0, tc_parse_sexpr(c, "(c3 0 1 $0)")};
      tc_pat pr1 = {0, tc_parse_sexpr(c, "(c3 1 1 $0)")};
      tc_pat pr2 = {0, tc_parse_sexpr(c, "(c3 2 1 $0)")};
      tc_make_pat mr0 = {0, tc_parse_sexpr(c, "(c3_d 0)"), 0};
      tc_make_pat mr1 = {0, tc_parse_sexpr(c, "(c3_d 1)"), 0};
      tc_make_pat mr2 = {0, tc_parse_sexpr(c, "(c3_d 2)"), 0};
      tr_guard g1 = {.kind = TR_G_EQUAL, .a = tr_local(c, 0), .b = tr_code(c, 1)};
      tc_rule crules[5] = {
          {.name = "indep", .takes = &p_seed, .ntakes = 1, .makes = &m_seed, .nmakes = 1, .ask_cut = TR_ASK_BEFORE_TELLS},
          {.name = "skip", .locals = 2, .takes = &p_skip, .ntakes = 1, .makes = &m_skip, .nmakes = 1, .ask_cut = TR_ASK_BEFORE_TELLS},
          {.name = "r0", .locals = 1, .takes = &pr0, .ntakes = 1, .makes = &mr0, .nmakes = 1, .guards = &g1, .nguards = 1, .ask_cut = TR_ASK_BEFORE_TELLS},
          {.name = "r1", .locals = 1, .takes = &pr1, .ntakes = 1, .makes = &mr1, .nmakes = 1, .guards = &g1, .nguards = 1, .ask_cut = TR_ASK_BEFORE_TELLS},
          {.name = "r2", .locals = 1, .takes = &pr2, .ntakes = 1, .makes = &mr2, .nmakes = 1, .guards = &g1, .nguards = 1, .ask_cut = TR_ASK_BEFORE_TELLS}};
      tc_program cprog = {crules, 5};
      tc_outcome_list couts = {0};
      tc_enumerate_maximal(sc, &cprog, false, TC_STORE_MULTISET, NULL, &couts);
      bool saw_size2 = false, saw_size4 = false;
      for (size_t i = 0; i < couts.count; i++) {
        if (has_label(couts.states[i], tc_parse_sexpr(c, "(c3_indep)")) &&
            has_label(couts.states[i], tc_parse_sexpr(c, "(c3_skip)")))
          saw_size2 = true;
        if (has_label(couts.states[i], tc_parse_sexpr(c, "(c3_indep)")) &&
            has_label(couts.states[i], tc_parse_sexpr(c, "(c3_d 0)")) &&
            has_label(couts.states[i], tc_parse_sexpr(c, "(c3_d 1)")) &&
            has_label(couts.states[i], tc_parse_sexpr(c, "(c3_d 2)")))
          saw_size4 = true;
      }
      check_cond(couts.finished && couts.count == 2 && saw_size2 && saw_size4,
                 "S17 Family 3b: competing take returns BOTH incomparable maximal groups (sizes 2 and 4)");
      tc_outcome_list_free(&couts);
      tr_state_free(sc);
    }

    /* Family 4: Live publication with general guard (job A inserts veto for job B vs unrelated arrival) */
    {
      tr_state *sl = tr_state_new(c);
      tr_state_set_backend(sl, backend);
      tr_occ oa = add_row(sl, 0, 0, tc_parse_sexpr(c, "(job a)"));
      tr_occ ob = add_row(sl, 0, 0, tc_parse_sexpr(c, "(job b)"));
      tr_use ta = {tc_parse_sexpr(c, "(job a)"), oa};
      tr_use tb = {tc_parse_sexpr(c, "(job b)"), ob};
      tr_make ma[2] = {{tc_parse_sexpr(c, "(done a)"), 0, 0}, {tc_parse_sexpr(c, "(veto b)"), 0, 0}};
      tr_make mb = {tc_parse_sexpr(c, "(done b)"), 0, 0};
      tr_guard gb_none = {.kind = TR_G_NONE, .a = tc_parse_sexpr(c, "(veto b)")};
      tc_proposal pa = {.takes = &ta, .ntakes = 1, .makes = ma, .nmakes = 2, .space = 0};
      tc_proposal pb = {.takes = &tb, .ntakes = 1, .makes = &mb, .nmakes = 1, .space = 0,
                        .guards = &gb_none, .nguards = 1};
      /* Both initially eligible on entry snapshot */
      check_cond(tc_commit_proposal(sl, NULL, &pa, TC_CONTRACT_ELIGIBLE, false) == TR_ADMITTED &&
                     tc_commit_proposal(sl, NULL, &pb, TC_CONTRACT_ELIGIBLE, false) == TR_ADMITTED,
                 "S17 Family 4: both job A and job B eligible initially");
      /* Case 4a: Job A commits and inserts (veto b) -> Job B refused against live store */
      tr_state *sv = tr_state_clone(sl);
      check_cond(tc_commit_proposal(sv, NULL, &pa, TC_CONTRACT_ELIGIBLE, true) == TR_ADMITTED &&
                     tc_commit_proposal(sv, NULL, &pb, TC_CONTRACT_ELIGIBLE, true) == TR_REFUSED &&
                     has_label(sv, tc_parse_sexpr(c, "(job b)")) &&
                     has_label(sv, tc_parse_sexpr(c, "(veto b)")) &&
                     !has_label(sv, tc_parse_sexpr(c, "(done b)")),
                 "S17 Family 4a: veto inserted by job A blocks live commit of job B");
      /* Case 4b: Unrelated arrival allows both jobs to complete */
      tr_state *su = tr_state_clone(sl);
      add_row(su, 0, 0, tc_parse_sexpr(c, "(unrelated 99)"));
      tr_make ma_clean = {tc_parse_sexpr(c, "(done a)"), 0, 0};
      tc_proposal pa_clean = {.takes = &ta, .ntakes = 1, .makes = &ma_clean, .nmakes = 1, .space = 0};
      check_cond(tc_commit_proposal(su, NULL, &pa_clean, TC_CONTRACT_ELIGIBLE, true) == TR_ADMITTED &&
                     tc_commit_proposal(su, NULL, &pb, TC_CONTRACT_ELIGIBLE, true) == TR_ADMITTED &&
                     has_label(su, tc_parse_sexpr(c, "(done a)")) &&
                     has_label(su, tc_parse_sexpr(c, "(done b)")),
                 "S17 Family 4b: unrelated arrival allows both job A and job B to finish");
      tr_state_free(sv);
      tr_state_free(su);
      tr_state_free(sl);
    }

    if (verbose) printf("  [PASS] S17 First-order witness families (snapshot-read cut, hollow cube, 17-ring, competing maximal, live veto) (%s)\n", bname);
    g_passed++;
  }

  tr_ctx_free(c);
  if (g_failed == before_fail)
    printf("tcalc_showcase [%s]: 17/17 showcases passed, 0 failed\n", bname);
}

/* ============================================================================================
 * Stdin oracle protocol shared by the five reference routes.
 * ========================================================================================== */

static int cmp_cstr_ptr(const void *a, const void *b) {
  return strcmp(*(const char *const *)a, *(const char *const *)b);
}

static void print_sorted_labels(const tr_state *st) {
  tr_ctx *c = tr_state_ctx(st);
  size_t n = tr_present_count(st);
  if (n == 0) {
    fputs("[]", stdout);
    return;
  }
  char **strs = malloc(n * sizeof *strs);
  size_t k = 0;
  for (tr_occ o = tr_next_present(st, 0, NULL); o && k < n; o = tr_next_present(st, o, NULL)) {
    tr_term l = TR_NONE;
    tr_present(st, o, &l);
    char *buf = NULL;
    size_t blen = 0;
    FILE *m = open_memstream(&buf, &blen);
    tc_print_sexpr(m, c, l);
    fclose(m);
    strs[k++] = buf;
  }
  qsort(strs, k, sizeof *strs, cmp_cstr_ptr);
  putchar('[');
  for (size_t i = 0; i < k; i++) {
    if (i) fputs(", ", stdout);
    fputs(strs[i], stdout);
    free(strs[i]);
  }
  putchar(']');
  free(strs);
}

static char *trim_str(char *s) {
  while (isspace((unsigned char)*s)) s++;
  size_t n = strlen(s);
  while (n && isspace((unsigned char)s[n - 1])) s[--n] = '\0';
  return s;
}

static void run_oracle_mode(tr_backend backend) {
  tr_ctx *c = tr_ctx_new();
  tr_state *st = tr_state_new(c);
  tr_state_set_backend(st, backend);
  char line[8192];
  while (fgets(line, sizeof line, stdin)) {
    char *s = trim_str(line);
    if (!*s || *s == '#') continue;
    if (strcmp(s, "RESET") == 0) {
      tr_state_free(st);
      st = tr_state_new(c);
      tr_state_set_backend(st, backend);
      continue;
    }
    if (strncmp(s, "SET ", 4) == 0) {
      char *tok = strtok(s + 4, " \t");
      while (tok) {
        if (strcmp(tok, "eta=1") == 0) tr_state_set_eta(st, true);
        else if (strcmp(tok, "eta=0") == 0) tr_state_set_eta(st, false);
        else if (strcmp(tok, "pair_eta=1") == 0) tr_state_set_pair_eta(st, true);
        else if (strcmp(tok, "pair_eta=0") == 0) tr_state_set_pair_eta(st, false);
        else if (strcmp(tok, "rational=1") == 0) tr_state_set_rational(st, true);
        else if (strcmp(tok, "rational=0") == 0) tr_state_set_rational(st, false);
        tok = strtok(NULL, " \t");
      }
      continue;
    }
    if (strcmp(s, "CLEAR_BUBBLES") == 0) {
      tr_state_clear_bubbles(st);
      continue;
    }
    if (strncmp(s, "BUBBLE ", 7) == 0) {
      char *bar = strchr(s + 7, '|');
      if (bar) {
        *bar = '\0';
        tr_term l = tc_parse_sexpr(c, trim_str(s + 7));
        tr_term r = tc_parse_sexpr(c, trim_str(bar + 1));
        if (l && r) tr_state_add_bubble_eq(st, l, r);
      }
      continue;
    }
    if (strncmp(s, "LEVEL ", 6) == 0) {
      char *k = strtok(s + 6, " \t");
      char *idx_s = strtok(NULL, " \t");
      char *lvl_s = strtok(NULL, " \t");
      if (k && idx_s && lvl_s) {
        uint32_t idx = (uint32_t)strtoul(idx_s, NULL, 10);
        uint32_t lvl = (uint32_t)strtoul(lvl_s, NULL, 10);
        if (strcmp(k, "var") == 0) tr_state_set_var_level(st, idx, lvl);
        else if (strcmp(k, "name") == 0) tr_state_set_name_level(st, idx, lvl);
      }
      continue;
    }
    if (strncmp(s, "RESOLVE ", 8) == 0) {
      tr_term t = tc_parse_sexpr(c, trim_str(s + 8));
      tr_term r = tr_resolve(st, t);
      fputs("RESOLVED ", stdout);
      tc_print_sexpr(stdout, c, r);
      putchar('\n');
      fflush(stdout);
      continue;
    }
    if (strncmp(s, "FIRE", 4) == 0) {
      uint32_t locals = 0, fresh = 0;
      tr_ask_cut cut = TR_ASK_AFTER_TELLS;
      bool has_budget = false;
      uint64_t budget = 0;
      uint32_t llevels_buf[256] = {0}, flevels_buf[256] = {0};
      bool has_llevels = false, has_flevels = false;
      char *tok = strtok(s + 4, " \t");
      while (tok) {
        if (strncmp(tok, "locals=", 7) == 0) locals = (uint32_t)strtoul(tok + 7, NULL, 10);
        else if (strncmp(tok, "fresh=", 6) == 0) fresh = (uint32_t)strtoul(tok + 6, NULL, 10);
        else if (strcmp(tok, "cut=before") == 0) cut = TR_ASK_BEFORE_TELLS;
        else if (strcmp(tok, "cut=after") == 0) cut = TR_ASK_AFTER_TELLS;
        else if (strncmp(tok, "llevels=", 8) == 0) {
          has_llevels = true;
          char *p = tok + 8;
          size_t idx = 0;
          while (*p && idx < 256) {
            llevels_buf[idx++] = (uint32_t)strtoul(p, &p, 10);
            if (*p == ',') p++;
          }
        } else if (strncmp(tok, "flevels=", 8) == 0) {
          has_flevels = true;
          char *p = tok + 8;
          size_t idx = 0;
          while (*p && idx < 256) {
            flevels_buf[idx++] = (uint32_t)strtoul(p, &p, 10);
            if (*p == ',') p++;
          }
        } else if (strncmp(tok, "budget=", 7) == 0) {
          long long b = strtoll(tok + 7, NULL, 10);
          if (b >= 0) {
            has_budget = true;
            budget = (uint64_t)b;
          }
        }
        tok = strtok(NULL, " \t");
      }
      tr_use takes[256], reads[256];
      tr_make makes[256];
      uint32_t make_spaces[256];
      tr_eq tells[256], apart[256];
      tr_guard guards[256];
      tr_guard_ext gexts[256];
      tr_occ seen_pool[64][32];
      tr_term bag_pool[64][32];
      size_t nt = 0, nr = 0, nm = 0, ntl = 0, nap = 0, ng = 0;

      while (fgets(line, sizeof line, stdin)) {
        char *b = trim_str(line);
        if (strcmp(b, "END") == 0) break;
        char *sp = strchr(b, ' ');
        if (!sp) continue;
        *sp++ = '\0';
        sp = trim_str(sp);
        if (strcmp(b, "TAKE") == 0) {
          if (nt >= 256) abort();
          char *p = strchr(sp, ' ');
          *p++ = '\0';
          takes[nt++] = (tr_use){tc_parse_sexpr(c, trim_str(p)), strtoull(sp, NULL, 10)};
        } else if (strcmp(b, "READ") == 0) {
          if (nr >= 256) abort();
          char *p = strchr(sp, ' ');
          *p++ = '\0';
          reads[nr++] = (tr_use){tc_parse_sexpr(c, trim_str(p)), strtoull(sp, NULL, 10)};
        } else if (strcmp(b, "MAKE") == 0) {
          if (nm >= 256) abort();
          char *p1 = strchr(sp, ' '); *p1++ = '\0'; p1 = trim_str(p1);
          char *p2 = strchr(p1, ' '); *p2++ = '\0'; p2 = trim_str(p2);
          char *p3 = strchr(p2, ' '); *p3++ = '\0'; p3 = trim_str(p3);
          make_spaces[nm] = (uint32_t)strtoul(sp, NULL, 10);
          makes[nm++] = (tr_make){tc_parse_sexpr(c, p3), strtoull(p2, NULL, 10),
                                  (uint32_t)strtoul(p1, NULL, 10)};
        } else if (strcmp(b, "TELL") == 0 || strcmp(b, "APART") == 0 ||
                   strcmp(b, "EQ") == 0 || strcmp(b, "DIFF") == 0 ||
                   strcmp(b, "LT") == 0 || strcmp(b, "LE") == 0) {
          char *bar = strchr(sp, '|');
          *bar++ = '\0';
          tr_term ta = tc_parse_sexpr(c, trim_str(sp));
          tr_term tb = tc_parse_sexpr(c, trim_str(bar));
          if (strcmp(b, "TELL") == 0) { if (ntl >= 256) abort(); tells[ntl++] = (tr_eq){ta, tb}; }
          else if (strcmp(b, "APART") == 0) { if (nap >= 256) abort(); apart[nap++] = (tr_eq){ta, tb}; }
          else {
            if (ng >= 256) abort();
            tr_guard_kind k = strcmp(b, "EQ") == 0 ? TR_G_EQUAL
                            : strcmp(b, "DIFF") == 0 ? TR_G_DIFFERENT
                            : strcmp(b, "LT") == 0 ? TR_G_LESS : TR_G_LE;
            guards[ng] = (tr_guard){k, ta, tb, 0, NULL, NULL, 0, NULL, NULL};
            gexts[ng] = (tr_guard_ext){0};
            ng++;
          }
        } else if (strcmp(b, "ANY") == 0 || strcmp(b, "NONE") == 0) {
          if (ng >= 256) abort();
          char *p = strchr(sp, ' '); *p++ = '\0';
          uint32_t gsp = (uint32_t)strtoul(sp, NULL, 10);
          guards[ng] = (tr_guard){strcmp(b, "ANY") == 0 ? TR_G_ANY : TR_G_NONE,
                                  tc_parse_sexpr(c, trim_str(p)), 0, 0, NULL, NULL, 0, NULL, NULL};
          gexts[ng] = (tr_guard_ext){gsp, 0, 0, NULL, 0, NULL, 0, false, false, 0};
          ng++;
        } else if (strcmp(b, "COUNT") == 0) {
          if (ng >= 256) abort();
          char *p1 = strchr(sp, ' '); *p1++ = '\0'; p1 = trim_str(p1);
          char *p2 = strchr(p1, ' '); *p2++ = '\0'; p2 = trim_str(p2);
          guards[ng] = (tr_guard){TR_G_COUNT, tc_parse_sexpr(c, p2), 0,
                                  (size_t)strtoull(p1, NULL, 10), NULL, NULL, 0, NULL, NULL};
          gexts[ng] = (tr_guard_ext){(uint32_t)strtoul(sp, NULL, 10), 0, 0, NULL, 0, NULL, 0, false, false, 0};
          ng++;
        } else if (strcmp(b, "COLLECT") == 0 || strcmp(b, "QUERY") == 0) {
          if (ng >= 64) abort();
          char *p1 = strchr(sp, ' '); *p1++ = '\0'; p1 = trim_str(p1);
          char *p2 = strchr(p1, ' '); *p2++ = '\0'; p2 = trim_str(p2);
          size_t ns = 0;
          if (strcmp(p1, "-") != 0) {
            char *q = p1;
            while (q && *q) {
              if (ns >= 32) abort();
              char *comma = strchr(q, ',');
              if (comma) *comma++ = '\0';
              seen_pool[ng][ns++] = strtoull(q, NULL, 10);
              q = comma;
            }
          }
          tr_guard_kind k = strcmp(b, "QUERY") == 0 ? TR_G_QUERY : TR_G_COLLECT;
          guards[ng] = (tr_guard){k, tc_parse_sexpr(c, p2), 0, 0, NULL,
                                  seen_pool[ng], ns, NULL, NULL};
          gexts[ng] = (tr_guard_ext){(uint32_t)strtoul(sp, NULL, 10), 0, 0, NULL, 0, NULL, 0, false, false, 0};
          ng++;
        } else if (strcmp(b, "AGG") == 0) {
          if (ng >= 64) abort();
          char *p1 = strchr(sp, ' '); *p1++ = '\0'; p1 = trim_str(p1);
          char *p2 = strchr(p1, ' '); *p2++ = '\0'; p2 = trim_str(p2);
          char *p3 = strchr(p2, ' '); *p3++ = '\0'; p3 = trim_str(p3);
          char *p4 = strchr(p3, ' '); *p4++ = '\0'; p4 = trim_str(p4);
          tr_agg_kind ak = strcmp(p1, "SIZE") == 0 ? TR_AGG_SIZE
                         : strcmp(p1, "SUM") == 0 ? TR_AGG_SUM
                         : strcmp(p1, "MIN") == 0 ? TR_AGG_MIN : TR_AGG_MAX;
          int32_t sarg = (int32_t)strtol(p2, NULL, 10);
          int64_t expv = (int64_t)strtoll(p3, NULL, 10);
          guards[ng] = (tr_guard){TR_G_AGGREGATE, tc_parse_sexpr(c, p4), 0, 0, NULL, NULL, 0, NULL, NULL};
          gexts[ng] = (tr_guard_ext){(uint32_t)strtoul(sp, NULL, 10), ak, expv, NULL, 0, NULL, 0, false, true, sarg};
          ng++;
        } else if (strcmp(b, "AGGBAG") == 0) {
          if (ng >= 64) abort();
          char *bar = strchr(sp, '|'); *bar++ = '\0';
          char *lhs = trim_str(sp), *rhs = trim_str(bar);
          char *p1 = strchr(lhs, ' '); *p1++ = '\0'; p1 = trim_str(p1);
          uint32_t gsp = (uint32_t)strtoul(lhs, NULL, 10);
          size_t nb = 0;
          if (strcmp(rhs, "-") != 0 && *rhs != '\0') {
            char *q = rhs;
            while (q && *q) {
              if (nb >= 32) abort();
              char *semi = strchr(q, ';');
              if (semi) *semi++ = '\0';
              char *item = trim_str(q);
              if (*item) bag_pool[ng][nb++] = tc_parse_sexpr(c, item);
              q = semi;
            }
          }
          guards[ng] = (tr_guard){TR_G_AGGREGATE, tc_parse_sexpr(c, p1), 0, 0, NULL, NULL, 0, NULL, NULL};
          gexts[ng] = (tr_guard_ext){gsp, TR_AGG_BAG, 0, nb ? bag_pool[ng] : NULL, nb, NULL, 0, false, false, 0};
          ng++;
        } else if (strcmp(b, "BEST") == 0) {
          if (ng >= 64) abort();
          char *p1 = strchr(sp, ' '); *p1++ = '\0'; p1 = trim_str(p1);
          char *p2 = strchr(p1, ' '); *p2++ = '\0'; p2 = trim_str(p2);
          char *p3 = strchr(p2, ' '); *p3++ = '\0'; p3 = trim_str(p3);
          char *p4 = strchr(p3, ' '); *p4++ = '\0'; p4 = trim_str(p4);
          tr_occ cand = strtoull(p1, NULL, 10);
          int32_t sarg = (int32_t)strtol(p2, NULL, 10);
          bool strict = strtol(p3, NULL, 10) != 0;
          guards[ng] = (tr_guard){TR_G_BEST, tc_parse_sexpr(c, p4), 0, 0, NULL, NULL, 0, NULL, NULL};
          gexts[ng] = (tr_guard_ext){(uint32_t)strtoul(sp, NULL, 10), 0, 0, NULL, 0, NULL, cand, strict, true, sarg};
          ng++;
        }
      }
      tr_occ made_out[256] = {0};
      tr_result r = {0};
      r.made = made_out;
      tr_firing f = {locals, fresh, takes, nt, reads, nr, makes, nm, tells, ntl, apart, nap, guards, ng};
      tr_firing_ext ext = {make_spaces, gexts, cut, NULL, NULL, has_budget, budget, 1.0, false,
                           has_llevels ? llevels_buf : NULL, has_flevels ? flevels_buf : NULL};
      tr_verdict v = tr_fire_ext(st, &f, &ext, &r);
      if (v == TR_ADMITTED) {
        printf("ADMITTED vars=%u names=%u occs=%zu apart=%zu made=",
               tr_vars(st), tr_names(st), tr_present_count(st), tr_apart_count(st));
        if (nm == 0) putchar('-');
        else
          for (size_t i = 0; i < nm; i++) printf("%s%llu", i ? "," : "", (unsigned long long)made_out[i]);
        putchar('\n');
      } else if (v == TR_REFUSED) {
        if (r.reason == TR_GUARD) printf("REFUSED reason=GUARD:%zu\n", r.guard);
        else {
          const char *rs = r.reason == TR_SHAPES ? "SHAPES"
                         : r.reason == TR_FITS ? "FITS"
                         : r.reason == TR_PERMISSIONS ? "PERMS" : "UNSOLVABLE";
          printf("REFUSED reason=%s\n", rs);
        }
      } else if (v == TR_NO_VERDICT) {
        puts("NO_VERDICT");
      } else {
        puts("BUDGET");
      }
      fflush(stdout);
    } else if (strncmp(s, "STEP", 4) == 0 || strncmp(s, "OUTCOMES", 8) == 0) {
      bool is_outcomes = strncmp(s, "OUTCOMES", 8) == 0;
      tc_step_discipline disc = is_outcomes ? TC_STEP_MAXIMAL : TC_STEP_ONE;
      tc_store_mode smode = TC_STORE_MULTISET;
      tc_search_budget sbud = {0};
      char *tok = strtok(s + (is_outcomes ? 8 : 4), " \t");
      while (tok) {
        if (strcmp(tok, "disc=ONE") == 0) disc = TC_STEP_ONE;
        else if (strcmp(tok, "disc=ROUND") == 0) disc = TC_STEP_ROUND;
        else if (strcmp(tok, "disc=SYNCHRONOUS") == 0) disc = TC_STEP_SYNCHRONOUS;
        else if (strcmp(tok, "disc=BAG") == 0) disc = TC_STEP_BAG;
        else if (strcmp(tok, "disc=EVERY") == 0) disc = TC_STEP_EVERY;
        else if (strcmp(tok, "disc=MAXIMAL") == 0) disc = TC_STEP_MAXIMAL;
        else if (strcmp(tok, "disc=UNIQUE") == 0) disc = TC_STEP_UNIQUE;
        else if (strcmp(tok, "store=MULTISET") == 0) smode = TC_STORE_MULTISET;
        else if (strcmp(tok, "store=SET") == 0) smode = TC_STORE_SET;
        else if (strncmp(tok, "budget=", 7) == 0) {
          long long bv = strtoll(tok + 7, NULL, 10);
          if (bv >= 0) { sbud.has_budget = true; sbud.budget = (uint64_t)bv; }
        } else if (strncmp(tok, "max_evals=", 10) == 0) {
          long long mv = strtoll(tok + 10, NULL, 10);
          if (mv >= 0) { sbud.has_max_evals = true; sbud.max_evals = (uint64_t)mv; }
        }
        tok = strtok(NULL, " \t");
      }
      tc_rule rules[32];
      tc_pat r_tks[32][8];
      tc_pat r_rds[32][8];
      tc_make_pat r_mks[32][8];
      tr_eq r_tls[32][8];
      tr_eq r_aps[32][8];
      tr_guard r_grds[32][8];
      tr_guard_ext r_gexts[32][8];
      char r_names[32][16];
      size_t nrules = 0;
      while (fgets(line, sizeof line, stdin)) {
        char *b = trim_str(line);
        if (strcmp(b, "END") == 0) break;
        char *sp = strchr(b, ' ');
        if (!sp) continue;
        *sp++ = '\0';
        sp = trim_str(sp);
        if (strcmp(b, "RULE") == 0 && nrules < 32) {
          char *p1 = strchr(sp, ' '); *p1++ = '\0'; p1 = trim_str(p1);
          uint32_t rloc = (uint32_t)strtoul(sp, NULL, 10);
          char *bar = strchr(p1, '|'); *bar++ = '\0';
          char *tks = trim_str(p1), *mks = trim_str(bar);
          size_t nt = 0, nm = 0;
          if (strcmp(tks, "-") != 0) {
            r_tks[nrules][0] = (tc_pat){0, tc_parse_sexpr(c, tks)};
            nt = 1;
          }
          if (strcmp(mks, "-") != 0) {
            r_mks[nrules][0] = (tc_make_pat){0, tc_parse_sexpr(c, mks), 0};
            nm = 1;
          }
          snprintf(r_names[nrules], sizeof r_names[nrules], "r%zu", nrules);
          rules[nrules] = (tc_rule){
              r_names[nrules], rloc, 0, nt ? r_tks[nrules] : NULL, nt, NULL, 0,
              nm ? r_mks[nrules] : NULL, nm, NULL, 0, NULL, 0, NULL, NULL, 0,
              TR_ASK_AFTER_TELLS, 1.0, 1.0, 0};
          nrules++;
        } else if (strcmp(b, "RULEX") == 0 && nrules < 32) {
          uint32_t rloc = (uint32_t)strtoul(sp, NULL, 10);
          size_t nt = 0, nr = 0, nm = 0, ntl = 0, nap = 0, ng = 0;
          tr_ask_cut rcut = TR_ASK_AFTER_TELLS;
          while (fgets(line, sizeof line, stdin)) {
            char *rb = trim_str(line);
            if (strcmp(rb, "REND") == 0) break;
            char *rsp = strchr(rb, ' ');
            if (!rsp) continue;
            *rsp++ = '\0';
            rsp = trim_str(rsp);
            if (strcmp(rb, "RTAKE") == 0 && nt < 8) {
              r_tks[nrules][nt++] = (tc_pat){0, tc_parse_sexpr(c, rsp)};
            } else if (strcmp(rb, "RREAD") == 0 && nr < 8) {
              r_rds[nrules][nr++] = (tc_pat){0, tc_parse_sexpr(c, rsp)};
            } else if (strcmp(rb, "RMAKE") == 0 && nm < 8) {
              r_mks[nrules][nm++] = (tc_make_pat){0, tc_parse_sexpr(c, rsp), 0};
            } else if (strcmp(rb, "RCUT") == 0) {
              rcut = (strcmp(rsp, "before") == 0) ? TR_ASK_BEFORE_TELLS : TR_ASK_AFTER_TELLS;
            } else if ((strcmp(rb, "RTELL") == 0 || strcmp(rb, "RAPART") == 0 ||
                        strcmp(rb, "REQ") == 0 || strcmp(rb, "RDIFF") == 0 ||
                        strcmp(rb, "RLT") == 0 || strcmp(rb, "RLE") == 0)) {
              char *bar = strchr(rsp, '|'); *bar++ = '\0';
              tr_term ta = tc_parse_sexpr(c, trim_str(rsp));
              tr_term tb = tc_parse_sexpr(c, trim_str(bar));
              if (strcmp(rb, "RTELL") == 0 && ntl < 8) r_tls[nrules][ntl++] = (tr_eq){ta, tb};
              else if (strcmp(rb, "RAPART") == 0 && nap < 8) r_aps[nrules][nap++] = (tr_eq){ta, tb};
              else if (ng < 8) {
                tr_guard_kind k = strcmp(rb, "REQ") == 0 ? TR_G_EQUAL
                                : strcmp(rb, "RDIFF") == 0 ? TR_G_DIFFERENT
                                : strcmp(rb, "RLT") == 0 ? TR_G_LESS : TR_G_LE;
                r_grds[nrules][ng] = (tr_guard){k, ta, tb, 0, NULL, NULL, 0, NULL, NULL};
                memset(&r_gexts[nrules][ng], 0, sizeof r_gexts[nrules][ng]);
                ng++;
              }
            } else if ((strcmp(rb, "RNONE") == 0 || strcmp(rb, "RANY") == 0) && ng < 8) {
              char *p = strchr(rsp, ' '); *p++ = '\0';
              uint32_t gsp = (uint32_t)strtoul(rsp, NULL, 10);
              r_grds[nrules][ng] = (tr_guard){
                  strcmp(rb, "RNONE") == 0 ? TR_G_NONE : TR_G_ANY,
                  tc_parse_sexpr(c, trim_str(p)), 0, 0, NULL, NULL, 0, NULL, NULL};
              memset(&r_gexts[nrules][ng], 0, sizeof r_gexts[nrules][ng]);
              r_gexts[nrules][ng].space = gsp;
              ng++;
            } else if (strcmp(rb, "RCOUNT") == 0 && ng < 8) {
              char *p1 = strchr(rsp, ' '); *p1++ = '\0'; p1 = trim_str(p1);
              char *p2 = strchr(p1, ' '); *p2++ = '\0';
              uint32_t gsp = (uint32_t)strtoul(rsp, NULL, 10);
              uint64_t expected = strtoull(p1, NULL, 10);
              r_grds[nrules][ng] = (tr_guard){
                  TR_G_COUNT, tc_parse_sexpr(c, trim_str(p2)), 0, expected, NULL, NULL, 0, NULL, NULL};
              memset(&r_gexts[nrules][ng], 0, sizeof r_gexts[nrules][ng]);
              r_gexts[nrules][ng].space = gsp;
              ng++;
            }
          }
          snprintf(r_names[nrules], sizeof r_names[nrules], "r%zu", nrules);
          rules[nrules] = (tc_rule){
              r_names[nrules], rloc, 0,
              nt ? r_tks[nrules] : NULL, nt,
              nr ? r_rds[nrules] : NULL, nr,
              nm ? r_mks[nrules] : NULL, nm,
              ntl ? r_tls[nrules] : NULL, ntl,
              nap ? r_aps[nrules] : NULL, nap,
              ng ? r_grds[nrules] : NULL, ng ? r_gexts[nrules] : NULL, ng,
              rcut, 1.0, 1.0, 0};
          nrules++;
        }
      }
      tc_program prog = {rules, nrules};
      if (is_outcomes) {
        tc_outcome_list outs = {0};
        tc_enumerate_maximal(st, &prog, disc == TC_STEP_SYNCHRONOUS, smode,
                             (sbud.has_budget || sbud.has_max_evals) ? &sbud : NULL, &outs);
        char **ostrs = outs.count ? malloc(outs.count * sizeof *ostrs) : NULL;
        for (size_t i = 0; i < outs.count; i++) {
          char *buf = NULL;
          size_t blen = 0;
          FILE *m = open_memstream(&buf, &blen);
          size_t nn = tr_present_count(outs.states[i]);
          if (nn == 0) {
            fputs("[]", m);
          } else {
            char **lstrs = malloc(nn * sizeof *lstrs);
            size_t k = 0;
            for (tr_occ o = tr_next_present(outs.states[i], 0, NULL); o && k < nn;
                 o = tr_next_present(outs.states[i], o, NULL)) {
              tr_term l = TR_NONE;
              tr_present(outs.states[i], o, &l);
              char *lb = NULL;
              size_t llen = 0;
              FILE *lm = open_memstream(&lb, &llen);
              tc_print_sexpr(lm, c, l);
              fclose(lm);
              lstrs[k++] = lb;
            }
            qsort(lstrs, k, sizeof *lstrs, cmp_cstr_ptr);
            fputc('[', m);
            for (size_t j = 0; j < k; j++) {
              if (j) fputs(", ", m);
              fputs(lstrs[j], m);
              free(lstrs[j]);
            }
            fputc(']', m);
            free(lstrs);
          }
          fclose(m);
          ostrs[i] = buf;
        }
        if (outs.count > 1) qsort(ostrs, outs.count, sizeof *ostrs, cmp_cstr_ptr);
        printf("OUTCOMES finished=%d count=%zu states=[", outs.finished ? 1 : 0, outs.count);
        for (size_t i = 0; i < outs.count; i++) {
          if (i) fputs("; ", stdout);
          fputs(ostrs[i], stdout);
          free(ostrs[i]);
        }
        puts("]");
        free(ostrs);
        tc_outcome_list_free(&outs);
      } else {
        bool progressed = tc_step_program(st, &prog, disc, smode);
        printf("STEPPED ok=%d occs=%zu labels=", progressed ? 1 : 0, tr_present_count(st));
        print_sorted_labels(st);
        putchar('\n');
      }
      fflush(stdout);
    }
  }
  tr_state_free(st);
  tr_ctx_free(c);
}

/* ============================================================================================
 * Benchmark: C11 vs idiomatic x86-64 on real DAG unification + disequations + none/count guards.
 * ========================================================================================== */

static double now_sec(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static double bench_backend(tr_backend backend, int iters) {
  tr_ctx *c = tr_ctx_new();
  tr_state *s = tr_state_new(c);
  tr_state_set_backend(s, backend);
  for (int i = 0; i < 64; i++) {
    char buf[64];
    snprintf(buf, sizeof buf, "(edge %d %d)", i, (i + 1) % 64);
    add_row(s, 0, 0, tc_parse_sexpr(c, buf));
  }
  tr_occ o0 = tr_next_present(s, 0, NULL);
  tr_use rd = {tc_parse_sexpr(c, "(edge $0 $1)"), o0};
  tr_eq ap = {tr_local(c, 0), tr_local(c, 1)};
  tr_guard gs[3] = {
      {TR_G_NONE, tc_parse_sexpr(c, "(blocked $0)"), 0, 0, NULL, NULL, 0, NULL, NULL},
      {TR_G_COUNT, tc_parse_sexpr(c, "(edge $0 $1)"), 0, 1, NULL, NULL, 0, NULL, NULL},
      {TR_G_LESS, tr_local(c, 0), tc_parse_sexpr(c, "(+ $1 10)"), 0, NULL, NULL, 0, NULL, NULL}};
  tr_firing f = {2, 0, NULL, 0, &rd, 1, NULL, 0, NULL, 0, &ap, 1, gs, 3};
  double t0 = now_sec();
  int ok = 0;
  for (int i = 0; i < iters; i++) ok += (tr_admits(s, &f, NULL) == TR_ADMITTED);
  double dt = now_sec() - t0;
  if (ok != iters) {
    fprintf(stderr, "bench invariant failed (%d != %d)\n", ok, iters);
    abort();
  }
  tr_state_free(s);
  tr_ctx_free(c);
  return dt;
}

int main(int argc, char **argv) {
  bool verbose = false, oracle = false, bench = false;
  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i], "--verbose") == 0) verbose = true;
    else if (strcmp(argv[i], "--oracle") == 0) oracle = true;
    else if (strcmp(argv[i], "--bench") == 0) bench = true;
  }
  if (oracle) {
    const char *env = getenv("TCALC_REF_BACKEND");
    tr_backend b = (env && strcmp(env, "x86") == 0) ? TR_BACKEND_X86
                 : (env && strcmp(env, "checked") == 0) ? TR_BACKEND_CHECKED
                 : (env && strcmp(env, "vericore") == 0) ? TR_BACKEND_VERICORE : TR_BACKEND_C;
    run_oracle_mode(b);
    return 0;
  }
  if (bench) {
    int iters = 200000;
    double tc = bench_backend(TR_BACKEND_C, iters);
    double tx = bench_backend(TR_BACKEND_X86, iters);
    printf("Real DAG+diseq+3-guard benchmark (%d firings):\n"
           "  C11 reference:  %.4f s (%.2f M firings/s)\n"
           "  Idiomatic x86:  %.4f s (%.2f M firings/s)  [%.2fx vs C11 -O2]\n",
           iters, tc, (iters / tc) / 1e6, tx, (iters / tx) / 1e6, tc / tx);

    /* Multi-argument sideways join & incremental tc_session benchmark: 400-edge chain, 200 2-hop steps */
    tr_ctx *c = tr_ctx_new();
    tr_state *s1 = tr_state_new(c);
    tr_state_set_backend(s1, TR_BACKEND_X86);
    uint32_t se = tr_symbol(c, "be", 2), st = tr_symbol(c, "bt", 1);
    for (int i = 0; i < 400; i++) {
      tr_term ea[2] = {tr_code(c, i), tr_code(c, i + 1)};
      add_row(s1, 0, 0, tr_app(c, se, ea));
    }
    tr_term zero = tr_code(c, 0);
    add_row(s1, 0, 0, tr_app(c, st, &zero));
    tr_state *s2 = tr_state_clone(s1);
    tr_term l0 = tr_local(c, 0), l1 = tr_local(c, 1), l2 = tr_local(c, 2);
    tr_term e01[2] = {l0, l1}, e12[2] = {l1, l2};
    tc_pat tk = {0, tr_app(c, st, &l0)};
    tc_pat rds[2] = {{0, tr_app(c, se, e01)}, {0, tr_app(c, se, e12)}};
    tc_make_pat mk = {0, tr_app(c, st, &l2), 0};
    tc_rule r = {"hop2", 3, 0, &tk, 1, rds, 2, &mk, 1, NULL, 0, NULL, 0,
                 NULL, NULL, 0, TR_ASK_AFTER_TELLS, 1.0, 1.0, 0};
    tc_program pr = {&r, 1};
    double t1 = now_sec();
    size_t n1 = 0;
    while (tc_step_program(s1, &pr, TC_STEP_ONE, TC_STORE_MULTISET)) n1++;
    double dt_step = now_sec() - t1;
    double t2 = now_sec();
    tc_session *sess = tc_session_new(s2, &pr);
    size_t n2 = tc_session_run(sess, TC_STEP_ONE, TC_STORE_MULTISET, 500);
    tc_session_free(sess);
    double dt_inc = now_sec() - t2;
    if (n1 != 200 || n2 != 200 || !tr_state_equal(s1, s2)) {
      fprintf(stderr, "engine bench invariant failed (%zu vs %zu)\n", n1, n2);
      abort();
    }
    printf("Multi-arg 2-hop join benchmark (400 edges, 200 steps, x86-64):\n"
           "  Fresh tc_step_program:  %.4f s (%.1f k steps/s)\n"
           "  Incremental tc_session: %.4f s (%.1f k steps/s)  [%.2fx vs fresh]\n",
           dt_step, (n1 / dt_step) / 1e3, dt_inc, (n2 / dt_inc) / 1e3, dt_step / dt_inc);
    tr_state_free(s1);
    tr_state_free(s2);
    tr_ctx_free(c);
    return 0;
  }
  run_showcase_suite(TR_BACKEND_C, verbose);
  run_showcase_suite(TR_BACKEND_X86, verbose);
  run_showcase_suite(TR_BACKEND_CHECKED, verbose);
  return g_failed ? 1 : 0;
}
