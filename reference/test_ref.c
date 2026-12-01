/* test_ref.c: controls for tcalc_ref.  Every control states its expected outcome; a control
 * transcribed from the Lean development carries the theorem's name. */
#include "tcalc_ref.h"

#include <stdlib.h>
#include <string.h>

static int passed, failed;
#define CHECK(cond, name)                                                  \
  do {                                                                     \
    if (cond) passed++;                                                    \
    else { failed++; fprintf(stderr, "FAIL %s (line %d)\n", name, __LINE__); } \
  } while (0)

/* ---- a firing builder for tests (fixed capacities are a test convenience, checked) ---- */
#define CAP 256
typedef struct {
  tr_ctx *c;
  tr_scope *sc;
  tr_use takes[CAP], reads[CAP];
  tr_make makes[CAP];
  tr_eq tells[CAP], apart[CAP];
  tr_guard guards[CAP];
  tr_firing f;
} fb;

static void fb_init(fb *b, tr_ctx *c) {
  memset(b, 0, sizeof *b);
  b->c = c;
  b->sc = tr_scope_new();
  b->f.takes = b->takes;
  b->f.reads = b->reads;
  b->f.makes = b->makes;
  b->f.tells = b->tells;
  b->f.apart = b->apart;
  b->f.guards = b->guards;
}
static void fb_free(fb *b) { tr_scope_free(b->sc); }
static tr_term T(fb *b, const char *text) {
  tr_term t = tr_read(b->c, b->sc, text);
  if (t == TR_NONE) { fprintf(stderr, "bad term %s\n", text); exit(2); }
  return t;
}
static const tr_firing *F(fb *b) {
  if (b->f.ntakes > CAP || b->f.nreads > CAP || b->f.nmakes > CAP || b->f.ntells > CAP ||
      b->f.napart > CAP || b->f.nguards > CAP) { fprintf(stderr, "test builder full\n"); exit(2); }
  b->f.locals = tr_scope_size(b->sc);
  return &b->f;
}
static void take(fb *b, const char *p, tr_occ o) { b->takes[b->f.ntakes++] = (tr_use){T(b, p), o}; }
static void readp(fb *b, const char *p, tr_occ o) { b->reads[b->f.nreads++] = (tr_use){T(b, p), o}; }
static void make(fb *b, const char *l) { b->makes[b->f.nmakes++] = (tr_make){T(b, l), 0, 0}; }
static void make_id(fb *b, const char *l, tr_occ id) { b->makes[b->f.nmakes++] = (tr_make){T(b, l), id, 0}; }
static void make_schema(fb *b, const char *l, uint32_t n) {
  /* a stored schema: its locals are its own, read in a scope of its own */
  tr_scope *own = tr_scope_new();
  tr_term t = tr_read(b->c, own, l);
  tr_scope_free(own);
  b->makes[b->f.nmakes++] = (tr_make){t, 0, n};
}
static void tell(fb *b, const char *l, const char *r) { b->tells[b->f.ntells++] = (tr_eq){T(b, l), T(b, r)}; }
static void apart(fb *b, const char *l, const char *r) { b->apart[b->f.napart++] = (tr_eq){T(b, l), T(b, r)}; }
static void guard(fb *b, tr_guard g) { b->guards[b->f.nguards++] = g; }
static void absent(fb *b, const char *p) { guard(b, (tr_guard){.kind = TR_G_ABSENT, .a = T(b, p)}); }
static void count(fb *b, const char *p, size_t n) { guard(b, (tr_guard){.kind = TR_G_COUNT, .a = T(b, p), .number = n}); }
static void ask(fb *b, const char *l, const char *r) { guard(b, (tr_guard){.kind = TR_G_EQUAL, .a = T(b, l), .b = T(b, r)}); }

/* One firing written in one line: "take p(X)@3; read q@4; make r(X); tell X=a; apart X=b;
 * absent s(X); count t(X)=2; ask X=a; mint 1". */
static tr_verdict run1(tr_state *s, const char *text, bool commit, tr_result *res) {
  fb b;
  fb_init(&b, tr_state_ctx(s));
  char *copy = strdup(text), *save = NULL;
  for (char *part = strtok_r(copy, ";", &save); part; part = strtok_r(NULL, ";", &save)) {
    while (*part == ' ') part++;
    char *arg = strchr(part, ' ');
    if (!arg) continue;
    *arg++ = 0;
    char *at = strrchr(arg, '@'), *eq = strchr(arg, '=');
    if (!strcmp(part, "take") || !strcmp(part, "read")) {
      /* the occurrence follows the last '@' that is followed by digits only up to the end */
      *at = 0;
      (part[0] == 't' ? take : readp)(&b, arg, strtoull(at + 1, NULL, 10));
    } else if (!strcmp(part, "make")) {
      if (at && at > arg && at[-1] == ' ') { *at = 0; make_id(&b, arg, strtoull(at + 1, NULL, 10)); }
      else make(&b, arg);
    } else if (!strcmp(part, "tell") || !strcmp(part, "apart") || !strcmp(part, "ask")) {
      *eq = 0;
      (part[1] == 'e' ? tell : part[1] == 'p' ? apart : ask)(&b, arg, eq + 1);
    } else if (!strcmp(part, "absent")) {
      absent(&b, arg);
    } else if (!strcmp(part, "count")) {
      *eq = 0;
      count(&b, arg, strtoull(eq + 1, NULL, 10));
    } else if (!strcmp(part, "mint")) {
      b.f.fresh = (uint32_t)strtoul(arg, NULL, 10);
    } else {
      fprintf(stderr, "bad part %s\n", part);
      exit(2);
    }
  }
  tr_result scratch = {0};
  if (!res) res = &scratch;
  tr_verdict v = commit ? tr_fire(s, F(&b), res) : tr_admits(s, F(&b), res);
  free(copy);
  fb_free(&b);
  return v;
}
static bool fires(tr_state *s, const char *text) { return run1(s, text, true, NULL) == TR_ADMITTED; }
static bool admits(tr_state *s, const char *text) { return run1(s, text, false, NULL) == TR_ADMITTED; }
static tr_reason why(tr_state *s, const char *text) {
  tr_result r = {0};
  run1(s, text, false, &r);
  return r.reason;
}

/* Present labels as a sorted text, for comparing stores as bags. */
static int cmpstr(const void *a, const void *b) { return strcmp(*(char *const *)a, *(char *const *)b); }
static char *bag(const tr_state *s) {
  size_t n = tr_present_count(s);
  char **items = calloc(n + 1, sizeof *items);
  size_t total = 1;
  tr_occ o = 0;
  for (size_t i = 0; i < n; i++) {
    tr_term l;
    o = tr_next_present(s, o, &l);
    char *buf = NULL;
    size_t len = 0;
    FILE *m = open_memstream(&buf, &len);
    tr_print(m, tr_state_ctx(s), l);
    fclose(m);
    items[i] = buf;
    total += len + 1;
  }
  qsort(items, n, sizeof *items, cmpstr);
  char *out = calloc(total, 1);
  for (size_t i = 0; i < n; i++) {
    if (i) strcat(out, " ");
    strcat(out, items[i]);
    free(items[i]);
  }
  free(items);
  return out;
}
static bool bag_is(const tr_state *s, const char *expect) {
  char *b = bag(s);
  bool ok = strcmp(b, expect) == 0;
  if (!ok) fprintf(stderr, "  bag [%s] expected [%s]\n", b, expect);
  free(b);
  return ok;
}

/* A state holding the occurrences ids[i] labelled labels[i] (made by one firing). */
static tr_state *store(tr_ctx *c, size_t n, const tr_occ *ids, const char *const *labels) {
  tr_state *s = tr_state_new(c);
  fb b;
  fb_init(&b, c);
  for (size_t i = 0; i < n; i++) make_id(&b, labels[i], ids[i]);
  if (tr_fire(s, F(&b), NULL) != TR_ADMITTED) { fprintf(stderr, "store setup failed\n"); exit(2); }
  fb_free(&b);
  return s;
}
/* Occurrences labelled by their own identity (the controls' `id` labelling). */
static tr_state *idstore(tr_ctx *c, size_t n, const tr_occ *ids) {
  const char **labels = calloc(n + 1, sizeof *labels);
  char (*text)[24] = calloc(n + 1, sizeof *text);
  for (size_t i = 0; i < n; i++) { snprintf(text[i], 24, "%llu", (unsigned long long)ids[i]); labels[i] = text[i]; }
  tr_state *s = store(c, n, ids, labels);
  free(labels);
  free(text);
  return s;
}
/* A firing that declares n unknowns: variables first .. first+n-1. */
static uint32_t declare(tr_state *s, uint32_t n) {
  fb b;
  fb_init(&b, tr_state_ctx(s));
  for (uint32_t i = 0; i < n; i++) { char v[32]; snprintf(v, sizeof v, "V%u", i); T(&b, v); }
  tr_term *locals = calloc(n + 1, sizeof *locals);
  tr_result r = {.locals = locals};
  tr_fire(s, F(&b), &r);
  fb_free(&b);
  uint32_t first = tr_term_index(tr_state_ctx(s), locals[0]); /* left unbound: new variables, in order */
  for (uint32_t i = 0; i < n; i++)
    if (tr_term_kind(tr_state_ctx(s), locals[i]) != TR_VAR || tr_term_index(tr_state_ctx(s), locals[i]) != first + i) {
      fprintf(stderr, "declare: unexpected variables\n");
      exit(2);
    }
  free(locals);
  return first;
}

/* ============================================================================================ */

static void lean_tensor_controls(tr_ctx *c) {
  /* KnowledgeTensorFirstOrderControls: labels are the identities themselves. */
  tr_state *one = idstore(c, 1, (tr_occ[]){5});
  tr_state *withNine = idstore(c, 2, (tr_occ[]){5, 9});
  CHECK(admits(one, "read 5@5; read 5@5; make 7 @7"), "pick_is_admitted (two reads of one occurrence)");
  {
    tr_state *s = tr_state_clone(one);
    fires(s, "read 5@5; read 5@5; make 7 @7");
    CHECK(bag_is(s, "5 7"), "the_use_reads_one_copy (the read occurrence stays, once)");
    tr_state_free(s);
  }
  CHECK(!admits(one, "take 5@5; take 5@5; make 7"), "one_copy_for_each_take: a take list with one occurrence twice is refused");
  CHECK(admits(one, "read 5@5") && admits(one, "take 5@5"), "OccurrenceCommits.Controls.reader_enabled, taker_enabled");
  CHECK(why(one, "read 5@0") == TR_FITS && why(one, "take 5@0") == TR_SHAPES && !tr_present(one, 0, NULL),
        "identity 0 names nothing (read: not present; take: not a take)");
  {
    tr_guard q = {.kind = TR_G_QUERY, .seen = (tr_occ[]){0}, .nseen = 1};
    extern tr_member everything(tr_view *, tr_term, void *);
    q.region = everything;
    tr_state *e = tr_state_new(c);
    tr_firing f = {.guards = &q, .nguards = 1};
    tr_guard q2 = {.kind = TR_G_QUERY, .region = everything};
    tr_firing f2 = {.guards = &q2, .nguards = 1};
    if (tr_state_backend(e) == TR_BACKEND_VERICORE) {
      tr_result r1 = {0}, r2 = {0};
      CHECK(tr_admits(e, &f, &r1) == TR_NO_VERDICT && r1.decision_route == TR_DECISION_VERICORE_DECLINED &&
            tr_admits(e, &f2, &r2) == TR_NO_VERDICT && r2.decision_route == TR_DECISION_VERICORE_DECLINED,
            "strict vericore declines callback TR_G_QUERY cleanly without C11 fallback");
    } else {
      CHECK(tr_admits(e, &f, NULL) == TR_REFUSED && tr_admits(e, &f2, NULL) == TR_ADMITTED,
            "a query that saw identity 0 never holds; the empty region with nothing seen holds");
    }
    tr_state_free(e);
  }
  CHECK(!admits(one, "take 5@5; read 5@5") && why(one, "take 5@5; read 5@5") == TR_FITS,
        "OccurrenceCommits.Controls.read_take_same_not_enabled (Enabled.apart)");
  CHECK(admits(one, "absent 9; make 7 @7"), "unless_nine_is_admitted");
  CHECK(!admits(withNine, "absent 9; make 7 @7"), "unless_nine_is_refused_beside_nine");
  {
    tr_state *s = store(c, 1, (tr_occ[]){1}, (const char *[]){"0"});
    tr_state *t = store(c, 1, (tr_occ[]){2}, (const char *[]){"0"});
    tr_guard q = {.kind = TR_G_QUERY, .seen = (tr_occ[]){1}, .nseen = 1};
    extern tr_member everything(tr_view *, tr_term, void *);
    q.region = everything;
    tr_firing f = {.guards = &q, .nguards = 1};
    if (tr_state_backend(s) == TR_BACKEND_VERICORE) {
      tr_result rs = {0}, rt = {0};
      CHECK(tr_admits(s, &f, &rs) == TR_NO_VERDICT && rs.decision_route == TR_DECISION_VERICORE_DECLINED &&
            tr_admits(t, &f, &rt) == TR_NO_VERDICT && rt.decision_route == TR_DECISION_VERICORE_DECLINED,
            "strict vericore declines callback identity query cleanly");
    } else {
      CHECK(tr_admits(s, &f, NULL) == TR_ADMITTED && tr_admits(t, &f, NULL) == TR_REFUSED,
            "a_predicate_query_observes_identities (same labels, different identities)");
    }
    tr_state_free(s);
    tr_state_free(t);
  }
  CHECK(!admits(one, "tell 1=2") && why(one, "tell 1=2") == TR_UNSOLVABLE, "and_it_has_no_admitted_firing (tell 1 = 2)");
  {
    /* KnowledgeTensorCoreControls: every occurrence labelled 5. */
    for (size_t n = 0; n <= 4; n++)
      for (size_t number = 0; number <= 5; number++) {
        tr_occ ids[4] = {10, 11, 12, 13};
        const char *labels[4] = {"5", "5", "5", "5"};
        tr_state *s = store(c, n, ids, labels);
        char text[32];
        snprintf(text, sizeof text, "count 5=%zu", number);
        CHECK(admits(s, text) == (n == number), "counts_valid_iff (present.card = number)");
        tr_state_free(s);
      }
    tr_state *zero = store(c, 1, (tr_occ[]){0 + 100}, (const char *[]){"5"});
    tr_state *both = store(c, 2, (tr_occ[]){100, 101}, (const char *[]){"5", "5"});
    tr_state *another = store(c, 1, (tr_occ[]){101}, (const char *[]){"5"});
    CHECK(admits(zero, "count 5=1"), "counts_one_admitted");
    CHECK(!admits(both, "count 5=1"), "counts_one_refused_beside_another");
    CHECK(why(both, "count 5=1") == TR_GUARD, "counts_one_prepared_beside_another (prepared; only the guard fails)");
    CHECK(admits(both, "count 5=2") && !admits(zero, "count 5=2") && !admits(another, "count 5=2"),
          "a_count_is_enabled_by_its_context (a count satisfied only in company)");
    tr_state *occupied = idstore(c, 2, (tr_occ[]){5, 7});
    CHECK(why(occupied, "read 5@5; read 5@5; make 7 @7") == TR_FITS, "nothing_fits_beside_an_occupied_output");
    tr_state_free(zero);
    tr_state_free(both);
    tr_state_free(another);
    tr_state_free(occupied);
  }
  {
    /* KnowledgeTensorCoreTraceControls.interchange_fails_for_counting: labels all 5. */
    const char *adds = "make 5 @7", *removes = "take 5@7", *counts1 = "count 5=1";
    tr_state *a = store(c, 1, (tr_occ[]){100}, (const char *[]){"5"}), *b = tr_state_clone(a), *m = tr_state_clone(a);
    bool cut = fires(a, adds) && fires(a, removes) && fires(a, counts1);
    bool tensor = fires(b, counts1) && fires(b, adds) && fires(b, removes);
    bool between = fires(m, adds) && !admits(m, counts1);
    CHECK(cut && tensor && between, "interchange_fails_for_counting (both orders run; between adds and removes the count is two)");
    tr_state_free(a); tr_state_free(b); tr_state_free(m);
    /* KnowledgeTensorCoreWeightInterchangeControls.interchange_fails_for_absence */
    const char *unlessFive = "absent 5";
    tr_state *e = tr_state_new(c), *g = tr_state_new(c), *h = tr_state_new(c);
    CHECK(!admits(e, removes), "removes_not_first_bare");
    bool cutA = fires(e, adds) && fires(e, removes) && fires(e, unlessFive);
    bool tensorA = fires(g, unlessFive) && fires(g, adds) && fires(g, removes);
    bool betweenA = fires(h, adds) && !admits(h, unlessFive);
    CHECK(cutA && tensorA && betweenA, "interchange_fails_for_absence (unlessFive_not_between)");
    tr_state_free(e); tr_state_free(g); tr_state_free(h);
  }
  {
    /* KnowledgeTensorCoreWeightChanceControls / SeparatedControls, exhaustively over S. */
    int okFive = 1, okSix = 1, okCounts = 1;
    for (unsigned S = 0; S < 1024; S++) {
      tr_occ ids[12];
      size_t n = 0;
      ids[n++] = 5;
      /* The unrelated zeroth bit uses a real ID outside the guard and make IDs. */
      if (S & 1) ids[n++] = 10;
      for (unsigned a = 1; a < 10; a++) if ((S >> a & 1) && a != 5) ids[n++] = a;
      tr_state *s = idstore(c, n, ids);
      bool disjoint79 = !(S >> 7 & 1) && !(S >> 9 & 1);
      okFive &= admits(s, "absent 9; make 7 @7") == disjoint79;
      tr_state_free(s);
      n = 0;
      ids[n++] = 6;
      if (S & 1) ids[n++] = 10;
      for (unsigned a = 1; a < 10; a++) if ((S >> a & 1) && a != 6) ids[n++] = a;
      s = idstore(c, n, ids);
      bool disjoint89 = !(S >> 8 & 1) && !(S >> 9 & 1);
      okSix &= admits(s, "absent 9; make 8 @8") == disjoint89;
      tr_state_free(s);
    }
    for (unsigned S = 0; S < 16; S++)
      for (size_t number = 0; number <= 6; number++) {
        tr_occ ids[5];
        const char *labels[5] = {"5", "5", "5", "5", "5"};
        size_t n = 0;
        ids[n++] = 0 + 1000;
        for (unsigned a = 0; a < 4; a++) if (S >> a & 1) ids[n++] = 1000 + a + 1;
        tr_state *s = store(c, n, ids, labels);
        char text[32];
        snprintf(text, sizeof text, "count 5=%zu", number);
        okCounts &= admits(s, text) == ((size_t)__builtin_popcount(S) + 1 == number);
        tr_state_free(s);
      }
    CHECK(okFive, "unless_nine_graded / survivesFive_iff (admitted iff S disjoint from {7, 9}), 1024 surroundings");
    CHECK(okSix, "survivesSix_iff (admitted iff S disjoint from {8, 9}), 1024 surroundings");
    CHECK(okCounts, "counts_graded (admitted iff |S| + 1 = number), 16 surroundings x 7 numbers");
    tr_state *t1 = idstore(c, 2, (tr_occ[]){5, 6}), *t2 = tr_state_clone(t1);
    bool one_then = fires(t1, "absent 9; make 7 @7") && fires(t1, "absent 9; make 8 @8");
    bool other_then = fires(t2, "absent 9; make 8 @8") && fires(t2, "absent 9; make 7 @7");
    char *b1 = bag(t1), *b2 = bag(t2);
    CHECK(one_then && other_then && !strcmp(b1, b2), "they_commute (separated absence firings)");
    free(b1); free(b2);
    tr_state_free(t1); tr_state_free(t2);
  }
  tr_state_free(one);
  tr_state_free(withNine);
}

tr_member everything(tr_view *v, tr_term label, void *env) {
  (void)v; (void)label; (void)env;
  return TR_IN;
}

/* TransportControls: the watched region holds the labels 1 when the solution sets X to 1. */
static tr_term watchedX;
static tr_member watched(tr_view *v, tr_term label, void *env) {
  (void)env;
  tr_ctx *c = tr_view_ctx(v);
  if (label != tr_code(c, 1)) return TR_OUT;
  if (tr_view_same(v, watchedX, tr_code(c, 1))) return TR_IN;
  return tr_view_possible(v, watchedX, tr_code(c, 1)) ? TR_DEPENDS : TR_OUT;
}

static void lean_transport_controls(tr_ctx *c) {
  tr_state *start = tr_state_new(c);
  uint32_t x = declare(start, 1);
  watchedX = tr_var(c, x);
  tr_guard q = {.kind = TR_G_QUERY, .region = watched};
  tr_firing watcher = {.guards = &q, .nguards = 1};
  if (tr_state_backend(start) == TR_BACKEND_VERICORE) {
    tr_result r = {0};
    CHECK(tr_admits(start, &watcher, &r) == TR_NO_VERDICT &&
          r.decision_route == TR_DECISION_VERICORE_DECLINED,
          "strict vericore declines callback TR_G_QUERY watcher cleanly");
    tr_state_free(start);
    return;
  }
  CHECK(tr_admits(start, &watcher, NULL) == TR_ADMITTED, "watcher_valid");
  tr_state *w = tr_state_clone(start);
  CHECK(fires(w, "make 1 @5"), "writer_valid");
  CHECK(tr_admits(w, &watcher, NULL) == TR_REFUSED, "watcher_refused_after_writer (at X = 1 the region holds 5)");
  tr_state *o = tr_state_clone(start);
  CHECK(fires(o, "make 0 @6") && tr_admits(o, &watcher, NULL) == TR_ADMITTED, "outsider_watcher_independent (outsider then watcher)");
  tr_state *o2 = tr_state_clone(start);
  CHECK(tr_fire(o2, &watcher, NULL) == TR_ADMITTED && fires(o2, "make 0 @6"), "outsider_watcher_independent (watcher then outsider)");
  tr_state *two = tr_state_clone(w);
  char text[64];
  snprintf(text, sizeof text, "tell $%u=2", x);
  CHECK(fires(two, text) && tr_admits(two, &watcher, NULL) == TR_ADMITTED,
        "overlap_at_one_solution_only (once X = 2 the writer is outside the region)");
  tr_state_free(start); tr_state_free(w); tr_state_free(o); tr_state_free(o2); tr_state_free(two);
}

static void lean_lawful_and_disequality_controls(tr_ctx *c) {
  /* LawfulControls: X = 1 and Y = 2 are independent; settlement by the most general unifier
   * asks nothing more than the information (settledBy_asks_more is the negative). */
  tr_state *a = tr_state_new(c);
  uint32_t x = declare(a, 2);
  tr_state *b = tr_state_clone(a);
  char one[32], two[32], askx[32];
  snprintf(one, 32, "tell $%u=1", x);
  snprintf(two, 32, "tell $%u=2", x + 1);
  snprintf(askx, 32, "ask $%u=1", x);
  tr_state *idle = tr_state_clone(a);
  CHECK(fires(idle, "") && !admits(idle, askx), "settledBy_asks_more (negative): after an idle firing X = 1 is not asked");
  CHECK(fires(a, one) && fires(a, two) && fires(b, two) && fires(b, one), "lawful_independent (tellOne, tellTwo in both orders)");
  CHECK(tr_resolve(a, tr_var(c, x)) == tr_resolve(b, tr_var(c, x)) &&
        tr_resolve(a, tr_var(c, x + 1)) == tr_resolve(b, tr_var(c, x + 1)) && admits(a, askx),
        "firstOrder_closes (both orders reach the same solutions)");
  tr_state_free(a); tr_state_free(b); tr_state_free(idle);

  /* DisequalityControls: X a variable, a and b constants, rec(a) the row recording X = a. */
  tr_state *open = tr_state_new(c);
  uint32_t X = declare(open, 1);
  char tA[32], tB[32], ap[32], abs[48];
  snprintf(tA, 32, "tell $%u=a", X);
  snprintf(tB, 32, "tell $%u=b", X);
  snprintf(ap, 32, "apart $%u=a", X);
  snprintf(abs, 48, "absent rec($%u); make marker", X);
  CHECK(admits(open, tA), "same_admitted_open");
  tr_state *after = tr_state_clone(open);
  CHECK(fires(after, ap), "tellApart_admitted");
  CHECK(tr_apart_count(after) == 1, "afterApart_disequations = [(X, a)]");
  CHECK(admits(after, tB), "other_admitted");
  CHECK(!admits(after, tA) && why(after, tA) == TR_UNSOLVABLE, "same_refused / disequality_checked");
  CHECK(admits(open, abs), "absent_record_admitted (absence of rec(X) at nothing present)");
  tr_state *openIns = tr_state_clone(open), *apartIns = tr_state_clone(after);
  CHECK(fires(openIns, "make rec(a)") && fires(apartIns, "make rec(a)"), "insert_admitted");
  CHECK(!admits(openIns, abs), "absent_record_refused (rec(X) could be rec(a))");
  CHECK(admits(openIns, tA) && !admits(apartIns, tA), "absence_vs_disequality / apart_persists_after_insert");
  CHECK(admits(apartIns, abs), "a disequation makes an absence hold that equations alone leave open (Disequality.lean)");
  CHECK(!admits(open, "apart a=a") && why(open, "apart a=a") == TR_SHAPES, "a told disequation must form a frame (Firing.formed)");
  tr_state_free(open); tr_state_free(after); tr_state_free(openIns); tr_state_free(apartIns);
}

static void lean_contextual_controls(tr_ctx *c) {
  /* ResolutionReadPortControls: goal p(X) with X the caller's variable 0; the stored clause
   * p(f(X)). with its own private variable 0. */
  tr_state *s = tr_state_new(c);
  uint32_t X = declare(s, 1);
  fb b;
  fb_init(&b, c);
  char goal[32];
  snprintf(goal, 32, "p($%u)", X);
  make_id(&b, goal, 1);
  make_schema(&b, "clause0(p(f(X)))", 1);
  b.makes[1].id = 2;
  CHECK(tr_fire(s, F(&b), NULL) == TR_ADMITTED, "before: the goal and the stored clause");
  fb_free(&b);
  tr_term schema;
  tr_present(s, 2, &schema);
  tr_state *s2 = tr_state_clone(s);
  CHECK(fires(s, "take G@1; read clause0(G)@2"), "capture_free_admitted (the read port renames apart)");
  tr_term after;
  CHECK(tr_present(s, 2, &after) && after == schema, "clause_still_stored (same unspecialized schema)");
  tr_term xv = tr_resolve(s, tr_var(c, X));
  CHECK(tr_term_kind(c, xv) == TR_APP && tr_term_kind(c, tr_term_arg(c, xv, 0)) == TR_VAR &&
        tr_term_index(c, tr_term_arg(c, xv, 0)) != X, "the goal's X = f(a fresh helper)");
  /* the one-frame reading with the clause built in and not renamed apart */
  tr_state *one = tr_state_new(c);
  uint32_t Y = declare(one, 1);
  char row[48], goal2[32];
  snprintf(goal2, 32, "make p($%u) @1", Y);
  snprintf(row, 48, "make clause0(p(f($%u))) @2", Y);
  fires(one, goal2);
  fires(one, row);
  CHECK(!admits(one, "take G@1; read clause0(G)@2") && why(one, "take G@1; read clause0(G)@2") == TR_UNSOLVABLE,
        "Resolution.Controls.capture_refused (occurs check)");
  /* two_reads_apart: two goals, the clause read at two ports in one firing */
  fb_init(&b, c);
  char g2[32];
  snprintf(g2, 32, "p($%u)", X);
  tr_state *t = tr_state_new(c);
  uint32_t Z = declare(t, 2);
  char ga[32], gb[32];
  snprintf(ga, 32, "make p($%u) @1", Z);
  snprintf(gb, 32, "make p($%u) @3", Z + 1);
  fires(t, ga);
  fires(t, gb);
  fb_free(&b);
  fb_init(&b, c);
  make_schema(&b, "clause0(p(f(X)))", 1);
  b.makes[0].id = 2;
  tr_fire(t, F(&b), NULL);
  fb_free(&b);
  CHECK(fires(t, "take G@1; take H@3; read clause0(G)@2; read clause0(H)@2"), "two reads of one clause in one firing");
  CHECK(!tr_bound(t, Z) == false && tr_resolve(t, tr_var(c, Z)) != tr_resolve(t, tr_var(c, Z + 1)),
        "two_reads_apart (the two opened copies have disjoint fresh variables)");
  tr_state_free(s); tr_state_free(s2); tr_state_free(one); tr_state_free(t);

  /* ContextualDiamond: helper firings make an occurrence and a fresh helper with a told value. */
  tr_state *h1 = tr_state_new(c), *h2;
  h2 = tr_state_clone(h1);
  const char *f1 = "make h(H); tell H=c1", *f2 = "make h(H); tell H=c2";
  CHECK(fires(h1, f1) && fires(h1, f2) && fires(h2, f2) && fires(h2, f1), "helper_closes (both orders admitted)");
  CHECK(!tr_state_equal(h1, h2), "Consumer.composites_differ (helpers in two orders)");
  char *b1 = bag(h1), *b2 = bag(h2);
  CHECK(!strcmp(b1, b2), "the composites are isomorphic (swapIso: same occurrences at every solution)");
  free(b1); free(b2);
  tr_state *h3 = tr_state_new(c);
  uint32_t W = declare(h3, 1);
  char hg[64], hb[32];
  snprintf(hg, 64, "make h(H); tell H=a; ask $%u=a", W);
  snprintf(hb, 32, "tell $%u=a", W);
  CHECK(!admits(h3, hg), "entails_information_iff (the helper's equation never constrains old names)");
  CHECK(fires(h3, hb) && admits(h3, hg), "entails_information_iff (positive: once the old name is a)");
  tr_state_free(h1); tr_state_free(h2); tr_state_free(h3);
}

/* ---- every solution, not only the most general unifier ---- */
static int at_mgu_only_count;
static tr_term at_mgu_pattern;
static int count_at_mgu(tr_view *v, void *env) { /* the wrong rule, as a host guard */
  (void)env;
  int n = 0;
  tr_term p = tr_view_resolve(v, at_mgu_pattern), l;
  for (tr_occ o = tr_view_next_present(v, 0, &l); o; o = tr_view_next_present(v, o, &l)) n += l == p;
  return n == at_mgu_only_count;
}

static void every_solution_controls(tr_ctx *c) {
  tr_state *s = store(c, 2, (tr_occ[]){1, 2}, (const char *[]){"p(a)", "p(b)"});
  uint32_t X = declare(s, 1);
  char t[96];
  snprintf(t, sizeof t, "absent p($%u)", X);
  CHECK(!admits(s, t), "absence with an open variable: p(X) could be p(a) -> refused");
  snprintf(t, sizeof t, "count p($%u)=0", X);
  CHECK(!admits(s, t), "count 0 with an open variable -> refused");
  at_mgu_only_count = 0;
  at_mgu_pattern = tr_var(c, 0);
  {
    char pat[32];
    snprintf(pat, 32, "p($%u)", X);
    tr_scope *sc = tr_scope_new();
    at_mgu_pattern = tr_read(c, sc, pat);
    tr_scope_free(sc);
    tr_guard g = {.kind = TR_G_HOST, .entailed = count_at_mgu};
    tr_firing f = {.guards = &g, .nguards = 1};
    if (tr_state_backend(s) == TR_BACKEND_VERICORE) {
      tr_result r = {0};
      CHECK(tr_admits(s, &f, &r) == TR_NO_VERDICT && r.decision_route == TR_DECISION_VERICORE_DECLINED,
            "strict vericore declines TR_G_HOST callback guard cleanly");
    } else {
      CHECK(tr_admits(s, &f, NULL) == TR_ADMITTED, "negative control: counting only at the mgu would admit count p(X) = 0");
    }
  }
  snprintf(t, sizeof t, "count p($%u)=1", X);
  CHECK(!admits(s, t), "count 1 with an open variable: 0 at the mgu, 1 at X = a -> refused");
  snprintf(t, sizeof t, "count p($%u)=1; tell $%u=a", X, X);
  CHECK(admits(s, t), "count 1 with X told a in the same firing -> admitted");
  snprintf(t, sizeof t, "absent p($%u); apart $%u=a; apart $%u=b", X, X, X);
  CHECK(admits(s, t), "absence holds when disequations exclude every match");
  snprintf(t, sizeof t, "absent p($%u); apart $%u=a", X, X);
  CHECK(!admits(s, t), "absence refused when one match is still possible (X = b)");
  CHECK(!admits(s, "absent p(Y)"), "a guard-local variable is shared by all occurrences: absent p(Y) refused");
  CHECK(admits(s, "absent q(Y)"), "absent q(Y) with no q present: admitted");
  CHECK(!admits(s, "count p(Y)=2"), "count p(Y) = 2 refused: no single solution makes both p(a) and p(b) match");
  CHECK(admits(s, "count p(a)=1") && admits(s, "count p(c)=0"), "ground counts");
  /* labels with open variables */
  tr_state *u = tr_state_new(c);
  uint32_t V = declare(u, 1);
  snprintf(t, sizeof t, "make p($%u) @9", V);
  fires(u, t);
  CHECK(!admits(u, "count p(a)=1") && !admits(u, "count p(a)=0"), "a label p(V) with V open: neither count of p(a) holds at every solution");
  tr_state *u1 = tr_state_clone(u), *u2 = tr_state_clone(u);
  snprintf(t, sizeof t, "tell $%u=a", V);
  fires(u1, t);
  snprintf(t, sizeof t, "tell $%u=b", V);
  fires(u2, t);
  CHECK(admits(u1, "count p(a)=1") && admits(u2, "count p(a)=0"), "once V is told, the count is determined");
  snprintf(t, sizeof t, "ask $%u=a", V);
  CHECK(!admits(u, t), "ask V = a with V open: refused");
  snprintf(t, sizeof t, "ask $%u=a; tell $%u=a", V, V);
  CHECK(admits(u, t), "ask V = a with the tell in the same firing: admitted");
  tr_state_free(s); tr_state_free(u); tr_state_free(u1); tr_state_free(u2);
}

/* A host guard: its first term is the same ground term at every solution. */
static int is_ground(tr_view *v, void *env) { return tr_view_ground(v, *(tr_term *)env); }

/* ---- every solution, by brute force ----
 * A naive model written from the statement (Frames.Entails, Disequality.entails_iff): labels
 * p(t) and q(t) with t a code 1..3 or a frame variable V0, V1; a firing tells equations and
 * disequations over V0, V1 and a local L, and guards with an absence or a count of p(u).  For
 * terms of depth one, a solution is fixed by which of the codes 1..3 or which of three values
 * fresh to everything (101..103) each variable takes, so enumerating those 6^3 assignments
 * enumerates the solutions.  The firing is admitted iff some assignment solves the information
 * and separates every disequation, and the guard holds at every such assignment. */
enum { BV0, BV1, BL, BNV };
static uint64_t brng = 88172645463325252ULL;
static unsigned brnd(unsigned n) {
  brng ^= brng << 13, brng ^= brng >> 7, brng ^= brng << 17;
  return (unsigned)(brng % n);
}
/* -3 L, -2 V1, -1 V0 (L only where a local may be), 0..2 the codes 1..3 */
static int bterm(bool local) { return local ? (int)brnd(6) - 3 : (int)brnd(5) - 2; }
static int bval(int t, const int *as) { return t < 0 ? as[-t - 1] : t + 1; }

static void brute_force_controls(tr_ctx *c) {
  int agree = 0, disagree = 0, admitted = 0, cases = 20000;
  for (int k = 0; k < cases; k++) {
    tr_state *s = tr_state_new(c);
    uint32_t V = declare(s, 2);
    int nl = (int)brnd(5), lab[4][2], neq = (int)brnd(3), eq[2][2], nap = (int)brnd(3), ap[2][2];
    for (int i = 0; i < nl; i++) lab[i][0] = (int)brnd(2), lab[i][1] = bterm(false);
    for (int i = 0; i < neq; i++) eq[i][0] = bterm(true), eq[i][1] = bterm(true);
    for (int i = 0; i < nap; i++) ap[i][0] = bterm(true), ap[i][1] = bterm(true);
    int pat = bterm(true), number = (int)brnd(4) - 1; /* -1: absence */
    char text[64], term[3][16];
    for (int i = 0; i < nl; i++) {
      int t = lab[i][1];
      snprintf(text, sizeof text, t < 0 ? "make %s($%u)" : "make %s(%d)", lab[i][0] ? "q" : "p", t < 0 ? V + (unsigned)(-t - 1) : (unsigned)t + 1);
      fires(s, text);
    }
    fb b;
    fb_init(&b, c);
    for (int v = 0; v < 2; v++) snprintf(term[v], 16, "$%u", V + (unsigned)v);
    snprintf(term[2], 16, "L");
    T(&b, "L");
#define BT(t) ((t) < 0 ? term[-(t) - 1] : (char[2]){(char)('1' + (t)), 0})
    for (int i = 0; i < neq; i++) tell(&b, BT(eq[i][0]), BT(eq[i][1]));
    for (int i = 0; i < nap; i++) apart(&b, BT(ap[i][0]), BT(ap[i][1]));
    char p[24];
    snprintf(p, sizeof p, "p(%s)", BT(pat));
    if (number < 0) absent(&b, p);
    else count(&b, p, (size_t)number);
#undef BT
    tr_verdict got = tr_admits(s, F(&b), NULL);
    fb_free(&b);
    /* the naive model */
    bool formed = true, solvable = false, holds = true;
    for (int i = 0; i < nap; i++) formed &= ap[i][0] != ap[i][1];
    int as[BNV];
    for (int x = 0; x < 216 && formed; x++) {
      as[0] = x % 6, as[1] = x / 6 % 6, as[2] = x / 36;
      for (int v = 0; v < BNV; v++) as[v] = as[v] < 3 ? as[v] + 1 : 101 + as[v] - 3;
      bool sol = true;
      for (int i = 0; i < neq; i++) sol &= bval(eq[i][0], as) == bval(eq[i][1], as);
      for (int i = 0; i < nap; i++) sol &= bval(ap[i][0], as) != bval(ap[i][1], as);
      if (!sol) continue;
      solvable = true;
      int n = 0;
      for (int i = 0; i < nl; i++) n += !lab[i][0] && bval(lab[i][1], as) == bval(pat, as);
      holds &= n == (number < 0 ? 0 : number);
    }
    bool want = formed && solvable && holds;
    if (want == (got == TR_ADMITTED)) agree++;
    else if (disagree++ < 3) {
      fprintf(stderr, "  brute force case %d: model %d, tcalc_ref verdict %d; labels", k, want, got);
      for (int i = 0; i < nl; i++) fprintf(stderr, " %c(%d)", lab[i][0] ? 'q' : 'p', lab[i][1]);
      fprintf(stderr, "; tells");
      for (int i = 0; i < neq; i++) fprintf(stderr, " %d=%d", eq[i][0], eq[i][1]);
      fprintf(stderr, "; apart");
      for (int i = 0; i < nap; i++) fprintf(stderr, " %d!=%d", ap[i][0], ap[i][1]);
      fprintf(stderr, "; guard p(%d) count %d (terms: -1 V0, -2 V1, -3 L, k code k+1)\n", pat, number);
    }
    admitted += want;
    tr_state_free(s);
  }
  CHECK(disagree == 0, "every solution, brute force over 20,000 random stores, tells, disequations and guards");
  CHECK(admitted > cases / 10 && admitted < cases * 9 / 10, "the brute-force cases admit and refuse in both directions");
}

/* KnowledgeTensorCoreGradeControls and HelperZonedControls. */
static void grade_controls(tr_ctx *c) {
  tr_state *bare = tr_state_new(c);
  uint32_t X = declare(bare, 1);
  char pins[32], made[32];
  snprintf(pins, sizeof pins, "tell $%u=5", X);
  snprintf(made, sizeof made, "make $%u @77", X);
  tr_state *a = tr_state_clone(bare), *b = tr_state_clone(bare);
  CHECK(fires(a, pins) && fires(a, "absent 9") && fires(b, "absent 9") && fires(b, pins),
        "the_two_orders_are_one_trace (nothing present)");
  tr_state *ctx = tr_state_clone(bare);
  fires(ctx, made); /* one occurrence labelled by the variable */
  tr_state *p = tr_state_clone(ctx);
  CHECK(fires(p, pins) && admits(p, "absent 9"), "tell_first_is_in_the_grade (every solution reads it as 5)");
  CHECK(!admits(ctx, "absent 9"), "ask_first_is_not_in_the_grade (some solution reads it as 9)");
  /* the helper pinned to 42; a firing makes occurrence 3 and a helper, guarded by the pin */
  tr_state *h = tr_state_new(c);
  uint32_t H = declare(h, 1);
  char pin[32], use[96];
  snprintf(pin, sizeof pin, "tell $%u=42", H);
  fires(h, pin);
  snprintf(use, sizeof use, "make 3 @3; tell G=g($%u); ask $%u=42", H, H);
  tr_state *h2 = tr_state_clone(h);
  CHECK(admits(h, use), "a_helper_run_is_a_zoned_proof (admitted where nothing is present)");
  CHECK(fires(h2, "make other @3") && why(h2, use) == TR_FITS, "no_run_where_the_occurrence_is_present");
  tr_state *list[] = {bare, a, b, ctx, p, h, h2};
  for (size_t i = 0; i < sizeof list / sizeof *list; i++) tr_state_free(list[i]);
}

static void view_controls(tr_ctx *c) {
  tr_state *s = tr_state_new(c);
  uint32_t X = declare(s, 2);
  CHECK(tr_vars(s) == X + 2 && tr_symbol_arity(c, tr_symbol(c, "pair", 2)) == 2, "frame size and symbol arity");
  tr_term t = tr_var(c, X);
  tr_guard g = {.kind = TR_G_HOST, .entailed = is_ground, .env = &t};
  tr_firing f = {.guards = &g, .nguards = 1};
  if (tr_state_backend(s) == TR_BACKEND_VERICORE) {
    tr_result r = {0};
    CHECK(tr_admits(s, &f, &r) == TR_NO_VERDICT && r.decision_route == TR_DECISION_VERICORE_DECLINED,
          "strict vericore declines TR_G_HOST ground callback cleanly");
    tr_state_free(s);
    return;
  }
  CHECK(tr_admits(s, &f, NULL) == TR_REFUSED, "ground(X) with X open: refused");
  char text[64];
  snprintf(text, sizeof text, "tell $%u=f($%u)", X, X + 1);
  tr_state *s1 = tr_state_clone(s);
  fires(s1, text);
  CHECK(tr_admits(s1, &f, NULL) == TR_REFUSED, "ground(X) with X = f(Y), Y open: refused");
  snprintf(text, sizeof text, "tell $%u=a", X + 1);
  fires(s1, text);
  CHECK(tr_admits(s1, &f, NULL) == TR_ADMITTED, "ground(X) once X = f(a): admitted");
  tr_state_free(s);
  tr_state_free(s1);
}

/* ---- the audit's semantic controls, restated ---- */
static int mod_zero(tr_view *v, void *env) { /* X mod Y = 0 for the codes X, Y */
  tr_term *xy = env;
  int64_t x, y;
  if (!tr_view_code(v, xy[0], &x) || !tr_view_code(v, xy[1], &y) || y == 0) return 0;
  return x % y == 0;
}

static void audit_controls(tr_ctx *c) {
  /* k03 guards never bypassed, on every entry point */
  tr_state *s = store(c, 2, (tr_occ[]){1, 2}, (const char *[]){"a", "b"});
  tr_state *before = tr_state_clone(s);
  CHECK(!admits(s, "take a@1; absent b; make z") && !fires(s, "take a@1; absent b; make z"), "k03 absence false: refused by admits and fire");
  CHECK(!fires(s, "take a@1; count b=2; make z") && tr_state_equal(s, before), "k03 count false: refused, state unchanged");
  {
    fb b;
    fb_init(&b, c);
    take(&b, "a", 1);
    absent(&b, "b");
    make(&b, "z");
    CHECK(tr_run(s, F(&b), 1) == 0 && tr_state_equal(s, before), "k03 through a run: refused, unchanged");
    fb_free(&b);
  }
  /* k04, k29, k30 names minted before use */
  tr_state *n = tr_state_new(c);
  CHECK(why(n, "make fa(@0)") == TR_SHAPES && !fires(n, "make fa(@0)"), "k04 a name used before it is minted is refused (fire and admits)");
  tr_result r = {0};
  CHECK(run1(n, "make t; mint 1; make tag(#0)", true, &r) == TR_ADMITTED && r.first_name == 0, "k30 a fresh firing mints the name 0");
  CHECK(fires(n, "make fa(@0)"), "k30 a minted name is then accepted");
  CHECK(fires(n, "make c(0)") && admits(n, "absent c(@0)") && admits(n, "absent fa(0)"), "k04 the name 0 is not the code 0");
  /* the scene: keep T |- A(x); take T |- U; keep U, fresh n |- B(n); keep A(x), keep B(x) |- W */
  tr_state *sc = tr_state_new(c);
  fires(sc, "make t @1");
  CHECK(!fires(sc, "read t@1; make fa(@0)"), "k29 scene: keep T |- A(x) with x not minted is refused");
  CHECK(fires(sc, "take t@1; make u @2"), "k29 scene: take T |- U");
  tr_result rn = {0};
  CHECK(run1(sc, "read u@2; mint 1; make fb(#0) @3", true, &rn) == TR_ADMITTED, "k29 scene: keep U, fresh n |- B(n)");
  CHECK(!fires(sc, "read fa(@0)@4; read fb(@0)@3; make w"), "k29 scene: W is not derived");
  CHECK(bag_is(sc, "fb(@0) u"), "k29 scene: the store holds only U and B(n)");
  /* the scene with x minted first: n is a new name, so B(n) is not B(x) */
  tr_state *sm = tr_state_new(c);
  fires(sm, "make t @1");
  fires(sm, "mint 1; make minted(#0) @9");
  CHECK(fires(sm, "read t@1; make fa(@0) @4") && fires(sm, "take t@1; make u @2"), "k29 minted scene: A(x), U");
  CHECK(run1(sm, "read u@2; mint 1; make fb(#0) @3", true, &rn) == TR_ADMITTED && rn.first_name == 1, "k29 minted scene: n = name 1");
  CHECK(!fires(sm, "read fa(X)@4; read fb(X)@3; make w"), "k29 minted scene: keep A(X), keep B(X) is refused (x and n are distinct names)");
  CHECK(fires(sm, "read fa(@0)@4; read fb(@1)@3; make w"), "k29 minted scene, positive: A(x) and B(n) are both present");
  /* k05 one take consumes exactly one copy; k33 a conversion replaces its source */
  tr_state *k = store(c, 3, (tr_occ[]){1, 2, 3}, (const char *[]){"a", "a", "b"});
  CHECK(!fires(k, "take a@1; take a@1; make z"), "k05 one occurrence taken twice: refused");
  CHECK(fires(k, "take a@1; make c") && bag_is(k, "a b c"), "k05/k33 one take consumes exactly one copy, the other stays");
  CHECK(fires(k, "take a@2; take b@3; make d") && bag_is(k, "c d"), "k05 two takes consume two occurrences");
  CHECK(!fires(k, "take a@2; make e"), "k05 a consumed occurrence cannot be taken again");
  /* k07 keep leaves the fact; a firing removes only what it takes */
  tr_state *kk = store(c, 2, (tr_occ[]){1, 2}, (const char *[]){"a", "b"});
  CHECK(fires(kk, "read a@1; make c") && bag_is(kk, "a b c"), "k07 keep leaves the fact");
  CHECK(!admits(kk, "absent a") && admits(kk, "absent z"), "k07 an absence query sees exactly the stores firings produce");
  /* k15, k22, k25 a refusal leaves no trace */
  tr_state *u = tr_state_new(c);
  uint32_t X = declare(u, 1);
  fires(u, "make q(1) @5");
  tr_state *u0 = tr_state_clone(u);
  char t[128];
  snprintf(t, sizeof t, "take q(N)@5; tell $%u=N; make got($%u); mint 2; absent q(1)", X, X);
  tr_result rr = {0};
  CHECK(run1(u, t, true, &rr) == TR_REFUSED && rr.reason == TR_GUARD, "k25 refused at its last check (after unification, with makes and mints)");
  CHECK(tr_state_equal(u, u0) && !tr_bound(u, X) && tr_names(u) == 0 && bag_is(u, "q(1)"), "k15 state, bindings and counters unchanged");
  snprintf(t, sizeof t, "take q(N)@5; tell $%u=N; make got($%u)", X, X);
  tr_state *u2 = tr_state_clone(u0);
  CHECK(fires(u, t) && fires(u2, t) && tr_state_equal(u, u2), "k22 a later firing is judged as if the refused one never ran");
  /* k20 a firing makes exactly its makes, once each */
  tr_state *m = tr_state_new(c);
  CHECK(fires(m, "make a; make a; make b") && bag_is(m, "a a b") && tr_present_count(m) == 3, "k20 three makes, three occurrences");
  /* k23 every fact is a well-formed term of the frame */
  CHECK(why(m, "make f($7)") == TR_SHAPES && why(m, "make f(L)") != TR_SHAPES && why(m, "make g(#0)") == TR_SHAPES,
        "k23 undeclared variable or undeclared fresh name: refused; a local of the firing: accepted");
  /* k26 an absence query sees every fact, wherever it was made */
  tr_state *w = tr_state_new(c);
  fires(w, "mint 1; make made_here(#0)");
  CHECK(!admits(w, "absent made_here(X)"), "k26 a fact made by an earlier fresh firing is seen");
  /* k27 a write to one occurrence changes no other occurrence */
  tr_state *sh = store(c, 2, (tr_occ[]){1, 2}, (const char *[]){"s(a)", "s(a)"});
  tr_term l1, l2;
  tr_present(sh, 2, &l1);
  fires(sh, "take s(a)@1; make t");
  CHECK(tr_present(sh, 2, &l2) && l1 == l2 && bag_is(sh, "s(a) t"), "k27 the other copy keeps its label");
  /* k35 an unbound unknown is not a value until a tell binds it */
  tr_state *ar = tr_state_new(c);
  uint32_t A = declare(ar, 1);
  tr_term xy[2] = {tr_var(c, A), tr_code(c, 3)};
  tr_guard g = {.kind = TR_G_HOST, .entailed = mod_zero, .env = xy};
  tr_firing f = {.guards = &g, .nguards = 1};
  if (tr_state_backend(ar) == TR_BACKEND_VERICORE) {
    tr_result r = {0};
    CHECK(tr_admits(ar, &f, &r) == TR_NO_VERDICT && r.decision_route == TR_DECISION_VERICORE_DECLINED,
          "k35 strict vericore declines TR_G_HOST mod_zero callback cleanly");
  } else {
    CHECK(tr_admits(ar, &f, NULL) == TR_REFUSED, "k35 X mod 3 = 0 with X unbound: refused (X itself is a solution)");
    snprintf(t, sizeof t, "tell $%u=9", A);
    fires(ar, t);
    CHECK(tr_admits(ar, &f, NULL) == TR_ADMITTED, "k35 after X = 9 is told: admitted");
  }
  tr_state *ar2 = tr_state_new(c);
  uint32_t A2 = declare(ar2, 1);
  snprintf(t, sizeof t, "tell $%u=10", A2);
  fires(ar2, t);
  xy[0] = tr_var(c, A2);
  if (tr_state_backend(ar2) == TR_BACKEND_VERICORE) {
    tr_result r = {0};
    CHECK(tr_admits(ar2, &f, &r) == TR_NO_VERDICT && r.decision_route == TR_DECISION_VERICORE_DECLINED,
          "k35 negative: strict vericore declines TR_G_HOST callback cleanly");
  } else {
    CHECK(tr_admits(ar2, &f, NULL) == TR_REFUSED, "k35 negative: 10 mod 3 != 0");
  }
  /* k13 only a firing changes the store: admits never does */
  tr_state *k13 = store(c, 1, (tr_occ[]){1}, (const char *[]){"a"});
  tr_state *k13b = tr_state_clone(k13);
  CHECK(admits(k13, "take a@1; make b") && tr_state_equal(k13, k13b), "k13 deciding admission changes nothing");
  /* k28: capture is avoided by opening stored schemas at fresh scopes (see the read-port controls) */
  tr_state *list[] = {s, before, n, sc, sm, k, kk, u, u0, u2, m, w, sh, ar, ar2, k13, k13b};
  for (size_t i = 0; i < sizeof list / sizeof *list; i++) tr_state_free(list[i]);
}

static void reader_and_terms(tr_ctx *c) {
  tr_scope *sc = tr_scope_new();
  tr_term a = tr_read(c, sc, "f(X, g(Y), 3, @2, $1, #0)");
  tr_term a2 = tr_read(c, sc, "f(X, g(Y), 3, @2, $1, #0)");
  CHECK(a == a2 && a != TR_NONE, "hash-consing: equal terms have equal ids");
  CHECK(tr_name(c, 0) != tr_code(c, 0), "NAME 0 and CODE 0 are distinct");
  CHECK(tr_read(c, sc, "f(a,") == TR_NONE, "reader refuses a syntax error");
  CHECK(tr_symbol(c, "f", 1) != tr_symbol(c, "f", 2), "f/1 and f/2 are distinct symbols");
  /* no fixed arity limit: a symbol of arity 1000 */
  tr_term *args = malloc(1000 * sizeof *args);
  for (int i = 0; i < 1000; i++) args[i] = tr_code(c, i);
  uint32_t big = tr_symbol(c, "big", 1000);
  tr_term t = tr_app(c, big, args);
  CHECK(tr_term_arity(c, t) == 1000 && tr_term_arg(c, t, 999) == tr_code(c, 999), "arity 1000");
  tr_state *s = tr_state_new(c);
  fb b;
  fb_init(&b, c);
  for (int i = 0; i < 100; i++) { char m[32]; snprintf(m, sizeof m, "item(%d)", i); make(&b, m); }
  CHECK(tr_fire(s, F(&b), NULL) == TR_ADMITTED && tr_present_count(s) == 100, "100 makes in one firing");
  fb_free(&b);
  fb_init(&b, c);
  for (int i = 0; i < 100; i++) { char m[32]; snprintf(m, sizeof m, "item(%d)", i); take(&b, m, (tr_occ)i + 1); }
  CHECK(tr_fire(s, F(&b), NULL) == TR_ADMITTED && tr_present_count(s) == 0, "100 takes in one firing");
  fb_free(&b);
  free(args);
  tr_state_free(s);
  tr_scope_free(sc);
  /* deep terms: a list of depth 1,000,000 whose spine holds locals, taken and made again */
  uint32_t cons = tr_symbol(c, "cons", 2);
  tr_term g = tr_const(c, "nil"), p = tr_local(c, 0);
  for (long i = 0; i < 1000000; i++) {
    tr_term ga[2] = {tr_code(c, i % 7), g}, pa[2] = {tr_local(c, 1 + (uint32_t)(i % 3)), p};
    g = tr_app(c, cons, ga);
    p = tr_app(c, cons, pa);
  }
  tr_state *d = tr_state_new(c);
  tr_make mk = {g, 7, 0};
  tr_firing f0 = {.makes = &mk, .nmakes = 1};
  tr_fire(d, &f0, NULL);
  tr_use u = {p, 7};
  tr_make again = {p, 8, 0};
  tr_firing f1 = {.locals = 4, .takes = &u, .ntakes = 1, .makes = &again, .nmakes = 1};
  CHECK(tr_admits(d, &f1, NULL) == TR_REFUSED, "deep: the spine's three locals cannot match seven codes");
  tr_term q = tr_local(c, 0);
  for (long i = 0; i < 1000000; i++) {
    tr_term qa[2] = {tr_local(c, 1 + (uint32_t)(i % 7)), q};
    q = tr_app(c, cons, qa);
  }
  u.pattern = q;
  again.label = q;
  f1.locals = 8;
  tr_term l;
  CHECK(tr_fire(d, &f1, NULL) == TR_ADMITTED && tr_present(d, 8, &l) && l == g, "deep: depth 1,000,000 unified and made again");
  tr_state_free(d);
}

static tr_member w_ovf_region(tr_view *v, tr_term label, void *env) {
  tr_ctx *c = tr_view_ctx(v);
  uint32_t wsym = *(const uint32_t *)env;
  return tr_term_kind(c, label) == TR_APP && tr_term_symbol(c, label) == wsym ? TR_IN : TR_OUT;
}

static bool w_ovf_score(tr_view *v, tr_term label, int64_t *out, void *env) {
  (void)env;
  tr_ctx *c = tr_view_ctx(v);
  if (tr_term_kind(c, label) != TR_APP || tr_term_arity(c, label) != 1) return false;
  return tr_view_code(v, tr_term_arg(c, label, 0), out);
}

static void arith_overflow_controls(tr_ctx *c) {
  uint32_t plus = tr_symbol(c, "+", 2);
  uint32_t wsym = tr_symbol(c, "wovf", 1);
  uint32_t schem = tr_symbol(c, "schovf", 1);
  tr_state *s = tr_state_new(c);

  tr_term maxv = tr_code(c, INT64_MAX);
  tr_term minv = tr_code(c, INT64_MIN);
  tr_term one = tr_code(c, 1);
  tr_term mone = tr_code(c, -1);
  tr_term zero = tr_code(c, 0);
  tr_term half = tr_code(c, INT64_MAX / 2);

  tr_term a_pos_ovf[2] = {maxv, one};
  tr_term pos_ovf = tr_app(c, plus, a_pos_ovf);
  tr_term a_neg_ovf[2] = {minv, mone};
  tr_term neg_ovf = tr_app(c, plus, a_neg_ovf);
  tr_term a_max_zero[2] = {maxv, zero};
  tr_term max_zero = tr_app(c, plus, a_max_zero);
  tr_term a_min_one[2] = {minv, one};
  tr_term min_one = tr_app(c, plus, a_min_one);
  tr_term a_max_mone[2] = {maxv, mone};
  tr_term max_mone = tr_app(c, plus, a_max_mone);
  tr_term a_halves[2] = {half, half};
  tr_term halves = tr_app(c, plus, a_halves);

  /* Overflow on LHS/RHS must decline with TR_NO_VERDICT, never wrap */
  tr_guard g_pos_l = {.kind = TR_G_LESS, .a = pos_ovf, .b = zero};
  tr_guard g_neg_l = {.kind = TR_G_LE, .a = neg_ovf, .b = zero};
  tr_guard g_pos_r = {.kind = TR_G_LESS, .a = zero, .b = pos_ovf};
  tr_guard g_neg_r = {.kind = TR_G_LE, .a = zero, .b = neg_ovf};
  tr_firing f1 = {.guards = &g_pos_l, .nguards = 1};
  tr_firing f2 = {.guards = &g_neg_l, .nguards = 1};
  tr_firing f3 = {.guards = &g_pos_r, .nguards = 1};
  tr_firing f4 = {.guards = &g_neg_r, .nguards = 1};
  CHECK(tr_admits(s, &f1, NULL) == TR_NO_VERDICT, "arith: INT64_MAX+1 < 0 declines (no wrap)");
  CHECK(tr_admits(s, &f2, NULL) == TR_NO_VERDICT, "arith: INT64_MIN+(-1) <= 0 declines (no wrap)");
  CHECK(tr_admits(s, &f3, NULL) == TR_NO_VERDICT, "arith: 0 < INT64_MAX+1 declines");
  CHECK(tr_admits(s, &f4, NULL) == TR_NO_VERDICT, "arith: 0 <= INT64_MIN+(-1) declines");

  /* Exact signed 64-bit boundary sums without overflow still decide cleanly */
  tr_guard g_ok1 = {.kind = TR_G_LE, .a = max_zero, .b = maxv};
  tr_guard g_ok2 = {.kind = TR_G_LESS, .a = min_one, .b = maxv};
  tr_guard g_ok3 = {.kind = TR_G_LESS, .a = max_mone, .b = maxv};
  tr_guard g_ok4 = {.kind = TR_G_LESS, .a = halves, .b = maxv};
  tr_guard g_no1 = {.kind = TR_G_LESS, .a = max_zero, .b = maxv};
  tr_firing fok1 = {.guards = &g_ok1, .nguards = 1};
  tr_firing fok2 = {.guards = &g_ok2, .nguards = 1};
  tr_firing fok3 = {.guards = &g_ok3, .nguards = 1};
  tr_firing fok4 = {.guards = &g_ok4, .nguards = 1};
  tr_firing fno1 = {.guards = &g_no1, .nguards = 1};
  CHECK(tr_admits(s, &fok1, NULL) == TR_ADMITTED, "arith: INT64_MAX+0 <= INT64_MAX admits");
  CHECK(tr_admits(s, &fok2, NULL) == TR_ADMITTED, "arith: INT64_MIN+1 < INT64_MAX admits");
  CHECK(tr_admits(s, &fok3, NULL) == TR_ADMITTED, "arith: INT64_MAX+(-1) < INT64_MAX admits");
  CHECK(tr_admits(s, &fok4, NULL) == TR_ADMITTED, "arith: 2*(INT64_MAX/2) < INT64_MAX admits");
  CHECK(tr_admits(s, &fno1, NULL) == TR_REFUSED, "arith: INT64_MAX+0 < INT64_MAX refuses");

  /* Overflow guard followed by definite refusal must still return TR_REFUSED at guard 1 */
  tr_guard g_ref[2] = {g_pos_l, {.kind = TR_G_EQUAL, .a = one, .b = zero}};
  tr_firing f_ref = {.guards = g_ref, .nguards = 2};
  tr_result rr = {0};
  CHECK(tr_admits(s, &f_ref, &rr) == TR_REFUSED && rr.reason == TR_GUARD && rr.guard == 1,
        "arith: overflow at guard 0 + definite false at guard 1 refuses at guard 1");

  /* Overflow guard followed by true guard returns TR_NO_VERDICT and leaves state unchanged */
  tr_guard g_nov[2] = {g_pos_l, {.kind = TR_G_EQUAL, .a = one, .b = one}};
  tr_make mk = {.label = one, .id = 42, .schema_locals = 0};
  tr_firing f_nov = {.makes = &mk, .nmakes = 1, .guards = g_nov, .nguards = 2};
  CHECK(tr_fire(s, &f_nov, NULL) == TR_NO_VERDICT && !tr_present(s, 42, NULL),
        "arith: overflow + true guard returns TR_NO_VERDICT with clean rollback");

  /* AskBeforeTells stops with TR_NO_VERDICT before tells */
  tr_eq bad_tell = {one, zero};
  tr_firing f_bt = {.tells = &bad_tell, .ntells = 1, .guards = &g_pos_l, .nguards = 1};
  tr_firing_ext ext_bt = {.ask_cut = TR_ASK_BEFORE_TELLS};
  CHECK(tr_admits_ext(s, &f_bt, &ext_bt, NULL) == TR_NO_VERDICT,
        "arith: AskBeforeTells overflow returns TR_NO_VERDICT before failing tell");

  /* Stored schema NONE guard under native x86/checked step must also decline with TR_NO_VERDICT */
  tr_term loc0 = tr_local(c, 0);
  tr_term s_lbl = tr_app(c, schem, &loc0);
  tr_make mk_sch = {.label = s_lbl, .id = 100, .schema_locals = 1};
  tr_firing f_sch = {.makes = &mk_sch, .nmakes = 1};
  CHECK(tr_fire(s, &f_sch, NULL) == TR_ADMITTED, "schema: install stored schema for NONE check");
  tr_term g_pat = tr_app(c, schem, &one);
  tr_guard g_none_sch = {.kind = TR_G_NONE, .a = g_pat};
  tr_firing f_none_sch = {.guards = &g_none_sch, .nguards = 1};
  CHECK(tr_admits(s, &f_none_sch, NULL) == TR_NO_VERDICT,
        "schema: NONE overlapping stored schema declines with TR_NO_VERDICT across all backends");

  /* TR_AGG_SUM signed 64-bit overflow declines with TR_NO_VERDICT */
  tr_term w1 = tr_app(c, wsym, &maxv);
  tr_term w2 = tr_app(c, wsym, &one);
  tr_make wmk[2] = {{.label = w1, .id = 201}, {.label = w2, .id = 202}};
  tr_firing f_w = {.makes = wmk, .nmakes = 2};
  CHECK(tr_fire(s, &f_w, NULL) == TR_ADMITTED, "agg: install INT64_MAX and 1 weights");
  tr_guard g_agg = {.kind = TR_G_AGGREGATE, .region = w_ovf_region, .env = &wsym};
  tr_guard_ext gx_agg = {.agg_kind = TR_AGG_SUM, .agg_expected = INT64_MIN, .score = w_ovf_score};
  tr_firing f_agg = {.guards = &g_agg, .nguards = 1};
  tr_firing_ext ex_agg = {.guards = &gx_agg};
  if (tr_state_backend(s) == TR_BACKEND_VERICORE) {
    tr_result r_agg = {0};
    CHECK(tr_admits_ext(s, &f_agg, &ex_agg, &r_agg) == TR_NO_VERDICT &&
          r_agg.decision_route == TR_DECISION_VERICORE_DECLINED,
          "agg: strict vericore declines callback TR_G_AGGREGATE cleanly");
  } else {
    CHECK(tr_admits_ext(s, &f_agg, &ex_agg, NULL) == TR_NO_VERDICT,
          "agg: TR_AGG_SUM overflow declines with TR_NO_VERDICT (never wraps to INT64_MIN)");
  }

  tr_state_free(s);
}

static void sep_and_huet_controls(tr_ctx *c) {
  uint32_t f2 = tr_symbol(c, "sf", 2);
  uint32_t g1 = tr_symbol(c, "sg", 1);
  uint32_t h2 = tr_symbol(c, "sh", 2);
  uint32_t p1 = tr_symbol(c, "sp", 1);
  uint32_t pr = tr_symbol(c, "spr", 2);
  tr_term n1 = tr_code(c, 1), n2 = tr_code(c, 2), n3 = tr_code(c, 3), n99 = tr_code(c, 99);
  tr_term v0 = tr_var(c, 0), v1 = tr_var(c, 1), v2 = tr_var(c, 2);

  /* 1. Residual watch migration under AskBeforeTells + clean rollback */
  {
    tr_state *s = tr_state_new(c);
    declare(s, 3);
    tr_term a_lhs[2] = {v0, v1}, a_rhs[2] = {n1, n2};
    tr_term fl = tr_app(c, f2, a_lhs), fr = tr_app(c, f2, a_rhs);
    tr_term p_one = tr_app(c, p1, &n1);
    tr_eq ap = {fl, fr};
    tr_make mk = {.label = p_one, .id = 1};
    tr_firing f_init = {.makes = &mk, .nmakes = 1, .apart = &ap, .napart = 1};
    CHECK(tr_fire(s, &f_init, NULL) == TR_ADMITTED && tr_apart_count(s) == 1,
          "sep: install (sf ?0 ?1) != (sf 1 2) and (sp 1)");

    /* Pattern match (sp ?0) binds ?0 = 1, waking watch -> migrates to ?1 != 2 -> entails G_DIFFERENT ?1 2 */
    tr_term p_v0 = tr_app(c, p1, &v0);
    tr_use rd = {.pattern = p_v0, .occ = 1};
    tr_guard gd = {.kind = TR_G_DIFFERENT, .a = v1, .b = n2};
    tr_firing f_ent = {.reads = &rd, .nreads = 1, .guards = &gd, .nguards = 1};
    tr_firing_ext ext_bt = {.ask_cut = TR_ASK_BEFORE_TELLS};
    CHECK(tr_admits_ext(s, &f_ent, &ext_bt, NULL) == TR_ADMITTED,
          "sep: residual watch migration entails TR_G_DIFFERENT ?1 2 under AskBeforeTells");

    /* Speculatively refusing ?1 = 2 after ?0 = 1 leaves original watch intact on rollback */
    tr_eq bad = {v1, n2};
    tr_firing f_bad = {.reads = &rd, .nreads = 1, .tells = &bad, .ntells = 1};
    CHECK(tr_fire(s, &f_bad, NULL) == TR_REFUSED && tr_apart_count(s) == 1,
          "sep: migrated watch refuses ?0=1, ?1=2 and rolls back cleanly");
    CHECK(tr_admits(s, &f_bad, NULL) == TR_REFUSED,
          "sep: original watch still fires after speculative rollback");

    /* Binding ?1 = 99 (unwatched var) simplifies disequation away -> representation-independent count 0 */
    tr_eq b99 = {v1, n99};
    tr_firing f_b99 = {.tells = &b99, .ntells = 1};
    CHECK(tr_fire(s, &f_b99, NULL) == TR_ADMITTED && tr_apart_count(s) == 0,
          "sep: binding unwatched var to conflicting value clears tr_apart_count to 0");
    tr_eq b1 = {v0, n1};
    tr_firing f_b1 = {.tells = &b1, .ntells = 1};
    CHECK(tr_fire(s, &f_b1, NULL) == TR_ADMITTED && tr_apart_count(s) == 0,
          "sep: subsequent ?0=1 admits cleanly once structurally apart");
    tr_state_free(s);
  }

  /* 2. Immediate structural conflict simplification & nested 3-var watch migration & 2-watch var-var */
  {
    tr_state *s = tr_state_new(c);
    declare(s, 6);
    tr_term cl[2] = {v0, n1}, cr[2] = {n1, n2};
    tr_eq ap_conf = {tr_app(c, f2, cl), tr_app(c, f2, cr)};
    tr_firing f0 = {.apart = &ap_conf, .napart = 1};
    CHECK(tr_fire(s, &f0, NULL) == TR_ADMITTED && tr_apart_count(s) == 0,
          "sep: structurally conflicting apart (sf ?0 1) != (sf 1 2) simplifies to 0 aparts");

    /* Nested 3-var migration: (sf (sg ?0) (sh ?1 ?2)) != (sf (sg 1) (sh 2 3)) */
    tr_term hl[2] = {v1, v2}, hr[2] = {n2, n3};
    tr_term nl[2] = {tr_app(c, g1, &v0), tr_app(c, h2, hl)};
    tr_term nr[2] = {tr_app(c, g1, &n1), tr_app(c, h2, hr)};
    tr_eq ap_nest = {tr_app(c, f2, nl), tr_app(c, f2, nr)};
    tr_firing f1 = {.apart = &ap_nest, .napart = 1};
    CHECK(tr_fire(s, &f1, NULL) == TR_ADMITTED && tr_apart_count(s) == 1,
          "sep: install 3-var nested apart");
    tr_eq t01[2] = {{v0, n1}, {v1, n2}};
    tr_firing f2f = {.tells = t01, .ntells = 2};
    CHECK(tr_fire(s, &f2f, NULL) == TR_ADMITTED && tr_apart_count(s) == 1,
          "sep: migrate nested watch across ?0=1 and ?1=2 onto ?2");
    tr_guard g_diff2 = {.kind = TR_G_DIFFERENT, .a = v2, .b = n3};
    tr_firing f_gd = {.guards = &g_diff2, .nguards = 1};
    CHECK(tr_admits(s, &f_gd, NULL) == TR_ADMITTED,
          "sep: nested migrated watch entails ?2 != 3");
    tr_eq t23 = {v2, n3};
    tr_firing f_bad2 = {.tells = &t23, .ntells = 1};
    CHECK(tr_admits(s, &f_bad2, NULL) == TR_REFUSED,
          "sep: nested migrated watch refuses ?2 = 3");

    /* 2-watch var-var disequation: ?3 != ?4, bind ?3 = ?5 -> refuses ?5 = ?4 */
    tr_term v3 = tr_var(c, 3), v4 = tr_var(c, 4), v5 = tr_var(c, 5);
    tr_eq ap_vv = {v3, v4};
    tr_firing fvv = {.apart = &ap_vv, .napart = 1};
    CHECK(tr_fire(s, &fvv, NULL) == TR_ADMITTED, "sep: install 2-watch var-var ?3 != ?4");
    tr_eq t35 = {v3, v5};
    tr_firing f35 = {.tells = &t35, .ntells = 1};
    CHECK(tr_fire(s, &f35, NULL) == TR_ADMITTED, "sep: alias ?3 = ?5 re-watches ?5 and ?4");
    tr_eq t54 = {v5, v4};
    tr_firing f54 = {.tells = &t54, .ntells = 1};
    CHECK(tr_admits(s, &f54, NULL) == TR_REFUSED, "sep: aliased 2-watch refuses ?5 = ?4");
    tr_state_free(s);
  }

  /* 3. Quadratic-avoidance sep_mark stress: 20 watched disequations + 300 binds + 200 guards */
  {
    tr_state *s = tr_state_new(c);
    declare(s, 320);
    tr_eq aps[20];
    for (uint32_t i = 0; i < 20; i++) {
      aps[i].left = tr_var(c, i);
      aps[i].right = tr_code(c, 999);
    }
    tr_firing f_ap = {.apart = aps, .napart = 20};
    CHECK(tr_fire(s, &f_ap, NULL) == TR_ADMITTED && tr_apart_count(s) == 20,
          "sep: install 20 watched disequations");

    tr_eq tells[300];
    for (uint32_t i = 0; i < 300; i++) {
      tells[i].left = tr_var(c, 20 + i);
      tells[i].right = tr_code(c, (int64_t)(20 + i));
    }
    tr_guard gs[200];
    for (uint32_t i = 0; i < 200; i++) {
      if (i % 2 == 0) {
        gs[i] = (tr_guard){.kind = TR_G_DIFFERENT, .a = tr_var(c, i % 20), .b = tr_code(c, 999)};
      } else {
        gs[i] = (tr_guard){.kind = TR_G_EQUAL, .a = tr_var(c, 20 + (i % 300)),
                           .b = tr_code(c, (int64_t)(20 + (i % 300)))};
      }
    }
    tr_firing f_big = {.tells = tells, .ntells = 300, .guards = gs, .nguards = 200};
    CHECK(tr_fire(s, &f_big, NULL) == TR_ADMITTED,
          "sep: 300 tells + 200 guards across sep_mark trail growth admits cleanly");
    tr_state_free(s);
  }

  /* 4. Huet path compression + exact 8-byte value-trail rollback on 200-var chain & 120-local chain */
  {
    tr_state *s = tr_state_new(c);
    declare(s, 200);
    tr_eq chain[199];
    for (uint32_t i = 0; i < 199; i++) {
      chain[i].left = tr_var(c, i);
      chain[i].right = tr_var(c, i + 1);
    }
    tr_firing fc = {.tells = chain, .ntells = 199};
    CHECK(tr_fire(s, &fc, NULL) == TR_ADMITTED, "huet: build 200-var chain ?0=?1=...?199");

    /* Speculative unify compresses chain onto 8B value trail, then fails on 1=2 -> must restore every link */
    tr_term d_lhs[2] = {tr_var(c, 0), tr_var(c, 0)};
    tr_term d_rhs[2] = {tr_code(c, 42), tr_code(c, 42)};
    tr_eq spec[2] = {{tr_app(c, pr, d_lhs), tr_app(c, pr, d_rhs)}, {n1, n2}};
    tr_firing fs = {.tells = spec, .ntells = 2};
    CHECK(tr_fire(s, &fs, NULL) == TR_REFUSED,
          "huet: speculative path compression + failure refuses and restores value trail");

    /* Verify chain root ?199 is still unbound (accepts 77 and 88 speculatively) */
    tr_eq ok77 = {tr_var(c, 0), tr_code(c, 77)};
    tr_eq ok88 = {tr_var(c, 199), tr_code(c, 88)};
    tr_firing f77 = {.tells = &ok77, .ntells = 1};
    tr_firing f88 = {.tells = &ok88, .ntells = 1};
    CHECK(tr_admits(s, &f77, NULL) == TR_ADMITTED && tr_admits(s, &f88, NULL) == TR_ADMITTED,
          "huet: rolled-back 200-var chain remains cleanly unbound");

    /* Also compress 120-local chain inside a single firing */
    tr_eq lchain[121];
    for (uint32_t i = 0; i < 120; i++) {
      lchain[i].left = tr_local(c, i);
      lchain[i].right = tr_local(c, i + 1);
    }
    lchain[120] = (tr_eq){tr_local(c, 0), tr_code(c, 55)};
    tr_guard gl = {.kind = TR_G_EQUAL, .a = tr_local(c, 120), .b = tr_code(c, 55)};
    tr_firing flc = {.tells = lchain, .ntells = 121, .guards = &gl, .nguards = 1, .locals = 121};
    CHECK(tr_admits(s, &flc, NULL) == TR_ADMITTED,
          "huet: 120-local chain compression + equality guard admits cleanly");
    tr_state_free(s);
  }

  /* 5. Huet 3-color DFS cycle negative controls + transactional rollback */
  {
    tr_state *s = tr_state_new(c);
    declare(s, 4);
    tr_term gv0 = tr_app(c, g1, &v0);
    tr_term gv1 = tr_app(c, g1, &v1);
    tr_term gv2 = tr_app(c, g1, &v2);

    /* Self-cycle ?0 = (sg ?0) */
    tr_eq cyc1 = {v0, gv0};
    tr_firing fc1 = {.tells = &cyc1, .ntells = 1};
    CHECK(tr_fire(s, &fc1, NULL) == TR_REFUSED, "huet: self-cycle ?0=(sg ?0) refused");

    /* Mutual 2-cycle ?0 = (sg ?1), ?1 = (sg ?0) */
    tr_eq cyc2[2] = {{v0, gv1}, {v1, gv0}};
    tr_firing fc2 = {.tells = cyc2, .ntells = 2};
    CHECK(tr_fire(s, &fc2, NULL) == TR_REFUSED, "huet: mutual 2-cycle refused");

    /* 3-cycle ?0 = (sg ?1), ?1 = (sg ?2), ?2 = (sg ?0) */
    tr_eq cyc3[3] = {{v0, gv1}, {v1, gv2}, {v2, gv0}};
    tr_firing fc3 = {.tells = cyc3, .ntells = 3};
    CHECK(tr_fire(s, &fc3, NULL) == TR_REFUSED, "huet: 3-cycle refused");

    /* Indirect var-chain cycle ?1 = ?0, ?0 = (sg ?1) */
    tr_eq cyci[2] = {{v1, v0}, {v0, gv1}};
    tr_firing fci = {.tells = cyci, .ntells = 2};
    CHECK(tr_fire(s, &fci, NULL) == TR_REFUSED, "huet: indirect var-chain cycle refused");

    /* Structural-failure-after-temporary-cycle: (spr ?0 1) = (spr (sg ?0) 2) must roll back ?0 cleanly! */
    tr_term pl[2] = {v0, n1}, pr_t[2] = {gv0, n2};
    tr_eq cyc_fail = {tr_app(c, pr, pl), tr_app(c, pr, pr_t)};
    tr_firing fcf = {.tells = &cyc_fail, .ntells = 1};
    CHECK(tr_fire(s, &fcf, NULL) == TR_REFUSED,
          "huet: structural failure after temporary cycle refuses");
    tr_eq chk0 = {v0, n3};
    tr_firing fchk0 = {.tells = &chk0, .ntells = 1};
    CHECK(tr_admits(s, &fchk0, NULL) == TR_ADMITTED,
          "huet: transactional rollback leaves ?0 unbound after cycle+structural failure");

    /* Local-var 2-cycle ($0, $1) = ((sg $1), (sg $0)) */
    tr_term l0 = tr_local(c, 0), l1 = tr_local(c, 1);
    tr_term ll[2] = {l0, l1}, lr[2] = {tr_app(c, g1, &l1), tr_app(c, g1, &l0)};
    tr_eq lcyc = {tr_app(c, pr, ll), tr_app(c, pr, lr)};
    tr_firing flcyc = {.tells = &lcyc, .ntells = 1, .locals = 2};
    CHECK(tr_admits(s, &flcyc, NULL) == TR_REFUSED, "huet: local-var 2-cycle refused");

    /* Pre-existing acyclic frame binding ?0 = (sg ?1), followed by cyclic ?1 = (sg ?0) */
    tr_eq pre = {v0, gv1};
    tr_firing fpre = {.tells = &pre, .ntells = 1};
    CHECK(tr_fire(s, &fpre, NULL) == TR_ADMITTED, "huet: commit acyclic ?0 = (sg ?1)");
    tr_eq post = {v1, gv0};
    tr_firing fpost = {.tells = &post, .ntells = 1};
    CHECK(tr_fire(s, &fpost, NULL) == TR_REFUSED,
          "huet: cycle closed against pre-existing frame binding refused");
    tr_eq bind1 = {v1, n2};
    tr_firing fbind1 = {.tells = &bind1, .ntells = 1};
    CHECK(tr_fire(s, &fbind1, NULL) == TR_ADMITTED,
          "huet: ?1 remains cleanly bindable after rejected cycle against pre-existing binding");
    tr_state_free(s);
  }

  /* 6. Huet 25-level shared binary diamond DAG (2^25 paths, 26 nodes): positive & cycle negative */
  {
    tr_state *s = tr_state_new(c);
    declare(s, 3);
    tr_term d = v0;
    for (int i = 0; i < 25; i++) {
      tr_term args[2] = {d, d};
      d = tr_app(c, pr, args);
    }
    tr_eq ok_dag = {v1, d};
    tr_firing fok = {.tells = &ok_dag, .ntells = 1};
    CHECK(tr_admits(s, &fok, NULL) == TR_ADMITTED,
          "huet: 25-level shared binary diamond DAG (2^25 paths) admits linearly without false cycle");
    tr_eq cyc_dag = {v0, d};
    tr_firing fcyc = {.tells = &cyc_dag, .ntells = 1};
    CHECK(tr_admits(s, &fcyc, NULL) == TR_REFUSED,
          "huet: 25-level shared binary diamond DAG cycle ?0 = d_25 refused linearly");
    tr_state_free(s);
  }
}

static void output_id_controls(tr_ctx *c) {
  tr_state *s = tr_state_new(c);
  tr_term a = tr_code(c, 1), b = tr_code(c, 2), at;
  tr_make mixed[] = {{.label = a}, {.label = b, .id = 1}};
  tr_firing f = {.makes = mixed, .nmakes = 2};
  tr_occ made[10];
  tr_result r = {.made = made};
  CHECK(tr_fire(s, &f, &r) == TR_ADMITTED && made[0] == 2 && made[1] == 1,
        "explicit output after auto reserves its ID");
  CHECK(tr_present_count(s) == 2 && tr_present(s, 2, &at) && at == a &&
        tr_present(s, 1, &at) && at == b,
        "both mixed publications have their own identity and payload");
  tr_state_free(s);

  s = tr_state_new(c);
  tr_make many[10];
  for (size_t i = 0; i < 10; ++i) many[i] = (tr_make){.label = a};
  many[9].id = 1;
  f = (tr_firing){.makes = many, .nmakes = 10};
  CHECK(tr_fire(s, &f, &r) == TR_ADMITTED && made[0] == 2 && made[8] == 10 &&
        made[9] == 1 && tr_present_count(s) == 10,
        "indexed reservation gives the same fresh-ID discipline");
  tr_state_free(s);

  s = tr_state_new(c);
  tr_make ends[] = {{.label = a, .id = UINT64_MAX - 1}, {.label = b}};
  f = (tr_firing){.makes = ends, .nmakes = 2};
  tr_state *before = tr_state_clone(s);
  CHECK(tr_admits(s, &f, NULL) == TR_NO_VERDICT &&
        tr_fire(s, &f, &r) == TR_NO_VERDICT && tr_state_equal(before, s),
        "the reserved sentinel is never published and capacity declines atomically");
  f.nmakes = 1;
  CHECK(tr_fire(s, &f, &r) == TR_ADMITTED && made[0] == UINT64_MAX - 1 &&
        tr_present(s, UINT64_MAX - 1, &at) && at == a,
        "the last usable explicit occurrence remains valid");
  tr_state_free(before);
  tr_state_free(s);
}

static void decision_route_controls(tr_ctx *c) {
  tr_state *s = tr_state_new(c);
  tr_backend backend = tr_state_backend(s);
  tr_decision_route native = TR_DECISION_HOST, resume = TR_DECISION_HOST;
#if defined(__x86_64__) && !defined(TCALC_NO_X86)
  if (backend == TR_BACKEND_X86) native = TR_DECISION_X86;
  if (backend == TR_BACKEND_CHECKED) native = TR_DECISION_CHECKED;
  if (backend == TR_BACKEND_VERICORE) native = TR_DECISION_VERICORE;
  if (backend == TR_BACKEND_X86 || backend == TR_BACKEND_CHECKED) resume = TR_DECISION_HOST_RESUME;
#else
  if (backend == TR_BACKEND_VERICORE) native = TR_DECISION_VERICORE_DECLINED;
#endif
  tr_result r = {0};
  CHECK(run1(s, "read 0@1234", false, &r) == TR_REFUSED &&
        r.decision_route == TR_DECISION_NOT_RUN,
        "a missing occurrence refuses before solvability and guards");
  CHECK(run1(s, "make a", true, &r) == TR_ADMITTED && r.decision_route == native,
        "the reported native decision executed the requested backend");
  CHECK(run1(s, "absent a", false, &r) == TR_REFUSED && r.decision_route == native,
        "a native guard refusal retains its decision route");

  tr_term x = tr_local(c, 0), y = tr_local(c, 1), one = tr_code(c, 1);
  tr_make pair[] = {{.label = x}, {.label = y}};
  tr_eq apart = {x, y};
  tr_firing init = {.locals = 2, .makes = pair, .nmakes = 2, .apart = &apart, .napart = 1};
  CHECK(tr_fire(s, &init, NULL) == TR_ADMITTED && tr_vars(s) == 2,
        "set up an open watched disequation");
  tr_state *before = tr_state_clone(s);
  tr_eq equation = {tr_var(c, 0), one};
  tr_guard different = {.kind = TR_G_DIFFERENT, .a = tr_var(c, 1), .b = one};
  tr_firing bind = {.tells = &equation, .ntells = 1, .guards = &different, .nguards = 1};
  /* M1 companion ext handles TC_TRUE_REWATCH natively inside x86-64 without host resume! */
  CHECK(tr_admits(s, &bind, &r) == TR_ADMITTED && r.decision_route == native &&
        tr_state_equal(before, s),
        "M1 x86 ext re-anchors woken open watches natively without committing the speculative binding");
  bool committed = tr_fire(s, &bind, NULL) == TR_ADMITTED;
  equation.left = tr_var(c, 1);
  bind.nguards = 0;
  CHECK(committed && tr_admits(s, &bind, NULL) == TR_REFUSED,
        "the re-anchored watcher still forbids equating the two variables");

  /* M2 companion ho handles Miller @apply natively across all x86 backends including vericore! */
  tr_term lam_id = tr_lam(c, tr_bvar(c, 0));
  tr_term app_one = tr_apply(c, lam_id, &one, 1);
  tr_eq ho_eq = {tr_local(c, 0), app_one};
  tr_firing ho_f = {.locals = 1, .tells = &ho_eq, .ntells = 1};
  CHECK(tr_admits(s, &ho_f, &r) == TR_ADMITTED && r.decision_route == native,
        "M2 companion ho executes @apply firing natively on requested backend");

  /* Genuine host-resume control: TR_G_HOST callback guard always requires host! */
  tr_guard host_g = {.kind = TR_G_HOST, .entailed = NULL};
  tr_firing host_f = {.guards = &host_g, .nguards = 1};
  if (backend == TR_BACKEND_VERICORE) {
    CHECK(tr_admits(s, &host_f, &r) == TR_NO_VERDICT &&
          r.decision_route == TR_DECISION_VERICORE_DECLINED,
          "strict vericore declines TR_G_HOST callback instead of falling back to host");
  } else {
    CHECK(tr_admits(s, &host_f, &r) == TR_REFUSED && r.decision_route == TR_DECISION_HOST,
          "non-strict backends run TR_G_HOST callback on host");
  }
  (void)resume;
  tr_state_free(before);
  tr_state_free(s);
}

static tr_term identity_normalizer(tr_ctx *ctx, tr_term t, void *env) {
  (void)ctx; (void)env;
  return t;
}

static void vericore_m1_controls(tr_ctx *c) {
#if defined(__x86_64__) && !defined(TCALC_NO_X86)
  tr_state *s = tr_state_new(c);
  tr_state_set_backend(s, TR_BACKEND_VERICORE);
  tr_result r = {0};

  /* 1. Positive: TR_G_COLLECT (exact set, unordered/duplicate seen, refusal on extra, invalid 0) */
  uint32_t item = tr_symbol(c, "vc_item", 1);
  tr_term n1 = tr_code(c, 1), n2 = tr_code(c, 2), n3 = tr_code(c, 3);
  tr_term it1 = tr_app(c, item, &n1), it2 = tr_app(c, item, &n1), it3 = tr_app(c, item, &n2);
  tr_make mks[3] = {{.label = it1, .id = 30}, {.label = it2, .id = 10}, {.label = it3, .id = 20}};
  tr_firing init = {.makes = mks, .nmakes = 3};
  CHECK(tr_fire(s, &init, &r) == TR_ADMITTED && r.decision_route == TR_DECISION_VERICORE,
        "vericore M1: setup items");
  tr_occ seen_ok[3] = {30, 10, 30}; /* unsorted + duplicate */
  tr_guard g_col_ok = {.kind = TR_G_COLLECT, .a = it1, .seen = seen_ok, .nseen = 3};
  tr_firing f_col = {.guards = &g_col_ok, .nguards = 1};
  CHECK(tr_admits(s, &f_col, &r) == TR_ADMITTED && r.decision_route == TR_DECISION_VERICORE,
        "vericore M1: TR_G_COLLECT exact unordered/dedup set admitted natively");
  tr_occ seen_miss[1] = {10};
  g_col_ok.seen = seen_miss; g_col_ok.nseen = 1;
  CHECK(tr_admits(s, &f_col, &r) == TR_REFUSED && r.reason == TR_GUARD &&
        r.decision_route == TR_DECISION_VERICORE,
        "vericore M1: TR_G_COLLECT missing occurrence refused natively");
  tr_occ seen_zero[2] = {10, 0};
  g_col_ok.seen = seen_zero; g_col_ok.nseen = 2;
  CHECK(tr_admits(s, &f_col, &r) == TR_REFUSED && r.reason == TR_GUARD &&
        r.decision_route == TR_DECISION_VERICORE,
        "vericore M1: TR_G_COLLECT invalid identity 0 refused natively");

  /* 2. Positive: AskBeforeTells with napart > 0 (guard asked BEFORE apart, then apart enforced) */
  tr_term loc0 = tr_local(c, 0), loc1 = tr_local(c, 1);
  tr_eq ap_bt = {loc0, n1};
  tr_eq tel_bt_bad = {loc0, n1};
  tr_eq tel_bt_ok = {loc0, n2};
  tr_guard g_diff_bt = {.kind = TR_G_DIFFERENT, .a = loc0, .b = n1};
  tr_firing_ext ext_bt = {.ask_cut = TR_ASK_BEFORE_TELLS};
  tr_firing f_bt_guard = {.locals = 1, .tells = &tel_bt_ok, .ntells = 1,
                          .apart = &ap_bt, .napart = 1, .guards = &g_diff_bt, .nguards = 1};
  /* Under AskBeforeTells, guard different(loc0, 1) does NOT see apart(loc0, 1) or tell(loc0=2), so refuses! */
  CHECK(tr_admits_ext(s, &f_bt_guard, &ext_bt, &r) == TR_REFUSED && r.reason == TR_GUARD &&
        r.decision_route == TR_DECISION_VERICORE,
        "vericore M1: AskBeforeTells+napart guard does not see told apart before cut");
  /* Under AskAfterTells, guard sees apart(loc0, 1) and admits! */
  tr_firing_ext ext_at = {.ask_cut = TR_ASK_AFTER_TELLS};
  CHECK(tr_admits_ext(s, &f_bt_guard, &ext_at, &r) == TR_ADMITTED &&
        r.decision_route == TR_DECISION_VERICORE,
        "vericore M1: AskAfterTells+napart guard sees activated apart natively");
  /* Under AskBeforeTells, empty guard passes, then apart(loc0,1) + tell(loc0=1) fails UNSOLVABLE! */
  tr_firing f_bt_unsat = {.locals = 1, .tells = &tel_bt_bad, .ntells = 1,
                          .apart = &ap_bt, .napart = 1};
  CHECK(tr_admits_ext(s, &f_bt_unsat, &ext_bt, &r) == TR_REFUSED && r.reason == TR_UNSOLVABLE &&
        r.decision_route == TR_DECISION_VERICORE,
        "vericore M1: AskBeforeTells+napart activates apart after guards and catches tell contradiction");

  /* 3. Positive: stored-schema NONE/COUNT/COLLECT/ANY natively in vericore */
  uint32_t sch_sym = tr_symbol(c, "vc_sch", 1);
  tr_term sch_lbl = tr_app(c, sch_sym, &loc0);
  tr_make mk_sch = {.label = sch_lbl, .id = 40, .schema_locals = 1};
  tr_firing f_mk_sch = {.makes = &mk_sch, .nmakes = 1};
  CHECK(tr_fire(s, &f_mk_sch, &r) == TR_ADMITTED && r.decision_route == TR_DECISION_VERICORE,
        "vericore M1: install stored schema");
  tr_term sch_q = tr_app(c, sch_sym, &n1);
  tr_guard g_sch_none = {.kind = TR_G_NONE, .a = sch_q};
  tr_firing f_sch_none = {.guards = &g_sch_none, .nguards = 1};
  CHECK(tr_admits(s, &f_sch_none, &r) == TR_NO_VERDICT && r.decision_route == TR_DECISION_VERICORE,
        "vericore M1: NONE over stored schema returns honest TR_NO_VERDICT on verified route");
  /* Definite refusal on guard 1 overrides guard 0 undetermined schema! */
  tr_guard g_pair[2] = {g_sch_none, {.kind = TR_G_EQUAL, .a = n1, .b = n2}};
  tr_firing f_pair = {.guards = g_pair, .nguards = 2};
  CHECK(tr_admits(s, &f_pair, &r) == TR_REFUSED && r.reason == TR_GUARD && r.guard == 1 &&
        r.decision_route == TR_DECISION_VERICORE,
        "vericore M1: definite refusal overrides earlier schema undetermined natively");
  /* Disjoint schema pattern (vc_item(3)) is definitely IMPOSSIBLE against vc_sch(L0) => NONE admitted! */
  tr_guard g_disj = {.kind = TR_G_NONE, .a = tr_app(c, item, &n3)};
  tr_firing f_disj = {.guards = &g_disj, .nguards = 1};
  CHECK(tr_admits(s, &f_disj, &r) == TR_ADMITTED && r.decision_route == TR_DECISION_VERICORE,
        "vericore M1: disjoint NONE ignores unrelated stored schema natively");
  /* G_ANY over only stored schema refuses natively */
  tr_guard g_sch_any = {.kind = TR_G_ANY, .a = sch_q};
  tr_firing f_sch_any = {.guards = &g_sch_any, .nguards = 1};
  CHECK(tr_admits(s, &f_sch_any, &r) == TR_REFUSED && r.reason == TR_GUARD &&
        r.decision_route == TR_DECISION_VERICORE,
        "vericore M1: ANY over stored schema refuses natively");

  /* 4. Positive: multi-var woken disequation re-anchoring (f(X,Y) != f(1,2)) */
  uint32_t f2 = tr_symbol(c, "vc_f2", 2);
  tr_term xy_a[2] = {loc0, loc1}, c12[2] = {n1, n2};
  tr_eq ap_f2 = {tr_app(c, f2, xy_a), tr_app(c, f2, c12)};
  tr_make mk_xy[2] = {{.label = loc0, .id = 50}, {.label = loc1, .id = 51}};
  tr_firing f_setup = {.locals = 2, .makes = mk_xy, .nmakes = 2, .apart = &ap_f2, .napart = 1};
  CHECK(tr_fire(s, &f_setup, &r) == TR_ADMITTED && r.decision_route == TR_DECISION_VERICORE,
        "vericore M1: setup multi-var disequation f(X,Y) != f(1,2)");
  tr_eq bind_x = {tr_var(c, 0), n1};
  tr_guard g_y_diff = {.kind = TR_G_DIFFERENT, .a = tr_var(c, 1), .b = n2};
  tr_firing f_rew = {.tells = &bind_x, .ntells = 1, .guards = &g_y_diff, .nguards = 1};
  CHECK(tr_admits(s, &f_rew, &r) == TR_ADMITTED && r.decision_route == TR_DECISION_VERICORE,
        "vericore M1: woken multi-var disequation migrates watch to Y and proves Y != 2 natively");

  /* 5. Negative controls: strict vericore MUST decline custom normalize, TR_G_HOST, @apply */
  tr_state_set_theory(s, identity_normalizer, NULL);
  tr_firing f_empty = {0};
  CHECK(tr_admits(s, &f_empty, &r) == TR_NO_VERDICT &&
        r.decision_route == TR_DECISION_VERICORE_DECLINED,
        "vericore M1 negative: custom equational normalizer is honestly declined");
  tr_state_set_theory(s, NULL, NULL);
  tr_guard g_host = {.kind = TR_G_HOST, .entailed = NULL};
  tr_firing f_host = {.guards = &g_host, .nguards = 1};
  CHECK(tr_admits(s, &f_host, &r) == TR_NO_VERDICT &&
        r.decision_route == TR_DECISION_VERICORE_DECLINED,
        "vericore M1 negative: TR_G_HOST callback guard is honestly declined");

  tr_state_free(s);
#else
  (void)c;
#endif
}

static void vericore_m2_controls(tr_ctx *c) {
  tr_backend backends[] = {
    TR_BACKEND_C,
#if defined(__x86_64__) && !defined(TCALC_NO_X86)
    TR_BACKEND_X86, TR_BACKEND_CHECKED, TR_BACKEND_VERICORE
#endif
  };
  for (size_t bi = 0; bi < sizeof backends / sizeof *backends; bi++) {
    tr_backend bk = backends[bi];
    tr_decision_route exp_route =
        bk == TR_BACKEND_C ? TR_DECISION_HOST
      : bk == TR_BACKEND_X86 ? TR_DECISION_X86
      : bk == TR_BACKEND_CHECKED ? TR_DECISION_CHECKED : TR_DECISION_VERICORE;
    tr_state *s = tr_state_new(c);
    tr_state_set_backend(s, bk);
    tr_result r = {0};

    tr_term l0 = tr_local(c, 0), l1 = tr_local(c, 1);
    tr_term b0 = tr_bvar(c, 0), b1 = tr_bvar(c, 1);
    tr_term c1 = tr_code(c, 1), c2 = tr_code(c, 2), c7 = tr_code(c, 7);
    uint32_t s_f = tr_symbol(c, "m2_f", 2);
    uint32_t s_pair = tr_symbol(c, "pair", 2);
    uint32_t s_fst = tr_symbol(c, "fst", 1);
    uint32_t s_snd = tr_symbol(c, "snd", 1);

    /* 1. Positive: Flex-flex same-head intersection: lam^2(F @ ^1 ^0) = lam^2(F @ ^0 ^1)
     *    forces F := lam^2(H) (constant in both arguments!), so F(1,2) = F(7,7) is entailed! */
    tr_term a10[2] = {b1, b0}, a01[2] = {b0, b1}, c12[2] = {c1, c2}, c77[2] = {c7, c7};
    tr_eq ff_same = {tr_lam(c, tr_lam(c, tr_apply(c, l0, a10, 2))),
                     tr_lam(c, tr_lam(c, tr_apply(c, l0, a01, 2)))};
    tr_guard ff_same_g = {.kind = TR_G_EQUAL, .a = tr_apply(c, l0, c12, 2), .b = tr_apply(c, l0, c77, 2)};
    tr_firing f_ffs = {.locals = 1, .tells = &ff_same, .ntells = 1, .guards = &ff_same_g, .nguards = 1};
    CHECK(tr_admits(s, &f_ffs, &r) == TR_ADMITTED && r.decision_route == exp_route,
          "M2 flex-flex same-head intersection binds F := lam^2(H) so F(1,2)=F(7,7)");

    /* 2. Positive: Flex-flex distinct-head intersection (Wide-Miller):
     *    lam^2(F @ ^1) = lam^2(G @ ^0) -> F := lam(H), G := lam(H), so F(1) = G(2)! */
    tr_eq ff_dist = {tr_lam(c, tr_lam(c, tr_apply(c, l0, &b1, 1))),
                     tr_lam(c, tr_lam(c, tr_apply(c, l1, &b0, 1)))};
    tr_guard ff_dist_g = {.kind = TR_G_EQUAL, .a = tr_apply(c, l0, &c1, 1), .b = tr_apply(c, l1, &c2, 1)};
    tr_firing f_ffd = {.locals = 2, .tells = &ff_dist, .ntells = 1, .guards = &ff_dist_g, .nguards = 1};
    CHECK(tr_admits(s, &f_ffd, &r) == TR_ADMITTED && r.decision_route == exp_route,
          "M2 flex-flex distinct-head intersection forces F(1)=G(2)");

    /* 3. Body variable (Core-conservative) vs Parameterless Miller hole (BinderBody.parameterless_no_model):
     *    - Bare (lam $0) = (lam ^0) ADMITS conservatively as a Core de Bruijn body variable.
     *    - Parameterless Miller hole (lam (@apply $0)) = (lam ^0) REFUSES dangling binder escape,
     *      while (lam (@apply $0)) = (lam 7) ADMITS and collapses (@apply $0) to 7! */
    tr_eq bare_body = {tr_lam(c, l0), tr_lam(c, b0)};
    tr_firing f_bare_body = {.locals = 1, .tells = &bare_body, .ntells = 1};
    CHECK(tr_admits(s, &f_bare_body, &r) == TR_ADMITTED && r.decision_route == exp_route,
          "M2 Core-conservative: bare body variable (lam $0) = (lam ^0) admits natively");
    uint32_t s_ap1 = tr_symbol(c, "@apply", 1);
    tr_term mhole0 = tr_app(c, s_ap1, &l0);
    tr_eq mhole_esc = {tr_lam(c, mhole0), tr_lam(c, b0)};
    tr_firing f_mhole_esc = {.locals = 1, .tells = &mhole_esc, .ntells = 1};
    CHECK(tr_admits(s, &f_mhole_esc, &r) == TR_REFUSED && r.reason == TR_UNSOLVABLE &&
          r.decision_route == exp_route,
          "M2 negative (BinderBody.parameterless_no_model): (lam (@apply $0)) = (lam ^0) refuses escape");
    tr_eq mhole_ok = {tr_lam(c, mhole0), tr_lam(c, c7)};
    tr_guard mhole_g = {.kind = TR_G_EQUAL, .a = mhole0, .b = c7};
    tr_firing f_mhole_ok = {.locals = 1, .tells = &mhole_ok, .ntells = 1, .guards = &mhole_g, .nguards = 1};
    CHECK(tr_admits(s, &f_mhole_ok, &r) == TR_ADMITTED && r.decision_route == exp_route,
          "M2 positive: (lam (@apply $0)) = (lam 7) admits and resolves (@apply $0) = 7");
    /* Deep ground DAG (>300 depth) + beta-ladder DAG stress (no rdepth>256 decline, O(n) speed) */
    tr_term deep = c7;
    for (int d = 0; d < 320; d++) {
      tr_term p[2] = {deep, c1};
      deep = tr_app(c, s_f, p);
    }
    tr_eq deep_eq = {l0, deep};
    tr_firing f_deep = {.locals = 1, .tells = &deep_eq, .ntells = 1};
    CHECK(tr_admits(s, &f_deep, &r) == TR_ADMITTED && r.decision_route == exp_route,
          "M2 fast path: depth-320 ground term unifies natively without rdepth decline");
    /* A lambda with a bound head is neutral during pruning. Applying the
     * lambda later can expose a redex even when the whole subterm is closed. */
    tr_term neutral = tr_lam(c, tr_apply(c, b0, &c7, 1));
    tr_term neutral_deep = neutral;
    for (unsigned i = 0; i < 1024; i++) {
      tr_term p[2] = {neutral_deep, c1};
      neutral_deep = tr_app(c, s_f, p);
    }
    tr_eq bind_neutral = {l0, neutral_deep};
    tr_firing f_neutral = {.locals = 1, .tells = &bind_neutral, .ntells = 1};
    CHECK(tr_admits(s, &f_neutral, &r) == TR_ADMITTED && r.decision_route == exp_route,
          "binding a depth-1024 neutral application preserves the native route");
    tr_term identity = tr_lam(c, b0);
    tr_term opened = tr_apply(c, neutral, &identity, 1);
    tr_eq apply_neutral = {opened, c7};
    tr_firing f_apply = {.tells = &apply_neutral, .ntells = 1};
    CHECK(tr_admits(s, &f_apply, &r) == TR_ADMITTED && r.decision_route == exp_route,
          "substitution into the neutral head exposes the identity redex");
    apply_neutral.right = c2;
    CHECK(tr_admits(s, &f_apply, &r) == TR_REFUSED && r.reason == TR_UNSOLVABLE &&
          r.decision_route == exp_route, "substitution into a neutral head rejects a different result");
    tr_term reducible = tr_apply(c, identity, &c7, 1);
    tr_term mixed_body = tr_apply(c, b0, &reducible, 1);
    tr_eq bind_mixed = {l0, tr_lam(c, mixed_body)};
    tr_guard compare_mixed = {.kind = TR_G_EQUAL, .a = l0, .b = neutral};
    tr_firing f_mixed = {.locals = 1, .tells = &bind_mixed, .ntells = 1,
                         .guards = &compare_mixed, .nguards = 1};
    CHECK(tr_admits(s, &f_mixed, &r) == TR_ADMITTED && r.decision_route == exp_route,
          "pruning preserves a beta reduction inside the argument of a neutral head");
    tr_state *with_pairs = tr_state_new(c);
    tr_state_set_backend(with_pairs, bk);
    tr_state_set_pair_eta(with_pairs, true);
    tr_term pair_args[2] = {c7, c2};
    tr_term pair = tr_app(c, s_pair, pair_args);
    tr_term projected = tr_app(c, s_fst, &pair);
    tr_eq bind_projection = {l0, tr_lam(c, tr_apply(c, b0, &projected, 1))};
    tr_firing f_projection = {.locals = 1, .tells = &bind_projection, .ntells = 1};
    tr_term observed[1] = {TR_NONE};
    tr_result pair_result = {.locals = observed};
    CHECK(tr_fire(with_pairs, &f_projection, &pair_result) == TR_ADMITTED &&
          pair_result.decision_route == exp_route && observed[0] == neutral,
          "a sibling state with pair projections publishes the reduced argument");
    tr_state_free(with_pairs);
    CHECK(tr_admits(s, &f_neutral, &r) == TR_ADMITTED && r.decision_route == exp_route,
          "sharing an intern table with the pair state preserves the original pruning profile");
    if (bk == TR_BACKEND_C) {
      tr_state *with_theory = tr_state_new(c);
      tr_state_set_backend(with_theory, bk);
      tr_state_set_eta(with_theory, true);
      tr_state_set_theory(with_theory, identity_normalizer, NULL);
      CHECK(tr_admits(with_theory, &f_deep, &r) == TR_ADMITTED,
            "a host normalizer retains admission of a deep first-order binding");
      tr_state_free(with_theory);
    }
    tr_term ladder = b0;
    for (int d = 0; d < 24; d++) {
      tr_term p[2] = {ladder, ladder};
      ladder = tr_app(c, s_f, p);
    }
    tr_term subst_out = tr_subst_bvar(c, ladder, 0, c7);
    CHECK(subst_out != TR_NONE && tr_term_kind(c, subst_out) == TR_APP,
          "M2 DAG memo: depth-24 shared binary DAG tr_subst_bvar completes in O(n)");

    /* 4. Positive + Negative: Miller pruning of rigid subterm:
     *    lam^2(F @ ^1) = lam^2(m2_f (G @ ^1 ^0) ^1) prunes ^0 from G! */
    tr_term g_app = tr_apply(c, l1, a10, 2);
    tr_term rhs_args[2] = {g_app, b1};
    tr_eq prune_eq = {tr_lam(c, tr_lam(c, tr_apply(c, l0, &b1, 1))),
                      tr_lam(c, tr_lam(c, tr_app(c, s_f, rhs_args)))};
    tr_term g12[2] = {c1, c2}, g17[2] = {c1, c7};
    tr_guard prune_g = {.kind = TR_G_EQUAL, .a = tr_apply(c, l1, g12, 2), .b = tr_apply(c, l1, g17, 2)};
    tr_firing f_prune = {.locals = 2, .tells = &prune_eq, .ntells = 1, .guards = &prune_g, .nguards = 1};
    CHECK(tr_admits(s, &f_prune, &r) == TR_ADMITTED && r.decision_route == exp_route,
          "M2 Miller pruning drops escaped binder from G so G(1,2)=G(1,7)");

    /* 5. Positive + Negative: Scope levels (eigenvariable escape vs lowering) */
    uint32_t ll_esc[1] = {1}, fl_esc[1] = {2};
    tr_eq ev_esc = {l0, tr_fresh(c, 0)};
    tr_firing f_ev_esc = {.locals = 1, .fresh = 1, .tells = &ev_esc, .ntells = 1};
    tr_firing_ext ex_ev_esc = {.local_levels = ll_esc, .fresh_levels = fl_esc};
    CHECK(tr_admits_ext(s, &f_ev_esc, &ex_ev_esc, &r) == TR_REFUSED && r.reason == TR_UNSOLVABLE &&
          r.decision_route == exp_route,
          "M2 negative: level-1 var cannot unify with level-2 eigenvariable #0");
    uint32_t ll_ok[1] = {2}, fl_ok[1] = {2};
    tr_firing_ext ex_ev_ok = {.local_levels = ll_ok, .fresh_levels = fl_ok};
    CHECK(tr_admits_ext(s, &f_ev_esc, &ex_ev_ok, &r) == TR_ADMITTED && r.decision_route == exp_route,
          "M2 positive: level-2 var unifies cleanly with level-2 eigenvariable #0");
    /* Lowering: level-1 $0 = (m2_f $1 7) where $1 has level 3 lowers $1 to level 1, so $1 != level-2 #0! */
    uint32_t ll_low[2] = {1, 3}, fl_low[1] = {2};
    tr_term f_l1_7[2] = {l1, c7};
    tr_eq low_tells[2] = {{l0, tr_app(c, s_f, f_l1_7)}, {l1, tr_fresh(c, 0)}};
    tr_firing f_low = {.locals = 2, .fresh = 1, .tells = low_tells, .ntells = 2};
    tr_firing_ext ex_low = {.local_levels = ll_low, .fresh_levels = fl_low};
    CHECK(tr_admits_ext(s, &f_low, &ex_low, &r) == TR_REFUSED && r.reason == TR_UNSOLVABLE &&
          r.decision_route == exp_route,
          "M2 scope lowering: level-3 $1 lowered to level 1 then refuses level-2 eigenvariable");

    /* 6. Function beta-eta: off => refuses (lam (@apply k ^0)) = k; on => admits! */
    tr_term k_sym = tr_const(c, "m2_k");
    tr_term eta_lhs = tr_lam(c, tr_apply(c, k_sym, &b0, 1));
    tr_guard g_eta = {.kind = TR_G_EQUAL, .a = eta_lhs, .b = k_sym};
    tr_firing f_eta = {.guards = &g_eta, .nguards = 1};
    CHECK(tr_admits(s, &f_eta, &r) == TR_REFUSED && r.reason == TR_GUARD && r.decision_route == exp_route,
          "M2 negative: without eta, (lam (@apply k ^0)) != k");
    tr_state_set_eta(s, true);
    CHECK(tr_admits(s, &f_eta, &r) == TR_ADMITTED && r.decision_route == exp_route,
          "M2 positive: with eta, (lam (@apply k ^0)) = k");
    /* Self-eta equation X = lam(@apply X ^0) must NOT fail occurs check under eta! */
    tr_eq self_eta = {l0, tr_lam(c, tr_apply(c, l0, &b0, 1))};
    tr_firing f_self_eta = {.locals = 1, .tells = &self_eta, .ntells = 1};
    CHECK(tr_admits(s, &f_self_eta, &r) == TR_ADMITTED && r.decision_route == exp_route,
          "M2 positive: under eta, $0 = (lam (@apply $0 ^0)) admits without false occurs");

    /* 7. Pair beta-eta: off => refuses pair(fst(p), snd(p)) = p; on => admits + guarded split! */
    tr_term p_sym = tr_const(c, "m2_p");
    tr_term fp_args[2] = {tr_app(c, s_fst, &p_sym), tr_app(c, s_snd, &p_sym)};
    tr_term p_eta = tr_app(c, s_pair, fp_args);
    tr_guard g_peta = {.kind = TR_G_EQUAL, .a = p_eta, .b = p_sym};
    tr_firing f_peta = {.guards = &g_peta, .nguards = 1};
    CHECK(tr_admits(s, &f_peta, &r) == TR_REFUSED && r.reason == TR_GUARD && r.decision_route == exp_route,
          "M2 negative: without pair_eta, pair(fst(p), snd(p)) != p");
    tr_state_set_pair_eta(s, true);
    CHECK(tr_admits(s, &f_peta, &r) == TR_ADMITTED && r.decision_route == exp_route,
          "M2 positive: with pair_eta, pair(fst(p), snd(p)) = p");
    /* Guarded pair split: $0 = pair(snd($0), 7) => $0 = pair(7, 7)! */
    tr_term sw_args[2] = {tr_app(c, s_snd, &l0), c7};
    tr_eq sw_eq = {l0, tr_app(c, s_pair, sw_args)};
    tr_guard sw_g = {.kind = TR_G_EQUAL, .a = l0, .b = tr_app(c, s_pair, c77)};
    tr_firing f_sw = {.locals = 1, .tells = &sw_eq, .ntells = 1, .guards = &sw_g, .nguards = 1};
    CHECK(tr_admits(s, &f_sw, &r) == TR_ADMITTED && r.decision_route == exp_route,
          "M2 positive: pair_eta guarded split solves $0 = pair(snd($0), 7) => pair(7, 7)");
    /* Bare occurs inside pair STILL refuses under pair_eta: $0 = pair($0, 7)! */
    tr_term bare_p[2] = {l0, c7};
    tr_eq bare_peq = {l0, tr_app(c, s_pair, bare_p)};
    tr_firing f_bpeq = {.locals = 1, .tells = &bare_peq, .ntells = 1};
    CHECK(tr_admits(s, &f_bpeq, &r) == TR_REFUSED && r.reason == TR_UNSOLVABLE &&
          r.decision_route == exp_route,
          "M2 negative: pair_eta still refuses bare occurs $0 = pair($0, 7)");

    tr_state_free(s);
  }
}

static void vericore_m3_controls(tr_ctx *c) {
  tr_backend modes[4] = {TR_BACKEND_C, TR_BACKEND_X86, TR_BACKEND_CHECKED, TR_BACKEND_VERICORE};
#if defined(__x86_64__) && !defined(TCALC_NO_X86)
  int nmodes = 4;
#else
  int nmodes = 1;
#endif
  for (int m = 0; m < nmodes; m++) {
    tr_state *s = tr_state_new(c);
    tr_state_set_backend(s, modes[m]);
    tr_decision_route exp_route = TR_DECISION_HOST;
#if defined(__x86_64__) && !defined(TCALC_NO_X86)
    if (modes[m] == TR_BACKEND_X86) exp_route = TR_DECISION_X86;
    if (modes[m] == TR_BACKEND_CHECKED) exp_route = TR_DECISION_CHECKED;
    if (modes[m] == TR_BACKEND_VERICORE) exp_route = TR_DECISION_VERICORE;
#endif
    uint32_t s_w = tr_symbol(c, "m3_w", 1);
    uint32_t s_tag = tr_symbol(c, "m3_tag", 2);
    tr_term c4 = tr_code(c, 4), c6 = tr_code(c, 6), c10 = tr_code(c, 10);
    tr_term w4 = tr_app(c, s_w, &c4);
    tr_term w6 = tr_app(c, s_w, &c6);
    tr_term t_a = tr_const(c, "m3_a"), t_b = tr_const(c, "m3_b");
    tr_term ta4[2] = {t_a, c4}, tb6[2] = {t_b, c6};
    tr_term tag_a4 = tr_app(c, s_tag, ta4);
    tr_term tag_b6 = tr_app(c, s_tag, tb6);
    tr_make init[4] = {
      {.label = w4, .id = 1},
      {.label = w6, .id = 2},
      {.label = tag_a4, .id = 3},
      {.label = tag_b6, .id = 4}
    };
    tr_firing f_init = {.makes = init, .nmakes = 4};
    tr_result r = {0};
    CHECK(tr_fire(s, &f_init, &r) == TR_ADMITTED && r.decision_route == exp_route,
          "M3 init: populate declarative query/aggregate/best rows");

    /* 1. Declarative TR_G_QUERY (exact sorted occurrence set vs missing/extra) */
    tr_term wild = tr_const(c, "_");
    tr_term l0 = tr_local(c, 0);
    tr_term pat_w = tr_app(c, s_w, &wild);
    tr_term pat_w_open = tr_app(c, s_w, &l0);
    tr_occ seen_ok[2] = {2, 1};
    tr_occ seen_bad[1] = {1};
    tr_guard g_qok = {.kind = TR_G_QUERY, .a = pat_w, .seen = seen_ok, .nseen = 2};
    tr_guard g_qbad = {.kind = TR_G_QUERY, .a = pat_w, .seen = seen_bad, .nseen = 1};
    tr_guard g_qopen = {.kind = TR_G_QUERY, .a = pat_w_open, .seen = seen_ok, .nseen = 2};
    tr_guard_ext gx_sp0 = {.space = 0};
    tr_firing f_qok = {.guards = &g_qok, .nguards = 1};
    tr_firing f_qbad = {.guards = &g_qbad, .nguards = 1};
    tr_firing f_qopen = {.locals = 1, .guards = &g_qopen, .nguards = 1};
    tr_firing_ext ex_sp0 = {.guards = &gx_sp0};
    CHECK(tr_admits_ext(s, &f_qok, &ex_sp0, &r) == TR_ADMITTED && r.decision_route == exp_route,
          "M3 declarative QUERY admits exact matching occurrence set (unsorted input)");
    CHECK(tr_admits_ext(s, &f_qbad, &ex_sp0, &r) == TR_REFUSED && r.reason == TR_GUARD &&
          r.decision_route == exp_route,
          "M3 declarative QUERY refuses incomplete occurrence set");
    CHECK(tr_admits_ext(s, &f_qopen, &ex_sp0, &r) == TR_REFUSED && r.reason == TR_GUARD &&
          r.decision_route == exp_route,
          "M3 negative: unbound local (m3_w $0) refuses under universal-over-all-solutions");

    /* 2. Declarative TR_G_AGGREGATE: SIZE, SUM, MIN, MAX, BAG (positive & negative) */
    tr_term pat_tag_args[2] = {wild, wild};
    tr_term pat_tag = tr_app(c, s_tag, pat_tag_args);
    tr_guard g_agg_w = {.kind = TR_G_AGGREGATE, .a = pat_w};
    tr_guard g_agg_tag = {.kind = TR_G_AGGREGATE, .a = pat_tag};
    tr_guard_ext gx_size = {.space = 0, .agg_kind = TR_AGG_SIZE, .agg_expected = 2};
    tr_guard_ext gx_sum = {.space = 0, .agg_kind = TR_AGG_SUM, .agg_expected = 10, .has_score_arg = true, .score_arg = 0};
    tr_guard_ext gx_min = {.space = 0, .agg_kind = TR_AGG_MIN, .agg_expected = 4, .has_score_arg = true, .score_arg = 1};
    tr_guard_ext gx_max = {.space = 0, .agg_kind = TR_AGG_MAX, .agg_expected = 6, .has_score_arg = true, .score_arg = 1};
    tr_guard_ext gx_wrong = {.space = 0, .agg_kind = TR_AGG_SUM, .agg_expected = 9, .has_score_arg = true, .score_arg = 0};
    tr_term bag_ok[2] = {w6, w4};
    tr_term bag_bad[2] = {w4, w4};
    tr_guard_ext gx_bag_ok = {.space = 0, .agg_kind = TR_AGG_BAG, .agg_bag = bag_ok, .agg_nbag = 2};
    tr_guard_ext gx_bag_bad = {.space = 0, .agg_kind = TR_AGG_BAG, .agg_bag = bag_bad, .agg_nbag = 2};
    tr_firing f_agg_w = {.guards = &g_agg_w, .nguards = 1};
    tr_firing f_agg_tag = {.guards = &g_agg_tag, .nguards = 1};
    tr_firing_ext ex_size = {.guards = &gx_size}, ex_sum = {.guards = &gx_sum};
    tr_firing_ext ex_min = {.guards = &gx_min}, ex_max = {.guards = &gx_max}, ex_wrong = {.guards = &gx_wrong};
    tr_firing_ext ex_bag_ok = {.guards = &gx_bag_ok}, ex_bag_bad = {.guards = &gx_bag_bad};
    CHECK(tr_admits_ext(s, &f_agg_w, &ex_size, &r) == TR_ADMITTED && r.decision_route == exp_route,
          "M3 declarative AGGREGATE SIZE=2 admits");
    CHECK(tr_admits_ext(s, &f_agg_w, &ex_sum, &r) == TR_ADMITTED && r.decision_route == exp_route,
          "M3 declarative AGGREGATE SUM=10 (score_arg=0) admits");
    CHECK(tr_admits_ext(s, &f_agg_tag, &ex_min, &r) == TR_ADMITTED && r.decision_route == exp_route,
          "M3 declarative AGGREGATE MIN=4 (score_arg=1) admits");
    CHECK(tr_admits_ext(s, &f_agg_tag, &ex_max, &r) == TR_ADMITTED && r.decision_route == exp_route,
          "M3 declarative AGGREGATE MAX=6 (score_arg=1) admits");
    CHECK(tr_admits_ext(s, &f_agg_w, &ex_wrong, &r) == TR_REFUSED && r.reason == TR_GUARD &&
          r.decision_route == exp_route,
          "M3 declarative AGGREGATE SUM=9 refuses");
    CHECK(tr_admits_ext(s, &f_agg_w, &ex_bag_ok, &r) == TR_ADMITTED && r.decision_route == exp_route,
          "M3 declarative AGGREGATE BAG admits permutation");
    CHECK(tr_admits_ext(s, &f_agg_w, &ex_bag_bad, &r) == TR_REFUSED && r.reason == TR_GUARD &&
          r.decision_route == exp_route,
          "M3 declarative AGGREGATE BAG refuses wrong multiset");

    /* 3. Declarative TR_G_BEST: argmax + strict_unique + tie refusal */
    tr_guard g_best = {.kind = TR_G_BEST, .a = pat_tag};
    tr_guard_ext gx_b4 = {.space = 0, .candidate_occ = 4, .strict_unique = true, .has_score_arg = true, .score_arg = 1};
    tr_guard_ext gx_b3 = {.space = 0, .candidate_occ = 3, .strict_unique = false, .has_score_arg = true, .score_arg = 1};
    tr_firing f_best = {.guards = &g_best, .nguards = 1};
    tr_firing_ext ex_b4 = {.guards = &gx_b4}, ex_b3 = {.guards = &gx_b3};
    CHECK(tr_admits_ext(s, &f_best, &ex_b4, &r) == TR_ADMITTED && r.decision_route == exp_route,
          "M3 declarative BEST strict_unique admits unique winner occ 4");
    CHECK(tr_admits_ext(s, &f_best, &ex_b3, &r) == TR_REFUSED && r.reason == TR_GUARD &&
          r.decision_route == exp_route,
          "M3 declarative BEST refuses dominated candidate occ 3");

    /* Add a tied score 6 at occ 5: non-strict admits, strict_unique refuses! */
    tr_term tc6[2] = {tr_const(c, "m3_c"), c6};
    tr_make tie_mk = {.label = tr_app(c, s_tag, tc6), .id = 5};
    tr_firing f_tie = {.makes = &tie_mk, .nmakes = 1};
    CHECK(tr_fire(s, &f_tie, NULL) == TR_ADMITTED, "M3 add tied score row occ 5");
    tr_guard_ext gx_b4_nonstrict = {.space = 0, .candidate_occ = 4, .strict_unique = false, .has_score_arg = true, .score_arg = 1};
    tr_firing_ext ex_b4_ns = {.guards = &gx_b4_nonstrict};
    CHECK(tr_admits_ext(s, &f_best, &ex_b4_ns, &r) == TR_ADMITTED && r.decision_route == exp_route,
          "M3 declarative BEST non-strict admits tied winner");
    CHECK(tr_admits_ext(s, &f_best, &ex_b4, &r) == TR_REFUSED && r.reason == TR_GUARD &&
          r.decision_route == exp_route,
          "M3 declarative BEST strict_unique refuses tie");

    /* 4. Exact signed 64-bit SUM overflow declines with TR_NO_VERDICT (never wraps!) */
    tr_term big = tr_code(c, INT64_MAX);
    tr_term w_big = tr_app(c, s_w, &big);
    tr_make big_mk = {.label = w_big, .id = 6};
    tr_firing f_big = {.makes = &big_mk, .nmakes = 1};
    CHECK(tr_fire(s, &f_big, NULL) == TR_ADMITTED, "M3 add INT64_MAX row for overflow control");
    CHECK(tr_admits_ext(s, &f_agg_w, &ex_sum, &r) == TR_NO_VERDICT && r.decision_route == exp_route,
          "M3 declarative AGGREGATE SUM overflow returns TR_NO_VERDICT");
    (void)c10;

    tr_state_free(s);
  }
}

static void snapshot_read_cut_controls(tr_ctx *c) {
  tr_state *s = tr_state_new(c);
  tr_backend backend = tr_state_backend(s);
  tr_decision_route native = TR_DECISION_HOST;
#if defined(__x86_64__) && !defined(TCALC_NO_X86)
  if (backend == TR_BACKEND_X86) native = TR_DECISION_X86;
  if (backend == TR_BACKEND_CHECKED) native = TR_DECISION_CHECKED;
  if (backend == TR_BACKEND_VERICORE) native = TR_DECISION_VERICORE;
#else
  (void)backend;
#endif
  uint32_t s_row = tr_symbol(c, "snap_row", 1);
  tr_term seven = tr_code(c, 7);
  tr_term row7 = tr_app(c, s_row, &seven);
  tr_term loc0 = tr_local(c, 0);
  tr_term row_y = tr_app(c, s_row, &loc0);
  tr_term gone = tr_const(c, "snap_gone");
  tr_term seen = tr_const(c, "snap_seen");

  tr_make init_mk = {.label = row7, .id = 1};
  tr_firing f_init = {.makes = &init_mk, .nmakes = 1};
  CHECK(tr_fire(s, &f_init, NULL) == TR_ADMITTED, "snapshot_cut: install (snap_row 7)");

  tr_use tk = {.pattern = row7, .occ = 1};
  tr_use rd = {.pattern = row_y, .occ = 1};
  tr_make mks[2] = {{.label = gone}, {.label = seen}};
  tr_guard g_eq7 = {.kind = TR_G_EQUAL, .a = loc0, .b = seven};
  tr_firing f = {.locals = 1, .takes = &tk, .ntakes = 1, .reads = &rd, .nreads = 1,
                 .makes = mks, .nmakes = 2, .guards = &g_eq7, .nguards = 1};

  /* Default (allow_read_of_taken = false) refuses take+read of same occurrence at Fits. */
  tr_result r_strict = {0};
  CHECK(tr_admits(s, &f, &r_strict) == TR_REFUSED && r_strict.reason == TR_FITS,
        "snapshot_cut: strict single firing refuses overlapping take and read");

  /* Synchronous snapshot read admits under BOTH AskBeforeTells and AskAfterTells with native x86 route. */
  tr_firing_ext ext_bt = {.ask_cut = TR_ASK_BEFORE_TELLS, .allow_read_of_taken = true};
  tr_firing_ext ext_at = {.ask_cut = TR_ASK_AFTER_TELLS, .allow_read_of_taken = true};
  tr_result r_bt = {0}, r_at = {0};
  CHECK(tr_admits_ext(s, &f, &ext_bt, &r_bt) == TR_ADMITTED && r_bt.decision_route == native,
        "snapshot_cut: AskBeforeTells sees snapshot-read match before guard on native backend");
  CHECK(tr_admits_ext(s, &f, &ext_at, &r_at) == TR_ADMITTED && r_at.decision_route == native,
        "snapshot_cut: AskAfterTells agrees identically on silent snapshot-read group");

  /* Commit publishes both outputs and removes taken occurrence once. */
  CHECK(tr_fire_ext(s, &f, &ext_bt, &r_bt) == TR_ADMITTED && tr_present_count(s) == 2 &&
        !tr_present(s, 1, NULL),
        "snapshot_cut: commit removes taken row once and publishes both outputs");
  tr_state_free(s);
}

static void vericore_m4_controls(tr_ctx *c) {
  tr_state *s = tr_state_new(c);
  tr_decision_route native = TR_DECISION_HOST;
#if defined(__x86_64__) && !defined(TCALC_NO_X86)
  if (tr_state_backend(s) == TR_BACKEND_X86) native = TR_DECISION_X86;
  else if (tr_state_backend(s) == TR_BACKEND_CHECKED) native = TR_DECISION_CHECKED;
  else if (tr_state_backend(s) == TR_BACKEND_VERICORE) native = TR_DECISION_VERICORE;
#endif
  uint32_t f_sym = tr_symbol(c, "m4f", 1);
  uint32_t g_sym = tr_symbol(c, "m4g", 1);
  uint32_t arr_sym = tr_symbol(c, "m4arrow", 2);
  uint32_t box_sym = tr_symbol(c, "m4box", 1);
  tr_term loc0 = tr_local(c, 0), loc1 = tr_local(c, 1);
  tr_term fx = tr_app(c, f_sym, &loc0);
  tr_term fy = tr_app(c, f_sym, &loc1);
  tr_term gy = tr_app(c, g_sym, &loc1);
  tr_term a = tr_const(c, "m4a"), b = tr_const(c, "m4b"), cc = tr_const(c, "m4c");
  tr_term fa = tr_app(c, f_sym, &a), fb = tr_app(c, f_sym, &b), fc = tr_app(c, f_sym, &cc);
  tr_term ga_t = tr_app(c, g_sym, &a), gb_t = tr_app(c, g_sym, &b);

  /* 1. Default profile is TR_PROFILE_FINITE: X = f(X) is REFUSED. */
  CHECK(!tr_state_rational(s), "m4: default profile is TR_PROFILE_FINITE");
  tr_eq cyc = {loc0, fx};
  tr_firing f_cyc = {.locals = 1, .tells = &cyc, .ntells = 1};
  tr_result r = {0};
  CHECK(tr_admits(s, &f_cyc, &r) == TR_REFUSED && r.reason == TR_UNSOLVABLE && r.decision_route == native,
        "m4: finite profile refuses X = f(X)");

  /* 2. Self-application typing A = arrow(A, B) refused finitely, admitted rationally. */
  tr_term arr_args[2] = {loc0, loc1};
  tr_term arr_ab = tr_app(c, arr_sym, arr_args);
  tr_eq self_app = {loc0, arr_ab};
  tr_firing f_self = {.locals = 2, .tells = &self_app, .ntells = 1};
  CHECK(tr_admits(s, &f_self, &r) == TR_REFUSED && r.reason == TR_UNSOLVABLE,
        "m4: finite profile refuses self-application type A = arrow(A, B)");

  /* 3. Enable TR_PROFILE_RATIONAL: X = f(X), unique fixpoints X=f(X) & Y=f(Y) => X=Y, clash refused. */
  tr_state_set_rational(s, true);
  CHECK(tr_state_rational(s), "m4: TR_PROFILE_RATIONAL enabled");
  CHECK(tr_admits(s, &f_cyc, &r) == TR_ADMITTED && r.decision_route == native,
        "m4: rational profile admits X = f(X) natively");
  CHECK(tr_admits(s, &f_self, &r) == TR_ADMITTED && r.decision_route == native,
        "m4: rational profile admits A = arrow(A, B) natively");

  tr_eq uniq_tells[2] = {{loc0, fx}, {loc1, fy}};
  tr_guard g_eq_xy = {.kind = TR_G_EQUAL, .a = loc0, .b = loc1};
  tr_firing f_uniq = {.locals = 2, .tells = uniq_tells, .ntells = 2, .guards = &g_eq_xy, .nguards = 1};
  CHECK(tr_admits(s, &f_uniq, &r) == TR_ADMITTED && r.decision_route == native,
        "m4: rational unique fixpoints X=f(X) & Y=f(Y) entails X=Y");

  tr_eq clash_eq = {fx, gy};
  tr_firing f_clash = {.locals = 2, .tells = &clash_eq, .ntells = 1};
  CHECK(tr_admits(s, &f_clash, &r) == TR_REFUSED && r.reason == TR_UNSOLVABLE && r.decision_route == native,
        "m4: rational profile still refuses rigid clash f(X) = g(Y)");

  /* 4. Cross-firing rational tree settlement & coinductive bisimilarity. */
  tr_term box_x = tr_app(c, box_sym, &loc0);
  tr_make mk_box = {.label = box_x};
  tr_firing f_store = {.locals = 1, .tells = &cyc, .ntells = 1, .makes = &mk_box, .nmakes = 1};
  tr_occ box_id = 0;
  r = (tr_result){.made = &box_id};
  CHECK(tr_fire(s, &f_store, &r) == TR_ADMITTED && box_id == 1 && r.decision_route == native,
        "m4: commit cyclic rational tree box(X) with X = f(X)");
  tr_use rd_box = {.pattern = box_x, .occ = box_id};
  tr_eq cyc_y = {loc1, fy};
  tr_firing f_cross = {.locals = 2, .reads = &rd_box, .nreads = 1, .tells = &cyc_y, .ntells = 1,
                       .guards = &g_eq_xy, .nguards = 1};
  CHECK(tr_admits(s, &f_cross, &r) == TR_ADMITTED && r.decision_route == native,
        "m4: cross-firing bisimilarity proves stored X=f(X) equals fresh Y=f(Y)");

  /* 5. Absence not transferred: present X makes NONE f(X) true finitely, false rationally. */
  tr_state *s_abs = tr_state_new(c);
  tr_make mk_v = {.label = loc0};
  tr_firing f_mk_v = {.locals = 1, .makes = &mk_v, .nmakes = 1};
  CHECK(tr_fire(s_abs, &f_mk_v, NULL) == TR_ADMITTED, "m4: install unbound frame var ?0");
  tr_term v0 = tr_var(c, 0);
  tr_term fv0 = tr_app(c, f_sym, &v0);
  tr_guard g_none_fv0 = {.kind = TR_G_NONE, .a = fv0};
  tr_firing f_none_fv0 = {.guards = &g_none_fv0, .nguards = 1};
  CHECK(tr_admits(s_abs, &f_none_fv0, &r) == TR_ADMITTED,
        "m4: finite profile admits NONE f(?0) when ?0 is present (occurs check)");
  tr_state_set_rational(s_abs, true);
  CHECK(tr_admits(s_abs, &f_none_fv0, &r) == TR_REFUSED && r.reason == TR_GUARD && r.decision_route == native,
        "m4: rational profile refuses NONE f(?0) because ?0 = f(?0) is possible");
  tr_state_free(s_abs);

  /* 6. Declarative Ground Equality Bubbles (EUF Congruence Closure) under FINITE profile! */
  tr_state *sb = tr_state_new(c);
  tr_guard g_fa_fb = {.kind = TR_G_EQUAL, .a = fa, .b = fb};
  tr_firing f_eq_fafb = {.guards = &g_fa_fb, .nguards = 1};
  CHECK(tr_admits(sb, &f_eq_fafb, &r) == TR_REFUSED && r.reason == TR_GUARD,
        "m4: without bubble a=b, EQ f(a)=f(b) is refused");

  tr_state_add_bubble_eq(sb, a, b);
  tr_state_add_bubble_eq(sb, b, cc);
  CHECK(tr_state_bubble_count(sb) == 2, "m4: bubble count tracks asserted ground equalities");
  CHECK(tr_admits(sb, &f_eq_fafb, &r) == TR_ADMITTED && r.decision_route == native,
        "m4: EUF bubble a=b entails f(a)=f(b) natively");

  tr_guard g_fa_fc = {.kind = TR_G_EQUAL, .a = fa, .b = fc};
  tr_firing f_eq_fafc = {.guards = &g_fa_fc, .nguards = 1};
  CHECK(tr_admits(sb, &f_eq_fafc, &r) == TR_ADMITTED && r.decision_route == native,
        "m4: EUF bubble transitivity a=b, b=c entails f(a)=f(c)");

  tr_eq apart_fafc = {fa, fc};
  tr_firing f_ap_fafc = {.apart = &apart_fafc, .napart = 1};
  CHECK(tr_admits(sb, &f_ap_fafc, &r) == TR_REFUSED,
        "m4: EUF bubble refuses APART f(a) != f(c)");

  /* Negative control: finite + bubbles STILL enforces acyclicity on X = f(X)! */
  CHECK(!tr_state_rational(sb), "m4: bubble state remains TR_PROFILE_FINITE");
  CHECK(tr_admits(sb, &f_cyc, &r) == TR_REFUSED && r.reason == TR_UNSOLVABLE && r.decision_route == native,
        "m4: finite + bubble profile still refuses cyclic X = f(X)");

  /* Negative control: distinct unrelated symbols f(a) = g(b) still refused under bubble a=b. */
  tr_guard g_fa_gb = {.kind = TR_G_EQUAL, .a = fa, .b = gb_t};
  tr_firing f_eq_fagb = {.guards = &g_fa_gb, .nguards = 1};
  CHECK(tr_admits(sb, &f_eq_fagb, &r) == TR_REFUSED && r.reason == TR_GUARD && r.decision_route == native,
        "m4: EUF bubble a=b does not equate f(a) and g(b)");

  /* Lazy CC refresh across bindings: bubble f(a)=m4c, tells X=a & f(X)=m4c -> admitted! */
  tr_state_clear_bubbles(sb);
  tr_state_add_bubble_eq(sb, fa, cc);
  tr_eq lazy_tells[2] = {{loc0, a}, {fx, cc}};
  tr_firing f_lazy = {.locals = 1, .tells = lazy_tells, .ntells = 2};
  CHECK(tr_admits(sb, &f_lazy, &r) == TR_ADMITTED && r.decision_route == native,
        "m4: EUF bubble f(a)=c admits X=a & f(X)=c via lazy CC refresh");

  (void)ga_t;
  tr_state_free(sb);
  tr_state_free(s);
}

int main(void) {
  tr_ctx *c = tr_ctx_new();
  reader_and_terms(c);
  lean_tensor_controls(c);
  lean_transport_controls(c);
  lean_lawful_and_disequality_controls(c);
  lean_contextual_controls(c);
  output_id_controls(c);
  decision_route_controls(c);
  vericore_m1_controls(c);
  vericore_m2_controls(c);
  vericore_m3_controls(c);
  vericore_m4_controls(c);
  snapshot_read_cut_controls(c);
  every_solution_controls(c);
  brute_force_controls(c);
  grade_controls(c);
  view_controls(c);
  audit_controls(c);
  arith_overflow_controls(c);
  sep_and_huet_controls(c);
  tr_ctx_free(c);
  printf("test_ref: %d passed, %d failed\n", passed, failed);
  return failed != 0;
}
