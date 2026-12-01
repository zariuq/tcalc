#!/usr/bin/env python3
"""Differential verifier across Lean, OCaml, C11, x86-64, and C11/x86 lockstep.

Generates thousands of randomized and adversarial multi-step Transform Calculus
programs covering:
  - hash-consed APP, CODE (positive/negative), STRING, generative NAME/FRESH,
    frame VAR, firing/schema LOCAL, de Bruijn LAM/BVAR, and Miller patterns
  - takes, reads, makes, stored schemas opened at multiple ports, born-ledger IDs
  - tells, dif/2 frame disequations (APART), AfterTells vs BeforeTells cuts
  - universal-over-all-solutions EQ, DIFF, LT, LE (with rule-level +),
    ANY, NONE, COUNT, COLLECT across multiple named spaces
  - explicit budget exhaustion (BUDGET vs REFUSED vs NO_VERDICT)
  - negative mutation control verifying that any single-line mismatch is caught.
"""
import argparse
import os
from pathlib import Path
import random
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
LEAN_BIN = ROOT / "lean" / ".lake" / "build" / "bin" / "tcalc_lean_oracle"


class OracleMismatch(Exception):
    pass


def rand_term(rng, nvars, nnames, nlocals, nfresh, depth=0, allow_lam=True):
    choices = ["const", "code", "str"]
    if nvars > 0:
        choices += ["var", "var"]
    if nlocals > 0:
        choices += ["local", "local"]
    if nnames > 0:
        choices += ["name"]
    if nfresh > 0:
        choices += ["fresh"]
    if depth < 2:
        choices += ["app1", "app2", "app2"]
        if allow_lam:
            choices += ["lam"]
    pick = rng.choice(choices)
    if pick == "const":
        return rng.choice(["a", "b", "c", "z"])
    if pick == "code":
        return str(rng.choice([-5, -1, 0, 1, 2, 7, 42, 9223372036854775807, -9223372036854775808]))
    if pick == "str":
        return rng.choice(['"hi"', '"ok"', '""', '"key"'])
    if pick == "var":
        return f"?{rng.randrange(nvars)}"
    if pick == "local":
        return f"${rng.randrange(nlocals)}"
    if pick == "name":
        return f"@{rng.randrange(nnames)}"
    if pick == "fresh":
        return f"#{rng.randrange(nfresh)}"
    if pick == "lam":
        body = rand_term(rng, nvars, nnames, nlocals, nfresh, depth + 1, allow_lam=False)
        if rng.random() < 0.5:
            body = f"(f {body} ^0)"
        return f"(lam {body})"
    if pick == "app1":
        fn = rng.choice(["f", "g", "p", "q"])
        a = rand_term(rng, nvars, nnames, nlocals, nfresh, depth + 1, allow_lam)
        return f"({fn} {a})"
    fn = rng.choice(["pair", "edge", "eq", "tag"])
    a = rand_term(rng, nvars, nnames, nlocals, nfresh, depth + 1, allow_lam)
    b = rand_term(rng, nvars, nnames, nlocals, nfresh, depth + 1, allow_lam)
    return f"({fn} {a} {b})"


def build_adversarial_script():
    lines = []
    # Block 1: Miller higher-order patterns, scope escape, alpha-canonical binders, strings
    lines += [
        "RESET",
        "FIRE locals=2 fresh=1 cut=after budget=-1",
        'MAKE 0 0 0 (doc "alpha" #0)',
        "MAKE 0 2 0 (beta (app (lam (@apply $0 ^0)) $1) (@apply $0 $1))",
        "MAKE 0 0 0 (lam (pair ^0 1))",
        "END",
        # Read stored beta schema and apply to (app (lam (f ^0 ^0)) 7)
        "FIRE locals=2 fresh=0 cut=after budget=-1",
        "READ 2 (beta (app (lam (f ^0 ^0)) 7) $1)",
        "EQ $1 | (f 7 7)",
        "DIFF @0 | 0",
        "END",
        # Miller scope escape must refuse identically in OCaml, C11, and x86-64
        "FIRE locals=1 fresh=0 cut=after budget=-1",
        "TELL (lam (lam (@apply $0 ^1))) | (lam (lam ^0))",
        "END",
        # Alpha-canonical LAM unification (pure x86-64 native!)
        "FIRE locals=1 fresh=0 cut=after budget=-1",
        "READ 3 (lam (pair ^0 $0))",
        "EQ $0 | 1",
        "LT $0 | (+ 1 1)",
        "LE $0 | 1",
        "END",
        # Schema guard triggers NO_VERDICT identically
        "FIRE locals=2 fresh=0 cut=after budget=-1",
        "NONE 0 (beta $0 $1)",
        "END",
        # Named space isolation + born-ledger enforcement
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        'MAKE 1 0 0 (only_in_1 "secret")',
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        'NONE 0 (only_in_1 "secret")',
        'ANY 1 (only_in_1 "secret")',
        'COUNT 1 1 (only_in_1 "secret")',
        'COLLECT 1 4 (only_in_1 "secret")',
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        'TAKE 4 (only_in_1 "secret")',
        "END",
        # Attempting to recycle spent id 4 must refuse (born ledger)
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "MAKE 1 0 4 (forged 1)",
        "END",
        # Disequation watched across 3 steps then triggered
        "FIRE locals=2 fresh=0 cut=after budget=-1",
        "MAKE 0 0 0 (hold $0 $1)",
        "APART $0 | $1",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "TELL ?0 | (f 1)",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "TELL ?1 | (f 1)",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "TELL ?1 | (f 2)",
        "DIFF ?0 | ?1",
        "END",
        # AfterTells vs BeforeTells
        "FIRE locals=1 fresh=0 cut=after budget=-1",
        "MAKE 0 0 0 (open $0)",
        "END",
        "FIRE locals=0 fresh=0 cut=before budget=-1",
        "TELL ?2 | 9",
        "EQ ?2 | 9",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "TELL ?2 | 9",
        "EQ ?2 | 9",
        "END",
        # Zero budget exhaustion
        "FIRE locals=0 fresh=0 cut=after budget=0",
        "EQ a | a",
        "END",
        # Occurs check
        "FIRE locals=1 fresh=0 cut=after budget=-1",
        "TELL $0 | (f $0)",
        "END",
        # Unbound arithmetic guard refused
        "FIRE locals=1 fresh=0 cut=after budget=-1",
        "LT $0 | 10",
        "END",
        # Signed 64-bit arithmetic overflow declines (NO_VERDICT, never wraps!)
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "LT (+ 9223372036854775807 1) | 0",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "LE (+ -9223372036854775808 -1) | 0",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "LT 0 | (+ 9223372036854775807 1)",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "LE 0 | (+ -9223372036854775808 -1)",
        "END",
        # Exact non-overflowing 64-bit boundaries still decide cleanly
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "LE (+ 9223372036854775807 0) | 9223372036854775807",
        "LT (+ -9223372036854775808 1) | 9223372036854775807",
        "LT (+ 9223372036854775807 -1) | 9223372036854775807",
        "END",
        # Overflow at guard 0 + definite refusal at guard 1 -> REFUSED (GUARD 1)
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "LT (+ 9223372036854775807 1) | 0",
        "EQ 1 | 2",
        "END",
        # Overflow + AskBeforeTells + failing tell -> NO_VERDICT before tells
        "FIRE locals=0 fresh=0 cut=before budget=-1",
        "TELL 1 | 2",
        "LT (+ 9223372036854775807 1) | 0",
        "END",
        # Overflow with MAKE must roll back cleanly (NO_VERDICT)
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "MAKE 0 0 99 (ghost 1)",
        "LT (+ 9223372036854775807 1) | 0",
        "EQ 1 | 1",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "NONE 0 (ghost 1)",
        "END",
    ]
    return lines


def build_random_scripts(seed, episodes, steps_per_ep):
    rng = random.Random(seed)
    lines = []
    for _ in range(episodes):
        lines.append("RESET")
        nvars = 0
        nnames = 0
        next_occ = 1
        live_occs = []  # list of (occ_id, space, is_schema)
        for _step in range(steps_per_ep):
            locals_n = rng.randint(0, 3)
            fresh_n = rng.randint(0, 1)
            cut = rng.choice(["after", "after", "after", "before"])
            lines.append(f"FIRE locals={locals_n} fresh={fresh_n} cut={cut} budget=-1")
            ntakes = rng.randint(0, min(2, len(live_occs)))
            nreads = rng.randint(0, min(2, len(live_occs)))
            chosen_takes = rng.sample(live_occs, ntakes) if ntakes else []
            for oid, _sp, _sc in chosen_takes:
                pat = rand_term(rng, nvars, nnames, locals_n, fresh_n)
                lines.append(f"TAKE {oid} {pat}")
            for _ in range(nreads):
                oid, _sp, _sc = rng.choice(live_occs)
                pat = rand_term(rng, nvars, nnames, locals_n, fresh_n)
                lines.append(f"READ {oid} {pat}")
            nmakes = rng.randint(0, 2)
            for _ in range(nmakes):
                sp = rng.choice([0, 0, 1])
                sl = 0 if rng.random() < 0.85 else rng.randint(1, 2)
                eid = 0 if rng.random() < 0.85 else rng.randint(1, max(1, next_occ + 2))
                loc_lim = sl if sl > 0 else locals_n
                lbl = rand_term(rng, nvars, nnames, loc_lim, fresh_n)
                lines.append(f"MAKE {sp} {sl} {eid} {lbl}")
            for _ in range(rng.randint(0, 2)):
                a = rand_term(rng, nvars, nnames, locals_n, fresh_n)
                b = rand_term(rng, nvars, nnames, locals_n, fresh_n)
                lines.append(f"TELL {a} | {b}")
            for _ in range(rng.randint(0, 1)):
                a = rand_term(rng, nvars, nnames, locals_n, fresh_n)
                b = rand_term(rng, nvars, nnames, locals_n, fresh_n)
                lines.append(f"APART {a} | {b}")
            for _ in range(rng.randint(0, 2)):
                gk = rng.choice(["EQ", "DIFF", "LT", "LE", "ANY", "NONE", "COUNT", "COLLECT"])
                sp = rng.choice([0, 1])
                if gk in ("EQ", "DIFF"):
                    a = rand_term(rng, nvars, nnames, locals_n, fresh_n)
                    b = rand_term(rng, nvars, nnames, locals_n, fresh_n)
                    lines.append(f"{gk} {a} | {b}")
                elif gk in ("LT", "LE"):
                    def arith_op():
                        if rng.random() < 0.35:
                            x = rand_term(rng, nvars, nnames, locals_n, 0, depth=2, allow_lam=False)
                            y = rand_term(rng, nvars, nnames, locals_n, 0, depth=2, allow_lam=False)
                            return f"(+ {x} {y})"
                        return rand_term(rng, nvars, nnames, locals_n, 0, depth=2, allow_lam=False)
                    lines.append(f"{gk} {arith_op()} | {arith_op()}")
                elif gk in ("ANY", "NONE"):
                    p = rand_term(rng, nvars, nnames, locals_n, fresh_n)
                    lines.append(f"{gk} {sp} {p}")
                elif gk == "COUNT":
                    p = rand_term(rng, nvars, nnames, locals_n, fresh_n)
                    lines.append(f"COUNT {sp} {rng.randint(0, 2)} {p}")
                else:
                    p = rand_term(rng, nvars, nnames, locals_n, fresh_n)
                    if live_occs and rng.random() < 0.6:
                        sub = rng.sample([o[0] for o in live_occs], rng.randint(1, min(2, len(live_occs))))
                        idstr = ",".join(str(x) for x in sub)
                    else:
                        idstr = "-"
                    lines.append(f"COLLECT {sp} {idstr} {p}")
            lines.append("END")
            # Optimistic tracking for richer follow-up references (verdicts may refuse; that's fine!)
            nvars = min(nvars + locals_n, 8)
            nnames = min(nnames + fresh_n, 6)
            for _ in range(nmakes):
                live_occs.append((next_occ, 0, False))
                next_occ += 1
            if len(live_occs) > 12:
                live_occs = live_occs[-12:]
    return lines


def run_engine(name, cmd, script_text, env_extra=None):
    env = os.environ.copy()
    if env_extra:
        env.update(env_extra)
    try:
        p = subprocess.run(cmd, input=script_text, text=True, capture_output=True,
                           env=env, check=True)
    except subprocess.CalledProcessError as exc:
        raise OracleMismatch(f"{name} exited {exc.returncode}:\n{exc.stderr}") from exc
    return p.stdout.splitlines()


def operation_blocks(script_lines):
    """Return each FIRE, STEP, OUTCOMES, or RESOLVE request in response order."""
    requests = []
    block = None
    for line in script_lines:
        if line.startswith("RESOLVE "):
            if block is not None:
                raise OracleMismatch(f"RESOLVE inside {block[0]}")
            requests.append(line)
        elif line.startswith(("FIRE ", "STEP ", "OUTCOMES ")):
            if block is not None:
                raise OracleMismatch(f"missing END for {block[0]}")
            block = [line]
        elif line == "END":
            if block is None:
                raise OracleMismatch("END outside a request")
            requests.append("\n".join(block))
            block = None
        elif block is not None:
            block.append(line)
    if block is not None:
        raise OracleMismatch(f"missing END for {block[0]}")
    return requests


def compare_runs(requests, outputs):
    expected = len(requests)
    for name, lines in outputs.items():
        if len(lines) != expected:
            raise OracleMismatch(f"{name}: expected {expected} replies, got {len(lines)}")
    for i, replies in enumerate(zip(*outputs.values())):
        if len(set(replies)) != 1:
            details = "\n".join(f"  {name}: {reply}" for name, reply in zip(outputs, replies))
            raise OracleMismatch(f"mismatch at op #{i}:\n{requests[i]}\n{details}")


def check_comparator(requests, outputs):
    """Exercise the same comparator on a truncated and an altered run."""
    for name in outputs:
        for bad in (outputs[name][:-1], ["MUTATED", *outputs[name][1:]]):
            try:
                compare_runs(requests, {**outputs, name: bad})
            except OracleMismatch:
                continue
            raise OracleMismatch(f"comparator accepted a mutation of {name}")


def build_deep_x86_stress_script():
    """Forces x86-64 buffer growth (work stack, trail > 64, pair-memo > 256) and
    multi-step dif/2 watch-list propagation across OCaml, C11, x86-64, and CHECKED."""
    lines = ["RESET"]
    # Create 90 frame variables ?0..?89 in one firing, then chain-unify all 90 (> 64 initial trail!)
    # plus 40 apart disequations watched by variables in the chain!
    vars_term = "0"
    for i in range(90):
        vars_term = f"(c ${i} {vars_term})"
    lines += [
        "FIRE locals=90 fresh=2 cut=after budget=-1",
        f"MAKE 0 0 0 {vars_term}",
        "MAKE 0 0 0 (names #0 #1)",
        "END",
        # Add 30 watched disequations on ?0..?59
        "FIRE locals=0 fresh=0 cut=after budget=-1",
    ]
    for i in range(30):
        lines.append(f"APART ?{i} | ?{i + 30}")
    lines += [
        "END",
        # Chain-bind ?0=?1=?2=...?29 and ?30=?31=...?59 and ?60=?61=...?89 (> 64 trail entries!)
        "FIRE locals=0 fresh=0 cut=after budget=-1",
    ]
    for i in range(29):
        lines.append(f"TELL ?{i} | ?{i + 1}")
        lines.append(f"TELL ?{i + 30} | ?{i + 31}")
        lines.append(f"TELL ?{i + 60} | ?{i + 61}")
    lines += [
        "DIFF ?0 | ?30",
        "EQ ?0 | ?29",
        "END",
        # Now try to equate ?29 = ?59 -> MUST fail because ?0 != ?30 is watched!
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "TELL ?29 | ?59",
        "END",
        # Equate ?29 = (lam (f ^0 @0)) and ?59 = (lam (f ^0 @1)) -> MUST succeed and drop all 30 ground disequations!
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "TELL ?29 | (lam (f ^0 @0))",
        "TELL ?59 | (lam (f ^0 @1))",
        "EQ ?0 | (lam (f ^0 @0))",
        "DIFF ?0 | ?59",
        "END",
        # Deep 25-level shared-subterm DAG equality & unification (exercises pair-memo + work stack)
        "FIRE locals=26 fresh=0 cut=after budget=-1",
    ]
    lines.append("TELL $0 | (pair a b)")
    for i in range(1, 26):
        lines.append(f"TELL ${i} | (pair ${i-1} ${i-1})")
    lines += [
        "EQ $25 | (pair $24 $24)",
        "END",
    ]
    return lines


def build_stateful_high_hit_script(seed, episodes, steps_per_ep):
    """Generates high-admission stateful scripts where variables, names, schemas,
    disequations, spaces, and guards actually interact deeply."""
    rng = random.Random(seed)
    lines = []
    for _ in range(episodes):
        lines.append("RESET")
        # Seed every episode with guaranteed live state: 2 frame vars, 2 names, 4 rows across spaces 0/1, 1 schema
        lines += [
            "FIRE locals=2 fresh=2 cut=after budget=-1",
            "MAKE 0 0 0 (v $0 $1)",
            'MAKE 0 0 0 (p 1 "ok")',
            "MAKE 0 0 0 (p 2 @0)",
            "MAKE 1 0 0 (q 5 @1)",
            "MAKE 0 1 0 (sch (f $0) $0)",
            "APART $0 | 99",
            "END",
        ]
        # Track only guaranteed-valid ranges (vars >= 2, names >= 2, occs 1..5 initially)
        for _step in range(steps_per_ep):
            locals_n = rng.randint(1, 3)
            cut = rng.choice(["after", "after", "before"])
            lines.append(f"FIRE locals={locals_n} fresh=0 cut={cut} budget=-1")
            mode = rng.choice(["read_guard", "make_check", "tell_apart", "schema_read", "arith_space"])
            if mode == "read_guard":
                oid = rng.choice([2, 3, 4])
                pat = rng.choice(["(p $0 $1)", "(p 1 $0)", "(q $0 @1)", "$0"])
                lines.append(f"READ {oid} {pat}")
                gk = rng.choice(["EQ", "DIFF", "NONE", "ANY", "COUNT", "COLLECT"])
                if gk == "EQ":
                    lines.append(f"EQ $0 | {rng.choice(['1', '2', '5', '?0', '$1'])}")
                elif gk == "DIFF":
                    lines.append(f"DIFF $0 | {rng.choice(['1', '2', '99', '@0', '\"ok\"'])}")
                elif gk == "NONE":
                    lines.append(f"NONE {rng.choice([0, 1])} {rng.choice(['(p $0 \"ok\")', '(p 9 $0)', '(q $0 @1)', '(sch $0 $1)'])}")
                elif gk == "ANY":
                    lines.append(f"ANY {rng.choice([0, 1])} {rng.choice(['(p 1 \"ok\")', '(p $0 \"ok\")', '(q 5 @1)', '(p 9 9)'])}")
                elif gk == "COUNT":
                    lines.append(f"COUNT {rng.choice([0, 1])} {rng.randint(0, 2)} {rng.choice(['(p 1 \"ok\")', '(p $0 $1)', '(q 5 @1)'])}")
                else:
                    lines.append(f"COLLECT {rng.choice([0, 1])} {rng.choice(['2', '2,3', '4', '-'])} {rng.choice(['(p 1 \"ok\")', '(p $0 $1)', '(q 5 @1)'])}")
            elif mode == "make_check":
                sp = rng.choice([0, 1])
                lbl = rand_term(rng, 2, 2, locals_n, 0, depth=1)
                lines.append(f"MAKE {sp} 0 0 {lbl}")
                if rng.random() < 0.5:
                    lines.append(f"NONE {sp} (never_there $0)")
            elif mode == "tell_apart":
                v = rng.choice(["?0", "?1", "$0"])
                val = rng.choice(["1", "2", "99", "(f 1)", "(lam (f ^0 1))", "@0", '"ok"'])
                lines.append(f"TELL {v} | {val}")
                if rng.random() < 0.4:
                    lines.append(f"APART {rng.choice(['?0', '?1', '$0'])} | {rng.choice(['1', '2', '3'])}")
            elif mode == "schema_read":
                lines.append(f"READ 5 (sch (f {rng.choice(['1', '2', '?0', '$0'])}) $1)")
                lines.append(f"EQ $1 | {rng.choice(['1', '2', '?0', '$0'])}")
            else:
                a = rng.choice(["1", "2", "-3", "(+ 2 3)", "(+ $0 1)", "?0", "$0"])
                b = rng.choice(["0", "5", "6", "(+ 1 4)", "?1"])
                if "$0" in a and rng.random() < 0.6:
                    lines.append(f"TELL $0 | {rng.choice(['2', '4', '-1'])}")
                lines.append(f"{rng.choice(['LT', 'LE'])} {a} | {b}")
            lines.append("END")
    return lines


def build_multistep_discipline_script():
    """Verify all 7 step disciplines (ONE..UNIQUE) x (MULTISET, SET) in 3-way lockstep."""
    lines = []
    discs = ["ONE", "ROUND", "SYNCHRONOUS", "BAG", "EVERY", "MAXIMAL", "UNIQUE"]
    stores = ["MULTISET", "SET"]
    for disc in discs:
        for store in stores:
            # Case A: two identical 'a' tokens + two rules (a->b, c->d)
            lines += [
                "RESET",
                "FIRE locals=0 fresh=0 cut=after budget=-1",
                "MAKE 0 0 0 a",
                "MAKE 0 0 0 a",
                "MAKE 0 0 0 c",
                "END",
                f"STEP disc={disc} store={store}",
                "RULE 0 a | b",
                "RULE 0 c | d",
                "END",
                f"STEP disc={disc} store={store}",
                "RULE 0 a | b",
                "RULE 0 c | d",
                "END",
                # Case B: rule with locals mapping (tag $0) -> (done $0), plus duplicate tokens
                "RESET",
                "FIRE locals=0 fresh=0 cut=after budget=-1",
                "MAKE 0 0 0 (tag 7)",
                "MAKE 0 0 0 (tag 7)",
                "MAKE 0 0 0 (tag 9)",
                "END",
                f"STEP disc={disc} store={store}",
                "RULE 1 (tag $0) | (done $0)",
                "END",
                # Case C: chained wave (x->y, y->z): snapshot wave must not cascade y->z in same step
                "RESET",
                "FIRE locals=0 fresh=0 cut=after budget=-1",
                "MAKE 0 0 0 x",
                "END",
                f"STEP disc={disc} store={store}",
                "RULE 0 x | y",
                "RULE 0 y | z",
                "END",
                f"STEP disc={disc} store={store}",
                "RULE 0 x | y",
                "RULE 0 y | z",
                "END",
            ]
    # Paper/Lean separating witnesses across ALL 7 step disciplines (checking BOTH 4-way agreement AND exact labels!)
    for disc in discs:
        # Witness B: addUnless 1 2 + addUnless 2 1 from empty state (Lean SynchronousUpdate)
        lines += [
            "RESET",
            f"STEP disc={disc} store=MULTISET",
            "RULEX 0", "RNONE 0 2", "RMAKE 1", "REND",
            "RULEX 0", "RNONE 0 1", "RMAKE 2", "REND",
            "END",
            # Witness C: read-while-take {a} with take a->b, read a->c (Lean Bag.AdmitsSnapshot)
            "RESET",
            "FIRE locals=0 fresh=0 cut=after budget=-1",
            "MAKE 0 0 0 a",
            "END",
            f"STEP disc={disc} store=MULTISET",
            "RULEX 0", "RTAKE a", "RMAKE b", "REND",
            "RULEX 0", "RREAD a", "RMAKE c", "REND",
            "END",
            # Witness D: non-commuting order {a, b} with R0: take b; none p; make q, R1: take a; make p
            "RESET",
            "FIRE locals=0 fresh=0 cut=after budget=-1",
            "MAKE 0 0 0 a",
            "MAKE 0 0 0 b",
            "END",
            f"STEP disc={disc} store=MULTISET",
            "RULEX 0", "RTAKE b", "RNONE 0 p", "RMAKE q", "REND",
            "RULEX 0", "RTAKE a", "RMAKE p", "REND",
            "END",
            # Witness E: clashing single-rule EVERY on {a, x, y} with take a; read $0; make (p $0)
            "RESET",
            "FIRE locals=0 fresh=0 cut=after budget=-1",
            "MAKE 0 0 0 a",
            "MAKE 0 0 0 x",
            "MAKE 0 0 0 y",
            "END",
            f"STEP disc={disc} store=MULTISET",
            "RULEX 1", "RTAKE a", "RREAD $0", "RMAKE (p $0)", "REND",
            "END",
            # Witness F: joint-tell guard unlocking (Bag.AdmitsOwn vs Bag.AdmitsMaximal)
            "RESET",
            "FIRE locals=1 fresh=0 cut=after budget=-1",
            "MAKE 0 0 0 (p $0)",
            "MAKE 0 0 0 (q $0)",
            "END",
            f"STEP disc={disc} store=MULTISET",
            "RULEX 0", "RTAKE (p ?0)", "RTELL ?0 | 1", "RMAKE d1", "REND",
            "RULEX 0", "RTAKE (q ?0)", "REQ ?0 | 1", "RMAKE d2", "REND",
            "END",
            # Witness G: Hollow Cube (X=Y, X=1, Y=2) pairwise ok, jointly inconsistent (Round.joint)
            "RESET",
            "FIRE locals=2 fresh=0 cut=after budget=-1",
            "MAKE 0 0 0 w",
            "MAKE 0 0 0 (h $0 $1)",
            "END",
            f"STEP disc={disc} store=MULTISET",
            "RULEX 0", "RREAD w", "RTELL ?0 | ?1", "RMAKE m0", "REND",
            "RULEX 0", "RREAD w", "RTELL ?0 | 1", "RMAKE m1", "REND",
            "RULEX 0", "RREAD w", "RTELL ?1 | 2", "RMAKE m2", "REND",
            "END",
        ]
    return lines


def build_random_multistep_script(seed, episodes, steps_per_ep):
    """Randomized multi-step programs exercising takes, reads, tells, aparts, none/any/count/eq/diff/lt/le
    guards across all 7 paper/Lean step disciplines (ONE, ROUND, SYNCHRONOUS, BAG, EVERY, MAXIMAL, UNIQUE)."""
    rng = random.Random(seed)
    discs = ["ONE", "ROUND", "SYNCHRONOUS", "BAG", "EVERY", "MAXIMAL", "UNIQUE"]
    lines = []
    atoms = ["a", "b", "c", "p", "q", "1", "2", "3"]
    for _ in range(episodes):
        lines += [
            "RESET",
            "FIRE locals=2 fresh=0 cut=after budget=-1",
            "MAKE 0 0 0 (v $0 $1)",
            f"MAKE 0 0 0 {rng.choice(['a', 'b', '(t 1)', '(t ?0)'])}",
            f"MAKE 0 0 0 {rng.choice(['a', 'b', 'c', '(t 2)', '(u ?0)'])}",
            f"MAKE 0 0 0 {rng.choice(['b', 'c', 'p', '(t 1)'])}",
            "END",
        ]
        # Build a 3-rule program and step it several times under varied disciplines
        prog_rules = []
        for _r in range(3):
            rloc = rng.randint(0, 1)
            r = [f"RULEX {rloc}"]
            nt = rng.randint(0, 1)
            nr = rng.randint(0, 1)
            if nt == 0 and nr == 0:
                # pure guard-gated rule (like addUnless)
                r.append(f"RNONE 0 {rng.choice(['a', 'b', 'p', 'q'])}")
            for _ in range(nt):
                pat = rng.choice(["a", "b", "c", "(t $0)", "(t ?0)", "(u ?0)", "$0"]) if rloc else rng.choice(["a", "b", "c", "(t 1)", "(t ?0)", "(u ?0)"])
                r.append(f"RTAKE {pat}")
            for _ in range(nr):
                pat = rng.choice(["a", "b", "c", "(t $0)", "(t ?0)"]) if rloc else rng.choice(["a", "b", "c", "(t 1)", "(t ?0)"])
                r.append(f"RREAD {pat}")
            if rng.random() < 0.35:
                r.append(f"RTELL {rng.choice(['?0', '?1'])} | {rng.choice(['1', '2', '?1'])}")
            if rng.random() < 0.25:
                r.append(f"RAPART ?0 | {rng.choice(['1', '2', '3'])}")
            if rng.random() < 0.45:
                gk = rng.choice(["RNONE", "RANY", "RCOUNT", "REQ", "RDIFF", "RLT"])
                if gk in ("RNONE", "RANY"):
                    r.append(f"{gk} 0 {rng.choice(['a', 'b', 'p', 'q', '(t 1)'])}")
                elif gk == "RCOUNT":
                    r.append(f"RCOUNT 0 {rng.randint(0, 2)} {rng.choice(['a', 'b', 'p', '(t 1)'])}")
                elif gk in ("REQ", "RDIFF"):
                    r.append(f"{gk} ?0 | {rng.choice(['1', '2'])}")
                else:
                    r.append(f"RLT {rng.choice(['(+ 1 2)', '(+ 9223372036854775807 1)', '?0'])} | {rng.choice(['4', '2'])}")
            mk = rng.choice(atoms + (["(done $0)"] if rloc else ["(done 1)"]))
            r.append(f"RMAKE {mk}")
            r.append("REND")
            prog_rules.extend(r)
        for _st in range(steps_per_ep):
            disc = rng.choice(discs)
            store = rng.choice(["MULTISET", "MULTISET", "SET"])
            lines.append(f"STEP disc={disc} store={store}")
            lines.extend(prog_rules)
            lines.append("END")
    return lines


def check_witness_ground_truth(requests, outputs):
    """Check separating witnesses independently of cross-engine agreement."""
    by_tag = dict(zip(requests, outputs, strict=True))
    def expect(block, expected):
        actual = by_tag.get(block)
        if actual != expected:
            raise OracleMismatch(f"witness {block}: expected {expected!r}, got {actual!r}")

    # Witness B: addUnless 1 2 + addUnless 2 1
    def wb(d):
        return f"STEP disc={d} store=MULTISET\nRULEX 0\nRNONE 0 2\nRMAKE 1\nREND\nRULEX 0\nRNONE 0 1\nRMAKE 2\nREND"
    expect(wb("ROUND"), "STEPPED ok=1 occs=1 labels=[1]")
    expect(wb("BAG"), "STEPPED ok=1 occs=2 labels=[1, 2]")
    expect(wb("MAXIMAL"), "STEPPED ok=1 occs=2 labels=[1, 2]")
    expect(wb("SYNCHRONOUS"), "STEPPED ok=1 occs=2 labels=[1, 2]")
    # Witness C: read-while-take
    def wc(d):
        return f"STEP disc={d} store=MULTISET\nRULEX 0\nRTAKE a\nRMAKE b\nREND\nRULEX 0\nRREAD a\nRMAKE c\nREND"
    expect(wc("BAG"), "STEPPED ok=1 occs=1 labels=[b]")
    expect(wc("ROUND"), "STEPPED ok=1 occs=1 labels=[b]")
    expect(wc("SYNCHRONOUS"), "STEPPED ok=1 occs=2 labels=[b, c]")
    # Witness D: non-commuting order
    def wd(d):
        return f"STEP disc={d} store=MULTISET\nRULEX 0\nRTAKE b\nRNONE 0 p\nRMAKE q\nREND\nRULEX 0\nRTAKE a\nRMAKE p\nREND"
    expect(wd("ROUND"), "STEPPED ok=1 occs=2 labels=[a, q]")
    expect(wd("BAG"), "STEPPED ok=1 occs=2 labels=[p, q]")
    # Witness E: clashing EVERY
    def we(d):
        return f"STEP disc={d} store=MULTISET\nRULEX 1\nRTAKE a\nRREAD $0\nRMAKE (p $0)\nREND"
    expect(we("EVERY"), "STEPPED ok=0 occs=3 labels=[a, x, y]")
    expect(we("ROUND"), "STEPPED ok=1 occs=3 labels=[(p x), x, y]")
    # Witness F: joint-tell guard unlocking
    def wf(d):
        return f"STEP disc={d} store=MULTISET\nRULEX 0\nRTAKE (p ?0)\nRTELL ?0 | 1\nRMAKE d1\nREND\nRULEX 0\nRTAKE (q ?0)\nREQ ?0 | 1\nRMAKE d2\nREND"
    expect(wf("BAG"), "STEPPED ok=1 occs=2 labels=[(q 1), d1]")
    expect(wf("MAXIMAL"), "STEPPED ok=1 occs=2 labels=[d1, d2]")
    # Witness G: Hollow Cube
    def wg(d):
        return f"STEP disc={d} store=MULTISET\nRULEX 0\nRREAD w\nRTELL ?0 | ?1\nRMAKE m0\nREND\nRULEX 0\nRREAD w\nRTELL ?0 | 1\nRMAKE m1\nREND\nRULEX 0\nRREAD w\nRTELL ?1 | 2\nRMAKE m2\nREND"
    expect(wg("ROUND"), "STEPPED ok=1 occs=4 labels=[(h 1 1), m0, m1, w]")


def build_sep_and_huet_script():
    """Adversarial controls for §3 (Chaff 1-or-2-watch migration & sep_mark)
    and §4 (Huet union-find, reversible path compression, 3-color DFS cycles & diamonds)."""
    def decl_vars(n):
        out = [f"FIRE locals={n} fresh=0 cut=after budget=-1"]
        for i in range(n):
            out.append(f"MAKE 9 0 0 (dv ${i})")
        out.append("END")
        return out

    lines = []
    # 1. Residual watch migration + representation-independent structural apart simplification
    lines += ["RESET"] + decl_vars(3) + [
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "MAKE 0 0 100 (p 1)",
        "APART (f ?0 ?1) | (f 1 2)",
        "END",
        # Pattern match binds ?0 = 1 -> migrates watch to ?1 -> entails DIFF ?1 | 2 under AskBeforeTells
        "FIRE locals=0 fresh=0 cut=before budget=-1",
        "READ 100 (p ?0)",
        "DIFF ?1 | 2",
        "END",
        # Refused ?0=1, ?1=2 must roll back leaving original watch intact
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "READ 100 (p ?0)",
        "TELL ?1 | 2",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "READ 100 (p ?0)",
        "TELL ?1 | 2",
        "END",
        # Binding unwatched ?1 = 99 makes apart structurally settled -> apart=0 across all 5 engines!
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "TELL ?1 | 99",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "TELL ?0 | 1",
        "END",
    ]
    # Immediate structural conflict apart -> apart=0; nested 3-var & 2-watch var-var migration
    lines += ["RESET"] + decl_vars(6) + [
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "APART (f ?0 1) | (f 1 2)",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "APART (f (g ?0) (h ?1 ?2)) | (f (g 1) (h 2 3))",
        "APART ?3 | ?4",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "TELL ?0 | 1",
        "TELL ?1 | 2",
        "TELL ?3 | ?5",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "DIFF ?2 | 3",
        "DIFF ?5 | ?4",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "TELL ?2 | 3",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "TELL ?5 | ?4",
        "END",
    ]
    # 2. Huet 120-var chain path compression + rollback
    lines += ["RESET"] + decl_vars(120)
    lines.append("FIRE locals=0 fresh=0 cut=after budget=-1")
    for i in range(119):
        lines.append(f"TELL ?{i} | ?{i+1}")
    lines.append("END")
    # Speculative unify compresses chain onto 8B value trail, then fails on 1 = 2
    lines += [
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "TELL (pair ?0 ?0) | (pair 42 42)",
        "TELL 1 | 2",
        "END",
        # Rolled-back chain still accepts 77
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "TELL ?0 | 77",
        "EQ ?119 | 77",
        "END",
    ]
    # 3. Huet 3-color DFS cycles (self, 2-cycle, 3-cycle, indirect, pre-existing, structural-failure-after-cycle)
    lines += ["RESET"] + decl_vars(4) + [
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "TELL ?0 | (g ?0)",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "TELL ?0 | (g ?1)",
        "TELL ?1 | (g ?0)",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "TELL ?0 | (g ?1)",
        "TELL ?1 | (g ?2)",
        "TELL ?2 | (g ?0)",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "TELL ?1 | ?0",
        "TELL ?0 | (g ?1)",
        "END",
        # Structural failure after temporary cycle -> clean rollback leaves ?0 unbound
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "TELL (pair ?0 1) | (pair (g ?0) 2)",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "TELL ?0 | (g ?1)",
        "END",
        # Cycle against pre-existing binding ?0 = (g ?1)
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "TELL ?1 | (g ?0)",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "TELL ?1 | 42",
        "EQ ?0 | (g 42)",
        "END",
    ]
    # 4. 12-level shared diamond DAG via local chain (positive & cycle negative; 25-level tested in test_ref.c)
    lines += ["RESET"] + decl_vars(3)
    lines.append("FIRE locals=13 fresh=0 cut=after budget=-1")
    lines.append("TELL $0 | ?0")
    for i in range(12):
        lines.append(f"TELL ${i+1} | (pair ${i} ${i})")
    lines.append("TELL ?1 | $12")
    lines.append("END")
    lines.append("FIRE locals=13 fresh=0 cut=after budget=-1")
    lines.append("TELL $0 | ?2")
    for i in range(12):
        lines.append(f"TELL ${i+1} | (pair ${i} ${i})")
    lines.append("TELL ?2 | $12")
    lines.append("END")
    return lines


def build_output_id_script():
    return [
        "RESET",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "MAKE 0 0 0 a",
        "MAKE 0 0 1 b",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "READ 1 b",
        "READ 2 a",
        "END",
    ]


def build_joint_search_script():
    lines, expected = [], []
    for discipline in ("MAXIMAL", "SYNCHRONOUS"):
        for size, seeded in ((3, False), (17, False), (3, True)):
            lines += ["RESET", f"FIRE locals={size} fresh=0 cut=after budget=-1"]
            lines += [f"MAKE 0 0 0 (edge ${i} ${(i + 1) % size})" for i in range(size)]
            if seeded:
                lines.append("MAKE 0 0 0 ready")
            lines += ["END", f"STEP disc={discipline} store=MULTISET"]
            if seeded:
                lines += [
                    "RULE 0 ready | marker",
                    "RULEX 2", "RTAKE (edge $0 $1)", "REQ 0 | 1", "RMAKE wrong", "REND",
                ]
            lines += [
                "RULEX 2", "RTAKE (edge $0 $1)", "RTELL $0 | 1", "REQ $1 | 1",
                "RMAKE done", "REND", "END",
            ]
            count = size + int(seeded)
            ids = ",".join(str(i) for i in range(1, count + 1))
            labels = ", ".join(["done"] * size + (["marker"] if seeded else []))
            expected += [
                f"ADMITTED vars={size} names=0 occs={count} apart=0 made={ids}",
                f"STEPPED ok=1 occs={count} labels=[{labels}]",
            ]
        # These guards would be jointly satisfied, but the two rules take the same row.
        lines += [
            "RESET", "FIRE locals=2 fresh=0 cut=after budget=-1",
            "MAKE 0 0 0 (frame $0 $1)", "MAKE 0 0 0 key", "END",
            f"STEP disc={discipline} store=MULTISET",
            "RULEX 0", "RTAKE key", "RTELL ?0 | 1", "REQ ?1 | 1", "RMAKE one", "REND",
            "RULEX 0", "RTAKE key", "RTELL ?1 | 1", "REQ ?0 | 1", "RMAKE two", "REND",
            "END",
        ]
        expected += [
            "ADMITTED vars=2 names=0 occs=2 apart=0 made=1,2",
            "STEPPED ok=0 occs=2 labels=[(frame ?0 ?1), key]",
        ]
    return lines, expected


def build_first_order_witness_script():
    """First-order discriminating witnesses across all five engines:
    1. Snapshot-read cut (SYNCHRONOUS + before/after tells, silent tells -> [gone, seen])
    2. Hollow cube maximal enumeration -> all 3 two-member successors
    3. Competing-take 3-ring + skip + indep -> both incomparable maximal groups (sizes 2 & 4)
    4. 17-member BeforeTells cycle + indep -> all 18 fire; budget=1 reports finished=0.
    """
    lines = []
    expected = []

    # 1. Snapshot-read cut: take (row 7) -> gone; read (row $0), ask $0=7 -> seen; no tells.
    for cut in ("before", "after"):
        lines += [
            "RESET",
            "FIRE locals=0 fresh=0 cut=after budget=-1",
            "MAKE 0 0 0 (row 7)",
            "END",
            "OUTCOMES disc=SYNCHRONOUS store=MULTISET",
            "RULEX 0", "RTAKE (row 7)", f"RCUT {cut}", "RMAKE gone", "REND",
            "RULEX 1", "RREAD (row $0)", f"RCUT {cut}", "REQ $0 | 7", "RMAKE seen", "REND",
            "END",
            "OUTCOMES disc=MAXIMAL store=MULTISET",
            "RULEX 0", "RTAKE (row 7)", f"RCUT {cut}", "RMAKE gone", "REND",
            "RULEX 1", "RREAD (row $0)", f"RCUT {cut}", "REQ $0 | 7", "RMAKE seen", "REND",
            "END",
            "STEP disc=SYNCHRONOUS store=MULTISET",
            "RULEX 0", "RTAKE (row 7)", f"RCUT {cut}", "RMAKE gone", "REND",
            "RULEX 1", "RREAD (row $0)", f"RCUT {cut}", "REQ $0 | 7", "RMAKE seen", "REND",
            "END",
        ]
        expected += [
            "ADMITTED vars=0 names=0 occs=1 apart=0 made=1",
            "OUTCOMES finished=1 count=1 states=[[gone, seen]]",
            "OUTCOMES finished=1 count=2 states=[[(row 7), seen]; [gone]]",
            "STEPPED ok=1 occs=2 labels=[gone, seen]",
        ]

    # 2. Hollow cube: X=Y, X=1, Y=2 -> all 3 two-member pairs, never triple
    lines += [
        "RESET",
        "FIRE locals=2 fresh=0 cut=after budget=-1",
        "MAKE 0 0 0 (h $0 $1)",
        "MAKE 0 0 0 (hc 1)",
        "MAKE 0 0 0 (hc 2)",
        "MAKE 0 0 0 (hc 3)",
        "END",
        "OUTCOMES disc=MAXIMAL store=MULTISET",
        "RULEX 0", "RTAKE (hc 1)", "RTELL ?0 | ?1", "RMAKE d1", "REND",
        "RULEX 0", "RTAKE (hc 2)", "RTELL ?0 | 1", "RMAKE d2", "REND",
        "RULEX 0", "RTAKE (hc 3)", "RTELL ?1 | 2", "RMAKE d3", "REND",
        "END",
    ]
    expected += [
        "ADMITTED vars=2 names=0 occs=4 apart=0 made=1,2,3,4",
        "OUTCOMES finished=1 count=3 states=[[(h 1 1), (hc 3), d1, d2]; [(h 1 2), (hc 1), d2, d3]; [(h 2 2), (hc 2), d1, d3]]",
    ]

    # 3. Competing take: 3-member BeforeTells ring + skip taking ticket 0 + indep -> sizes 2 & 4
    lines += [
        "RESET",
        "FIRE locals=3 fresh=0 cut=after budget=-1",
        "MAKE 0 0 0 (c3 0 $0 $1)",
        "MAKE 0 0 0 (c3 1 $1 $2)",
        "MAKE 0 0 0 (c3 2 $2 $0)",
        "MAKE 0 0 0 seed",
        "END",
        "OUTCOMES disc=MAXIMAL store=MULTISET",
        "RULEX 0", "RTAKE seed", "RCUT before", "RMAKE indep", "REND",
        "RULEX 2", "RTAKE (c3 0 $0 $1)", "RCUT before", "RMAKE skipped", "REND",
        "RULEX 1", "RTAKE (c3 0 1 $0)", "RCUT before", "REQ $0 | 1", "RMAKE r0", "REND",
        "RULEX 1", "RTAKE (c3 1 1 $0)", "RCUT before", "REQ $0 | 1", "RMAKE r1", "REND",
        "RULEX 1", "RTAKE (c3 2 1 $0)", "RCUT before", "REQ $0 | 1", "RMAKE r2", "REND",
        "END",
    ]
    expected += [
        "ADMITTED vars=3 names=0 occs=4 apart=0 made=1,2,3,4",
        "OUTCOMES finished=1 count=2 states=[[(c3 1 ?1 ?2), (c3 2 ?2 ?0), indep, skipped]; [indep, r0, r1, r2]]",
    ]

    # 4. 17-member BeforeTells cycle + indep -> all 18 fire together; budget=1 -> finished=0
    lines += ["RESET", "FIRE locals=17 fresh=0 cut=after budget=-1"]
    for i in range(17):
        lines.append(f"MAKE 0 0 0 (ring {i} ${i} ${(i + 1) % 17})")
    lines += ["MAKE 0 0 0 seed", "END"]
    ring_rules = ["RULEX 0", "RTAKE seed", "RCUT before", "RMAKE indep", "REND"]
    for i in range(17):
        ring_rules += [
            "RULEX 1", f"RTAKE (ring {i} 1 $0)", "RCUT before", "REQ $0 | 1",
            f"RMAKE (done {i})", "REND",
        ]
    lines += ["OUTCOMES disc=MAXIMAL store=MULTISET"] + ring_rules + ["END"]
    lines += ["OUTCOMES disc=MAXIMAL store=MULTISET budget=1"] + ring_rules + ["END"]
    made18 = ",".join(str(i) for i in range(1, 19))
    done18 = sorted(["indep"] + [f"(done {i})" for i in range(17)])
    expected += [
        f"ADMITTED vars=17 names=0 occs=18 apart=0 made={made18}",
        f"OUTCOMES finished=1 count=1 states=[[{', '.join(done18)}]]",
        "OUTCOMES finished=0 count=0 states=[]",
    ]

    return lines, expected


def build_m2_higher_order_script():
    """M2 higher-order Miller pattern, scope-level, function beta-eta, and pair beta-eta
    positive and negative witnesses across all 6 engines (incl. strict vericore)."""
    lines = []
    expected = []

    # 1. Flex-flex same-head intersection: (lam (lam (@apply ?0 ^0 ^1))) = (lam (lam (@apply ?0 ^1 ^0)))
    #    => ?0 must drop both args => constant (lam (lam H)); instantiating with 42 binds H := 42!
    lines += [
        "RESET",
        "FIRE locals=1 fresh=0 cut=after budget=-1",
        "MAKE 0 0 0 (slot $0)",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "TELL (lam (lam (@apply ?0 ^0 ^1))) | (lam (lam (@apply ?0 ^1 ^0)))",
        "TELL (@apply ?0 1 2) | 42",
        "EQ (@apply ?0 9 8) | 42",
        "END",
        "RESOLVE (@apply ?0 5 6)",
    ]
    expected += [
        "ADMITTED vars=1 names=0 occs=1 apart=0 made=1",
        "ADMITTED vars=1 names=0 occs=1 apart=0 made=-",
        "RESOLVED 42",
    ]

    # 2. Flex-flex distinct-head Wide-Miller intersection:
    #    (lam (lam (lam (@apply ?0 ^2 ^1)))) = (lam (lam (lam (@apply ?1 ^1 ^0))))
    #    Common bvar is ^1 => both ?0 and ?1 depend only on that shared slot!
    #    Then Miller-pattern TELL (lam (@apply ?0 10 ^0)) = (lam (k ^0)) solves H = (lam (k ^0)).
    lines += [
        "RESET",
        "FIRE locals=2 fresh=0 cut=after budget=-1",
        "MAKE 0 0 0 (pair $0 $1)",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "TELL (lam (lam (lam (@apply ?0 ^2 ^1)))) | (lam (lam (lam (@apply ?1 ^1 ^0))))",
        "TELL (lam (@apply ?0 10 ^0)) | (lam (k ^0))",
        "EQ (@apply ?1 20 99) | (k 20)",
        "END",
        "RESOLVE (@apply ?1 20 777)",
    ]
    expected += [
        "ADMITTED vars=2 names=0 occs=1 apart=0 made=1",
        "ADMITTED vars=2 names=0 occs=1 apart=0 made=-",
        "RESOLVED (k 20)",
    ]

    # 3. Body variable (Core-conservative) vs Parameterless Miller hole (BinderBody.parameterless_no_model):
    #    - Bare (lam $0) = (lam ^0) ADMITS conservatively as a Core de Bruijn body variable.
    #    - Parameterless Miller hole (lam (@apply $0)) = (lam ^0) REFUSES dangling binder escape,
    #      while (lam (@apply $0)) = (lam 7) ADMITS and collapses (@apply $0) to 7!
    lines += [
        "RESET",
        "FIRE locals=1 fresh=0 cut=after budget=-1",
        "TELL (lam $0) | (lam ^0)",
        "END",
        "FIRE locals=1 fresh=0 cut=after budget=-1",
        "TELL (lam (@apply $0)) | (lam ^0)",
        "END",
        "FIRE locals=1 fresh=0 cut=after budget=-1",
        "TELL (lam (@apply $0)) | (lam 7)",
        "EQ (@apply $0) | 7",
        "END",
    ]
    expected += [
        "ADMITTED vars=0 names=0 occs=0 apart=0 made=-",
        "REFUSED reason=UNSOLVABLE",
        "ADMITTED vars=0 names=0 occs=0 apart=0 made=-",
    ]

    # 4. Miller pruning of nested rigid subterm:
    #    (lam (lam (@apply ?0 ^1))) = (lam (lam (g (@apply ?1 ^1 ^0))))
    #    ^0 is forbidden in ?0's spine [^1] => ?1 is pruned to drop its 2nd arg!
    lines += [
        "RESET",
        "FIRE locals=2 fresh=0 cut=after budget=-1",
        "MAKE 0 0 0 (hold $0 $1)",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "TELL (lam (lam (@apply ?0 ^1))) | (lam (lam (g (@apply ?1 ^1 ^0))))",
        "TELL (lam (@apply ?1 ^0 1)) | (lam (tag ^0))",
        "EQ (@apply ?1 7 2) | (tag 7)",
        "EQ (@apply ?0 7) | (g (tag 7))",
        "END",
        "RESOLVE (@apply ?0 7)",
    ]
    expected += [
        "ADMITTED vars=2 names=0 occs=1 apart=0 made=1",
        "ADMITTED vars=2 names=0 occs=1 apart=0 made=-",
        "RESOLVED (g (tag 7))",
    ]

    # 5. Scope levels: eigenvariable escape refused, equal-level admitted,
    #    and scope lowering ($0@0 = (box $1@2)) lowers promoted ?1 to level 0
    #    so a subsequent binding ?1 = @0 (name level 1) is REFUSED!
    lines += [
        "RESET",
        "FIRE locals=2 fresh=1 cut=after budget=-1 llevels=0,2 flevels=1",
        "MAKE 0 0 0 (keep $0 $1 #0)",
        "END",
        # Negative: ?0 (lvl 0) = @0 (lvl 1) MUST refuse!
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "TELL ?0 | @0",
        "END",
        # Positive: ?1 (lvl 2) = @0 (lvl 1) MUST admit!
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "TELL ?1 | @0",
        "EQ ?1 | @0",
        "END",
        # Scope lowering across steps: ?0 (lvl 0) = (box $0@2), promote lowered $0 -> ?1 (lvl 0!)
        "RESET",
        "FIRE locals=1 fresh=1 cut=after budget=-1 llevels=0 flevels=1",
        "MAKE 0 0 0 (env $0 #0)",
        "END",
        "FIRE locals=1 fresh=0 cut=after budget=-1 llevels=2",
        "TELL ?0 | (box $0)",
        "MAKE 0 0 0 (inner $0)",
        "END",
        # Now ?1 (the promoted inner var) MUST have lowered level 0, so ?1 = @0 (lvl 1) MUST refuse!
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "TELL ?1 | @0",
        "END",
    ]
    expected += [
        "ADMITTED vars=2 names=1 occs=1 apart=0 made=1",
        "REFUSED reason=UNSOLVABLE",
        "ADMITTED vars=2 names=1 occs=1 apart=0 made=-",
        "ADMITTED vars=1 names=1 occs=1 apart=0 made=1",
        "ADMITTED vars=2 names=1 occs=2 apart=0 made=2",
        "REFUSED reason=UNSOLVABLE",
    ]

    # 6. Function beta-eta: off refuses, on admits, self-eta $0 = (lam (@apply $0 ^0)) admits!
    lines += [
        "RESET",
        "SET eta=0 pair_eta=0",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "EQ (lam (@apply f ^0)) | f",
        "END",
        "SET eta=1",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "EQ (lam (@apply f ^0)) | f",
        "END",
        "FIRE locals=1 fresh=0 cut=after budget=-1",
        "TELL $0 | (lam (@apply $0 ^0))",
        "TELL $0 | (lam (h ^0))",
        "EQ (@apply $0 5) | (h 5)",
        "END",
    ]
    expected += [
        "REFUSED reason=GUARD:0",
        "ADMITTED vars=0 names=0 occs=0 apart=0 made=-",
        "ADMITTED vars=0 names=0 occs=0 apart=0 made=-",
    ]

    # 7. Pair beta-eta: off refuses, on admits, guarded split $0 = (pair (snd $0) 7) => (pair 7 7),
    #    and bare occurs $0 = (pair $0 7) STILL refuses!
    lines += [
        "RESET",
        "SET eta=0 pair_eta=0",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "EQ (pair (fst p) (snd p)) | p",
        "END",
        "SET pair_eta=1",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "EQ (pair (fst p) (snd p)) | p",
        "END",
        "FIRE locals=1 fresh=0 cut=after budget=-1",
        "TELL $0 | (pair (snd $0) 7)",
        "MAKE 0 0 0 (res $0)",
        "END",
        "RESOLVE (pair (fst (pair 7 7)) (snd (pair 7 7)))",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "READ 1 (res (pair 7 7))",
        "END",
        # Negative control: bare occurs $0 = (pair $0 7) MUST refuse even with pair_eta=1!
        "FIRE locals=1 fresh=0 cut=after budget=-1",
        "TELL $0 | (pair $0 7)",
        "END",
    ]
    expected += [
        "REFUSED reason=GUARD:0",
        "ADMITTED vars=0 names=0 occs=0 apart=0 made=-",
        "ADMITTED vars=0 names=0 occs=1 apart=0 made=1",
        "RESOLVED (pair 7 7)",
        "ADMITTED vars=0 names=0 occs=1 apart=0 made=-",
        "REFUSED reason=UNSOLVABLE",
    ]

    return lines, expected


def build_m3_queries_script():
    """M3 declarative pure region queries, aggregates (SIZE/SUM/MIN/MAX/BAG),
    signed 64-bit overflow NO_VERDICT, live maximality BEST (strict vs non-strict),
    stored-schema UNDETERMINED, definite loss beating UNDETERMINED, and
    AskAfterTells vs AskBeforeTells disequation visibility across all 6 engines."""
    lines = []
    expected = []

    # 1. Populate rows (w 4)=1, (w 6)=2, (tag a 4)=3, (tag b 6)=4
    lines += [
        "RESET",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "MAKE 0 0 0 (w 4)",
        "MAKE 0 0 0 (w 6)",
        "MAKE 0 0 0 (tag a 4)",
        "MAKE 0 0 0 (tag b 6)",
        "END",
        # Declarative QUERY: unsorted exact match admits; incomplete/extra/unbound-local refuse
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "QUERY 0 2,1 (w _)",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "QUERY 0 1 (w _)",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "QUERY 0 1,2,3 (w _)",
        "END",
        "FIRE locals=1 fresh=0 cut=after budget=-1",
        "QUERY 0 1,2 (w $0)",
        "END",
        # Declarative AGG: SIZE, SUM, MIN, MAX, wrong SUM, BAG permutation, wrong BAG
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "AGG 0 SIZE -1 2 (w _)",
        "AGG 0 SUM 0 10 (w _)",
        "AGG 0 MIN 0 4 (w _)",
        "AGG 0 MAX 0 6 (w _)",
        "AGGBAG 0 (w _) | (w 6) ; (w 4)",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "AGG 0 SUM 0 9 (w _)",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "AGGBAG 0 (w _) | (w 4) ; (w 4)",
        "END",
        # Declarative BEST: unique winner (occ 4) admits strict & non-strict; dominated (occ 3) refuses
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "BEST 0 4 1 1 (tag _ _)",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "BEST 0 3 1 0 (tag _ _)",
        "END",
        # Add tied winner (tag c 6)=5: non-strict admits, strict_unique refuses!
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "MAKE 0 0 0 (tag c 6)",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "BEST 0 4 1 0 (tag _ _)",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "BEST 0 4 1 1 (tag _ _)",
        "END",
        # Signed 64-bit SUM overflow declines with NO_VERDICT (never wraps!)
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "MAKE 0 0 0 (w 9223372036854775807)",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "AGG 0 SUM 0 10 (w _)",
        "END",
        # Stored-schema overlapping region => NO_VERDICT for QUERY/AGG;
        # definite BEST loss (occ 3 score 4 < occ 4 score 6) BEATS schema UNDETERMINED!
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "MAKE 0 1 0 (tag $0 100)",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "QUERY 0 3,4,5 (tag _ _)",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "BEST 0 4 1 0 (tag _ _)",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "BEST 0 3 1 0 (tag _ _)",
        "END",
        # AskAfterTells vs AskBeforeTells with firing APART excluding open row (k ?0):
        # Under after-tells, APART ?0 | 5 excludes (k 5) from region (k ?0) => SIZE=0 admits!
        # Under before-tells, APART not yet visible => (k 5) is POSSIBLE => SIZE=0 refuses!
        "RESET",
        "FIRE locals=1 fresh=0 cut=after budget=-1",
        "MAKE 0 0 0 (u $0)",
        "MAKE 0 0 0 (k 5)",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "APART ?0 | 5",
        "AGG 0 SIZE -1 0 (k ?0)",
        "END",
        "RESET",
        "FIRE locals=1 fresh=0 cut=after budget=-1",
        "MAKE 0 0 0 (u $0)",
        "MAKE 0 0 0 (k 5)",
        "END",
        "FIRE locals=0 fresh=0 cut=before budget=-1",
        "APART ?0 | 5",
        "AGG 0 SIZE -1 0 (k ?0)",
        "END",
    ]
    expected += [
        "ADMITTED vars=0 names=0 occs=4 apart=0 made=1,2,3,4",
        "ADMITTED vars=0 names=0 occs=4 apart=0 made=-",
        "REFUSED reason=GUARD:0",
        "REFUSED reason=GUARD:0",
        "REFUSED reason=GUARD:0",
        "ADMITTED vars=0 names=0 occs=4 apart=0 made=-",
        "REFUSED reason=GUARD:0",
        "REFUSED reason=GUARD:0",
        "ADMITTED vars=0 names=0 occs=4 apart=0 made=-",
        "REFUSED reason=GUARD:0",
        "ADMITTED vars=0 names=0 occs=5 apart=0 made=5",
        "ADMITTED vars=0 names=0 occs=5 apart=0 made=-",
        "REFUSED reason=GUARD:0",
        "ADMITTED vars=0 names=0 occs=6 apart=0 made=6",
        "NO_VERDICT",
        "ADMITTED vars=0 names=0 occs=7 apart=0 made=7",
        "NO_VERDICT",
        "NO_VERDICT",
        "REFUSED reason=GUARD:0",
        "ADMITTED vars=1 names=0 occs=2 apart=0 made=1,2",
        "ADMITTED vars=1 names=0 occs=2 apart=1 made=-",
        "ADMITTED vars=1 names=0 occs=2 apart=0 made=1,2",
        "REFUSED reason=GUARD:0",
    ]
    return lines, expected


def build_m4_rational_and_bubbles_script():
    """M4 rational-tree profile (TR_PROFILE_RATIONAL, keeping TR_PROFILE_FINITE default)
    and declarative ground EUF congruence-closure equality bubbles across all 6 engines."""
    lines = []
    expected = []

    # 1. Default finite profile refuses cyclic X = f(X) and self-app A = arrow(A, B).
    lines += [
        "RESET",
        "FIRE locals=1 fresh=0 cut=after budget=-1",
        "TELL $0 | (f $0)",
        "END",
        "FIRE locals=2 fresh=0 cut=after budget=-1",
        "TELL $0 | (arrow $0 $1)",
        "END",
        # 2. Enable TR_PROFILE_RATIONAL: admits cyclic X=f(X), A=arrow(A,B), unique fixpoints X=Y,
        #    refuses rigid clash f(X) = g(Y).
        "SET rational=1",
        "FIRE locals=1 fresh=0 cut=after budget=-1",
        "TELL $0 | (f $0)",
        "END",
        "FIRE locals=2 fresh=0 cut=after budget=-1",
        "TELL $0 | (arrow $0 $1)",
        "END",
        "FIRE locals=2 fresh=0 cut=after budget=-1",
        "TELL $0 | (f $0)",
        "TELL $1 | (f $1)",
        "EQ $0 | $1",
        "END",
        "FIRE locals=2 fresh=0 cut=after budget=-1",
        "TELL (f $0) | (g $1)",
        "END",
        # 3. Cross-firing rational tree settlement, RESOLVE ?0, and coinductive bisimilarity.
        "FIRE locals=1 fresh=0 cut=after budget=-1",
        "TELL $0 | (f $0)",
        "MAKE 0 0 0 (box $0)",
        "END",
        "RESOLVE ?0",
        "FIRE locals=2 fresh=0 cut=after budget=-1",
        "READ 1 (box $0)",
        "TELL $1 | (f $1)",
        "EQ $0 | $1",
        "END",
        # 4. Absence not transferred: present ?0 makes NONE (f ?0) admit finitely, refuse rationally.
        "RESET",
        "FIRE locals=1 fresh=0 cut=after budget=-1",
        "MAKE 0 0 0 $0",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "NONE 0 (f ?0)",
        "END",
        "SET rational=1",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "NONE 0 (f ?0)",
        "END",
        # 5. Declarative Ground Equality Bubbles (EUF CC) under default FINITE profile!
        "RESET",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "EQ (f a) | (f b)",
        "END",
        "BUBBLE a | b",
        "BUBBLE b | c",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "EQ (f a) | (f b)",
        "EQ (f a) | (f c)",
        "END",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "APART (f a) | (f c)",
        "END",
        # Negative: finite + bubbles STILL enforces acyclicity on X = f(X)!
        "FIRE locals=1 fresh=0 cut=after budget=-1",
        "TELL $0 | (f $0)",
        "END",
        # Negative: unrelated symbols f(a) = g(b) still refused under bubble a=b!
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "EQ (f a) | (g b)",
        "END",
        # Lazy CC refresh across bindings: bubble (f a) = c, tells X=a & (f X)=c => admitted!
        "CLEAR_BUBBLES",
        "BUBBLE (f a) | c",
        "FIRE locals=1 fresh=0 cut=after budget=-1",
        "TELL $0 | a",
        "TELL (f $0) | c",
        "END",
        # After CLEAR_BUBBLES, (f a) = c refuses again!
        "CLEAR_BUBBLES",
        "FIRE locals=0 fresh=0 cut=after budget=-1",
        "EQ (f a) | c",
        "END",
    ]
    expected += [
        "REFUSED reason=UNSOLVABLE",
        "REFUSED reason=UNSOLVABLE",
        "ADMITTED vars=0 names=0 occs=0 apart=0 made=-",
        "ADMITTED vars=0 names=0 occs=0 apart=0 made=-",
        "ADMITTED vars=0 names=0 occs=0 apart=0 made=-",
        "REFUSED reason=UNSOLVABLE",
        "ADMITTED vars=1 names=0 occs=1 apart=0 made=1",
        "RESOLVED (f ?0)",
        "ADMITTED vars=1 names=0 occs=1 apart=0 made=-",
        "ADMITTED vars=1 names=0 occs=1 apart=0 made=1",
        "ADMITTED vars=1 names=0 occs=1 apart=0 made=-",
        "REFUSED reason=GUARD:0",
        "REFUSED reason=GUARD:0",
        "ADMITTED vars=0 names=0 occs=0 apart=0 made=-",
        "REFUSED reason=SHAPES",
        "REFUSED reason=UNSOLVABLE",
        "REFUSED reason=GUARD:0",
        "ADMITTED vars=0 names=0 occs=0 apart=0 made=-",
        "REFUSED reason=GUARD:0",
    ]
    return lines, expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-dir", type=Path, default=ROOT / "build",
                        help="directory containing tcalc_spec and tcalc_showcase")
    parser.add_argument("--lean-oracle", type=Path, default=LEAN_BIN)
    args = parser.parse_args()
    ocaml = args.build_dir.resolve() / "tcalc_spec"
    showcase = args.build_dir.resolve() / "tcalc_showcase"
    lean = args.lean_oracle.resolve()

    adv = build_adversarial_script()
    seph = build_sep_and_huet_script()
    stress = build_deep_x86_stress_script()
    mstep = build_multistep_discipline_script()
    rmstep = build_random_multistep_script(seed=20261122, episodes=60, steps_per_ep=4)
    hi = build_stateful_high_hit_script(seed=777, episodes=60, steps_per_ep=30)
    rnd = build_random_scripts(seed=20261121, episodes=100, steps_per_ep=30)
    ids = build_output_id_script()
    joint, expected_joint = build_joint_search_script()
    fo_wit, expected_fo = build_first_order_witness_script()
    m2_wit, expected_m2 = build_m2_higher_order_script()
    m3_wit, expected_m3 = build_m3_queries_script()
    m4_wit, expected_m4 = build_m4_rational_and_bubbles_script()
    script_lines = ids + adv + seph + stress + mstep + rmstep + hi + rnd + joint + fo_wit + m2_wit + m3_wit + m4_wit
    script_text = "\n".join(script_lines) + "\n"
    requests = operation_blocks(script_lines)
    n_ops = len(requests)
    commands = {
        "OCaml": ([ocaml, "--oracle"], None),
        "Lean": ([lean], None),
        "C11": ([showcase, "--oracle"], {"TCALC_REF_BACKEND": "c"}),
        "x86-64": ([showcase, "--oracle"], {"TCALC_REF_BACKEND": "x86"}),
        "checked": ([showcase, "--oracle"], {"TCALC_REF_BACKEND": "checked"}),
        "vericore": ([showcase, "--oracle"], {"TCALC_REF_BACKEND": "vericore"}),
    }
    outputs = {name: run_engine(name, command, script_text, env)
               for name, (command, env) in commands.items()}
    compare_runs(requests, outputs)

    out_ocaml = outputs["OCaml"]
    if out_ocaml[:2] != [
        "ADMITTED vars=0 names=0 occs=2 apart=0 made=2,1",
        "ADMITTED vars=0 names=0 occs=2 apart=0 made=-",
    ]:
        raise OracleMismatch(f"automatic output did not respect its explicit reservation: {out_ocaml[:2]}")
    witness_start = len(operation_blocks(ids + adv + seph + stress))
    witness_requests = operation_blocks(mstep)
    check_witness_ground_truth(witness_requests,
                               out_ocaml[witness_start:witness_start + len(witness_requests)])
    tail_expected = expected_joint + expected_fo + expected_m2 + expected_m3 + expected_m4
    for request, actual, expected in zip(requests[-len(tail_expected):],
                                         out_ocaml[-len(tail_expected):], tail_expected):
        if actual != expected:
            raise OracleMismatch(f"joint/witness control failed for:\n{request}\n"
                                 f"  expected: {expected}\n  actual: {actual}")
    check_comparator(requests, outputs)

    # Summarize verdict diversity so we know we didn't test trivial all-refuse scripts!
    admitted = sum(1 for l in out_ocaml if l.startswith("ADMITTED"))
    refused = sum(1 for l in out_ocaml if l.startswith("REFUSED"))
    stepped = sum(1 for l in out_ocaml if l.startswith("STEPPED"))
    outcomes = sum(1 for l in out_ocaml if l.startswith("OUTCOMES"))
    noverd = sum(1 for l in out_ocaml if l == "NO_VERDICT")
    budget = sum(1 for l in out_ocaml if l == "BUDGET")
    guard_ref = sum(1 for l in out_ocaml if "GUARD:" in l)
    unsolv_ref = sum(1 for l in out_ocaml if "UNSOLVABLE" in l)

    print(
        f"diff_6way (Lean 4 == OCaml == C11 == x86-64 == CHECKED == VERICORE): "
        f"{n_ops}/{n_ops} ops matched 100% "
        f"(admitted={admitted}, refused={refused} [unsolv={unsolv_ref}, guard={guard_ref}], "
        f"stepped={stepped}, outcomes={outcomes}, no_verdict={noverd}, budget={budget}; "
        f"truncation and mutation controls caught)"
    )


if __name__ == "__main__":
    try:
        main()
    except (OSError, OracleMismatch) as exc:
        sys.exit(str(exc))
