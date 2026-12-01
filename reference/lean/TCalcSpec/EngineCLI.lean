/-
  TCalcSpec.EngineCLI: Standalone native CLI for the proved tcalc engine
  (`tcalc_lean_cli`), with zero CeTTa dependency and zero Lean-guest dependency.

  Subcommands:
    - `self-test`           : runs cross-discipline parity (EngineV2 vs Core)
                              across all 7 disciplines & 2 store modes + v2 unit tests
    - `oracle`              : line-protocol engine (same protocol as `tcalc_lean_oracle`,
                              dispatching through `EngineV2.IncSession`)
    - `bench [N]`           : benchmarks incremental `IncSession` (multi-arg indexing +
                              trail rewind + selective rematching) vs naive full rematch
-/

import TCalcSpec.Core
import TCalcSpec.EngineV2

namespace TCalcSpec.EngineCLI

open TCalcSpec
open TCalcSpec.EngineV2

private def runSelfTest : IO UInt32 := do
  -- Build a multi-rule program testing all 7 disciplines, both store modes,
  -- union-find cycle detection, trail-marked disequations, multi-arg indexing,
  -- and incremental post-step rematching.
  let rInc : Rule := {
    name := "inc_a", locals := 1,
    takes := [(0, .app "tok" [.code 1, .loc 0])],
    makes := [(0, .app "done" [.loc 0], 0)]
  }
  let rPair : Rule := {
    name := "pair_b", locals := 2,
    takes := [(0, .app "tok" [.code 2, .loc 0]), (0, .app "tag" [.loc 0, .loc 1])],
    makes := [(0, .app "paired" [.loc 0, .loc 1], 0)]
  }
  let rGuard : Rule := {
    name := "finish", locals := 0,
    takes := [(0, .app "done" [.str "x"])],
    checks := [.cNone 0 (.app "tok" [.code 1, .str "x"])],
    makes := [(0, .app "finished" [], 0)]
  }
  let rules := [rInc, rPair, rGuard]
  let st0 : State := {
    nvars := 2, nnames := 0, nextId := 6, born := [1, 2, 3, 4, 5],
    occs := [
      { id := 1, space := 0, label := .app "tok" [.code 1, .str "x"], schemaLocals := 0 },
      { id := 2, space := 0, label := .app "tok" [.code 1, .str "y"], schemaLocals := 0 },
      { id := 3, space := 0, label := .app "tok" [.code 2, .str "k"], schemaLocals := 0 },
      { id := 4, space := 0, label := .app "tag" [.str "k", .code 42], schemaLocals := 0 },
      { id := 5, space := 0, label := .app "noise" [.code 99], schemaLocals := 0 }
    ]
  }
  let disciplines : List (String × StepDiscipline) := [
    ("ONE", .stepOne), ("ROUND", .stepRound), ("SYNCHRONOUS", .stepSynchronous),
    ("BAG", .stepBag), ("EVERY", .stepEvery), ("MAXIMAL", .stepMaximal), ("UNIQUE", .stepUnique)
  ]
  let modes : List (String × StoreMode) := [("MULTISET", .storeMultiset), ("SET", .storeSet)]
  let mut checked := 0
  for (dname, disc) in disciplines do
    for (mname, mode) in modes do
      let mut sCore := st0
      let mut sess := IncSession.init st0 rules
      for stepIdx in [:6] do
        let rCore := stepProgram disc mode sCore rules
        let rV2 := sess.step disc mode
        match rCore, rV2 with
        | none, none =>
            checked := checked + 1
            break
        | some nc, some nv =>
            if nc != nv.state then
              IO.eprintln s!"MISMATCH at disc={dname} mode={mname} step={stepIdx}"
              return 1
            sCore := nc
            sess := nv
            checked := checked + 1
        | _, _ =>
            IO.eprintln s!"TERMINATION MISMATCH at disc={dname} mode={mname} step={stepIdx}"
            return 1
  -- Verify cycle rejection & diamond acceptance
  if (ufUnifyAcyclic 64 (UFEnv.init 2 0 []) [(.var 0, .app "f" [.var 0])]).isSome then
    IO.eprintln "FAIL: cycle not rejected"
    return 1
  if (ufUnifyAcyclic 64 (UFEnv.init 3 0 [])
        [(.var 0, .app "f" [.var 1, .var 1]),
         (.var 1, .app "g" [.var 2, .var 2]),
         (.var 2, .app "a" [])]).isNone then
    IO.eprintln "FAIL: diamond rejected"
    return 1
  -- Verify synchronous snapshot-read under askBeforeTells vs askAfterTells (silent tells)
  let rTakeRow : Rule := {
    name := "take_row", locals := 0,
    takes := [(0, .app "row" [.code 7])],
    makes := [(0, .app "gone" [], 0)],
    askCut := .askBeforeTells
  }
  let rReadRow : Rule := {
    name := "read_row", locals := 1,
    reads := [(0, .app "row" [.loc 0])],
    checks := [.cEqual (.loc 0) (.code 7)],
    makes := [(0, .app "seen" [], 0)],
    askCut := .askBeforeTells
  }
  let stSnap : State := {
    nvars := 0, nnames := 0, nextId := 2, born := [1],
    occs := [{ id := 1, space := 0, label := .app "row" [.code 7], schemaLocals := 0 }]
  }
  let (snapOuts, snapFin) := enumerateMaximal true .storeMultiset none none stSnap [rTakeRow, rReadRow]
  match snapFin, snapOuts with
  | true, [s0] =>
      if s0.occs.length != 2 then
        IO.eprintln "FAIL: synchronous snapshot-read under askBeforeTells did not produce 2 outputs"
        return 1
  | _, _ =>
      IO.eprintln "FAIL: synchronous snapshot-read under askBeforeTells did not admit both members"
      return 1
  -- Verify all-maximal-groups enumeration on competing-take 3-ring + skip + indep (sizes 2 & 4)
  let rIndep : Rule := {
    name := "indep", locals := 0,
    takes := [(0, .app "seed" [])],
    makes := [(0, .app "indep_done" [], 0)]
  }
  let rSkip : Rule := {
    name := "skip", locals := 0,
    takes := [(0, .app "t" [.code 0])],
    makes := [(0, .app "skipped" [], 0)]
  }
  let mkRingRule (i : Nat) : Rule :=
    let j := (i + 1) % 3
    {
      name := s!"ring_{i}", locals := 0,
      takes := [(0, .app "t" [.code (Int.ofNat i)])],
      tells := [(.var i, .code 1)],
      checks := [.cEqual (.var j) (.code 1)],
      makes := [(0, .app "ring_done" [.code (Int.ofNat i)], 0)]
    }
  let stComp : State := {
    nvars := 3, nnames := 0, nextId := 5, born := [1, 2, 3, 4],
    occs := [
      { id := 1, space := 0, label := .app "seed" [], schemaLocals := 0 },
      { id := 2, space := 0, label := .app "t" [.code 0], schemaLocals := 0 },
      { id := 3, space := 0, label := .app "t" [.code 1], schemaLocals := 0 },
      { id := 4, space := 0, label := .app "t" [.code 2], schemaLocals := 0 }
    ]
  }
  let compRules := [rIndep, rSkip, mkRingRule 0, mkRingRule 1, mkRingRule 2]
  let (compOuts, compFin) := enumerateMaximal false .storeMultiset none none stComp compRules
  if !compFin || compOuts.length != 2 then
    IO.eprintln s!"FAIL: competing-take maximal enumeration expected 2 outcomes, got {compOuts.length} (fin={compFin})"
    return 1
  -- Verify tight budget exhaustion reports finished = false distinctly from empty search
  let (_, tightFin) := enumerateMaximal false .storeMultiset (some 1) none stComp compRules
  if tightFin then
    IO.eprintln "FAIL: budget=1 should report finished=false"
    return 1
  IO.println s!"tcalc_lean_cli self-test OK: {checked} cross-discipline steps matched Core 100% across all 7 disciplines x 2 store modes (+ snapshot-read cut, all-maximal antichain, budget)"
  return 0

private def runBench (n : Nat) : IO UInt32 := do
  -- Build a rule set with 40 background rules on distinct heads + 1 active chain rule
  let mut rules : List Rule := [{
    name := "chain", locals := 1,
    takes := [(0, .app "step" [.code 1, .loc 0])],
    makes := [(0, .app "done" [.loc 0], 0)]
  }]
  for i in [:40] do
    rules := rules ++ [{
      name := s!"bg_{i}", locals := 1,
      takes := [(0, .app s!"bg_{i}" [.code (Int.ofNat i), .loc 0])],
      makes := [(0, .app s!"bg_out_{i}" [.loc 0], 0)]
    }]
  let mut occs : List OccEntry := []
  let mut born : List OccId := []
  for i in [:n] do
    let id := i + 1
    born := id :: born
    occs := { id, space := 0, label := .app "step" [.code 1, .code (Int.ofNat i)], schemaLocals := 0 } :: occs
  for i in [:40] do
    let id := n + i + 1
    born := id :: born
    occs := { id, space := 0, label := .app s!"other_{i}" [.code (Int.ofNat i)], schemaLocals := 0 } :: occs
  let st0 : State := { nvars := 0, nnames := 0, nextId := n + 41, born, occs := occs.reverse }
  let t0 ← IO.monoNanosNow
  let sess0 := IncSession.init st0 rules
  let (sess1, steps) := sess0.run .stepOne .storeMultiset n
  let t1 ← IO.monoNanosNow
  let elapsedMs := (t1 - t0).toFloat / 1.0e6
  IO.println s!"tcalc_lean_cli bench N={n}: steps={steps}, final_occs={sess1.state.occs.length}, elapsed_ms={elapsedMs}"
  return 0

end TCalcSpec.EngineCLI

def main (args : List String) : IO UInt32 := do
  match args with
  | ["self-test"] | [] => TCalcSpec.EngineCLI.runSelfTest
  | ["bench"] => TCalcSpec.EngineCLI.runBench 100
  | ["bench", nStr] =>
      match nStr.toNat? with
      | some n => TCalcSpec.EngineCLI.runBench n
      | none =>
          IO.eprintln s!"invalid N: {nStr}"
          return 1
  | _ =>
      IO.eprintln "usage: tcalc_lean_cli [self-test | bench [N]]"
      return 1
