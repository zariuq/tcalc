/-
  TCalcSpec.Oracle: Standalone Lean 4 differential oracle binary (`tcalc_lean_oracle`).
  Speaks the exact line protocol of diff_3way.py (RESET, FIRE ... END, STEP ... RULE/RULEX ... END).
-/

import TCalcSpec.Core
import TCalcSpec.HigherOrder

namespace TCalcSpec.Oracle

open TCalcSpec
open TCalcSpec.HigherOrder

private def isSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r' || c == '\n'

private def tokenize (s : String) : List String := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let mut i := 0
  let mut acc : List String := []
  while i < n do
    let c := cs[i]!
    if isSpace c then
      i := i + 1
    else if c == '(' || c == ')' then
      acc := c.toString :: acc
      i := i + 1
    else if c == '"' then
      i := i + 1
      let mut buf := "\""
      while i < n && cs[i]! != '"' do
        if cs[i]! == '\\' && i + 1 < n then
          buf := buf.push '\\'
          buf := buf.push cs[i + 1]!
          i := i + 2
        else
          buf := buf.push cs[i]!
          i := i + 1
      if i < n && cs[i]! == '"' then i := i + 1
      buf := buf.push '"'
      acc := buf :: acc
    else
      let mut buf := ""
      while i < n && !isSpace cs[i]! && cs[i]! != '(' && cs[i]! != ')' do
        buf := buf.push cs[i]!
        i := i + 1
      acc := buf :: acc
  return acc.reverse

private def unescapeQuoted (tok : String) : String := Id.run do
  let cs := tok.toList.toArray
  if cs.size < 2 then return ""
  let mut i := 1
  let lim := cs.size - 1
  let mut out := ""
  while i < lim do
    if cs[i]! == '\\' && i + 1 < lim then
      out := out.push cs[i + 1]!
      i := i + 2
    else
      out := out.push cs[i]!
      i := i + 1
  return out

private def parseAtom (tok : String) : Term :=
  if tok.startsWith "\"" && tok.endsWith "\"" && tok.length ≥ 2 then
    .str (unescapeQuoted tok)
  else if tok.startsWith "?" && tok.length > 1 then
    match (tok.drop 1).toNat? with
    | some n => .var n
    | none => .app tok []
  else if tok.startsWith "$" && tok.length > 1 then
    match (tok.drop 1).toNat? with
    | some n => .loc n
    | none => .app tok []
  else if tok.startsWith "@" && tok.length > 1 then
    match (tok.drop 1).toNat? with
    | some n => .name n
    | none => .app tok []
  else if tok.startsWith "#" && tok.length > 1 then
    match (tok.drop 1).toNat? with
    | some n => .fresh n
    | none => .app tok []
  else if tok.startsWith "^" && tok.length > 1 then
    match (tok.drop 1).toNat? with
    | some n => .bvar n
    | none => .app tok []
  else
    match tok.toInt? with
    | some z => .code z
    | none => .app tok []

private partial def parseExpr : List String → Term × List String
  | [] => (.app "" [], [])
  | "(" :: "lam" :: rest =>
      let (body, r1) := parseExpr rest
      match r1 with
      | ")" :: r2 => (.lam body, r2)
      | _ => (.lam body, r1)
  | "(" :: head :: rest =>
      let rec goArgs (acc : List Term) : List String → List Term × List String
        | [] => (acc.reverse, [])
        | ")" :: r => (acc.reverse, r)
        | ts =>
            let (e, r') := parseExpr ts
            goArgs (e :: acc) r'
      let (args, r1) := goArgs [] rest
      (.app head args, r1)
  | tok :: rest => (parseAtom tok, rest)

private def parseSexpr (s : String) : Term :=
  (parseExpr (tokenize s)).1

private def splitPipe (s : String) : String × String :=
  match s.splitOn "|" with
  | [a, b] => (a.trimAscii.toString, b.trimAscii.toString)
  | a :: rest => (a.trimAscii.toString, (String.intercalate "|" rest).trimAscii.toString)
  | [] => ("", "")

private def splitFirstSpace (s : String) : String × String :=
  let s := s.trimAscii.toString
  let cs := s.toList
  let rec go (acc : List Char) : List Char → String × String
    | [] => (String.ofList acc.reverse, "")
    | c :: rest =>
        if c == ' ' || c == '\t' then
          (String.ofList acc.reverse, (String.ofList rest).trimAscii.toString)
        else go (c :: acc) rest
  go [] cs

private def formatLabels (st : State) : String :=
  let strs := st.occs.map fun o =>
    let l := if o.schemaLocals > 0 then o.label else resolveInState st o.label
    termToSexpr l
  let sorted := strs.mergeSort (· ≤ ·)
  "[" ++ String.intercalate ", " sorted ++ "]"

private def parseIdList (s : String) : List OccId :=
  if s == "-" || s.isEmpty then []
  else (s.splitOn ",").filterMap fun part => part.trimAscii.toString.toNat?

def runOracle : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut hst : HOState := emptyHOState
  let mut done := false
  while !done do
    let raw ← stdin.getLine
    if raw.isEmpty then
      done := true
    else
      let line := raw.trimAscii.toString
      if line.isEmpty || line.startsWith "#" then
        pure ()
      else if line == "RESET" then
        hst := emptyHOState
      else if line.startsWith "SET " then
        let rest := (line.drop 4).toString
        for tok in (rest.splitOn " ").filter (!·.isEmpty) do
          match tok.splitOn "=" with
          | ["eta", "1"] => hst := { hst with etaEnabled := true }
          | ["eta", "0"] => hst := { hst with etaEnabled := false }
          | ["pair_eta", "1"] => hst := { hst with pairEtaEnabled := true }
          | ["pair_eta", "0"] => hst := { hst with pairEtaEnabled := false }
          | ["rational", "1"] => hst := { hst with rationalEnabled := true }
          | ["rational", "0"] => hst := { hst with rationalEnabled := false }
          | _ => pure ()
      else if line.startsWith "BUBBLE " then
        let (a, b) := splitPipe (line.drop 7).toString
        let ta := parseSexpr a
        let tb := parseSexpr b
        if ta != tb then
          hst := { hst with eqBubbles := hst.eqBubbles ++ [(ta, tb)] }
      else if line == "CLEAR_BUBBLES" then
        hst := { hst with eqBubbles := [] }
      else if line.startsWith "LEVEL " then
        let rest := (line.drop 6).toString
        match (rest.splitOn " ").filter (!·.isEmpty) with
        | ["var", idxS, lvlS] =>
            let idx := idxS.toNat?.getD 0
            let lvl := lvlS.toNat?.getD 0
            hst := { hst with varLevels := setAssocLevel idx lvl hst.varLevels }
        | ["name", idxS, lvlS] =>
            let idx := idxS.toNat?.getD 0
            let lvl := lvlS.toNat?.getD 0
            hst := { hst with nameLevels := setAssocLevel idx lvl hst.nameLevels }
        | _ => pure ()
      else if line.startsWith "RESOLVE " then
        let termS := (line.drop 8).toString.trimAscii.toString
        let r := hoResolveInState hst (parseSexpr termS)
        stdout.putStrLn s!"RESOLVED {termToSexpr r}"
      else if line.startsWith "FIRE" then
        let mut locals : Nat := 0
        let mut fresh : Nat := 0
        let mut cut : AskCut := .askAfterTells
        let mut budget : Option Nat := none
        let mut localLevels : List Nat := []
        let mut freshLevels : List Nat := []
        for tok in (line.splitOn " ").filter (!·.isEmpty) do
          match tok.splitOn "=" with
          | ["locals", v] => locals := v.toNat?.getD 0
          | ["fresh", v] => fresh := v.toNat?.getD 0
          | ["cut", "before"] => cut := .askBeforeTells
          | ["cut", "after"] => cut := .askAfterTells
          | ["llevels", v] =>
              localLevels := if v.isEmpty then [] else (v.splitOn ",").filterMap (·.trimAscii.toString.toNat?)
          | ["flevels", v] =>
              freshLevels := if v.isEmpty then [] else (v.splitOn ",").filterMap (·.trimAscii.toString.toNat?)
          | ["budget", v] =>
              match v.toInt? with
              | some b => if b ≥ 0 then budget := some b.toNat
              | none => pure ()
          | _ => pure ()
        let mut takes : List (Term × OccId) := []
        let mut reads : List (Term × OccId) := []
        let mut makes : List MakeSpec := []
        let mut tells : List (Term × Term) := []
        let mut apart : List (Term × Term) := []
        let mut hoChecks : List HOCheck := []
        let mut inFire := true
        while inFire do
          let b := (← stdin.getLine).trimAscii.toString
          if b == "END" || b.isEmpty then
            inFire := false
          else
            let (cmd, rest) := splitFirstSpace b
            match cmd with
            | "TAKE" =>
                let (idS, patS) := splitFirstSpace rest
                takes := (parseSexpr patS, idS.toNat?.getD 0) :: takes
            | "READ" =>
                let (idS, patS) := splitFirstSpace rest
                reads := (parseSexpr patS, idS.toNat?.getD 0) :: reads
            | "MAKE" =>
                let (spS, r1) := splitFirstSpace rest
                let (slS, r2) := splitFirstSpace r1
                let (eidS, lblS) := splitFirstSpace r2
                let sp := spS.toNat?.getD 0
                let sl := slS.toNat?.getD 0
                let eid := eidS.toNat?.getD 0
                makes := { label := parseSexpr lblS, id := if eid == 0 then none else some eid, space := sp, schemaLocals := sl } :: makes
            | "TELL" =>
                let (a, b) := splitPipe rest
                tells := (parseSexpr a, parseSexpr b) :: tells
            | "APART" =>
                let (a, b) := splitPipe rest
                apart := (parseSexpr a, parseSexpr b) :: apart
            | "EQ" =>
                let (a, b) := splitPipe rest
                hoChecks := .base (.cEqual (parseSexpr a) (parseSexpr b)) :: hoChecks
            | "DIFF" =>
                let (a, b) := splitPipe rest
                hoChecks := .base (.cDifferent (parseSexpr a) (parseSexpr b)) :: hoChecks
            | "LT" =>
                let (a, b) := splitPipe rest
                hoChecks := .base (.cLess (parseSexpr a) (parseSexpr b)) :: hoChecks
            | "LE" =>
                let (a, b) := splitPipe rest
                hoChecks := .base (.cLessEq (parseSexpr a) (parseSexpr b)) :: hoChecks
            | "ANY" =>
                let (spS, patS) := splitFirstSpace rest
                hoChecks := .base (.cAny (spS.toNat?.getD 0) (parseSexpr patS)) :: hoChecks
            | "NONE" =>
                let (spS, patS) := splitFirstSpace rest
                hoChecks := .base (.cNone (spS.toNat?.getD 0) (parseSexpr patS)) :: hoChecks
            | "COUNT" =>
                let (spS, r1) := splitFirstSpace rest
                let (expS, patS) := splitFirstSpace r1
                hoChecks := .base (.cCount (spS.toNat?.getD 0) (parseSexpr patS) (expS.toNat?.getD 0)) :: hoChecks
            | "COLLECT" =>
                let (spS, r1) := splitFirstSpace rest
                let (idsS, patS) := splitFirstSpace r1
                hoChecks := .base (.cCollect (spS.toNat?.getD 0) (parseSexpr patS) (parseIdList idsS)) :: hoChecks
            | "QUERY" =>
                let (spS, r1) := splitFirstSpace rest
                let (idsS, patS) := splitFirstSpace r1
                hoChecks := .declQuery (spS.toNat?.getD 0) (parseSexpr patS) (parseIdList idsS) :: hoChecks
            | "AGG" =>
                let (spS, r1) := splitFirstSpace rest
                let (akS, r2) := splitFirstSpace r1
                let (saS, r3) := splitFirstSpace r2
                let (expS, patS) := splitFirstSpace r3
                let sarg := saS.toInt?.getD (-1)
                let expv := expS.toInt?.getD 0
                let agg : HOAggKind := match akS with
                  | "SIZE" => .aggSize expv
                  | "SUM" => .aggSum expv
                  | "MIN" => .aggMin expv
                  | _ => .aggMax expv
                hoChecks := .declAgg (spS.toNat?.getD 0) (parseSexpr patS) sarg agg :: hoChecks
            | "AGGBAG" =>
                let (lhs, rhs) := splitPipe rest
                let (spS, patS) := splitFirstSpace lhs
                let bag : List Term :=
                  if rhs == "-" || rhs.isEmpty then []
                  else (rhs.splitOn ";").filterMap fun item =>
                    let s := item.trimAscii.toString
                    if s.isEmpty then none else some (parseSexpr s)
                hoChecks := .declAgg (spS.toNat?.getD 0) (parseSexpr patS) (-1) (.aggBag bag) :: hoChecks
            | "BEST" =>
                let (spS, r1) := splitFirstSpace rest
                let (candS, r2) := splitFirstSpace r1
                let (saS, r3) := splitFirstSpace r2
                let (strictS, patS) := splitFirstSpace r3
                hoChecks := .declBest (spS.toNat?.getD 0) (parseSexpr patS) (candS.toNat?.getD 0)
                              (saS.toInt?.getD (-1)) (strictS.toInt?.getD 0 != 0) :: hoChecks
            | _ => pure ()
        let f : HOFiring := {
          base := {
            locals, fresh,
            takes := takes.reverse, reads := reads.reverse, makes := makes.reverse,
            tells := tells.reverse, apart := apart.reverse, checks := [],
            askCut := cut, budget
          },
          localLevels, freshLevels,
          hoChecks := hoChecks.reverse
        }
        match hoFire hst f with
        | .admitted res =>
            hst := res.nextState
            let st := hst.base
            let madeS :=
              if res.madeIds.isEmpty then "-"
              else String.intercalate "," (res.madeIds.map toString)
            stdout.putStrLn s!"ADMITTED vars={st.nvars} names={st.nnames} occs={st.occs.length} apart={st.apart.length} made={madeS}"
        | .refused r =>
            let rs := match r with
              | .rShapes => "SHAPES"
              | .rFits => "FITS"
              | .rPermissions => "PERMS"
              | .rUnsolvable => "UNSOLVABLE"
              | .rGuard idx => s!"GUARD:{idx}"
            stdout.putStrLn s!"REFUSED reason={rs}"
        | .noVerdict => stdout.putStrLn "NO_VERDICT"
        | .budgetExhausted => stdout.putStrLn "BUDGET"
      else if line.startsWith "STEP" || line.startsWith "OUTCOMES" then
        let isOutcomes := line.startsWith "OUTCOMES"
        let mut disc : StepDiscipline := if isOutcomes then .stepMaximal else .stepOne
        let mut smode : StoreMode := .storeMultiset
        let mut obBudget : Option Nat := none
        let mut obMaxEvals : Option Nat := none
        for tok in (line.splitOn " ").filter (!·.isEmpty) do
          match tok.splitOn "=" with
          | ["disc", "ONE"] => disc := .stepOne
          | ["disc", "ROUND"] => disc := .stepRound
          | ["disc", "SYNCHRONOUS"] => disc := .stepSynchronous
          | ["disc", "BAG"] => disc := .stepBag
          | ["disc", "EVERY"] => disc := .stepEvery
          | ["disc", "MAXIMAL"] => disc := .stepMaximal
          | ["disc", "UNIQUE"] => disc := .stepUnique
          | ["store", "MULTISET"] => smode := .storeMultiset
          | ["store", "SET"] => smode := .storeSet
          | ["budget", v] =>
              obBudget := if v.startsWith "-" then none else v.toNat?
          | ["max_evals", v] =>
              obMaxEvals := if v.startsWith "-" then none else v.toNat?
          | _ => pure ()
        let mut rulesRev : List Rule := []
        let mut ridx : Nat := 0
        let mut inStep := true
        while inStep do
          let b := (← stdin.getLine).trimAscii.toString
          if b == "END" || b.isEmpty then
            inStep := false
          else
            let (cmd, rest) := splitFirstSpace b
            if cmd == "RULE" then
              let (locS, body) := splitFirstSpace rest
              let rloc := locS.toNat?.getD 0
              let (tkS, mkS) := splitPipe body
              let tks := if tkS == "-" then [] else [(0, parseSexpr tkS)]
              let mks := if mkS == "-" then [] else [(0, parseSexpr mkS, 0)]
              rulesRev := { name := s!"r{ridx}", locals := rloc, takes := tks, makes := mks } :: rulesRev
              ridx := ridx + 1
            else if cmd == "RULEX" then
              let rloc := rest.toNat?.getD 0
              let mut rtks : List (SpaceId × Term) := []
              let mut rrds : List (SpaceId × Term) := []
              let mut rmks : List (SpaceId × Term × Nat) := []
              let mut rtls : List (Term × Term) := []
              let mut raps : List (Term × Term) := []
              let mut rchks : List Check := []
              let mut rcut : AskCut := .askAfterTells
              let mut inRule := true
              while inRule do
                let rb := (← stdin.getLine).trimAscii.toString
                if rb == "REND" || rb.isEmpty then
                  inRule := false
                else
                  let (rcmd, rarg) := splitFirstSpace rb
                  match rcmd with
                  | "RTAKE" => rtks := (0, parseSexpr rarg) :: rtks
                  | "RREAD" => rrds := (0, parseSexpr rarg) :: rrds
                  | "RMAKE" => rmks := (0, parseSexpr rarg, 0) :: rmks
                  | "RCUT" => rcut := if rarg == "before" then .askBeforeTells else .askAfterTells
                  | "RTELL" =>
                      let (a, b) := splitPipe rarg
                      rtls := (parseSexpr a, parseSexpr b) :: rtls
                  | "RAPART" =>
                      let (a, b) := splitPipe rarg
                      raps := (parseSexpr a, parseSexpr b) :: raps
                  | "REQ" =>
                      let (a, b) := splitPipe rarg
                      rchks := .cEqual (parseSexpr a) (parseSexpr b) :: rchks
                  | "RDIFF" =>
                      let (a, b) := splitPipe rarg
                      rchks := .cDifferent (parseSexpr a) (parseSexpr b) :: rchks
                  | "RLT" =>
                      let (a, b) := splitPipe rarg
                      rchks := .cLess (parseSexpr a) (parseSexpr b) :: rchks
                  | "RLE" =>
                      let (a, b) := splitPipe rarg
                      rchks := .cLessEq (parseSexpr a) (parseSexpr b) :: rchks
                  | "RNONE" =>
                      let (spS, patS) := splitFirstSpace rarg
                      rchks := .cNone (spS.toNat?.getD 0) (parseSexpr patS) :: rchks
                  | "RANY" =>
                      let (spS, patS) := splitFirstSpace rarg
                      rchks := .cAny (spS.toNat?.getD 0) (parseSexpr patS) :: rchks
                  | "RCOUNT" =>
                      let (spS, r1) := splitFirstSpace rarg
                      let (expS, patS) := splitFirstSpace r1
                      rchks := .cCount (spS.toNat?.getD 0) (parseSexpr patS) (expS.toNat?.getD 0) :: rchks
                  | _ => pure ()
              rulesRev := {
                name := s!"r{ridx}", locals := rloc,
                takes := rtks.reverse, reads := rrds.reverse, makes := rmks.reverse,
                tells := rtls.reverse, apart := raps.reverse, checks := rchks.reverse,
                askCut := rcut
              } :: rulesRev
              ridx := ridx + 1
        if isOutcomes then
          let allowRot := disc == .stepSynchronous
          let (states, fin) := enumerateMaximal allowRot smode obBudget obMaxEvals hst.base rulesRev.reverse
          let outs := (states.map formatLabels).mergeSort (· ≤ ·)
          let joined := String.intercalate "; " outs
          stdout.putStrLn s!"OUTCOMES finished={if fin then 1 else 0} count={outs.length} states=[{joined}]"
        else
          match stepProgram disc smode hst.base rulesRev.reverse with
          | some nxt =>
              hst := { hst with base := nxt }
              stdout.putStrLn s!"STEPPED ok=1 occs={hst.base.occs.length} labels={formatLabels hst.base}"
          | none =>
              stdout.putStrLn s!"STEPPED ok=0 occs={hst.base.occs.length} labels={formatLabels hst.base}"
  stdout.flush

end TCalcSpec.Oracle

def main (args : List String) : IO Unit := do
  if args.contains "--oracle" then
    TCalcSpec.Oracle.runOracle
  else
    TCalcSpec.Oracle.runOracle
