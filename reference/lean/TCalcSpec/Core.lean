/-
  TCalcSpec.Core: Executable, decidable Transform Calculus semantics in Lean 4.

  Executes a term-and-rule fragment of the Transform Calculus:
    - Algebraic terms with APP, CODE (signed 64-bit), STR, generative NAME,
      frame VAR, firing/schema LOCAL, minted FRESH, and de Bruijn LAM / BVAR
    - First-order + Miller higher-order pattern unification with occurs check
    - Disequation entailment (apart / separated / possible)
    - Overflow-declining 64-bit rule arithmetic (evalArith -> ArithResult)
    - Universal-over-all-solutions guards (EQ, DIFF, LT, LE, ANY, NONE, COUNT, COLLECT)
    - AskAfterTells vs AskBeforeTells cuts, born-identity ledger, named spaces, budget
    - All 7 step disciplines (ONE, ROUND, SYNCHRONOUS, BAG, EVERY, MAXIMAL, UNIQUE)
      with paper/Lean snapshot compatibility and MULTISET/SET store modes
-/

import TCalcSpec.JointSearch

namespace TCalcSpec

inductive Term where
  | app   : String → List Term → Term
  | code  : Int → Term
  | str   : String → Term
  | name  : Nat → Term
  | var   : Nat → Term
  | loc   : Nat → Term
  | fresh : Nat → Term
  | bvar  : Nat → Term
  | lam   : Term → Term
  deriving Repr, Inhabited

mutual
def Term.beq : Term → Term → Bool
  | .app f1 a1, .app f2 a2 => f1 == f2 && Term.beqList a1 a2
  | .code a, .code b => a == b
  | .str a, .str b => a == b
  | .name a, .name b => a == b
  | .var a, .var b => a == b
  | .loc a, .loc b => a == b
  | .fresh a, .fresh b => a == b
  | .bvar a, .bvar b => a == b
  | .lam a, .lam b => Term.beq a b
  | _, _ => false

def Term.beqList : List Term → List Term → Bool
  | [], [] => true
  | x :: xs, y :: ys => Term.beq x y && Term.beqList xs ys
  | _, _ => false
end

instance : BEq Term := ⟨Term.beq⟩

partial def termToSexpr : Term → String
  | .app f [] => f
  | .app f args => "(" ++ f ++ " " ++ String.intercalate " " (args.map termToSexpr) ++ ")"
  | .code n => toString n
  | .str s =>
      let esc := s.foldl (fun acc ch =>
        if ch == '"' then acc ++ "\\\""
        else if ch == '\\' then acc ++ "\\\\"
        else acc.push ch) ""
      "\"" ++ esc ++ "\""
  | .name i => s!"@{i}"
  | .var i => s!"?{i}"
  | .loc i => s!"${i}"
  | .fresh i => s!"#{i}"
  | .bvar i => s!"^{i}"
  | .lam b => "(lam " ++ termToSexpr b ++ ")"

mutual
def shiftBVar (delta : Int) (cutoff : Nat) : Term → Term
  | .bvar i => if i >= cutoff then .bvar (Int.toNat (Int.ofNat i + delta)) else .bvar i
  | .lam b => .lam (shiftBVar delta (cutoff + 1) b)
  | .app f args => .app f (shiftBVarList delta cutoff args)
  | t => t

def shiftBVarList (delta : Int) (cutoff : Nat) : List Term → List Term
  | [] => []
  | x :: xs => shiftBVar delta cutoff x :: shiftBVarList delta cutoff xs
end

mutual
def substBVar (idx : Nat) (repl : Term) : Term → Term
  | .bvar i =>
      if i == idx then repl
      else if i > idx then .bvar (i - 1)
      else .bvar i
  | .lam b => .lam (substBVar (idx + 1) (shiftBVar 1 0 repl) b)
  | .app f args => .app f (substBVarList idx repl args)
  | t => t

def substBVarList (idx : Nat) (repl : Term) : List Term → List Term
  | [] => []
  | x :: xs => substBVar idx repl x :: substBVarList idx repl xs
end

def betaApply : Term → List Term → Term
  | .lam body, a :: rest => betaApply (substBVar 0 a body) rest
  | t, [] => t
  | .app f xs, rest => .app f (xs ++ rest)
  | t, rest => .app "@apply" (t :: rest)

def millerSpine (depth : Nat) (args : List Term) : Option (List Nat) :=
  let rec go (seen acc : List Nat) : List Term → Option (List Nat)
    | [] => some acc.reverse
    | .bvar y :: rest =>
        if y < depth && !seen.contains y then go (y :: seen) (y :: acc) rest
        else none
    | _ => none
  if args.isEmpty then none else go [] [] args

partial def millerRename (depth : Nat) (ys : List Nat) (t : Term) : Option Term :=
  let arity := ys.length
  let rec findPos (j : Nat) : List Nat → Option Nat
    | [] => none
    | y :: rest => if y == j then some 0 else (findPos j rest).map (· + 1)
  let rec go (extra : Nat) : Term → Option Term
    | .bvar k =>
        if k < extra then some (.bvar k)
        else
          let i := k - extra
          if i < depth then
            match findPos i ys with
            | some pos => some (.bvar (extra + (arity - 1 - pos)))
            | none => none
          else some (.bvar (k - depth + arity))
    | .lam b => (go (extra + 1) b).map .lam
    | .app f args =>
        let rec mapAll (acc : List Term) : List Term → Option Term
          | [] => some (.app f acc.reverse)
          | x :: xs =>
              match go extra x with
              | none => none
              | some x' => mapAll (x' :: acc) xs
        mapAll [] args
    | other => some other
  let rec wrapLams (n : Nat) (b : Term) : Term :=
    match n with
    | 0 => b
    | k + 1 => wrapLams k (.lam b)
  (go 0 t).map (wrapLams arity)

abbrev SpaceId := Nat
abbrev OccId := Nat

structure OccEntry where
  id           : OccId
  space        : SpaceId
  label        : Term
  schemaLocals : Nat
  deriving Repr, BEq

inductive VarKey where
  | vFrame : Nat → VarKey
  | vLocal : Nat → VarKey
  deriving Repr, DecidableEq, Inhabited

structure State where
  nvars  : Nat := 0
  nnames : Nat := 0
  nextId : OccId := 1
  born   : List OccId := []
  binds  : List (Nat × Term) := []
  apart  : List (Term × Term) := []
  occs   : List OccEntry := []
  rev    : Nat := 0
  deriving Repr, BEq

def emptyState : State := {}

structure Env where
  vbinds : List (VarKey × Term) := []
  fuel   : Option Nat := none
  deriving Repr

abbrev EvalM := ExceptT Unit (StateM Env)

def tick : EvalM Unit := do
  let e ← get
  match e.fuel with
  | none => pure ()
  | some 0 => throw ()
  | some (n + 1) => set { e with fuel := some n }

def lookupVar (k : VarKey) : List (VarKey × Term) → Option Term
  | [] => none
  | (k', v) :: rest => if k == k' then some v else lookupVar k rest

def defaultEvalFuel : Nat := 10000000

def derefFuel : Nat → Term → EvalM Term
  | 0, _ => throw ()
  | k + 1, t => do
      tick
      let e ← get
      match t with
      | .var i =>
          match lookupVar (.vFrame i) e.vbinds with
          | some t' => derefFuel k t'
          | none => pure t
      | .loc i =>
          match lookupVar (.vLocal i) e.vbinds with
          | some t' => derefFuel k t'
          | none => pure t
      | .app "@apply" (fn :: args) =>
          let fn' ← derefFuel k fn
          match fn' with
          | .lam _ => derefFuel k (betaApply fn' args)
          | _ => pure (.app "@apply" (fn' :: args))
      | _ => pure t

def deref (t : Term) : EvalM Term := derefFuel defaultEvalFuel t

partial def resolveEnv (t : Term) : EvalM Term := do
  match (← deref t) with
  | .app f args =>
      let args' ← args.mapM resolveEnv
      if f == "@apply" then
        match args' with
        | fn'@(.lam _) :: rest => pure (betaApply fn' rest)
        | _ => pure (.app f args')
      else pure (.app f args')
  | .lam b => pure (.lam (← resolveEnv b))
  | other => pure other

mutual
def occursVisFuel (key : VarKey) : Nat → Term → StateT (List VarKey) EvalM Bool
  | 0, _ => return true
  | k + 1, t => do
      let e ← (get : EvalM Env)
      match t with
      | .var i =>
          if e.fuel.isSome then (tick : EvalM Unit)
          else
            let vis ← get
            if vis.contains (.vFrame i) then return false
          match lookupVar (.vFrame i) e.vbinds with
          | some t' =>
              let found ← occursVisFuel key k t'
              if !found && !e.fuel.isSome then modify fun s => .vFrame i :: s
              return found
          | none =>
              if key == .vFrame i then return true
              else
                if !e.fuel.isSome then modify fun s => .vFrame i :: s
                return false
      | .loc i =>
          if e.fuel.isSome then (tick : EvalM Unit)
          else
            let vis ← get
            if vis.contains (.vLocal i) then return false
          match lookupVar (.vLocal i) e.vbinds with
          | some t' =>
              let found ← occursVisFuel key k t'
              if !found && !e.fuel.isSome then modify fun s => .vLocal i :: s
              return found
          | none =>
              if key == .vLocal i then return true
              else
                if !e.fuel.isSome then modify fun s => .vLocal i :: s
                return false
      | .app "@apply" (fn :: args) =>
          let fn' ← (deref fn : EvalM Term)
          match fn' with
          | .lam _ => occursVisFuel key k (betaApply fn' args)
          | _ =>
              if (← occursVisFuel key k fn') then return true
              occursVisListFuel key k args
      | .app _ args =>
          if e.fuel.isSome then (tick : EvalM Unit)
          occursVisListFuel key k args
      | .lam b =>
          if e.fuel.isSome then (tick : EvalM Unit)
          occursVisFuel key k b
      | _ =>
          if e.fuel.isSome then (tick : EvalM Unit)
          return false

def occursVisListFuel (key : VarKey) : Nat → List Term → StateT (List VarKey) EvalM Bool
  | _, [] => return false
  | k, a :: rest => do
      if (← occursVisFuel key k a) then return true
      occursVisListFuel key k rest
end

def occursVis (key : VarKey) (t : Term) : StateT (List VarKey) EvalM Bool :=
  occursVisFuel key defaultEvalFuel t

def occurs (key : VarKey) (t : Term) : EvalM Bool := do
  let (b, _) ← (occursVis key t).run []
  return b

def bindFirst (k1 k2 : VarKey) : Bool :=
  match k1, k2 with
  | .vLocal _, .vFrame _ => true
  | .vFrame _, .vLocal _ => false
  | .vLocal a, .vLocal b => a > b
  | .vFrame a, .vFrame b => a > b

mutual
def unifyDepthFuel : Nat → Nat → Term → Term → EvalM Bool
  | 0, _, _, _ => return false
  | k + 1, depth, a, b => do
      let x ← deref a
      let y ← deref b
      if x == y then return true
      match x, y with
      | .app "@apply" (fn :: args), rhs =>
          if depth > 0 then
            let fn' ← deref fn
            match fn', millerSpine depth args with
            | .var i, some ys =>
                let rhs' ← resolveEnv rhs
                if (← occurs (.vFrame i) rhs') then return false
                match millerRename depth ys rhs' with
                | some sol =>
                    modify fun e => { e with vbinds := (.vFrame i, sol) :: e.vbinds }
                    return true
                | none => return false
            | .loc i, some ys =>
                let rhs' ← resolveEnv rhs
                if (← occurs (.vLocal i) rhs') then return false
                match millerRename depth ys rhs' with
                | some sol =>
                    modify fun e => { e with vbinds := (.vLocal i, sol) :: e.vbinds }
                    return true
                | none => return false
            | _, _ => unifyStructuralFuel k depth x y
          else unifyStructuralFuel k depth x y
      | _, .app "@apply" (fn :: args) =>
          if depth > 0 then
            let fn' ← deref fn
            match fn', millerSpine depth args with
            | .var _, some _ => unifyDepthFuel k depth y x
            | .loc _, some _ => unifyDepthFuel k depth y x
            | _, _ => unifyStructuralFuel k depth x y
          else unifyStructuralFuel k depth x y
      | _, _ => unifyStructuralFuel k depth x y

def unifyStructuralFuel (k depth : Nat) (x y : Term) : EvalM Bool := do
  match x, y with
  | .var i, .var j =>
      let k1 := VarKey.vFrame i
      let k2 := VarKey.vFrame j
      if bindFirst k1 k2 then modify fun e => { e with vbinds := (k1, y) :: e.vbinds }
      else modify fun e => { e with vbinds := (k2, x) :: e.vbinds }
      return true
  | .loc i, .loc j =>
      let k1 := VarKey.vLocal i
      let k2 := VarKey.vLocal j
      if bindFirst k1 k2 then modify fun e => { e with vbinds := (k1, y) :: e.vbinds }
      else modify fun e => { e with vbinds := (k2, x) :: e.vbinds }
      return true
  | .loc i, .var _ =>
      modify fun e => { e with vbinds := (.vLocal i, y) :: e.vbinds }
      return true
  | .var _, .loc j =>
      modify fun e => { e with vbinds := (.vLocal j, x) :: e.vbinds }
      return true
  | .var i, t =>
      if (← occurs (.vFrame i) t) then return false
      modify fun e => { e with vbinds := (.vFrame i, t) :: e.vbinds }
      return true
  | t, .var j =>
      if (← occurs (.vFrame j) t) then return false
      modify fun e => { e with vbinds := (.vFrame j, t) :: e.vbinds }
      return true
  | .loc i, t =>
      if (← occurs (.vLocal i) t) then return false
      modify fun e => { e with vbinds := (.vLocal i, t) :: e.vbinds }
      return true
  | t, .loc j =>
      if (← occurs (.vLocal j) t) then return false
      modify fun e => { e with vbinds := (.vLocal j, t) :: e.vbinds }
      return true
  | .lam bx, .lam by_ => unifyDepthFuel k (depth + 1) bx by_
  | .app fx ax, .app fy ay =>
      if fx == fy && ax.length == ay.length then
        unifyListFuel k depth ax ay
      else return false
  | _, _ => return false

def unifyListFuel (k depth : Nat) : List Term → List Term → EvalM Bool
  | [], [] => return true
  | h1 :: t1, h2 :: t2 => do
      if !(← unifyDepthFuel k depth h1 h2) then return false
      unifyListFuel k depth t1 t2
  | _, _ => return false
end

def unifyDepth (depth : Nat) (a b : Term) : EvalM Bool :=
  unifyDepthFuel defaultEvalFuel depth a b

def unify (a b : Term) : EvalM Bool := unifyDepth 0 a b

def unifyPairs : List (Term × Term) → EvalM Bool
  | [] => return true
  | (a, b) :: rest => do
      if !(← unify a b) then return false
      unifyPairs rest

mutual
def sameFuel : Nat → Term → Term → EvalM Bool
  | 0, _, _ => throw ()
  | k + 1, a, b => do
      let x ← deref a
      let y ← deref b
      if x == y then return true
      match x, y with
      | .lam bx, .lam by_ => sameFuel k bx by_
      | .app fx ax, .app fy ay =>
          if fx == fy && ax.length == ay.length then
            sameListFuel k ax ay
          else return false
      | _, _ => return false

def sameListFuel (k : Nat) : List Term → List Term → EvalM Bool
  | [], [] => return true
  | h1 :: t1, h2 :: t2 => do
      if !(← sameFuel k h1 h2) then return false
      sameListFuel k t1 t2
  | _, _ => return false
end

def same (a b : Term) : EvalM Bool := sameFuel defaultEvalFuel a b

def separated (apartList : List (Term × Term)) : EvalM Bool := do
  for (l, r) in apartList do
    if (← same l r) then return false
  return true

def possible (apartList : List (Term × Term)) (a b : Term) : EvalM Bool := do
  let saved := (← get).vbinds
  let ok ← do
    if (← unify a b) then separated apartList else pure false
  modify fun e => { e with vbinds := saved }
  return ok

/-! ## Overflow-Declining Signed 64-Bit Rule Arithmetic -/

def i64Min : Int := -(9223372036854775808 : Int)
def i64Max : Int := (9223372036854775807 : Int)

def inI64Range (z : Int) : Bool :=
  decide (i64Min ≤ z ∧ z ≤ i64Max)

inductive ArithResult where
  | ok       : Int → ArithResult
  | notInt   : ArithResult
  | overflow : ArithResult
  deriving Repr, BEq, DecidableEq

def evalArith (t : Term) : EvalM ArithResult := do
  let evalAtom (x : Term) : EvalM ArithResult := do
    match (← deref x) with
    | .code v => return .ok v
    | _ => return .notInt
  match t with
  | .app "+" [a, b] =>
      match (← evalAtom a), (← evalAtom b) with
      | .ok va, .ok vb =>
          let s := va + vb
          if inI64Range s then return .ok s else return .overflow
      | _, _ => return .notInt
  | _ => evalAtom t

/-! ## Checks, Firings, and Admission / Settlement -/

inductive Tri where
  | triTrue
  | triFalse
  | triUnknown
  deriving Repr, BEq

inductive Check where
  | cEqual     : Term → Term → Check
  | cDifferent : Term → Term → Check
  | cLess      : Term → Term → Check
  | cLessEq    : Term → Term → Check
  | cAny       : SpaceId → Term → Check
  | cNone      : SpaceId → Term → Check
  | cCount     : SpaceId → Term → Nat → Check
  | cCollect   : SpaceId → Term → List OccId → Check
  deriving Repr, BEq

structure MakeSpec where
  label        : Term
  id           : Option OccId := none
  space        : SpaceId := 0
  schemaLocals : Nat := 0
  deriving Repr, BEq

inductive AskCut where
  | askAfterTells
  | askBeforeTells
  deriving Repr, BEq, Inhabited

structure Firing where
  locals : Nat := 0
  fresh  : Nat := 0
  takes  : List (Term × OccId) := []
  reads  : List (Term × OccId) := []
  makes  : List MakeSpec := []
  tells  : List (Term × Term) := []
  apart  : List (Term × Term) := []
  checks : List Check := []
  askCut : AskCut := .askAfterTells
  budget : Option Nat := none
  deriving Repr, BEq

inductive Reason where
  | rShapes
  | rFits
  | rPermissions
  | rUnsolvable
  | rGuard : Nat → Reason
  deriving Repr, BEq

structure StepResult where
  nextState   : State
  madeIds     : List OccId
  localValues : List Term
  firstName   : Nat
  deriving Repr, BEq

inductive Verdict where
  | admitted        : StepResult → Verdict
  | refused         : Reason → Verdict
  | noVerdict
  | budgetExhausted
  deriving Repr, BEq

mutual
def openSchema (base : Nat) : Term → Term
  | .loc i => .loc (base + i)
  | .lam b => .lam (openSchema base b)
  | .app f args => .app f (openSchemaList base args)
  | other => other

def openSchemaList (base : Nat) : List Term → List Term
  | [] => []
  | x :: xs => openSchema base x :: openSchemaList base xs
end

inductive MatchClass where
  | mcDefinite
  | mcImpossible
  | mcPossible
  | mcUndetermined
  deriving Repr, BEq

def classifyOcc (apartList : List (Term × Term)) (scratch : Nat) (pat : Term) (o : OccEntry) : EvalM MatchClass := do
  if o.schemaLocals > 0 then
    let opened := openSchema scratch o.label
    if (← possible apartList pat opened) then return .mcUndetermined else return .mcImpossible
  else if (← same pat o.label) then return .mcDefinite
  else if (← possible apartList pat o.label) then return .mcPossible
  else return .mcImpossible

def sortOccs (xs : List OccId) : List OccId :=
  xs.mergeSort (· ≤ ·)

def uniqOccs (xs : List OccId) : List OccId :=
  let rec go : List OccId → List OccId
    | a :: b :: rest => if a == b then go (b :: rest) else a :: go (b :: rest)
    | other => other
  go (sortOccs xs)

def checkEntailed (st : State) (apartList : List (Term × Term)) (scratch : Nat) : Check → EvalM Tri
  | .cEqual a b => do
      if (← same a b) then return .triTrue else return .triFalse
  | .cDifferent a b => do
      if (← possible apartList a b) then return .triFalse else return .triTrue
  | .cLess a b => do
      match (← evalArith a) with
      | .notInt => return .triFalse
      | .overflow => return .triUnknown
      | .ok va =>
          match (← evalArith b) with
          | .notInt => return .triFalse
          | .overflow => return .triUnknown
          | .ok vb => return (if va < vb then .triTrue else .triFalse)
  | .cLessEq a b => do
      match (← evalArith a) with
      | .notInt => return .triFalse
      | .overflow => return .triUnknown
      | .ok va =>
          match (← evalArith b) with
          | .notInt => return .triFalse
          | .overflow => return .triUnknown
          | .ok vb => return (if va ≤ vb then .triTrue else .triFalse)
  | .cAny sp pat => do
      let occs := st.occs.filter (·.space == sp)
      for o in occs do
        if (← classifyOcc apartList scratch pat o) == .mcDefinite then return .triTrue
      return .triFalse
  | .cNone sp pat => do
      let occs := st.occs.filter (·.space == sp)
      let mut undet := false
      for o in occs do
        match (← classifyOcc apartList scratch pat o) with
        | .mcDefinite | .mcPossible => return .triFalse
        | .mcUndetermined => undet := true
        | .mcImpossible => pure ()
      return (if undet then .triUnknown else .triTrue)
  | .cCount sp pat expected => do
      let occs := st.occs.filter (·.space == sp)
      let mut defCnt := 0
      let mut undet := false
      for o in occs do
        match (← classifyOcc apartList scratch pat o) with
        | .mcPossible => return .triFalse
        | .mcDefinite => defCnt := defCnt + 1
        | .mcUndetermined => undet := true
        | .mcImpossible => pure ()
      if undet then return .triUnknown
      return (if defCnt == expected then .triTrue else .triFalse)
  | .cCollect sp pat seen => do
      let occs := st.occs.filter (·.space == sp)
      let mut acc : List OccId := []
      let mut undet := false
      for o in occs do
        match (← classifyOcc apartList scratch pat o) with
        | .mcPossible => return .triFalse
        | .mcDefinite => acc := o.id :: acc
        | .mcUndetermined => undet := true
        | .mcImpossible => pure ()
      if undet then return .triUnknown
      return (if sortOccs acc == uniqOccs seen then .triTrue else .triFalse)

mutual
def openTerm (st : State) (f : Firing) (baseName : Nat) (maxLoc : Nat) : Term → Option Term
  | .var i => if i < st.nvars then some (.var i) else none
  | .name i => if i < st.nnames then some (.name i) else none
  | .loc i => if i < maxLoc then some (.loc i) else none
  | .fresh i => if i < f.fresh then some (.name (baseName + i)) else none
  | .lam b => (openTerm st f baseName maxLoc b).map .lam
  | .app fn args => (openTermList st f baseName maxLoc args).map (.app fn)
  | other => some other

def openTermList (st : State) (f : Firing) (baseName : Nat) (maxLoc : Nat) : List Term → Option (List Term)
  | [] => some []
  | x :: xs =>
      match openTerm st f baseName maxLoc x, openTermList st f baseName maxLoc xs with
      | some x', some xs' => some (x' :: xs')
      | _, _ => none
end

def openCheck (st : State) (f : Firing) (baseName : Nat) : Check → Option Check
  | .cEqual a b => do pure (.cEqual (← openTerm st f baseName f.locals a) (← openTerm st f baseName f.locals b))
  | .cDifferent a b => do pure (.cDifferent (← openTerm st f baseName f.locals a) (← openTerm st f baseName f.locals b))
  | .cLess a b => do pure (.cLess (← openTerm st f baseName f.locals a) (← openTerm st f baseName f.locals b))
  | .cLessEq a b => do pure (.cLessEq (← openTerm st f baseName f.locals a) (← openTerm st f baseName f.locals b))
  | .cAny sp p => do pure (.cAny sp (← openTerm st f baseName f.locals p))
  | .cNone sp p => do pure (.cNone sp (← openTerm st f baseName f.locals p))
  | .cCount sp p n => do pure (.cCount sp (← openTerm st f baseName f.locals p) n)
  | .cCollect sp p seen => do pure (.cCollect sp (← openTerm st f baseName f.locals p) seen)

partial def hasVar : Term → Bool
  | .var _ => true
  | .lam b => hasVar b
  | .app _ args => args.any hasVar
  | _ => false

partial def hasApply : Term → Bool
  | .app "@apply" _ => true
  | .app _ args => args.any hasApply
  | .lam b => hasApply b
  | _ => false

partial def structurallyApart (a b : Term) : Bool :=
  if a == b || hasApply a || hasApply b then false
  else
    match a, b with
    | .var _, _ | _, .var _ | .loc _, _ | _, .loc _ => false
    | .lam ba, .lam bb => structurallyApart ba bb
    | .app fa xa, .app fb xb =>
        if fa != fb || xa.length != xb.length then true
        else
          let rec loop : List Term → List Term → Bool
            | [], [] => false
            | h1 :: t1, h2 :: t2 => structurallyApart h1 h2 || loop t1 t2
            | _, _ => true
          loop xa xb
    | _, _ => true

def hasDupNat (xs : List Nat) : Bool :=
  let rec go (seen : List Nat) : List Nat → Bool
    | [] => false
    | x :: rest => if seen.contains x then true else go (x :: seen) rest
  go [] xs

mutual
def settleTermAux (finalEnv : Env) (derefPure : Term → Term) (keepLocals : Bool) :
    Nat → Term → StateM (List (Nat × Nat) × Nat) Term
  | rem, .loc i =>
      if keepLocals then return .loc i
      else
        match lookupVar (.vLocal i) finalEnv.vbinds with
        | some t' =>
            match rem with
            | 0 => return .loc i
            | rem' + 1 => settleTermAux finalEnv derefPure false rem' t'
        | none => do
            let (prom, nv) ← get
            match prom.find? (·.1 == i) with
            | some (_, v) => return .var v
            | none =>
                set ((i, nv) :: prom, nv + 1)
                return .var nv
  | rem, .var i =>
      match lookupVar (.vFrame i) finalEnv.vbinds with
      | some t' =>
          match rem with
          | 0 => return .var i
          | rem' + 1 => settleTermAux finalEnv derefPure false rem' t'
      | none => return .var i
  | rem, .lam b => do
      return .lam (← settleTermAux finalEnv derefPure keepLocals rem b)
  | rem, .app fn args => do
      if !keepLocals && fn == "@apply" then
        match args with
        | f0 :: rest =>
            match derefPure f0 with
            | fn'@(.lam _) =>
                match rem with
                | 0 => return .app fn args
                | rem' + 1 => settleTermAux finalEnv derefPure false rem' (betaApply fn' rest)
            | _ =>
                let args' ← settleTermListAux finalEnv derefPure keepLocals rem (f0 :: rest)
                match args' with
                | fn'@(.lam _) :: rest' => return betaApply fn' rest'
                | _ => return .app fn args'
        | [] => return .app fn []
      else
        let args' ← settleTermListAux finalEnv derefPure keepLocals rem args
        if fn == "@apply" then
          match args' with
          | fn'@(.lam _) :: rest => return betaApply fn' rest
          | _ => return .app fn args'
        else return .app fn args'
  | _, other => return other
termination_by rem t => (rem, sizeOf t)

def settleTermListAux (finalEnv : Env) (derefPure : Term → Term) (keepLocals : Bool) :
    Nat → List Term → StateM (List (Nat × Nat) × Nat) (List Term)
  | _, [] => return []
  | rem, x :: xs => do
      let x' ← settleTermAux finalEnv derefPure keepLocals rem x
      let xs' ← settleTermListAux finalEnv derefPure keepLocals rem xs
      return x' :: xs'
termination_by rem xs => (rem, sizeOf xs)
end

def settleTerm (finalEnv : Env) (derefPure : Term → Term) (keepLocals : Bool) (t : Term) :
    StateM (List (Nat × Nat) × Nat) Term :=
  settleTermAux finalEnv derefPure keepLocals (Nat.max defaultEvalFuel finalEnv.vbinds.length) t

def freshAutoIdAux (born : List OccId) : Nat → OccId → OccId
  | 0, n => n
  | k + 1, n => if born.contains n then freshAutoIdAux born k (n + 1) else n

def freshAutoId (born : List OccId) (n : OccId) : OccId :=
  freshAutoIdAux born born.length n

def stepDecide (commit : Bool) (wantLocals : Bool := false) (st : State) (f : Firing) : Verdict :=
  let baseName := st.nnames
  let takeIds0 := f.takes.map Prod.snd
  let explicitIds0 := f.makes.filterMap (·.id)
  if hasDupNat takeIds0 || takeIds0.any (· == 0)
     || hasDupNat explicitIds0 || explicitIds0.any (· == 0) then
    .refused .rShapes
  else
  let openOpt : Option (List (Term × OccId) × List (Term × OccId) × List MakeSpec × List (Term × Term) × List (Term × Term) × List Check) := do
    let otakes ← f.takes.mapM fun ((p, id) : Term × OccId) => do pure (← openTerm st f baseName f.locals p, id)
    let oreads ← f.reads.mapM fun ((p, id) : Term × OccId) => do pure (← openTerm st f baseName f.locals p, id)
    let omakes ← f.makes.mapM fun (m : MakeSpec) => do
      let lim := if m.schemaLocals > 0 then m.schemaLocals else f.locals
      pure { m with label := ← openTerm st f baseName lim m.label }
    let otells ← f.tells.mapM fun ((a, b) : Term × Term) => do pure (← openTerm st f baseName f.locals a, ← openTerm st f baseName f.locals b)
    let oapart ← f.apart.mapM fun ((a, b) : Term × Term) => do pure (← openTerm st f baseName f.locals a, ← openTerm st f baseName f.locals b)
    let ochecks ← f.checks.mapM (openCheck st f baseName)
    pure (otakes, oreads, omakes, otells, oapart, ochecks)
  match openOpt with
  | none => .refused .rShapes
  | some (otakes, oreads, omakes, otells, oapart, ochecks) =>
      let initEnv0 : Env := {
        vbinds := st.binds.map fun (v, t) => (.vFrame v, t)
        fuel := f.budget
      }
      let checkPreApart : EvalM Bool := do
        for (l, r) in oapart do
          if (← same l r) then return true
        return false
      match (checkPreApart.run).run initEnv0 with
      | (.error (), _) => .budgetExhausted
      | (.ok true, _) => .refused .rShapes
      | (.ok false, _) =>
      let takeIds := otakes.map Prod.snd
      let findOcc (id : OccId) : Option OccEntry := st.occs.find? (·.id == id)
      let takeEntries : List (Term × OccEntry) := otakes.filterMap fun (p, id) => (findOcc id).map (p, ·)
      let readEntries : List (Term × OccEntry) := oreads.filterMap fun (p, id) => (findOcc id).map (p, ·)
      let overlap := oreads.any fun (_, id) => takeIds.contains id
      let explicitIds := omakes.filterMap (·.id)
      let makeConflict := explicitIds.any (fun id => st.born.contains id)
      if takeEntries.length != otakes.length
         || readEntries.length != oreads.length
         || overlap || makeConflict then
        .refused .rFits
      else
        let (takePairs, nl1) :=
          takeEntries.foldl (fun (acc, nl) (p, o) =>
            if o.schemaLocals > 0 then ((p, openSchema nl o.label) :: acc, nl + o.schemaLocals)
            else ((p, o.label) :: acc, nl)) ([], f.locals)
        let (readPairs, nextLocal) :=
          readEntries.foldl (fun (acc, nl) (p, o) =>
            if o.schemaLocals > 0 then ((p, openSchema nl o.label) :: acc, nl + o.schemaLocals)
            else ((p, o.label) :: acc, nl)) ([], nl1)
        let usePairs := takePairs.reverse ++ readPairs.reverse
        let allApart := oapart ++ st.apart
        let initEnv : Env := {
          vbinds := st.binds.map fun (v, t) => (.vFrame v, t)
          fuel := f.budget
        }
          let runGuards : EvalM (Option (Option Nat)) := do
            let mut undet := false
            let mut idx := 0
            for c in ochecks do
              match (← checkEntailed st allApart nextLocal c) with
              | .triFalse => return some (some idx)
              | .triUnknown => undet := true
              | .triTrue => pure ()
              idx := idx + 1
            if undet then return some none else return none
          let phaseM : EvalM Verdict := do
            if !(← unifyPairs usePairs) then return .refused .rUnsolvable
            match f.askCut with
            | .askAfterTells =>
                for (a, b) in otells do
                  if !(← unify a b) then return .refused .rUnsolvable
                if !(← separated allApart) then return .refused .rUnsolvable
                match (← runGuards) with
                | some (some idx) => return .refused (.rGuard idx)
                | some none => return .noVerdict
                | none => return .admitted { nextState := st, madeIds := [], localValues := [], firstName := baseName }
            | .askBeforeTells =>
                if !(← separated st.apart) then return .refused .rUnsolvable
                match (← runGuards) with
                | some (some idx) => return .refused (.rGuard idx)
                | some none => return .noVerdict
                | none =>
                    for (a, b) in otells do
                      if !(← unify a b) then return .refused .rUnsolvable
                    if !(← separated allApart) then return .refused .rUnsolvable
                    return .admitted { nextState := st, madeIds := [], localValues := [], firstName := baseName }
          match (phaseM.run).run initEnv with
          | (.error (), _) => .budgetExhausted
          | (.ok (.refused r), _) => .refused r
          | (.ok .noVerdict, _) => .noVerdict
          | (.ok .budgetExhausted, _) => .budgetExhausted
          | (.ok (.admitted res), finalEnv) =>
              if !commit then .admitted res
              else
                let noFuelEnv := { finalEnv with fuel := none }
                let derefPure (t : Term) : Term :=
                  match ((deref t).run).run noFuelEnv with
                  | (.ok t', _) => t'
                  | _ => t
                let settle := settleTerm finalEnv derefPure
                let settleAll : StateM (List (Nat × Nat) × Nat)
                    (List (Nat × Term) × List MakeSpec × List (Term × Term) × List Term) := do
                  let mut newBinds : List (Nat × Term) := []
                  for v in List.range st.nvars do
                    match lookupVar (.vFrame v) finalEnv.vbinds with
                    | some t => newBinds := newBinds ++ [(v, ← settle false t)]
                    | none => pure ()
                  let settledMakes ← omakes.mapM fun m => do
                    pure { m with label := ← settle (m.schemaLocals > 0) m.label }
                  let mut settledApart : List (Term × Term) := []
                  for (l, r) in st.apart ++ oapart do
                    let l' ← settle false l
                    let r' ← settle false r
                    if (hasVar l' || hasVar r') && !structurallyApart l' r' then
                      settledApart := settledApart ++ [(l', r')]
                  let mut locVals : List Term := []
                  if wantLocals then
                    for i in List.range f.locals do
                      locVals := locVals ++ [← settle false (.loc i)]
                  return (newBinds, settledMakes, settledApart, locVals)
                let ((newBinds, settledMakes, settledApart, locVals), (_, nextVar)) :=
                  settleAll.run ([], st.nvars)
                let keptOccs := st.occs.filter fun o => !takeIds.contains o.id
                let (newOccsRev, madeIdsRev, nextId', born') :=
                  settledMakes.foldl (fun (os, mids, nid, brn) m =>
                    let id := match m.id with
                      | some eid => eid
                      | none => freshAutoId (explicitIds0 ++ brn) nid
                    let nid' := if id ≥ nid then id + 1 else nid
                    let entry : OccEntry := { id, space := m.space, label := m.label, schemaLocals := m.schemaLocals }
                    (entry :: os, id :: mids, nid', id :: brn)) ([], [], st.nextId, st.born)
                let nextState : State := {
                  nvars := nextVar
                  nnames := st.nnames + f.fresh
                  nextId := nextId'
                  born := born'
                  binds := newBinds
                  apart := settledApart
                  occs := keptOccs ++ newOccsRev.reverse
                  rev := st.rev + 1
                }
                .admitted { nextState, madeIds := madeIdsRev.reverse, localValues := locVals, firstName := baseName }

def admits (st : State) (f : Firing) : Verdict := stepDecide false false st f
def fire (st : State) (f : Firing) : Verdict := stepDecide true false st f

/-- Snapshot-bag decision rule (`SYNCHRONOUS` / `Bag.AdmitsSnapshot`): allows a firing's
    `reads` to reference an entry-snapshot occurrence that is also in `takes`, keeping all
    port-matching equations in `usePairs` before either ask cut (never in authored `tells`). -/
def stepDecideSnapshot (commit : Bool) (wantLocals : Bool := false) (st : State) (f : Firing) : Verdict :=
  let baseName := st.nnames
  let takeIds0 := f.takes.map Prod.snd
  let explicitIds0 := f.makes.filterMap (·.id)
  if hasDupNat takeIds0 || takeIds0.any (· == 0)
     || hasDupNat explicitIds0 || explicitIds0.any (· == 0) then
    .refused .rShapes
  else
  let openOpt : Option (List (Term × OccId) × List (Term × OccId) × List MakeSpec × List (Term × Term) × List (Term × Term) × List Check) := do
    let otakes ← f.takes.mapM fun ((p, id) : Term × OccId) => do pure (← openTerm st f baseName f.locals p, id)
    let oreads ← f.reads.mapM fun ((p, id) : Term × OccId) => do pure (← openTerm st f baseName f.locals p, id)
    let omakes ← f.makes.mapM fun (m : MakeSpec) => do
      let lim := if m.schemaLocals > 0 then m.schemaLocals else f.locals
      pure { m with label := ← openTerm st f baseName lim m.label }
    let otells ← f.tells.mapM fun ((a, b) : Term × Term) => do pure (← openTerm st f baseName f.locals a, ← openTerm st f baseName f.locals b)
    let oapart ← f.apart.mapM fun ((a, b) : Term × Term) => do pure (← openTerm st f baseName f.locals a, ← openTerm st f baseName f.locals b)
    let ochecks ← f.checks.mapM (openCheck st f baseName)
    pure (otakes, oreads, omakes, otells, oapart, ochecks)
  match openOpt with
  | none => .refused .rShapes
  | some (otakes, oreads, omakes, otells, oapart, ochecks) =>
      let initEnv0 : Env := {
        vbinds := st.binds.map fun (v, t) => (.vFrame v, t)
        fuel := f.budget
      }
      let checkPreApart : EvalM Bool := do
        for (l, r) in oapart do
          if (← same l r) then return true
        return false
      match (checkPreApart.run).run initEnv0 with
      | (.error (), _) => .budgetExhausted
      | (.ok true, _) => .refused .rShapes
      | (.ok false, _) =>
      let takeIds := otakes.map Prod.snd
      let findOcc (id : OccId) : Option OccEntry := st.occs.find? (·.id == id)
      let takeEntries : List (Term × OccEntry) := otakes.filterMap fun (p, id) => (findOcc id).map (p, ·)
      let readEntries : List (Term × OccEntry) := oreads.filterMap fun (p, id) => (findOcc id).map (p, ·)
      let explicitIds := omakes.filterMap (·.id)
      let makeConflict := explicitIds.any (fun id => st.born.contains id)
      if takeEntries.length != otakes.length
         || readEntries.length != oreads.length
         || makeConflict then
        .refused .rFits
      else
        let (takePairs, nl1) :=
          takeEntries.foldl (fun (acc, nl) (p, o) =>
            if o.schemaLocals > 0 then ((p, openSchema nl o.label) :: acc, nl + o.schemaLocals)
            else ((p, o.label) :: acc, nl)) ([], f.locals)
        let (readPairs, nextLocal) :=
          readEntries.foldl (fun (acc, nl) (p, o) =>
            if o.schemaLocals > 0 then ((p, openSchema nl o.label) :: acc, nl + o.schemaLocals)
            else ((p, o.label) :: acc, nl)) ([], nl1)
        let usePairs := takePairs.reverse ++ readPairs.reverse
        let allApart := oapart ++ st.apart
        let initEnv : Env := {
          vbinds := st.binds.map fun (v, t) => (.vFrame v, t)
          fuel := f.budget
        }
        let runGuards : EvalM (Option (Option Nat)) := do
          let mut undet := false
          let mut idx := 0
          for c in ochecks do
            match (← checkEntailed st allApart nextLocal c) with
            | .triFalse => return some (some idx)
            | .triUnknown => undet := true
            | .triTrue => pure ()
            idx := idx + 1
          if undet then return some none else return none
        let phaseM : EvalM Verdict := do
          if !(← unifyPairs usePairs) then return .refused .rUnsolvable
          match f.askCut with
          | .askAfterTells =>
              for (a, b) in otells do
                if !(← unify a b) then return .refused .rUnsolvable
              if !(← separated allApart) then return .refused .rUnsolvable
              match (← runGuards) with
              | some (some idx) => return .refused (.rGuard idx)
              | some none => return .noVerdict
              | none => return .admitted { nextState := st, madeIds := [], localValues := [], firstName := baseName }
          | .askBeforeTells =>
              if !(← separated st.apart) then return .refused .rUnsolvable
              match (← runGuards) with
              | some (some idx) => return .refused (.rGuard idx)
              | some none => return .noVerdict
              | none =>
                  for (a, b) in otells do
                    if !(← unify a b) then return .refused .rUnsolvable
                  if !(← separated allApart) then return .refused .rUnsolvable
                  return .admitted { nextState := st, madeIds := [], localValues := [], firstName := baseName }
        match (phaseM.run).run initEnv with
        | (.error (), _) => .budgetExhausted
        | (.ok (.refused r), _) => .refused r
        | (.ok .noVerdict, _) => .noVerdict
        | (.ok .budgetExhausted, _) => .budgetExhausted
        | (.ok (.admitted res), finalEnv) =>
            if !commit then .admitted res
            else
              let noFuelEnv := { finalEnv with fuel := none }
              let derefPure (t : Term) : Term :=
                match ((deref t).run).run noFuelEnv with
                | (.ok t', _) => t'
                | _ => t
              let settle := settleTerm finalEnv derefPure
              let settleAll : StateM (List (Nat × Nat) × Nat)
                  (List (Nat × Term) × List MakeSpec × List (Term × Term) × List Term) := do
                let mut newBinds : List (Nat × Term) := []
                for v in List.range st.nvars do
                  match lookupVar (.vFrame v) finalEnv.vbinds with
                  | some t => newBinds := newBinds ++ [(v, ← settle false t)]
                  | none => pure ()
                let settledMakes ← omakes.mapM fun m => do
                  pure { m with label := ← settle (m.schemaLocals > 0) m.label }
                let mut settledApart : List (Term × Term) := []
                for (l, r) in st.apart ++ oapart do
                  let l' ← settle false l
                  let r' ← settle false r
                  if (hasVar l' || hasVar r') && !structurallyApart l' r' then
                    settledApart := settledApart ++ [(l', r')]
                let mut locVals : List Term := []
                if wantLocals then
                  for i in List.range f.locals do
                    locVals := locVals ++ [← settle false (.loc i)]
                return (newBinds, settledMakes, settledApart, locVals)
              let ((newBinds, settledMakes, settledApart, locVals), (_, nextVar)) :=
                settleAll.run ([], st.nvars)
              let keptOccs := st.occs.filter fun o => !takeIds.contains o.id
              let (newOccsRev, madeIdsRev, nextId', born') :=
                settledMakes.foldl (fun (os, mids, nid, brn) m =>
                  let id := match m.id with
                    | some eid => eid
                    | none => freshAutoId (explicitIds0 ++ brn) nid
                  let nid' := if id ≥ nid then id + 1 else nid
                  let entry : OccEntry := { id, space := m.space, label := m.label, schemaLocals := m.schemaLocals }
                  (entry :: os, id :: mids, nid', id :: brn)) ([], [], st.nextId, st.born)
              let nextState : State := {
                nvars := nextVar
                nnames := st.nnames + f.fresh
                nextId := nextId'
                born := born'
                binds := newBinds
                apart := settledApart
                occs := keptOccs ++ newOccsRev.reverse
                rev := st.rev + 1
              }
              .admitted { nextState, madeIds := madeIdsRev.reverse, localValues := locVals, firstName := baseName }

mutual
private theorem openTerm_eq_of_fresh (st : State) {f1 f2 : Firing} (hfr : f1.fresh = f2.fresh)
    (bn ml : Nat) : ∀ t, openTerm st f1 bn ml t = openTerm st f2 bn ml t
  | .var _ | .name _ | .loc _ | .code _ | .str _ | .bvar _ => rfl
  | .fresh _ => by simp only [openTerm, hfr]
  | .lam b => by simp only [openTerm, openTerm_eq_of_fresh st hfr bn ml b]
  | .app fn args => by simp only [openTerm, openTermList_eq_of_fresh st hfr bn ml args]

private theorem openTermList_eq_of_fresh (st : State) {f1 f2 : Firing} (hfr : f1.fresh = f2.fresh)
    (bn ml : Nat) : ∀ ts, openTermList st f1 bn ml ts = openTermList st f2 bn ml ts
  | [] => rfl
  | x :: xs => by
      simp only [openTermList, openTerm_eq_of_fresh st hfr bn ml x,
        openTermList_eq_of_fresh st hfr bn ml xs]
end

private theorem openCheck_eq_of_fresh_locals (st : State) {f1 f2 : Firing}
    (hfr : f1.fresh = f2.fresh) (hloc : f1.locals = f2.locals) (bn : Nat) :
    ∀ ch, openCheck st f1 bn ch = openCheck st f2 bn ch
  | .cEqual a b => by simp only [openCheck, hloc, openTerm_eq_of_fresh st hfr]
  | .cDifferent a b => by simp only [openCheck, hloc, openTerm_eq_of_fresh st hfr]
  | .cLess a b => by simp only [openCheck, hloc, openTerm_eq_of_fresh st hfr]
  | .cLessEq a b => by simp only [openCheck, hloc, openTerm_eq_of_fresh st hfr]
  | .cAny sp p => by simp only [openCheck, hloc, openTerm_eq_of_fresh st hfr]
  | .cNone sp p => by simp only [openCheck, hloc, openTerm_eq_of_fresh st hfr]
  | .cCount sp p n => by simp only [openCheck, hloc, openTerm_eq_of_fresh st hfr]
  | .cCollect sp p seen => by simp only [openCheck, hloc, openTerm_eq_of_fresh st hfr]

/-- Mirror of `Bag.beforeTells_iff_of_no_tells`: when a synchronous snapshot firing has no
    authored tells and no disequations, `askBeforeTells` and `askAfterTells` agree identically
    because snapshot-read matching equations stay in `usePairs` before either ask cut. -/
theorem stepDecideSnapshot_beforeTells_eq_afterTells_of_nil_tells
    (commit wantLocals : Bool) (st : State) (f : Firing)
    (htells : f.tells = []) (hapart : f.apart = []) (hstap : st.apart = []) :
    stepDecideSnapshot commit wantLocals st { f with askCut := .askBeforeTells } =
      stepDecideSnapshot commit wantLocals st { f with askCut := .askAfterTells } := by
  rcases f with ⟨loc, fr, tks, rds, mks, tls, aps, chks, cut, bud⟩
  dsimp only at htells hapart
  subst htells; subst hapart
  have hot : ∀ t bn ml,
      openTerm st ⟨loc, fr, tks, rds, mks, [], [], chks, .askBeforeTells, bud⟩ bn ml t =
      openTerm st ⟨loc, fr, tks, rds, mks, [], [], chks, .askAfterTells, bud⟩ bn ml t :=
    fun t bn ml => openTerm_eq_of_fresh st
      (f1 := ⟨loc, fr, tks, rds, mks, [], [], chks, .askBeforeTells, bud⟩)
      (f2 := ⟨loc, fr, tks, rds, mks, [], [], chks, .askAfterTells, bud⟩) rfl bn ml t
  have hoc :
      openCheck st ⟨loc, fr, tks, rds, mks, [], [], chks, .askBeforeTells, bud⟩ st.nnames =
      openCheck st ⟨loc, fr, tks, rds, mks, [], [], chks, .askAfterTells, bud⟩ st.nnames :=
    funext fun ch => openCheck_eq_of_fresh_locals st
      (f1 := ⟨loc, fr, tks, rds, mks, [], [], chks, .askBeforeTells, bud⟩)
      (f2 := ⟨loc, fr, tks, rds, mks, [], [], chks, .askAfterTells, bud⟩) rfl rfl st.nnames ch
  have hphase : ∀ (usePairs : List (Term × Term)) (runGuards : EvalM (Option (Option Nat))),
      (do
        if !(← unifyPairs usePairs) then return Verdict.refused Reason.rUnsolvable
        if !(← separated []) then return Verdict.refused Reason.rUnsolvable
        match (← runGuards) with
        | some (some idx) => return Verdict.refused (Reason.rGuard idx)
        | some none => return Verdict.noVerdict
        | none =>
            for (a, b) in ([] : List (Term × Term)) do
              if !(← unify a b) then return Verdict.refused Reason.rUnsolvable
            if !(← separated []) then return Verdict.refused Reason.rUnsolvable
            return Verdict.admitted { nextState := st, madeIds := [], localValues := [], firstName := st.nnames } : EvalM Verdict) =
      (do
        if !(← unifyPairs usePairs) then return Verdict.refused Reason.rUnsolvable
        for (a, b) in ([] : List (Term × Term)) do
          if !(← unify a b) then return Verdict.refused Reason.rUnsolvable
        if !(← separated []) then return Verdict.refused Reason.rUnsolvable
        match (← runGuards) with
        | some (some idx) => return Verdict.refused (Reason.rGuard idx)
        | some none => return Verdict.noVerdict
        | none => return Verdict.admitted { nextState := st, madeIds := [], localValues := [], firstName := st.nnames } : EvalM Verdict) := by
    intro usePairs runGuards
    simp only [separated, List.forIn_nil, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold stepDecideSnapshot
  simp only [hot, hoc, hstap]
  by_cases hbad : ((hasDupNat (tks.map Prod.snd) || (tks.map Prod.snd).any (· == 0) ||
      hasDupNat (mks.filterMap (·.id)) || (mks.filterMap (·.id)).any (· == 0)) = true)
  · simp only [hbad, ↓reduceIte]
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
    cases hopen : (do
      let otakes ← tks.mapM fun ((p, id) : Term × OccId) => do
        pure (← openTerm st ⟨loc, fr, tks, rds, mks, [], [], chks, .askAfterTells, bud⟩ st.nnames loc p, id)
      let oreads ← rds.mapM fun ((p, id) : Term × OccId) => do
        pure (← openTerm st ⟨loc, fr, tks, rds, mks, [], [], chks, .askAfterTells, bud⟩ st.nnames loc p, id)
      let omakes ← mks.mapM fun (m : MakeSpec) => do
        let lim := if m.schemaLocals > 0 then m.schemaLocals else loc
        pure { m with label := ← openTerm st ⟨loc, fr, tks, rds, mks, [], [], chks, .askAfterTells, bud⟩ st.nnames lim m.label }
      let otells ← ([] : List (Term × Term)).mapM fun ((a, b) : Term × Term) => do
        pure (← openTerm st ⟨loc, fr, tks, rds, mks, [], [], chks, .askAfterTells, bud⟩ st.nnames loc a,
              ← openTerm st ⟨loc, fr, tks, rds, mks, [], [], chks, .askAfterTells, bud⟩ st.nnames loc b)
      let oapart ← ([] : List (Term × Term)).mapM fun ((a, b) : Term × Term) => do
        pure (← openTerm st ⟨loc, fr, tks, rds, mks, [], [], chks, .askAfterTells, bud⟩ st.nnames loc a,
              ← openTerm st ⟨loc, fr, tks, rds, mks, [], [], chks, .askAfterTells, bud⟩ st.nnames loc b)
      let ochecks ← chks.mapM (openCheck st ⟨loc, fr, tks, rds, mks, [], [], chks, .askAfterTells, bud⟩ st.nnames)
      pure (otakes, oreads, omakes, otells, oapart, ochecks) : Option _) with
    | none => rfl
    | some tup =>
        rcases tup with ⟨otakes, oreads, omakes, otells, oapart, ochecks⟩
        have hnil : otells = [] ∧ oapart = [] := by
          simp only [List.mapM_nil, pure, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq,
            Prod.mk.injEq] at hopen
          rcases hopen with ⟨_, _, _, _, _, _, _, rfl, _, rfl, _, _, _, _, _, htl, hap, _⟩
          exact ⟨htl.symm, hap.symm⟩
        rcases hnil with ⟨rfl, rfl⟩
        simp only [List.nil_append, hphase]

#print axioms stepDecideSnapshot_beforeTells_eq_afterTells_of_nil_tells

def isAdmitted : Verdict → Bool
  | .admitted _ => true
  | _ => false

def resolveInState (st : State) (t : Term) : Term :=
  let env : Env := { vbinds := st.binds.map fun (v, x) => (.vFrame v, x), fuel := none }
  match ((resolveEnv t).run).run env with
  | (.ok t', _) => t'
  | _ => t

/-! ## Rules, Canonical Match Enumeration, and All 7 Paper/Lean Step Disciplines -/

structure Rule where
  name   : String := ""
  locals : Nat := 0
  fresh  : Nat := 0
  takes  : List (SpaceId × Term) := []
  reads  : List (SpaceId × Term) := []
  makes  : List (SpaceId × Term × Nat) := []
  tells  : List (Term × Term) := []
  apart  : List (Term × Term) := []
  checks : List Check := []
  askCut : AskCut := .askAfterTells
  deriving Repr, BEq, Inhabited

def instantiateRule (r : Rule) (tids rids : List OccId) : Firing :=
  { locals := r.locals
    fresh := r.fresh
    takes := (r.takes.zip tids).map fun ((_, p), id) => (p, id)
    reads := (r.reads.zip rids).map fun ((_, p), id) => (p, id)
    makes := r.makes.map fun (sp, l, sl) => { label := l, id := none, space := sp, schemaLocals := sl }
    tells := r.tells
    apart := r.apart
    checks := r.checks
    askCut := r.askCut }

def ruleCandidateFirings (ignoreGuards : Bool) (st : State) (r : Rule) :
    List (List OccId × List OccId) :=
  let occsIn (sp : SpaceId) := st.occs.filter (·.space == sp)
  let rec chooseTakes (used acc : List OccId) : List (SpaceId × Term) → List (List OccId)
    | [] => [acc.reverse]
    | (sp, _) :: rest =>
        (occsIn sp).flatMap fun o =>
          if used.contains o.id then []
          else chooseTakes (o.id :: used) (o.id :: acc) rest
  let rec chooseReads (taken acc : List OccId) : List (SpaceId × Term) → List (List OccId)
    | [] => [acc.reverse]
    | (sp, _) :: rest =>
        (occsIn sp).flatMap fun o =>
          if taken.contains o.id then []
          else chooseReads taken (o.id :: acc) rest
  (chooseTakes [] [] r.takes).flatMap fun tids =>
    (chooseReads tids [] r.reads).filterMap fun rids =>
      let f := instantiateRule r tids rids
      let fTry := if ignoreGuards then { f with checks := [] } else f
      if isAdmitted (admits st fTry) then some (tids, rids) else none

abbrev MatchKey := Nat × Rule × List OccId × List OccId

def listNatLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: ta, b :: tb => if a != b then a < b else listNatLe ta tb

def matchKeyLe (m1 m2 : MatchKey) : Bool :=
  let (i1, _, t1, r1) := m1
  let (i2, _, t2, r2) := m2
  if i1 != i2 then i1 < i2
  else if t1 != t2 then listNatLe t1 t2
  else listNatLe r1 r2

def enumerateProgramMatches (ignoreGuards : Bool) (st : State) (rules : List Rule) : List MatchKey :=
  let indexed := rules.zipIdx
  let raw := indexed.flatMap fun (r, idx) =>
    (ruleCandidateFirings ignoreGuards st r).map fun (tids, rids) => (idx, r, tids, rids)
  raw.mergeSort matchKeyLe

partial def shiftTerm (keepLocals : Bool) (locOff freshOff : Nat) : Term → Term
  | .loc i => if keepLocals then .loc i else .loc (i + locOff)
  | .fresh i => .fresh (i + freshOff)
  | .lam b => .lam (shiftTerm keepLocals locOff freshOff b)
  | .app f args => .app f (args.map (shiftTerm keepLocals locOff freshOff))
  | other => other

def shiftCheck (locOff freshOff : Nat) : Check → Check
  | .cEqual a b => .cEqual (shiftTerm false locOff freshOff a) (shiftTerm false locOff freshOff b)
  | .cDifferent a b => .cDifferent (shiftTerm false locOff freshOff a) (shiftTerm false locOff freshOff b)
  | .cLess a b => .cLess (shiftTerm false locOff freshOff a) (shiftTerm false locOff freshOff b)
  | .cLessEq a b => .cLessEq (shiftTerm false locOff freshOff a) (shiftTerm false locOff freshOff b)
  | .cAny sp p => .cAny sp (shiftTerm false locOff freshOff p)
  | .cNone sp p => .cNone sp (shiftTerm false locOff freshOff p)
  | .cCount sp p n => .cCount sp (shiftTerm false locOff freshOff p) n
  | .cCollect sp p seen => .cCollect sp (shiftTerm false locOff freshOff p) seen

partial def instSettledTerm (keepLocals : Bool) (locals : List Term) (baseName : Nat) : Term → Term
  | .loc i => if keepLocals then .loc i else locals.getD i (.loc i)
  | .fresh i => .name (baseName + i)
  | .lam b => .lam (instSettledTerm keepLocals locals baseName b)
  | .app f args => .app f (args.map (instSettledTerm keepLocals locals baseName))
  | other => other

def tryBagFiringVerdict (allowReadOfTaken commit : Bool) (budget : Option Nat := none)
    (st : State) (chosen : List MatchKey) : Verdict := Id.run do
  if chosen.isEmpty then return .refused .rShapes
  let totLocals := chosen.foldl (fun acc (_, r, _, _) => acc + r.locals) 0
  let totFresh := chosen.foldl (fun acc (_, r, _, _) => acc + r.fresh) 0
  let allBefore := chosen.all (fun (_, r, _, _) => r.askCut == .askBeforeTells)
  let mut seenTakes : List OccId := []
  let mut takesRev : List (Term × OccId) := []
  let mut locOff := 0
  let mut freshOff := 0
  for (_, r, tids, _) in chosen do
    for ((_, pat), id) in r.takes.zip tids do
      if seenTakes.contains id then return .refused .rFits
      seenTakes := id :: seenTakes
      takesRev := (shiftTerm false locOff freshOff pat, id) :: takesRev
    locOff := locOff + r.locals
    freshOff := freshOff + r.fresh
  let mut readsRev : List (Term × OccId) := []
  let mut makesRev : List MakeSpec := []
  let mut tellsRev : List (Term × Term) := []
  let mut apartRev : List (Term × Term) := []
  let mut checksRev : List Check := []
  locOff := 0
  freshOff := 0
  for (_, r, _, rids) in chosen do
    for ((_, pat), id) in r.reads.zip rids do
      let spat := shiftTerm false locOff freshOff pat
      if seenTakes.contains id && !allowReadOfTaken then return .refused .rFits
      readsRev := (spat, id) :: readsRev
    for (sp, l, sl) in r.makes do
      makesRev := { label := shiftTerm (sl > 0) locOff freshOff l, id := none, space := sp, schemaLocals := sl } :: makesRev
    for (a, b) in r.tells do
      tellsRev := (shiftTerm false locOff freshOff a, shiftTerm false locOff freshOff b) :: tellsRev
    for (a, b) in r.apart do
      apartRev := (shiftTerm false locOff freshOff a, shiftTerm false locOff freshOff b) :: apartRev
    for c in r.checks do
      checksRev := shiftCheck locOff freshOff c :: checksRev
    locOff := locOff + r.locals
    freshOff := freshOff + r.fresh
  let f : Firing := {
    locals := totLocals
    fresh := totFresh
    takes := takesRev.reverse
    reads := readsRev.reverse
    makes := makesRev.reverse
    tells := tellsRev.reverse
    apart := apartRev.reverse
    checks := checksRev.reverse
    askCut := if allBefore then .askBeforeTells else .askAfterTells
    budget := budget
  }
  if allowReadOfTaken then
    return stepDecideSnapshot commit false st f
  else
    return stepDecide commit false st f

def tryBagFiring (allowReadOfTaken commit : Bool) (st : State) (chosen : List MatchKey) : Option State :=
  match tryBagFiringVerdict allowReadOfTaken commit none st chosen with
  | .admitted res => some res.nextState
  | _ => none

def jointPortsFit (allowReadOfTaken : Bool) (ma mb : MatchKey) : Bool :=
  let (_, _, takesA, readsA) := ma
  let (_, _, takesB, readsB) := mb
  !(takesA.any fun id => takesB.contains id || (!allowReadOfTaken && readsB.contains id)) &&
    (allowReadOfTaken || !(takesB.any fun id => readsA.contains id))

def compatiblePair (st : State) (ma mb : MatchKey) : Bool :=
  let (_, ra, tidsA, ridsA) := ma
  let (_, rb, tidsB, ridsB) := mb
  if !jointPortsFit false ma mb then false
  else
    let lo := ra.locals
    let fo := ra.fresh
    let shB := shiftTerm false lo fo
    let fCut : Firing := {
      locals := ra.locals + rb.locals
      fresh := ra.fresh + rb.fresh
      reads :=
        (ra.takes.zip tidsA).map (fun ((_, p), id) => (p, id))
        ++ (ra.reads.zip ridsA).map (fun ((_, p), id) => (p, id))
        ++ (rb.takes.zip tidsB).map (fun ((_, p), id) => (shB p, id))
        ++ (rb.reads.zip ridsB).map (fun ((_, p), id) => (shB p, id))
      tells := ra.tells ++ rb.tells.map (fun (a, b) => (shB a, shB b))
      apart := ra.apart ++ rb.apart.map (fun (a, b) => (shB a, shB b))
    }
    match stepDecide true true st fCut with
    | .admitted rCut =>
        let pairSt := rCut.nextState
        let locA := rCut.localValues.take ra.locals
        let locB := rCut.localValues.drop ra.locals
        let nameA := rCut.firstName
        let nameB := rCut.firstName + ra.fresh
        let guardIgnoresTerm (pat writeLbl : Term) (writeSl : Nat) : Bool :=
          let fDiff : Firing := { locals := writeSl, checks := [.cDifferent pat writeLbl] }
          isAdmitted (admits pairSt fDiff)
        let checksIgnore (ra' : Rule) (la : List Term) (na : Nat) (rb' : Rule) (tb : List OccId) (lb : List Term) (nb : Nat) : Bool :=
          ra'.checks.all fun chk =>
            match chk with
            | .cNone sp p | .cCount sp p _ | .cAny sp p | .cCollect sp p _ =>
                let pat := instSettledTerm false la na p
                let takesOk := tb.all fun id =>
                  match st.occs.find? (·.id == id) with
                  | none => false
                  | some o => if o.space != sp then true else guardIgnoresTerm pat o.label o.schemaLocals
                let makesOk := rb'.makes.all fun (msp, mlbl, msl) =>
                  if msp != sp then true
                  else
                    let lbl := instSettledTerm (msl > 0) lb nb mlbl
                    guardIgnoresTerm pat lbl msl
                takesOk && makesOk
            | .cEqual _ _ | .cDifferent _ _ | .cLess _ _ | .cLessEq _ _ => true
        checksIgnore ra locA nameA rb tidsB locB nameB
        && checksIgnore rb locB nameB ra tidsA locA nameA
    | _ => false

inductive StepDiscipline where
  | stepOne
  | stepRound
  | stepSynchronous
  | stepBag
  | stepEvery
  | stepMaximal
  | stepUnique
  deriving Repr, BEq

inductive StoreMode where
  | storeMultiset
  | storeSet
  deriving Repr, BEq

def dedupSetState (st : State) : State := Id.run do
  let mut seen : List (SpaceId × Nat × Term) := []
  let mut keepRev : List OccEntry := []
  for o in st.occs do
    let lbl := if o.schemaLocals > 0 then o.label else resolveInState st o.label
    let k := (o.space, o.schemaLocals, lbl)
    if !seen.contains k then
      seen := k :: seen
      keepRev := o :: keepRev
  return { st with occs := keepRev.reverse }

def stepMaximalOrSync (allowReadOfTaken : Bool) (st : State) (rules : List Rule) : Option State := Id.run do
  let allStruct := (enumerateProgramMatches true st rules).toArray
  let n := allStruct.size
  if n == 0 then return none
  let mut indiv := Array.replicate n false
  for i in [:n] do
    indiv := indiv.set! i ((tryBagFiring false false st [allStruct[i]!]).isSome)
  let mut inWave := Array.replicate n false
  let mut wave : List MatchKey := []
  for i in [:n] do
    if indiv[i]! then
      let cand := wave ++ [allStruct[i]!]
      if (tryBagFiring allowReadOfTaken false st cand).isSome then
        inWave := inWave.set! i true
        wave := cand
  if !wave.isEmpty then
    let mut changed := true
    while changed do
      changed := false
      for i in [:n] do
        if !inWave[i]! then
          let cand := wave ++ [allStruct[i]!]
          if (tryBagFiring allowReadOfTaken false st cand).isSome then
            inWave := inWave.set! i true
            wave := cand
            changed := true
  let remaining := (List.range n).filterMap fun i =>
    if inWave[i]! then none else some allStruct[i]!
  let admits := fun chosen => (tryBagFiring allowReadOfTaken false st chosen).isSome
  match JointSearch.first (jointPortsFit allowReadOfTaken) admits wave remaining with
  | none => return none
  | some extension => return tryBagFiring allowReadOfTaken true st (wave ++ extension)

/-- Enumerate ALL incomparable inclusion-maximal admitted successor states using
    `JointSearch.allMaximalBudgeted` (sound, maximal, antichain, and complete when `finished = true`). -/
def enumerateMaximal (allowReadOfTaken : Bool) (storeMode : StoreMode)
    (budget : Option Nat := none) (maxEvals : Option Nat := none)
    (st : State) (rules : List Rule) : List State × Bool := Id.run do
  let finalize (s : State) := match storeMode with | .storeSet => dedupSetState s | .storeMultiset => s
  let allStruct := (enumerateProgramMatches true st rules).toArray
  let n := allStruct.size
  if n == 0 then return ([], true)
  let cands := List.range n
  let fits (i j : Nat) : Bool := jointPortsFit allowReadOfTaken allStruct[i]! allStruct[j]!
  let eval (idxs : List Nat) : JointSearch.EvalVerdict :=
    let ms := idxs.map fun i => allStruct[i]!
    match tryBagFiringVerdict allowReadOfTaken false budget st ms with
    | .admitted _ => .admitted
    | .budgetExhausted => .budgetExhausted
    | _ => .refused
  let (groups, fin0) := JointSearch.allMaximalBudgeted fits eval cands maxEvals
  let mut fin := fin0
  let mut outRev : List State := []
  for grp in groups do
    let ms := grp.map fun i => allStruct[i]!
    match tryBagFiringVerdict allowReadOfTaken true budget st ms with
    | .admitted res => outRev := finalize res.nextState :: outRev
    | .budgetExhausted => fin := false
    | _ => pure ()
  return (outRev.reverse, fin)

partial def tryEveryRules (st : State) : List MatchKey → Option State
  | [] => none
  | rest@((ridx, _, _, _) :: _) =>
      let (grp, after) := rest.partition (fun (i, _, _, _) => i == ridx)
      match tryBagFiring false true st grp with
      | some nxt => some nxt
      | none => tryEveryRules st after

def stepProgram (disc : StepDiscipline) (storeMode : StoreMode) (st : State) (rules : List Rule) : Option State :=
  let finalize (s : State) := match storeMode with | .storeSet => dedupSetState s | .storeMultiset => s
  let resOpt :=
    match disc with
    | .stepMaximal => stepMaximalOrSync false st rules
    | .stepSynchronous => stepMaximalOrSync true st rules
    | _ =>
        let all := enumerateProgramMatches false st rules
        match disc, all with
        | _, [] => none
        | .stepOne, m0 :: _ => tryBagFiring false true st [m0]
        | .stepUnique, [m0] => tryBagFiring false true st [m0]
        | .stepUnique, _ => none
        | .stepRound, _ =>
            let wave := all.foldl (fun (acc : List MatchKey) cand =>
              if acc.all (fun w => compatiblePair st w cand)
                 && (tryBagFiring false false st (acc ++ [cand])).isSome
              then acc ++ [cand] else acc) []
            tryBagFiring false true st wave
        | .stepBag, _ =>
            let wave := all.foldl (fun (acc : List MatchKey) cand =>
              if (tryBagFiring false false st (acc ++ [cand])).isSome
              then acc ++ [cand] else acc) []
            tryBagFiring false true st wave
        | .stepEvery, _ => tryEveryRules st all
        | .stepMaximal, _ | .stepSynchronous, _ => none
  resOpt.map finalize

end TCalcSpec
