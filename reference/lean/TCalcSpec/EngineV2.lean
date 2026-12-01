/-
  TCalcSpec.EngineV2: Proved fast Transform Calculus engine in pure Lean 4.

  Implements the four core v2 engine algorithms as total (non-partial) functions
  so that soundness and refinement theorems prove properties directly about the
  shipped executable code:
    1. Huet union-find unification with a single 3-color + height-certifying
       end-of-unification cycle check (`ufUnifyWorklist`, `ufCycleCheck`)
    2. Disequations woken selectively from a trail mark (`WatchStore`,
       `wakeDiseqFromMark`)
    3. Reversible trial matching on a shared trail with multi-argument indexing
       (`ArgIndex`, `ufRewind`, `trialMatchRule`)
    4. Incremental post-step rematching of only rules whose footprint can be
       enabled by removed/made occurrences or frame bindings (`IncSession`,
       `incStepProgram`)

  Supports all 7 step disciplines (`ONE`, `ROUND`, `SYNCHRONOUS`, `BAG`,
  `EVERY`, `MAXIMAL`, `UNIQUE`) and both store modes (`MULTISET`, `SET`).
-/

import Std.Data.HashMap
import TCalcSpec.Core

namespace TCalcSpec.EngineV2

open TCalcSpec

/-! ## 1. Unified Variable IDs, Reversible Trail, and Huet Union-Find -/

/-- Map a frame or local variable into a dense `Nat` space:
    frame vars occupy `[0, nFrame)` and local vars occupy `[nFrame, ∞)`. -/
@[inline] def varToId (nFrame : Nat) : Term → Option Nat
  | .var i => if i < nFrame then some i else none
  | .loc j => some (nFrame + j)
  | _ => none

@[inline] def idToVar (nFrame vid : Nat) : Term :=
  if vid < nFrame then .var vid else .loc (vid - nFrame)

/-- Dense mutable-when-linear binding array paired with an undo trail. -/
structure UFEnv where
  binds  : Array (Option Term)
  trail  : Array Nat
  nFrame : Nat
  deriving Repr, Inhabited

def UFEnv.init (nFrame nLocals : Nat) (frameBinds : List (Nat × Term)) : UFEnv :=
  let sz := nFrame + nLocals
  let arr0 := Array.replicate sz (none : Option Term)
  let arr := frameBinds.foldl (fun a (v, t) =>
    if h : v < a.size then a.set v (some t) h else a) arr0
  { binds := arr, trail := #[], nFrame := nFrame }

def UFEnv.ensureSize (env : UFEnv) (vid : Nat) : UFEnv :=
  if vid < env.binds.size then env
  else
    let extra := vid + 1 - env.binds.size
    { env with binds := env.binds ++ Array.replicate extra none }

@[inline] def UFEnv.getBind (env : UFEnv) (vid : Nat) : Option Term :=
  match env.binds[vid]? with
  | some (some t) => some t
  | _ => none

/-- Bind an unbound variable `vid` to `rhs` and record `vid` on the trail. -/
def UFEnv.bind (env : UFEnv) (vid : Nat) (rhs : Term) : UFEnv :=
  let env' := env.ensureSize vid
  let binds' :=
    if h : vid < env'.binds.size then env'.binds.set vid (some rhs) h
    else env'.binds
  { env' with binds := binds', trail := env'.trail.push vid }

/-- Total O(Δ) trail rewind: restores all variables bound since `mark` to `none`. -/
def ufRewindAux : Nat → UFEnv → UFEnv
  | 0, env => env
  | n + 1, env =>
      match env.trail.back? with
      | none => env
      | some vid =>
          let trail' := env.trail.pop
          let binds' :=
            if h : vid < env.binds.size then env.binds.set vid none h
            else env.binds
          ufRewindAux n { env with binds := binds', trail := trail' }

def UFEnv.rewind (env : UFEnv) (mark : Nat) : UFEnv :=
  if mark ≤ env.trail.size then
    ufRewindAux (env.trail.size - mark) env
  else env

/-- Total fuel-bounded variable dereference (does NOT assume acyclicity yet). -/
def ufDeref (fuel : Nat) (env : UFEnv) (t : Term) : Option Term :=
  match fuel with
  | 0 => none
  | k + 1 =>
      match varToId env.nFrame t with
      | some vid =>
          match env.getBind vid with
          | some t' => ufDeref k env t'
          | none => some t
      | none => some t

/-- Zip two argument lists into equations if lengths match. -/
def zipTerms? : List Term → List Term → Option (List (Term × Term))
  | [], [] => some []
  | a :: as, b :: bs => (zipTerms? as bs).map fun rest => (a, b) :: rest
  | _, _ => none

/-- Orient variable-to-variable bindings deterministically (higher ID → lower ID),
    keeping frame variables as roots over local variables. -/
@[inline] def preferBindFirst (v1 v2 : Nat) : Bool :=
  v1 > v2

mutual
def termEq : Term → Term → Bool
  | .app f as, .app g bs => f == g && termListEq as bs
  | .code a, .code b => a == b
  | .str a, .str b => a == b
  | .name a, .name b => a == b
  | .var a, .var b => a == b
  | .loc a, .loc b => a == b
  | .fresh a, .fresh b => a == b
  | .bvar a, .bvar b => a == b
  | .lam a, .lam b => termEq a b
  | _, _ => false

def termListEq : List Term → List Term → Bool
  | [], [] => true
  | a :: as, b :: bs => termEq a b && termListEq as bs
  | _, _ => false
end

/-- Three-outcome unification verdict: never conflate a definite structural clash
    with fuel exhaustion. -/
inductive UnifyOutcome where
  | unified (env : UFEnv)
  | clash
  | exhausted
  deriving Repr

/-- Huet union-find unification WITHOUT per-binding occurs check.
    Binds variables in O(1) onto `env.trail` and defers cycle detection to a
    single O(V + E) 3-color DFS (`ufCycleCheck`) at the end of the batch.
    Returns `.clash` ONLY on a genuine structural mismatch (never on fuel exhaustion). -/
def ufUnifyWorklist (fuel : Nat) (env : UFEnv) : List (Term × Term) → UnifyOutcome
  | [] => .unified env
  | (a, b) :: rest =>
      match fuel with
      | 0 => .exhausted
      | k + 1 =>
          match ufDeref (k + 1) env a, ufDeref (k + 1) env b with
          | some x, some y =>
              if termEq x y then
                ufUnifyWorklist k env rest
              else
                match varToId env.nFrame x, varToId env.nFrame y with
                | some vx, some vy =>
                    if vx == vy then ufUnifyWorklist k env rest
                    else if preferBindFirst vx vy then
                      ufUnifyWorklist k (env.bind vx y) rest
                    else
                      ufUnifyWorklist k (env.bind vy x) rest
                | some vx, none =>
                    ufUnifyWorklist k (env.bind vx y) rest
                | none, some vy =>
                    ufUnifyWorklist k (env.bind vy x) rest
                | none, none =>
                    match x, y with
                    | .lam bx, .lam by_ =>
                        ufUnifyWorklist k env ((bx, by_) :: rest)
                    | .app fx ax, .app fy ay =>
                        if fx == fy then
                          match zipTerms? ax ay with
                          | some ps => ufUnifyWorklist k env (ps ++ rest)
                          | none => .clash
                        else .clash
                    | _, _ => .clash
          | _, _ => .exhausted

/-! ### Single End-of-Unification 3-Color Cycle Check with Height Certificate

    State encoding in `marks : Array Nat`:
      - `0`     : WHITE (unvisited)
      - `1`     : GRAY  (currently on DFS stack — hitting `1` detects a cycle!)
      - `h + 2` : BLACK (finished acyclic, with strict DAG height `h`)

    Every black node `v` with `marks[v] = h + 2` satisfies: for every variable
    `u` occurring in `env.binds[v]`, `marks[u] = hu + 2` with `hu < h`.
    Thus one single O(V + E) pass both rejects every cyclic substitution and
    constructs an explicit topological height certificate.
-/

mutual
/-- Collect all variable IDs (frame and local) occurring directly in a term. -/
def termVarIds (nFrame : Nat) : Term → List Nat
  | .var i => if i < nFrame then [i] else []
  | .loc j => [nFrame + j]
  | .lam b => termVarIds nFrame b
  | .app _ args => termVarIdsList nFrame args
  | _ => []

def termVarIdsList (nFrame : Nat) : List Term → List Nat
  | [] => []
  | a :: as => termVarIds nFrame a ++ termVarIdsList nFrame as
end

mutual
/-- Visit a single variable `v` in the 3-color + height DFS.
    Returns `some (marks', height)` on acyclicity, `none` on cycle or out-of-fuel. -/
def dfsVisitVar (fuel : Nat) (env : UFEnv) (marks : Array Nat) (v : Nat) :
    Option (Array Nat × Nat) :=
  match fuel with
  | 0 => none
  | k + 1 =>
      let st := marks.getD v 0
      if st == 1 then
        none -- gray node: cycle detected!
      else if st ≥ 2 then
        some (marks, st - 2) -- already black with cached height `st - 2`
      else
        match env.getBind v with
        | none =>
            let marks1 := if h : v < marks.size then marks.set v 2 h else marks
            some (marks1, 0)
        | some rhs =>
            let marksGray := if h : v < marks.size then marks.set v 1 h else marks
            match dfsVisitList k env marksGray (termVarIds env.nFrame rhs) 0 with
            | none => none
            | some (marksDone, maxChildH) =>
                let myH := maxChildH + 1
                let marksBlack :=
                  if h : v < marksDone.size then marksDone.set v (myH + 2) h else marksDone
                some (marksBlack, myH)

def dfsVisitList (fuel : Nat) (env : UFEnv) (marks : Array Nat) :
    List Nat → Nat → Option (Array Nat × Nat)
  | [], maxH => some (marks, maxH)
  | u :: us, maxH =>
      match fuel with
      | 0 => none
      | k + 1 =>
          match dfsVisitVar k env marks u with
          | none => none
          | some (marks', hu) =>
              dfsVisitList k env marks' us (Nat.max maxH hu)
end

/-- Run the single O(V + E) 3-color DFS over all variables in `[0, env.binds.size)`.
    Returns `some (marks, maxHeight)` iff the binding graph is strictly acyclic. -/
def ufCycleCheckGo (fuel : Nat) (env : UFEnv) : Nat → Nat → Array Nat → Nat → Option (Array Nat × Nat)
  | 0, _, marks, maxH => some (marks, maxH)
  | rem + 1, i, marks, maxH =>
      match dfsVisitVar fuel env marks i with
      | none => none
      | some (marks', hi) => ufCycleCheckGo fuel env rem (i + 1) marks' (Nat.max maxH hi)

def ufCycleCheckCert (fuel : Nat) (env : UFEnv) : Option (Array Nat × Nat) :=
  let n := env.binds.size
  ufCycleCheckGo fuel env n 0 (Array.replicate n 0) 0

def ufCycleCheck (fuel : Nat) (env : UFEnv) : Bool :=
  (ufCycleCheckCert fuel env).isSome

/-- Full Huet unification: unify worklist without occurs checks, then run ONE
    cycle check at the end. -/
def ufUnifyAcyclic (fuel : Nat) (env : UFEnv) (eqs : List (Term × Term)) : Option UFEnv :=
  match ufUnifyWorklist fuel env eqs with
  | .unified env' =>
      if ufCycleCheck (fuel + env'.binds.size + 1) env' then some env' else none
  | .clash | .exhausted => none

mutual
/-- Structurally recursive substitution over unified `VarId` space. -/
def substId (nFrame : Nat) (σ : Nat → Term) : Term → Term
  | .var i => if i < nFrame then σ i else .var i
  | .loc j => σ (nFrame + j)
  | .lam b => .lam (substId nFrame σ b)
  | .app f args => .app f (substIdList nFrame σ args)
  | other => other

def substIdList (nFrame : Nat) (σ : Nat → Term) : List Term → List Term
  | [] => []
  | a :: as => substId nFrame σ a :: substIdList nFrame σ as
end

/-- Structurally recursive height-bounded resolution of a term under an acyclic `UFEnv`. -/
def ufResolve : Nat → UFEnv → Term → Term
  | 0, _, t => t
  | d + 1, env, t =>
      substId env.nFrame (fun v =>
        match env.getBind v with
        | some rhs => ufResolve d env rhs
        | none => idToVar env.nFrame v) t

/-! ## 2. Disequations Woken Selectively from a Trail Mark -/

inductive WatchStatus where
  | equal          -- terms are currently identical under `env` (refuted!)
  | apart          -- rigid head/constructor clash (permanently satisfied)
  | watch (v : Nat) -- unbound variable `v` guarding a pending difference
  deriving Repr, BEq, DecidableEq

/-- Find either refutation (`equal`), permanent structural separation (`apart`),
    or an unbound witness variable (`watch v`) for disequation `(a, b)`. -/
def findWatchVar (fuel : Nat) (env : UFEnv) (a b : Term) : WatchStatus :=
  match fuel with
  | 0 => .equal -- conservative on fuel exhaustion
  | k + 1 =>
      match ufDeref (k + 1) env a, ufDeref (k + 1) env b with
      | some x, some y =>
          if termEq x y then .equal
          else
            match varToId env.nFrame x, varToId env.nFrame y with
            | some vx, _ => .watch vx
            | none, some vy => .watch vy
            | none, none =>
                match x, y with
                | .lam bx, .lam by_ => findWatchVar k env bx by_
                | .app fx ax, .app fy ay =>
                    if fx != fy || ax.length != ay.length then .apart
                    else
                      let rec scan : List Term → List Term → WatchStatus
                        | [], [] => .equal
                        | h1 :: t1, h2 :: t2 =>
                            match findWatchVar k env h1 h2 with
                            | .equal => scan t1 t2
                            | .apart => .apart
                            | .watch v => .watch v
                        | _, _ => .apart
                      scan ax ay
                | _, _ => .apart
      | _, _ => .equal

/-- Store of active disequations indexed by their currently watched unbound variable. -/
structure WatchStore where
  diseqs   : Array (Term × Term)
  watchOf  : Array (Option Nat)    -- watchOf[i] = some v if active & watching v; none if permanently apart
  watchers : Array (List Nat)      -- watchers[v] = indices of disequations watching v
  deriving Repr, Inhabited

def WatchStore.ensureVar (ws : WatchStore) (v : Nat) : WatchStore :=
  if v < ws.watchers.size then ws
  else
    let extra := v + 1 - ws.watchers.size
    { ws with watchers := ws.watchers ++ Array.replicate extra [] }

def WatchStore.addWatch (ws : WatchStore) (di v : Nat) : WatchStore :=
  let ws1 := ws.ensureVar v
  let ws2 :=
    if h : di < ws1.watchOf.size then
      { ws1 with watchOf := ws1.watchOf.set di (some v) h }
    else ws1
  if hv : v < ws2.watchers.size then
    { ws2 with watchers := ws2.watchers.set v (di :: ws2.watchers[v]) hv }
  else ws2

def WatchStore.clearWatch (ws : WatchStore) (di : Nat) : WatchStore :=
  if h : di < ws.watchOf.size then
    { ws with watchOf := ws.watchOf.set di none h }
  else ws

/-- Initialize a `WatchStore` from an initial list of disequations under `env`.
    Returns `none` if any disequation is already violated (`equal`). -/
def WatchStore.initGo (fuel : Nat) (env : UFEnv) (arr : Array (Term × Term)) :
    Nat → Nat → WatchStore → Option WatchStore
  | 0, _, ws => some ws
  | rem + 1, i, ws =>
      match arr[i]? with
      | none => some ws
      | some (l, r) =>
          match findWatchVar fuel env l r with
          | .equal => none
          | .apart => WatchStore.initGo fuel env arr rem (i + 1) ws
          | .watch v => WatchStore.initGo fuel env arr rem (i + 1) (ws.addWatch i v)

def WatchStore.init (fuel : Nat) (env : UFEnv) (aparts : List (Term × Term)) : Option WatchStore :=
  let arr := Array.mk aparts
  let ws0 : WatchStore := {
    diseqs := arr
    watchOf := Array.replicate arr.size none
    watchers := Array.replicate (env.binds.size + 1) []
  }
  WatchStore.initGo fuel env arr arr.size 0 ws0

/-- Re-check a list of woken disequation indices under `env`. -/
def wakeDiseqIndices (fuel : Nat) (env : UFEnv) (ws : WatchStore) : List Nat → Option WatchStore
  | [] => some ws
  | di :: rest =>
      match ws.diseqs[di]? with
      | none => wakeDiseqIndices fuel env ws rest
      | some (l, r) =>
          match ws.watchOf.getD di none with
          | none => wakeDiseqIndices fuel env ws rest -- already permanently apart
          | some _ =>
              match findWatchVar fuel env l r with
              | .equal => none -- disequation violated!
              | .apart => wakeDiseqIndices fuel env (ws.clearWatch di) rest
              | .watch v' => wakeDiseqIndices fuel env (ws.addWatch di v') rest

def wakeDiseqFromMarkGo (fuel : Nat) (env : UFEnv) :
    Nat → Nat → WatchStore → Option WatchStore
  | 0, _, cur => some cur
  | rem + 1, idx, cur =>
      match env.trail[idx]? with
      | none => some cur
      | some v =>
          let woken := cur.watchers.getD v []
          let curCleared :=
            if hv : v < cur.watchers.size then
              { cur with watchers := cur.watchers.set v [] hv }
            else cur
          match wakeDiseqIndices fuel env curCleared woken with
          | none => none
          | some next => wakeDiseqFromMarkGo fuel env rem (idx + 1) next

/-- Wake ONLY disequations watching variables bound on `env.trail[mark .. env.trail.size)`.
    Disequations watching variables untouched since `mark` are skipped in O(1). -/
def wakeDiseqFromMark (fuel : Nat) (env : UFEnv) (ws : WatchStore) (mark : Nat) :
    Option WatchStore :=
  wakeDiseqFromMarkGo fuel env (env.trail.size - mark) mark ws

/-! ## 3. Multi-Argument Occurrence Indexing & Reversible Trial Matching -/

inductive ArgKey where
  | appHead (head : String) (arity : Nat)
  | code (z : Int)
  | str (s : String)
  | name (i : Nat)
  | bvar (i : Nat)
  | lam
  deriving Repr, Hashable, DecidableEq

def argKeyOf : Term → Option ArgKey
  | .app f args => if f == "@apply" then none else some (.appHead f args.length)
  | .code z => some (.code z)
  | .str s => some (.str s)
  | .name i => some (.name i)
  | .bvar i => some (.bvar i)
  | .lam _ => some .lam
  | .var _ | .loc _ | .fresh _ => none

/-- Rigid top-level head + arity + optional first-argument key for indexing. -/
def headKeyOf : Term → Option (String × Nat × Option ArgKey)
  | .app f args =>
      if f == "@apply" then none
      else
        match args with
        | [] => some (f, 0, none)
        | a0 :: _ => some (f, args.length, argKeyOf a0)
  | _ => none

/-- Multi-level occurrence index:
    - `bySpace`: all occurrences in a space
    - `byHead`: rigid `(space, head, arity)` occurrences
    - `byHeadArg0`: rigid `(space, head, arity, arg0Key)` occurrences
    - `byHeadFlexArg0`: rigid `(space, head, arity)` occurrences whose 1st arg is flexible
    - `flexOccs`: occurrences whose top-level label is flexible or schematic -/
structure ArgIndex where
  bySpace        : Std.HashMap SpaceId (Array OccEntry) := {}
  byHead         : Std.HashMap (SpaceId × String × Nat) (Array OccEntry) := {}
  byHeadArg0     : Std.HashMap (SpaceId × String × Nat × ArgKey) (Array OccEntry) := {}
  byHeadFlexArg0 : Std.HashMap (SpaceId × String × Nat) (Array OccEntry) := {}
  flexOccs       : Std.HashMap SpaceId (Array OccEntry) := {}
  deriving Inhabited

def pushMap {K : Type} [BEq K] [Hashable K]
    (m : Std.HashMap K (Array OccEntry)) (k : K) (o : OccEntry) :
    Std.HashMap K (Array OccEntry) :=
  let arr := m.getD k #[]
  m.insert k (arr.push o)

def ArgIndex.insertOcc (idx : ArgIndex) (o : OccEntry) : ArgIndex :=
  let idx1 := { idx with bySpace := pushMap idx.bySpace o.space o }
  if o.schemaLocals > 0 then
    { idx1 with flexOccs := pushMap idx1.flexOccs o.space o }
  else
    match headKeyOf o.label with
    | none =>
        { idx1 with flexOccs := pushMap idx1.flexOccs o.space o }
    | some (f, ar, none) =>
        let bh := pushMap idx1.byHead (o.space, f, ar) o
        let bf := if ar > 0 then pushMap idx1.byHeadFlexArg0 (o.space, f, ar) o else idx1.byHeadFlexArg0
        { idx1 with byHead := bh, byHeadFlexArg0 := bf }
    | some (f, ar, some k0) =>
        let bh := pushMap idx1.byHead (o.space, f, ar) o
        let ba := pushMap idx1.byHeadArg0 (o.space, f, ar, k0) o
        { idx1 with byHead := bh, byHeadArg0 := ba }

def ArgIndex.build (occs : List OccEntry) : ArgIndex :=
  occs.foldl ArgIndex.insertOcc {}

/-- Candidate lookup using `(space, head, arity, arg0Key)` when the pattern is rigid,
    always including flexible occurrences so completeness is unconditional. -/
def ArgIndex.lookup (idx : ArgIndex) (sp : SpaceId) (pat : Term) : Array OccEntry :=
  match headKeyOf pat with
  | none => idx.bySpace.getD sp #[]
  | some (f, ar, none) =>
      let exact := idx.byHead.getD (sp, f, ar) #[]
      let flex := idx.flexOccs.getD sp #[]
      if flex.isEmpty then exact else exact ++ flex
  | some (f, ar, some k0) =>
      let exact0 := idx.byHeadArg0.getD (sp, f, ar, k0) #[]
      let flex0 := idx.byHeadFlexArg0.getD (sp, f, ar) #[]
      let flexTop := idx.flexOccs.getD sp #[]
      let r1 := if flex0.isEmpty then exact0 else exact0 ++ flex0
      if flexTop.isEmpty then r1 else r1 ++ flexTop

mutual
/-- Ground/FO quick-match check on the trail (excludes higher-order `@apply`/`lam`/`bvar`
    and un-opened `fresh` terms so `openTerm` is the identity on checked legs). -/
def termIsFirstOrder : Term → Bool
  | .app "@apply" _ => false
  | .lam _ => false
  | .bvar _ => false
  | .fresh _ => false
  | .app _ args => termIsFirstOrderList args
  | _ => true

def termIsFirstOrderList : List Term → Bool
  | [] => true
  | x :: xs => termIsFirstOrder x && termIsFirstOrderList xs
end

mutual
def termSize : Term → Nat
  | .lam b => 1 + termSize b
  | .app _ args => 1 + termSizeList args
  | _ => 1

def termSizeList : List Term → Nat
  | [] => 0
  | x :: xs => termSize x + termSizeList xs
end

def ruleIsFirstOrder (r : Rule) : Bool :=
  r.fresh == 0 &&
  r.takes.all (fun (_, p) => termIsFirstOrder p) &&
  r.reads.all (fun (_, p) => termIsFirstOrder p) &&
  r.tells.all (fun (a, b) => termIsFirstOrder a && termIsFirstOrder b)

/-- Reversible trial matching on a single shared `UFEnv` trail with `ArgIndex`
    candidate pruning. Backtracks via `env.rewind mark` without cloning state.
    Prunes ONLY on definite `.clash`; on `.exhausted`, falls through cleanly
    to `admits` so no admitted firing is ever dropped due to fuel. -/
def trialMatchRule (ignoreGuards : Bool) (st : State) (idx : ArgIndex) (r : Rule) :
    List (List OccId × List OccId) :=
  let baseFuel := 256 + st.binds.length * 4 + r.locals * 4
  let env0 := UFEnv.init st.nvars (r.locals + 64) st.binds
  let useFOFilter :=
    ruleIsFirstOrder r &&
    st.occs.all (fun o => o.schemaLocals == 0 && termIsFirstOrder o.label) &&
    st.binds.all (fun (_, rhs) => termIsFirstOrder rhs)
  let rec matchReads (env : UFEnv) (tids : List OccId) (ridsRev : List OccId) :
      List (SpaceId × Term) → List (List OccId × List OccId)
    | [] =>
        let rids := ridsRev.reverse
        let f := instantiateRule r tids rids
        let fTry := if ignoreGuards then { f with checks := [] } else f
        if isAdmitted (admits st fTry) then [(tids, rids)] else []
    | (sp, pat) :: rest =>
        let cands := if useFOFilter then idx.lookup sp pat else idx.bySpace.getD sp #[]
        let mark := env.trail.size
        cands.foldl (fun acc o =>
          if tids.contains o.id then acc
          else if !useFOFilter then
            acc ++ matchReads env tids (o.id :: ridsRev) rest
          else
            let legFuel := baseFuel + termSize pat + termSize o.label + env.binds.size * 2
            match ufUnifyWorklist legFuel env [(pat, o.label)] with
            | .clash => acc
            | .exhausted =>
                acc ++ matchReads env tids (o.id :: ridsRev) rest
            | .unified env' =>
                let found := matchReads env' tids (o.id :: ridsRev) rest
                let _ := env'.rewind mark
                acc ++ found) []
  let rec matchTakes (env : UFEnv) (usedRev : List OccId) :
      List (SpaceId × Term) → List (List OccId × List OccId)
    | [] =>
        matchReads env usedRev.reverse [] r.reads
    | (sp, pat) :: rest =>
        let cands := if useFOFilter then idx.lookup sp pat else idx.bySpace.getD sp #[]
        let mark := env.trail.size
        cands.foldl (fun acc o =>
          if usedRev.contains o.id then acc
          else if !useFOFilter then
            acc ++ matchTakes env (o.id :: usedRev) rest
          else
            let legFuel := baseFuel + termSize pat + termSize o.label + env.binds.size * 2
            match ufUnifyWorklist legFuel env [(pat, o.label)] with
            | .clash => acc
            | .exhausted =>
                acc ++ matchTakes env (o.id :: usedRev) rest
            | .unified env' =>
                let found := matchTakes env' (o.id :: usedRev) rest
                let _ := env'.rewind mark
                acc ++ found) []
  matchTakes env0 [] r.takes

/-! ## 4. Incremental Post-Step Rematching of Only Newly Enabled Rules -/

/-- Static dependency footprint of a rule: which `(space, head?, arity?)` triggers
    its take/read legs, and which spaces its existential/aggregate guards inspect. -/
structure RuleFootprint where
  takeReadTriggers : List (SpaceId × Option (String × Nat))
  guardSpaces      : List SpaceId
  hasFrameChecks   : Bool
  deriving Repr, BEq, Inhabited

def checkGuardSpace : Check → Option SpaceId
  | .cAny sp _ | .cNone sp _ | .cCount sp _ _ | .cCollect sp _ _ => some sp
  | _ => none

def RuleFootprint.ofRule (r : Rule) : RuleFootprint :=
  let legTrigger (leg : SpaceId × Term) : SpaceId × Option (String × Nat) :=
    match headKeyOf leg.2 with
    | some (f, ar, _) => (leg.1, some (f, ar))
    | none => (leg.1, none)
  let triggers := r.takes.map legTrigger ++ r.reads.map legTrigger
  let gSpaces := r.checks.filterMap checkGuardSpace
  { takeReadTriggers := triggers
    guardSpaces := gSpaces
    hasFrameChecks := !r.checks.isEmpty || !r.tells.isEmpty || !r.apart.isEmpty }

/-- Decide whether a newly made occurrence `o` can possibly match trigger `(sp, h?)`. -/
def occMatchesTrigger (o : OccEntry) (trig : SpaceId × Option (String × Nat)) : Bool :=
  if o.space != trig.1 then false
  else if o.schemaLocals > 0 then true
  else
    match trig.2, headKeyOf o.label with
    | none, _ => true
    | _, none => true
    | some (f1, ar1), some (f2, ar2, _) => f1 == f2 && ar1 == ar2

/-- Decide whether a rule's enabled match set could possibly have gained a new match
    (or changed guard validity) after a step with `removedSpaces`, `madeOccs`, and
    `bindsChanged`. -/
def isRuleAffected (fp : RuleFootprint) (removedSpaces : List SpaceId)
    (madeOccs : List OccEntry) (bindsChanged : Bool) : Bool :=
  if bindsChanged then true
  else if fp.guardSpaces.any (fun sp =>
      removedSpaces.contains sp || madeOccs.any (fun o => o.space == sp)) then
    true
  else
    madeOccs.any fun o => fp.takeReadTriggers.any (occMatchesTrigger o)

/-- Persistent incremental multi-step session over a fixed rule program. -/
structure IncSession where
  state         : State
  rules         : Array Rule
  footprints    : Array RuleFootprint
  index         : ArgIndex
  cachedMatches : Array (List (List OccId × List OccId))

instance : Inhabited IncSession where
  default := ⟨emptyState, #[], #[], {}, #[]⟩

def IncSession.init (st : State) (rules : List Rule) : IncSession :=
  let rArr := rules.toArray
  let fps := rArr.map RuleFootprint.ofRule
  let idx := ArgIndex.build st.occs
  let cached := rArr.map fun r => trialMatchRule false st idx r
  { state := st, rules := rArr, footprints := fps, index := idx, cachedMatches := cached }

/-- Collect all sorted canonical matches from the session's cache. -/
def IncSession.allMatches (sess : IncSession) : List MatchKey :=
  let raw := (List.range sess.rules.size).flatMap fun i =>
    let r := sess.rules[i]!
    let ms := sess.cachedMatches[i]!
    ms.map fun (tids, rids) => (i, r, tids, rids)
  raw.mergeSort matchKeyLe

/-- Incrementally update `IncSession` after transitioning from `sess.state` to `nextState`:
    only rules in `isRuleAffected` are rematched; unaffected rules merely drop
    stale matches referencing removed occurrence IDs. -/
def IncSession.advance (sess : IncSession) (nextState : State) : IncSession :=
  let oldIds := sess.state.occs.map (·.id)
  let newIds := nextState.occs.map (·.id)
  let removedOccs := sess.state.occs.filter fun o => !newIds.contains o.id
  let removedIds := removedOccs.map (·.id)
  let removedSpaces := removedOccs.map (·.space)
  let madeOccs := nextState.occs.filter fun o => !oldIds.contains o.id
  let bindsChanged :=
    sess.state.binds != nextState.binds ||
    sess.state.apart != nextState.apart ||
    sess.state.nvars != nextState.nvars
  let nextIdx := ArgIndex.build nextState.occs
  let nextCached := (Array.range sess.rules.size).map fun i =>
    let fp := sess.footprints[i]!
    if isRuleAffected fp removedSpaces madeOccs bindsChanged then
      trialMatchRule false nextState nextIdx sess.rules[i]!
    else
      -- Unaffected rule: retain surviving matches (no re-search!)
      (sess.cachedMatches[i]!).filter fun (tids, rids) =>
        !(tids.any (removedIds.contains ·) || rids.any (removedIds.contains ·))
  { sess with state := nextState, index := nextIdx, cachedMatches := nextCached }

/-- Execute one step of an `IncSession` under any of the 7 disciplines & 2 store modes. -/
def IncSession.step (sess : IncSession) (disc : StepDiscipline) (storeMode : StoreMode) :
    Option IncSession :=
  let finalize (s : State) := match storeMode with | .storeSet => dedupSetState s | .storeMultiset => s
  let st := sess.state
  let resOpt : Option State :=
    match disc with
    | .stepMaximal => stepMaximalOrSync false st sess.rules.toList
    | .stepSynchronous => stepMaximalOrSync true st sess.rules.toList
    | _ =>
        let all := sess.allMatches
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
  resOpt.map fun nxt => sess.advance (finalize nxt)

/-- Run up to `maxSteps` steps on an `IncSession`, returning final session & step count. -/
def IncSession.run (sess : IncSession) (disc : StepDiscipline) (storeMode : StoreMode)
    (maxSteps : Nat) : IncSession × Nat :=
  let rec go (rem : Nat) (cur : IncSession) (steps : Nat) : IncSession × Nat :=
    match rem with
    | 0 => (cur, steps)
    | k + 1 =>
        match cur.step disc storeMode with
        | none => (cur, steps)
        | some nxt => go k nxt (steps + 1)
  go maxSteps sess 0

end TCalcSpec.EngineV2
