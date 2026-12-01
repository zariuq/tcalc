/-
  TCalcSpec.Theory: Machine-checked foundational laws of the Transform Calculus.

  Zero sorries, zero extra axioms (verified via #print axioms):
    1. First-order unification soundness and Most General Unifier (MGU) theorem
       (`unifyFOAux_sound`, `unifyFOAux_mgu`) over algebraic terms with occurs check
    2. Disequation consistency and entailment (`disequation_consistency`,
       `apart_entailed_of_refuted_extension`)
    3. Overflow-free 64-bit rule arithmetic soundness (`evalArithSpec_sound`)
       plus signed 64-bit positive/negative boundary controls
    4. Abstract round permutation serializability (`round_perm_eq`)
    5. Certified positive & negative controls (Hollow Cube, occurs check cycle)
-/

import TCalcSpec.Core
import TCalcSpec.HigherOrder

namespace TCalcSpec.Theory

open TCalcSpec
open TCalcSpec.HigherOrder

/-! ## 1. First-Order Terms, Decidable Equality, Substitutions, and MGU Unification -/

inductive FOTerm where
  | var : Nat → FOTerm
  | app : String → List FOTerm → FOTerm
  deriving Repr

mutual
def foBeq : FOTerm → FOTerm → Bool
  | .var x, .var y => x == y
  | .app f as, .app g bs => f == g && foBeqList as bs
  | _, _ => false

def foBeqList : List FOTerm → List FOTerm → Bool
  | [], [] => true
  | a :: as, b :: bs => foBeq a b && foBeqList as bs
  | _, _ => false
end

mutual
theorem foBeq_iff : ∀ s t, foBeq s t = true ↔ s = t
  | .var x, .var y => by simp [foBeq]
  | .var _, .app _ _ => by simp [foBeq]
  | .app _ _, .var _ => by simp [foBeq]
  | .app f as, .app g bs => by
      simp only [foBeq, Bool.and_eq_true, beq_iff_eq, FOTerm.app.injEq]
      exact and_congr Iff.rfl (foBeqList_iff as bs)

theorem foBeqList_iff : ∀ as bs, foBeqList as bs = true ↔ as = bs
  | [], [] => by simp [foBeqList]
  | [], _ :: _ => by simp [foBeqList]
  | _ :: _, [] => by simp [foBeqList]
  | a :: as, b :: bs => by
      simp only [foBeqList, Bool.and_eq_true, List.cons.injEq]
      exact and_congr (foBeq_iff a b) (foBeqList_iff as bs)
end

instance : BEq FOTerm := ⟨foBeq⟩

instance : LawfulBEq FOTerm where
  eq_of_beq {a b} h := (foBeq_iff a b).mp h
  rfl {a} := (foBeq_iff a a).mpr rfl

instance : DecidableEq FOTerm := fun a b =>
  if h : foBeq a b = true then isTrue ((foBeq_iff a b).mp h)
  else isFalse fun heq => h ((foBeq_iff a b).mpr heq)

abbrev FOSubst := Nat → FOTerm

def FOSubst.id : FOSubst := FOTerm.var

mutual
def applySub (σ : FOSubst) : FOTerm → FOTerm
  | .var v => σ v
  | .app f args => .app f (applySubList σ args)

def applySubList (σ : FOSubst) : List FOTerm → List FOTerm
  | [] => []
  | t :: ts => applySub σ t :: applySubList σ ts
end

theorem applySubList_eq_map (σ : FOSubst) : ∀ ts, applySubList σ ts = ts.map (applySub σ)
  | [] => rfl
  | t :: ts => by simp [applySubList, applySubList_eq_map σ ts]

def compSub (τ σ : FOSubst) : FOSubst := fun v => applySub τ (σ v)

def singleSub (x : Nat) (t : FOTerm) : FOSubst :=
  fun v => if v == x then t else .var v

mutual
def occursFO (x : Nat) : FOTerm → Bool
  | .var v => v == x
  | .app _ args => occursFOList x args

def occursFOList (x : Nat) : List FOTerm → Bool
  | [] => false
  | t :: ts => occursFO x t || occursFOList x ts
end

mutual
theorem applySub_id : ∀ t, applySub FOSubst.id t = t
  | .var _ => rfl
  | .app f args => congrArg (FOTerm.app f) (applySubList_id args)

theorem applySubList_id : ∀ ts, applySubList FOSubst.id ts = ts
  | [] => rfl
  | t :: ts => by simp only [applySubList, applySub_id t, applySubList_id ts]
end

mutual
theorem applySub_comp (τ σ : FOSubst) : ∀ t, applySub (compSub τ σ) t = applySub τ (applySub σ t)
  | .var _ => rfl
  | .app f args => congrArg (FOTerm.app f) (applySubList_comp τ σ args)

theorem applySubList_comp (τ σ : FOSubst) :
    ∀ ts, applySubList (compSub τ σ) ts = applySubList τ (applySubList σ ts)
  | [] => rfl
  | t :: ts => by simp only [applySubList, applySub_comp τ σ t, applySubList_comp τ σ ts]
end

mutual
theorem applySub_ext {σ τ : FOSubst} (h : ∀ v, σ v = τ v) : ∀ t, applySub σ t = applySub τ t
  | .var v => h v
  | .app f args => congrArg (FOTerm.app f) (applySubList_ext h args)

theorem applySubList_ext {σ τ : FOSubst} (h : ∀ v, σ v = τ v) :
    ∀ ts, applySubList σ ts = applySubList τ ts
  | [] => rfl
  | t :: ts => by simp only [applySubList, applySub_ext h t, applySubList_ext h ts]
end

mutual
theorem applySub_single_of_not_occurs (x : Nat) (u : FOTerm) :
    ∀ t, occursFO x t = false → applySub (singleSub x u) t = t
  | .var v, hocc => by simp [occursFO] at hocc; simp [applySub, singleSub, hocc]
  | .app f args, hocc => congrArg (FOTerm.app f) (applySubList_single_of_not_occurs x u args hocc)

theorem applySubList_single_of_not_occurs (x : Nat) (u : FOTerm) :
    ∀ ts, occursFOList x ts = false → applySubList (singleSub x u) ts = ts
  | [], _ => rfl
  | t :: ts, hocc => by
      simp only [occursFOList, Bool.or_eq_false_iff] at hocc
      simp only [applySubList, applySub_single_of_not_occurs x u t hocc.1,
        applySubList_single_of_not_occurs x u ts hocc.2]
end

def Unifies (σ : FOSubst) (eqs : List (FOTerm × FOTerm)) : Prop :=
  ∀ p ∈ eqs, applySub σ p.1 = applySub σ p.2

def MoreGeneral (σ τ : FOSubst) : Prop :=
  ∃ δ : FOSubst, ∀ v, applySub δ (σ v) = τ v

theorem singleSub_mgu {x : Nat} {t : FOTerm} {τ : FOSubst}
    (heq : τ x = applySub τ t) :
    ∀ v, applySub τ (singleSub x t v) = τ v := by
  intro v
  simp only [singleSub]
  split
  · next h =>
      have hv : v = x := eq_of_beq h
      subst hv
      exact heq.symm
  · rfl

theorem applySub_single_factor {x : Nat} {t : FOTerm} {τ : FOSubst}
    (heq : τ x = applySub τ t) (u : FOTerm) :
    applySub τ (applySub (singleSub x t) u) = applySub τ u := by
  rw [← applySub_comp]
  exact applySub_ext (singleSub_mgu heq) u

def applyEqs (σ : FOSubst) (eqs : List (FOTerm × FOTerm)) : List (FOTerm × FOTerm) :=
  eqs.map fun (a, b) => (applySub σ a, applySub σ b)

def zipArgs? : List FOTerm → List FOTerm → Option (List (FOTerm × FOTerm))
  | [], [] => some []
  | a :: as, b :: bs => (zipArgs? as bs).map fun r => (a, b) :: r
  | _, _ => none

theorem zipArgs?_sound {as bs : List FOTerm} {ps : List (FOTerm × FOTerm)}
    (hz : zipArgs? as bs = some ps) {σ : FOSubst} (hu : Unifies σ ps) :
    applySubList σ as = applySubList σ bs := by
  induction as generalizing bs ps with
  | nil =>
      cases bs with
      | nil => rfl
      | cons _ _ => simp [zipArgs?] at hz
  | cons a as ih =>
      cases bs with
      | nil => simp [zipArgs?] at hz
      | cons b bs =>
          simp only [zipArgs?, Option.map_eq_some_iff] at hz
          rcases hz with ⟨r, hr, rfl⟩
          have hhead : applySub σ a = applySub σ b := hu (a, b) (by simp)
          have htail : Unifies σ r := fun p hp => hu p (by simp [hp])
          simp only [applySubList, hhead, ih hr htail]

theorem zipArgs?_of_list_eq {as bs : List FOTerm} {τ : FOSubst}
    (hm : applySubList τ as = applySubList τ bs) :
    ∃ ps, zipArgs? as bs = some ps ∧ Unifies τ ps := by
  induction as generalizing bs with
  | nil =>
      cases bs with
      | nil => exact ⟨[], rfl, fun _ h => by cases h⟩
      | cons _ _ => simp [applySubList] at hm
  | cons a as ih =>
      cases bs with
      | nil => simp [applySubList] at hm
      | cons b bs =>
          simp only [applySubList, List.cons.injEq] at hm
          rcases ih hm.2 with ⟨r, hr, hur⟩
          refine ⟨(a, b) :: r, by simp [zipArgs?, hr], ?_⟩
          intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hmem
          · exact hm.1
          · exact hur p hmem

/-- Fueled Martelli-Montanari first-order unification returning an exact MGU. -/
def unifyFOAux : Nat → List (FOTerm × FOTerm) → Option FOSubst
  | 0, _ => none
  | _ + 1, [] => some FOSubst.id
  | k + 1, (s, t) :: rest =>
      if s == t then
        unifyFOAux k rest
      else
        match s, t with
        | .var x, u =>
            if occursFO x u then none
            else
              let sub := singleSub x u
              (unifyFOAux k (applyEqs sub rest)).map (fun σ => compSub σ sub)
        | .app f as, .var x =>
            let u := FOTerm.app f as
            if occursFO x u then none
            else
              let sub := singleSub x u
              (unifyFOAux k (applyEqs sub rest)).map (fun σ => compSub σ sub)
        | .app f as, .app g bs =>
            if f == g then
              match zipArgs? as bs with
              | some ps => unifyFOAux k (ps ++ rest)
              | none => none
            else none

/-- **Theorem 1 (First-Order Unification Soundness):**
    Every substitution returned by `unifyFOAux` unifies every equation in the input list. -/
theorem unifyFOAux_sound : ∀ k eqs σ, unifyFOAux k eqs = some σ → Unifies σ eqs
  | 0, _, _, h => by simp [unifyFOAux] at h
  | k + 1, [], σ, h => by
      simp only [unifyFOAux, Option.some.injEq] at h
      subst h
      intro p hp
      cases hp
  | k + 1, (s, t) :: rest, σ, h => by
      simp only [unifyFOAux] at h
      by_cases hst : (s == t) = true
      · simp only [hst, ↓reduceIte] at h
        have hse : s = t := eq_of_beq hst
        subst hse
        have hrest := unifyFOAux_sound k rest σ h
        intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hmem
        · rfl
        · exact hrest p hmem
      · simp only [hst] at h
        cases s with
        | var x =>
            cases hocc : occursFO x t with
            | true => simp [hocc] at h
            | false =>
                simp only [hocc, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
                rcases h with ⟨σ', hσ', rfl⟩
                have hrest := unifyFOAux_sound k (applyEqs (singleSub x t) rest) σ' hσ'
                intro p hp
                simp only [List.mem_cons] at hp
                rcases hp with rfl | hmem
                · simp only [applySub_comp, applySub_single_of_not_occurs x t t hocc]
                  simp [applySub, singleSub]
                · have hmem' : (applySub (singleSub x t) p.1, applySub (singleSub x t) p.2) ∈
                      applyEqs (singleSub x t) rest :=
                    List.mem_map.mpr ⟨p, hmem, rfl⟩
                  simpa only [applySub_comp] using hrest _ hmem'
        | app f as =>
            cases t with
            | var x =>
                cases hocc : occursFO x (.app f as) with
                | true => simp [hocc] at h
                | false =>
                    simp only [hocc, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
                    rcases h with ⟨σ', hσ', rfl⟩
                    have hrest := unifyFOAux_sound k (applyEqs (singleSub x (.app f as)) rest) σ' hσ'
                    intro p hp
                    simp only [List.mem_cons] at hp
                    rcases hp with rfl | hmem
                    · simp only [applySub_comp, applySub_single_of_not_occurs x (.app f as) (.app f as) hocc]
                      simp [applySub, singleSub]
                    · have hmem' : (applySub (singleSub x (.app f as)) p.1,
                          applySub (singleSub x (.app f as)) p.2) ∈
                          applyEqs (singleSub x (.app f as)) rest :=
                        List.mem_map.mpr ⟨p, hmem, rfl⟩
                      simpa only [applySub_comp] using hrest _ hmem'
            | app g bs =>
                by_cases hfg : (f == g) = true
                · simp only [hfg, ↓reduceIte] at h
                  have hfg' : f = g := eq_of_beq hfg
                  subst hfg'
                  cases hz : zipArgs? as bs with
                  | none => simp [hz] at h
                  | some ps =>
                      simp only [hz] at h
                      have hall := unifyFOAux_sound k (ps ++ rest) σ h
                      have hps : Unifies σ ps := fun p hp => hall p (List.mem_append_left _ hp)
                      have hrest : Unifies σ rest := fun p hp => hall p (List.mem_append_right _ hp)
                      intro p hp
                      simp only [List.mem_cons] at hp
                      rcases hp with rfl | hmem
                      · exact congrArg (FOTerm.app f) (zipArgs?_sound hz hps)
                      · exact hrest p hmem
                · simp [hfg] at h

/-- **Theorem 2 (Most General Unifier — MGU):**
    Every unifier `τ` of `eqs` factors through `σ` returned by `unifyFOAux`. -/
theorem unifyFOAux_mgu : ∀ k eqs σ, unifyFOAux k eqs = some σ →
    ∀ τ, Unifies τ eqs → MoreGeneral σ τ
  | 0, _, _, h, _, _ => by simp [unifyFOAux] at h
  | k + 1, [], σ, h, τ, _ => by
      simp only [unifyFOAux, Option.some.injEq] at h
      subst h
      exact ⟨τ, fun _ => rfl⟩
  | k + 1, (s, t) :: rest, σ, h, τ, hτ => by
      have hhead : applySub τ s = applySub τ t := hτ (s, t) (by simp)
      have hrestτ : Unifies τ rest := fun p hp => hτ p (by simp [hp])
      simp only [unifyFOAux] at h
      by_cases hst : (s == t) = true
      · simp only [hst, ↓reduceIte] at h
        exact unifyFOAux_mgu k rest σ h τ hrestτ
      · simp only [hst] at h
        cases s with
        | var x =>
            cases hocc : occursFO x t with
            | true => simp [hocc] at h
            | false =>
                simp only [hocc, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
                rcases h with ⟨σ', hσ', rfl⟩
                have hτeq : τ x = applySub τ t := hhead
                have hrest' : Unifies τ (applyEqs (singleSub x t) rest) := by
                  intro p hp
                  rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
                  rw [applySub_single_factor hτeq, applySub_single_factor hτeq]
                  exact hrestτ q hq
                rcases unifyFOAux_mgu k _ σ' hσ' τ hrest' with ⟨δ, hδ⟩
                refine ⟨δ, fun v => ?_⟩
                simp only [compSub]
                rw [← applySub_comp]
                exact (applySub_ext hδ (singleSub x t v)).trans (singleSub_mgu hτeq v)
        | app f as =>
            cases t with
            | var x =>
                cases hocc : occursFO x (.app f as) with
                | true => simp [hocc] at h
                | false =>
                    simp only [hocc, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
                    rcases h with ⟨σ', hσ', rfl⟩
                    have hτeq : τ x = applySub τ (.app f as) := hhead.symm
                    have hrest' : Unifies τ (applyEqs (singleSub x (.app f as)) rest) := by
                      intro p hp
                      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
                      rw [applySub_single_factor hτeq, applySub_single_factor hτeq]
                      exact hrestτ q hq
                    rcases unifyFOAux_mgu k _ σ' hσ' τ hrest' with ⟨δ, hδ⟩
                    refine ⟨δ, fun v => ?_⟩
                    simp only [compSub]
                    rw [← applySub_comp]
                    exact (applySub_ext hδ (singleSub x (.app f as) v)).trans (singleSub_mgu hτeq v)
            | app g bs =>
                by_cases hfg : (f == g) = true
                · simp only [hfg, ↓reduceIte] at h
                  have hfg' : f = g := eq_of_beq hfg
                  subst hfg'
                  simp only [applySub, FOTerm.app.injEq, true_and] at hhead
                  rcases zipArgs?_of_list_eq hhead with ⟨ps, hz, hps⟩
                  simp only [hz] at h
                  have hall : Unifies τ (ps ++ rest) := by
                    intro p hp
                    rcases List.mem_append.mp hp with h1 | h2
                    · exact hps p h1
                    · exact hrestτ p h2
                  exact unifyFOAux_mgu k (ps ++ rest) σ h τ hall
                · simp [hfg] at h

/-! ## 2. Disequation Consistency & Entailment -/

def SatisfiesApart (σ : FOSubst) (apart : List (FOTerm × FOTerm)) : Prop :=
  ∀ p ∈ apart, applySub σ p.1 ≠ applySub σ p.2

def separatedFO (σ : FOSubst) (apart : List (FOTerm × FOTerm)) : Bool :=
  apart.all fun (a, b) => decide (applySub σ a ≠ applySub σ b)

theorem separatedFO_iff (σ : FOSubst) (apart : List (FOTerm × FOTerm)) :
    separatedFO σ apart = true ↔ SatisfiesApart σ apart := by
  simp [separatedFO, SatisfiesApart, List.all_eq_true]

/-- **Theorem 3 (Disequation Consistency):**
    For an MGU `σ` of `eqs`, `separatedFO σ apart = true` holds iff the combined
    equation + disequation system `(eqs, apart)` has a solution. -/
theorem disequation_consistency {k : Nat} {eqs apart : List (FOTerm × FOTerm)} {σ : FOSubst}
    (hu : unifyFOAux k eqs = some σ) :
    separatedFO σ apart = true ↔ ∃ τ, Unifies τ eqs ∧ SatisfiesApart τ apart := by
  constructor
  · intro hsep
    exact ⟨σ, unifyFOAux_sound k eqs σ hu, (separatedFO_iff σ apart).mp hsep⟩
  · rintro ⟨τ, hτu, hτa⟩
    rw [separatedFO_iff]
    intro p hp heq
    rcases unifyFOAux_mgu k eqs σ hu τ hτu with ⟨δ, hδ⟩
    have hδSub : ∀ u, applySub δ (applySub σ u) = applySub τ u := fun u => by
      rw [← applySub_comp]; exact applySub_ext hδ u
    have hcoll : applySub τ p.1 = applySub τ p.2 := by
      rw [← hδSub p.1, ← hδSub p.2, heq]
    exact hτa p hp hcoll

/-- **Theorem 4 (Soundness of Disequation Guard Entailment):**
    If extending `eqs` with `(a, b)` yields an MGU `σ'` that violates `apart`,
    then EVERY solution of `(eqs, apart)` separates `a` and `b`. -/
theorem apart_entailed_of_refuted_extension {k : Nat} {eqs apart : List (FOTerm × FOTerm)}
    {a b : FOTerm} {σ' : FOSubst}
    (hu : unifyFOAux k ((a, b) :: eqs) = some σ')
    (hbad : separatedFO σ' apart = false) :
    ∀ τ, Unifies τ eqs → SatisfiesApart τ apart → applySub τ a ≠ applySub τ b := by
  intro τ hτu hτa heq
  have hτext : Unifies τ ((a, b) :: eqs) := by
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hmem
    · exact heq
    · exact hτu p hmem
  have hsat := (disequation_consistency hu).mpr ⟨τ, hτext, hτa⟩
  rw [hbad] at hsat
  cases hsat

/-! ## 3. Exact Overflow-Declining 64-Bit Rule Arithmetic Soundness -/

def asPlus? : Term → Option (Term × Term)
  | .app "+" [a, b] => some (a, b)
  | _ => none

def evalArithSpec (evalAtom : Term → Option Int) (t : Term) : ArithResult :=
  match asPlus? t with
  | some (a, b) =>
      match evalAtom a, evalAtom b with
      | some va, some vb =>
          let s := va + vb
          if inI64Range s then .ok s else .overflow
      | _, _ => .notInt
  | none =>
      match evalAtom t with
      | some v => .ok v
      | none => .notInt

def exactArithInt (evalAtom : Term → Option Int) (t : Term) : Option Int :=
  match asPlus? t with
  | some (a, b) =>
      match evalAtom a, evalAtom b with
      | some va, some vb => some (va + vb)
      | _, _ => none
  | none => evalAtom t

/-- **Theorem 5 (Overflow-Free Rule Arithmetic Soundness):**
    Whenever `evalArithSpec` returns `.ok v`, `v` equals the exact mathematical ℤ value;
    whenever it returns `.overflow`, the true ℤ sum lies outside `[-2^63, 2^63 - 1]`. -/
theorem evalArithSpec_sound (evalAtom : Term → Option Int) (t : Term) :
    match evalArithSpec evalAtom t with
    | .ok v      => exactArithInt evalAtom t = some v
    | .overflow  => ∃ z, exactArithInt evalAtom t = some z ∧ ¬ (i64Min ≤ z ∧ z ≤ i64Max)
    | .notInt    => exactArithInt evalAtom t = none := by
  unfold evalArithSpec exactArithInt
  cases asPlus? t with
  | none =>
      cases evalAtom t <;> rfl
  | some p =>
      rcases p with ⟨a, b⟩
      dsimp only
      cases evalAtom a <;> cases evalAtom b
      · rfl
      · rfl
      · rfl
      · next va vb =>
          dsimp only
          by_cases hr : i64Min ≤ va + vb ∧ va + vb ≤ i64Max
          · simp [inI64Range, hr]
          · simp only [inI64Range, decide_eq_false hr, Bool.false_eq_true, ↓reduceIte]
            exact ⟨va + vb, rfl, hr⟩

def codeAtom : Term → Option Int
  | .code v => some v
  | _ => none

theorem arith_max_plus_one_overflows :
    evalArithSpec codeAtom (.app "+" [.code i64Max, .code 1]) = .overflow := by
  rfl

theorem arith_min_minus_one_overflows :
    evalArithSpec codeAtom (.app "+" [.code i64Min, .code (-1)]) = .overflow := by
  rfl

theorem arith_max_plus_zero_ok :
    evalArithSpec codeAtom (.app "+" [.code i64Max, .code 0]) = .ok i64Max := by
  rfl

theorem arith_min_plus_one_ok :
    evalArithSpec codeAtom (.app "+" [.code i64Min, .code 1]) = .ok (i64Min + 1) := by
  rfl

/-! ## 4. Abstract Round Permutation Serializability -/

section RoundSerializability

variable {S F : Type} (step : S → F → Option S)

def execSeq : S → List F → Option S
  | s, [] => some s
  | s, f :: rest =>
      match step s f with
      | some s' => execSeq s' rest
      | none => none

def PairCommutes (Inv : S → Prop) (f g : F) : Prop :=
  ∀ s, Inv s → ∃ s', execSeq step s [f, g] = some s' ∧ execSeq step s [g, f] = some s' ∧ Inv s'

def PreservesInv (Inv : S → Prop) (f : F) : Prop :=
  ∀ s s', Inv s → step s f = some s' → Inv s'

theorem execSeq_append : ∀ (s : S) (xs ys : List F),
    execSeq step s (xs ++ ys) =
      match execSeq step s xs with
      | some s' => execSeq step s' ys
      | none => none
  | s, [], ys => rfl
  | s, f :: xs, ys => by
      simp only [List.cons_append, execSeq]
      cases step s f with
      | none => rfl
      | some s' => exact execSeq_append s' xs ys

/-- **Theorem 6 (Round Permutation Serializability):**
    If every pair of members commutes on `Inv`, then every permutation of the round
    executes to the exact same final state. -/
theorem round_perm_eq {Inv : S → Prop}
    (hInv : ∀ f, PreservesInv step Inv f)
    (hComm : ∀ f g, PairCommutes step Inv f g)
    {xs ys : List F} (hperm : List.Perm xs ys) :
    ∀ {s : S}, Inv s → execSeq step s xs = execSeq step s ys := by
  induction hperm with
  | nil => intro s _; rfl
  | cons x _ ih =>
      intro s hs
      simp only [execSeq]
      cases hstep : step s x with
      | none => rfl
      | some s' => exact ih (hInv x s s' hs hstep)
  | swap x y l =>
      intro s hs
      have hxyl : execSeq step s (y :: x :: l) = execSeq step s ([y, x] ++ l) := rfl
      have hyxl : execSeq step s (x :: y :: l) = execSeq step s ([x, y] ++ l) := rfl
      rw [hxyl, hyxl, execSeq_append, execSeq_append]
      rcases hComm y x s hs with ⟨s', h1, h2, _⟩
      rw [h1, h2]
  | trans _ _ ih1 ih2 =>
      intro s hs
      exact (ih1 hs).trans (ih2 hs)

end RoundSerializability

/-! ## 5. Huet/Robinson Acyclicity Soundness (No Finite Solution to Cyclic Occurs) -/

mutual
def foSize : FOTerm → Nat
  | .var _ => 1
  | .app _ args => 1 + foSizeList args

def foSizeList : List FOTerm → Nat
  | [] => 0
  | t :: ts => foSize t + foSizeList ts
end

mutual
theorem foSize_applySub_ge (τ : FOSubst) (x : Nat) :
    ∀ t, occursFO x t = true → foSize (τ x) ≤ foSize (applySub τ t)
  | .var y, h => by
      simp only [occursFO, beq_iff_eq] at h
      subst h
      exact Nat.le_refl _
  | .app f as, h => by
      simp only [occursFO] at h
      have hlt := foSizeList_applySub_ge τ x as h
      simp only [applySub, foSize]
      omega

theorem foSizeList_applySub_ge (τ : FOSubst) (x : Nat) :
    ∀ ts, occursFOList x ts = true → foSize (τ x) ≤ foSizeList (applySubList τ ts)
  | [], h => by simp [occursFOList] at h
  | t :: ts, h => by
      simp only [occursFOList, Bool.or_eq_true] at h
      simp only [applySubList, foSizeList]
      rcases h with h1 | h2
      · have := foSize_applySub_ge τ x t h1; omega
      · have := foSizeList_applySub_ge τ x ts h2; omega
end

/-- **Theorem 7 (Acyclicity / Occurs-Check Soundness):**
    If variable `x` occurs strictly inside compound term `app f as`, then NO finite
    first-order substitution `τ` can ever equate `var x` and `app f as`. -/
theorem occurs_implies_no_finite_unifier {x : Nat} {f : String} {as : List FOTerm}
    (hocc : occursFO x (.app f as) = true) :
    ∀ τ : FOSubst, applySub τ (.var x) ≠ applySub τ (.app f as) := by
  intro τ heq
  simp only [occursFO] at hocc
  have hge := foSizeList_applySub_ge τ x as hocc
  have hsz : foSize (applySub τ (.var x)) = foSize (applySub τ (.app f as)) :=
    congrArg foSize heq
  simp only [applySub, foSize] at hsz
  omega

/-! ## 6. Chaff / SICStus 1-or-2-Watch Residual Disequation Soundness -/

inductive ResidualWatch where
  | equal    : ResidualWatch
  | conflict : ResidualWatch
  | watch1   : Nat → ResidualWatch
  | watch2   : Nat → Nat → ResidualWatch
  deriving Repr, BEq, DecidableEq

def combineResidual : ResidualWatch → ResidualWatch → ResidualWatch
  | .conflict, _ => .conflict
  | _, .conflict => .conflict
  | .equal, r => r
  | l, _ => l

mutual
def findResidual : FOTerm → FOTerm → ResidualWatch
  | .var v, .var w => if v == w then .equal else .watch2 v w
  | .var v, .app _ _ => .watch1 v
  | .app _ _, .var v => .watch1 v
  | .app f as, .app g bs =>
      if f == g && as.length == bs.length then findResidualList as bs else .conflict

def findResidualList : List FOTerm → List FOTerm → ResidualWatch
  | [], [] => .equal
  | a :: as, b :: bs => combineResidual (findResidual a b) (findResidualList as bs)
  | _, _ => .conflict
end

def ResidualHolds (τ : FOSubst) (a b : FOTerm) : ResidualWatch → Prop
  | .equal => applySub τ a = applySub τ b
  | .conflict => applySub τ a ≠ applySub τ b
  | .watch1 v => τ v = .var v → applySub τ a ≠ applySub τ b
  | .watch2 v w => τ v = .var v → τ w = .var w → applySub τ a ≠ applySub τ b

def ResidualHoldsList (τ : FOSubst) (as bs : List FOTerm) : ResidualWatch → Prop
  | .equal => applySubList τ as = applySubList τ bs
  | .conflict => applySubList τ as ≠ applySubList τ bs
  | .watch1 v => τ v = .var v → applySubList τ as ≠ applySubList τ bs
  | .watch2 v w => τ v = .var v → τ w = .var w → applySubList τ as ≠ applySubList τ bs

theorem combineResidual_sound {τ : FOSubst} {a b : FOTerm} {as bs : List FOTerm}
    {r1 r2 : ResidualWatch}
    (h1 : ResidualHolds τ a b r1) (h2 : ResidualHoldsList τ as bs r2) :
    ResidualHoldsList τ (a :: as) (b :: bs) (combineResidual r1 r2) := by
  cases r1 <;> cases r2 <;> simp only [combineResidual, ResidualHolds, ResidualHoldsList, applySubList] at *
  all_goals
    try (rw [h1, h2])
    try (intro heq; injection heq with hhd htl; exact h1 hhd)
    try (intro heq; injection heq with hhd htl; exact h2 htl)
    try (intro hv heq; injection heq with hhd htl; exact h1 hv hhd)
    try (intro hv heq; injection heq with hhd htl; exact h2 hv htl)
    try (intro hv hw heq; injection heq with hhd htl; exact h1 hv hw hhd)
    try (intro hv hw heq; injection heq with hhd htl; exact h2 hv hw htl)

theorem applySubList_length (τ : FOSubst) : ∀ ts, (applySubList τ ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [applySubList, applySubList_length τ ts]

mutual
/-- **Theorem 8 (1-or-2-Watch Residual Disequation Soundness):**
    - `.equal`    ⇒ `a` and `b` are already identical under every `τ` (violated).
    - `.conflict` ⇒ `a` and `b` can NEVER unify under any `τ` (drop with 0 watches!).
    - `.watch1 v` ⇒ `a` and `b` stay distinct under every `τ` leaving `v` unbound (1 watch!).
    - `.watch2 v w` ⇒ `a` and `b` stay distinct under every `τ` leaving both `v, w` unbound (2 watches!). -/
theorem findResidual_sound (τ : FOSubst) :
    ∀ a b, ResidualHolds τ a b (findResidual a b)
  | .var v, .var w => by
      simp only [findResidual]
      by_cases hvw : (v == w) = true
      · simp only [hvw, ↓reduceIte, ResidualHolds]
        have heq : v = w := eq_of_beq hvw
        subst heq; rfl
      · simp only [hvw, Bool.false_eq_true, ↓reduceIte, ResidualHolds, applySub]
        intro hv hw heq
        rw [hv, hw] at heq
        injection heq with hve
        exact hvw (beq_iff_eq.mpr hve)
  | .var v, .app g bs => by
      simp only [findResidual, ResidualHolds, applySub]
      intro hv heq
      rw [hv] at heq
      cases heq
  | .app f as, .var v => by
      simp only [findResidual, ResidualHolds, applySub]
      intro hv heq
      rw [hv] at heq
      cases heq
  | .app f as, .app g bs => by
      simp only [findResidual]
      by_cases hfg : (f == g && as.length == bs.length) = true
      · simp only [hfg, ↓reduceIte]
        have hf : f = g := eq_of_beq (Bool.and_eq_true_iff.mp hfg).1
        subst hf
        have hlist := findResidualList_sound τ as bs
        cases hr : findResidualList as bs <;>
          simp only [hr, ResidualHolds, ResidualHoldsList, applySub] at hlist ⊢
        · rw [hlist]
        · intro heq; injection heq with _ hargs; exact hlist hargs
        · intro hv heq; injection heq with _ hargs; exact hlist hv hargs
        · intro hv hw heq; injection heq with _ hargs; exact hlist hv hw hargs
      · simp only [hfg, Bool.false_eq_true, ↓reduceIte, ResidualHolds, applySub]
        intro heq
        injection heq with hf hargs
        have hlen : as.length = bs.length := by
          have := congrArg List.length hargs
          simpa only [applySubList_length] using this
        have htrue : (f == g && as.length == bs.length) = true := by
          simp [hf, hlen]
        exact hfg htrue

theorem findResidualList_sound (τ : FOSubst) :
    ∀ as bs, ResidualHoldsList τ as bs (findResidualList as bs)
  | [], [] => rfl
  | [], _ :: _ => by
      simp only [findResidualList, ResidualHoldsList, applySubList]
      intro h; cases h
  | _ :: _, [] => by
      simp only [findResidualList, ResidualHoldsList, applySubList]
      intro h; cases h
  | a :: as, b :: bs => by
      simp only [findResidualList]
      exact combineResidual_sound (findResidual_sound τ a b) (findResidualList_sound τ as bs)
end

/-! ## 7. Miller Higher-Order Pattern Unification Soundness & Uniqueness (MGU) -/

inductive HOTerm where
  | bvar : Nat → HOTerm
  | cnst : String → HOTerm
  | lam  : HOTerm → HOTerm
  | app  : HOTerm → HOTerm → HOTerm
  deriving Repr, BEq, DecidableEq

def findSpinePos (j : Nat) : List Nat → Option Nat
  | [] => none
  | y :: rest => if y == j then some 0 else (findSpinePos j rest).map (· + 1)

def getSpineAt : List Nat → Nat → Option Nat
  | [], _ => none
  | y :: _, 0 => some y
  | _ :: rest, k + 1 => getSpineAt rest k

theorem getSpineAt_of_findSpinePos : ∀ (ys : List Nat) (j pos : Nat),
    findSpinePos j ys = some pos → pos < ys.length ∧ getSpineAt ys pos = some j
  | [], _, _, h => by simp [findSpinePos] at h
  | y :: rest, j, pos, h => by
      simp only [findSpinePos] at h
      by_cases hy : (y == j) = true
      · simp only [hy, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨Nat.zero_lt_succ _, by simp [getSpineAt, eq_of_beq hy]⟩
      · simp only [hy, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
        rcases h with ⟨p', hp', rfl⟩
        rcases getSpineAt_of_findSpinePos rest j p' hp' with ⟨hlt, hget⟩
        exact ⟨Nat.succ_lt_succ hlt, by simp [getSpineAt, hget]⟩

theorem findSpinePos_of_getSpineAt_nodup : ∀ (ys : List Nat) (pos j : Nat),
    ys.Nodup → getSpineAt ys pos = some j → findSpinePos j ys = some pos
  | [], _, _, _, h => by simp [getSpineAt] at h
  | y :: rest, 0, j, _, h => by
      simp only [getSpineAt, Option.some.injEq] at h
      subst h
      simp [findSpinePos]
  | y :: rest, p + 1, j, hnd, h => by
      simp only [getSpineAt] at h
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hnotmem, hnd'⟩
      have hmem : j ∈ rest := by
        clear hnotmem hnd'
        induction rest generalizing p with
        | nil => simp [getSpineAt] at h
        | cons z zs ih =>
            cases p with
            | zero =>
                simp only [getSpineAt, Option.some.injEq] at h
                subst h; simp
            | succ p' =>
                simp only [getSpineAt] at h
                exact List.mem_cons_of_mem z (ih p' h)
      have hne : (y == j) = false := by
        cases hbj : (y == j) with
        | false => rfl
        | true => exact absurd (eq_of_beq hbj ▸ hmem) hnotmem
      simp only [findSpinePos, hne, Bool.false_eq_true, ↓reduceIte]
      rw [findSpinePos_of_getSpineAt_nodup rest p j hnd' h]
      rfl

/-- Exact Miller pattern binder renaming (mirrors `millerRename` in `Core.lean`). -/
def hoRename (depth : Nat) (ys : List Nat) (extra : Nat) : HOTerm → Option HOTerm
  | .bvar k =>
      if k < extra then some (.bvar k)
      else
        let i := k - extra
        if i < depth then
          match findSpinePos i ys with
          | some pos => some (.bvar (extra + (ys.length - 1 - pos)))
          | none => none
        else some (.bvar (k - depth + ys.length))
  | .cnst s => some (.cnst s)
  | .lam b => (hoRename depth ys (extra + 1) b).map .lam
  | .app f a =>
      match hoRename depth ys extra f, hoRename depth ys extra a with
      | some f', some a' => some (.app f' a')
      | _, _ => none

/-- Number of surrounding binders needed to close an applicative Miller term. -/
def HOTerm.looseBound : HOTerm → Nat
  | .bvar i => i + 1
  | .cnst _ => 0
  | .lam body => body.looseBound - 1
  | .app f a => max f.looseBound a.looseBound

theorem hoRename_eq_self_of_looseBound (depth : Nat) (spine : List Nat) (t : HOTerm)
    (extra : Nat) (inside : t.looseBound ≤ extra) : hoRename depth spine extra t = some t := by
  induction t generalizing extra with
  | bvar i =>
    have small : i < extra := inside
    simp [hoRename, small]
  | cnst c => rfl
  | lam body ih =>
    have h : body.looseBound ≤ extra + 1 := by simp [HOTerm.looseBound] at inside; omega
    simp [hoRename, ih _ h]
  | app f a hf ha =>
    have sub := Nat.max_le.mp inside
    simp [hoRename, hf _ sub.1, ha _ sub.2]

theorem hoRename_empty_eq_self (t : HOTerm) (extra : Nat) :
    hoRename 0 [] extra t = some t := by
  induction t generalizing extra with
  | bvar i => simp [hoRename]
  | cnst c => rfl
  | lam body ih => simp [hoRename, ih]
  | app f a hf ha => simp [hoRename, hf, ha]

/-- Looking through the bound head of a nonempty application exposes no redex. -/
theorem hoDeref_bound_head (k i : Nat) (a : Term) (args : List Term) (e : HOEnv) :
    ((hoDerefFuel (k + 2) (.app "@apply" (.bvar i :: a :: args))).run {e with fuel := none}) =
      (.ok (.app "@apply" (.bvar i :: a :: args)), {e with fuel := none}) := by
  rfl

/-- Parallel β-application of a `ys.length`-ary lambda body to spine `ys` under `extra` inner binders. -/
def hoApplySpine (depth : Nat) (ys : List Nat) (extra : Nat) : HOTerm → HOTerm
  | .bvar k =>
      if k < extra then .bvar k
      else
        let j := k - extra
        if j < ys.length then
          match getSpineAt ys (ys.length - 1 - j) with
          | some y => .bvar (extra + y)
          | none => .bvar k
        else .bvar (k - ys.length + depth)
  | .cnst s => .cnst s
  | .lam b => .lam (hoApplySpine depth ys (extra + 1) b)
  | .app f a => .app (hoApplySpine depth ys extra f) (hoApplySpine depth ys extra a)

/-- **Theorem 9a (Miller Higher-Order Pattern Soundness):**
    Whenever `hoRename depth ys extra rhs = some sol`, applying `sol` to the bound-variable
    spine `ys` recovers `rhs` identically. -/
theorem hoRename_beta_inverse (depth : Nat) (ys : List Nat) :
    ∀ extra t sol, hoRename depth ys extra t = some sol →
      hoApplySpine depth ys extra sol = t
  | extra, .cnst s, sol, h => by
      simp only [hoRename, Option.some.injEq] at h
      subst h; rfl
  | extra, .lam b, sol, h => by
      simp only [hoRename, Option.map_eq_some_iff] at h
      rcases h with ⟨b', hb', rfl⟩
      simp only [hoApplySpine]
      exact congrArg HOTerm.lam (hoRename_beta_inverse depth ys (extra + 1) b b' hb')
  | extra, .app f a, sol, h => by
      simp only [hoRename] at h
      cases hf : hoRename depth ys extra f with
      | none => simp [hf] at h
      | some f' =>
          cases ha : hoRename depth ys extra a with
          | none => simp [hf, ha] at h
          | some a' =>
              simp only [hf, ha, Option.some.injEq] at h
              subst h
              simp only [hoApplySpine]
              rw [hoRename_beta_inverse depth ys extra f f' hf,
                  hoRename_beta_inverse depth ys extra a a' ha]
  | extra, .bvar k, sol, h => by
      simp only [hoRename] at h
      by_cases hlt : k < extra
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp [hoApplySpine, hlt]
      · simp only [hlt, ↓reduceIte] at h
        by_cases hd : k - extra < depth
        · simp only [hd, ↓reduceIte] at h
          cases hp : findSpinePos (k - extra) ys with
          | none => simp [hp] at h
          | some pos =>
              simp only [hp, Option.some.injEq] at h
              subst h
              rcases getSpineAt_of_findSpinePos ys (k - extra) pos hp with ⟨hpos, hget⟩
              have hnotlt : ¬ (extra + (ys.length - 1 - pos) < extra) := by omega
              have hsub : extra + (ys.length - 1 - pos) - extra = ys.length - 1 - pos := by omega
              have hjlt : ys.length - 1 - pos < ys.length := by omega
              have hinv : ys.length - 1 - (ys.length - 1 - pos) = pos := by omega
              simp only [hoApplySpine, hnotlt, ↓reduceIte, hsub, hjlt, hinv, hget]
              congr 1; omega
        · simp only [hd, ↓reduceIte, Option.some.injEq] at h
          subst h
          have hnotlt : ¬ (k - depth + ys.length < extra) := by omega
          have hnotj : ¬ (k - depth + ys.length - extra < ys.length) := by omega
          simp only [hoApplySpine, hnotlt, hnotj, ↓reduceIte]
          congr 1; omega

/-- **Theorem 9b (Miller Higher-Order Pattern Uniqueness — MGU):**
    For a distinct bound-variable spine `ys` (`ys.Nodup`, all `< depth`), the solution produced
    by `hoRename` is UNIQUE: any two candidate lambda bodies yielding the same β-application
    on spine `ys` are syntactically identical! -/
theorem hoApplySpine_injective (depth : Nat) (ys : List Nat)
    (hnd : ys.Nodup) (hlt_ys : ∀ y ∈ ys, y < depth) :
    ∀ extra s1 s2, hoApplySpine depth ys extra s1 = hoApplySpine depth ys extra s2 → s1 = s2
  | extra, .cnst a, .cnst b, h => by
      simp only [hoApplySpine] at h; exact h
  | extra, .lam a, .lam b, h => by
      simp only [hoApplySpine, HOTerm.lam.injEq] at h
      exact congrArg HOTerm.lam (hoApplySpine_injective depth ys hnd hlt_ys (extra + 1) a b h)
  | extra, .app f1 a1, .app f2 a2, h => by
      simp only [hoApplySpine, HOTerm.app.injEq] at h
      rw [hoApplySpine_injective depth ys hnd hlt_ys extra f1 f2 h.1,
          hoApplySpine_injective depth ys hnd hlt_ys extra a1 a2 h.2]
  | extra, .bvar k1, .bvar k2, h => by
      -- Every case of hoApplySpine on bvar maps into three disjoint bands:
      --   band 0: [0, extra)
      --   band 1: [extra, extra + depth) via injective spine lookup
      --   band 2: [extra + depth, ∞)
      have hget_lt : ∀ idx, idx < ys.length → ∃ y, getSpineAt ys idx = some y ∧ y < depth := by
        intro idx hidx
        have hmem_get : ∀ (zs : List Nat) (i : Nat), i < zs.length → ∃ y, getSpineAt zs i = some y ∧ y ∈ zs := by
          intro zs
          induction zs with
          | nil => intro i hi; simp at hi
          | cons z zs ih =>
              intro i hi
              cases i with
              | zero => exact ⟨z, rfl, by simp⟩
              | succ i' =>
                  rcases ih i' (Nat.lt_of_succ_lt_succ hi) with ⟨y, hg, hm⟩
                  exact ⟨y, hg, List.mem_cons_of_mem z hm⟩
        rcases hmem_get ys idx hidx with ⟨y, hg, hm⟩
        exact ⟨y, hg, hlt_ys y hm⟩
      simp only [hoApplySpine] at h
      by_cases h1 : k1 < extra <;> by_cases h2 : k2 < extra
      · simp only [h1, h2, ↓reduceIte] at h; exact h
      · simp only [h1, h2, ↓reduceIte] at h
        by_cases j2 : k2 - extra < ys.length
        · rcases hget_lt (ys.length - 1 - (k2 - extra)) (by omega) with ⟨y2, hg2, _⟩
          simp only [j2, ↓reduceIte, hg2, HOTerm.bvar.injEq] at h; omega
        · simp only [j2, ↓reduceIte, HOTerm.bvar.injEq] at h; omega
      · simp only [h1, h2, ↓reduceIte] at h
        by_cases j1 : k1 - extra < ys.length
        · rcases hget_lt (ys.length - 1 - (k1 - extra)) (by omega) with ⟨y1, hg1, _⟩
          simp only [j1, ↓reduceIte, hg1, HOTerm.bvar.injEq] at h; omega
        · simp only [j1, ↓reduceIte, HOTerm.bvar.injEq] at h; omega
      · simp only [h1, h2, ↓reduceIte] at h
        by_cases j1 : k1 - extra < ys.length <;> by_cases j2 : k2 - extra < ys.length
        · rcases hget_lt (ys.length - 1 - (k1 - extra)) (by omega) with ⟨y1, hg1, _⟩
          rcases hget_lt (ys.length - 1 - (k2 - extra)) (by omega) with ⟨y2, hg2, _⟩
          simp only [j1, j2, ↓reduceIte, hg1, hg2, HOTerm.bvar.injEq] at h
          have hy : y1 = y2 := by omega
          subst hy
          have p1 := findSpinePos_of_getSpineAt_nodup ys (ys.length - 1 - (k1 - extra)) y1 hnd hg1
          have p2 := findSpinePos_of_getSpineAt_nodup ys (ys.length - 1 - (k2 - extra)) y1 hnd hg2
          rw [p1] at p2
          injection p2 with hpos
          congr 1; omega
        · rcases hget_lt (ys.length - 1 - (k1 - extra)) (by omega) with ⟨y1, hg1, hy1⟩
          simp only [j1, j2, ↓reduceIte, hg1, HOTerm.bvar.injEq] at h; omega
        · rcases hget_lt (ys.length - 1 - (k2 - extra)) (by omega) with ⟨y2, hg2, hy2⟩
          simp only [j1, j2, ↓reduceIte, hg2, HOTerm.bvar.injEq] at h; omega
        · simp only [j1, j2, ↓reduceIte, HOTerm.bvar.injEq] at h
          congr 1; omega
  | extra, .bvar k1, .cnst _, h => by
      simp only [hoApplySpine] at h
      split at h <;> first | cases h | (split at h <;> first | cases h | (split at h <;> cases h))
  | extra, .bvar k1, .lam _, h => by
      simp only [hoApplySpine] at h
      split at h <;> first | cases h | (split at h <;> first | cases h | (split at h <;> cases h))
  | extra, .bvar k1, .app _ _, h => by
      simp only [hoApplySpine] at h
      split at h <;> first | cases h | (split at h <;> first | cases h | (split at h <;> cases h))
  | extra, .cnst _, .bvar k2, h => by
      simp only [hoApplySpine] at h
      split at h <;> first | cases h | (split at h <;> first | cases h | (split at h <;> cases h))
  | extra, .lam _, .bvar k2, h => by
      simp only [hoApplySpine] at h
      split at h <;> first | cases h | (split at h <;> first | cases h | (split at h <;> cases h))
  | extra, .app _ _, .bvar k2, h => by
      simp only [hoApplySpine] at h
      split at h <;> first | cases h | (split at h <;> first | cases h | (split at h <;> cases h))
  | _, .cnst _, .lam _, h => by cases h
  | _, .cnst _, .app _ _, h => by cases h
  | _, .lam _, .cnst _, h => by cases h
  | _, .lam _, .app _ _, h => by cases h
  | _, .app _ _, .cnst _, h => by cases h
  | _, .app _ _, .lam _, h => by cases h

/-! ## 8. Certified Positive & Negative Controls (Zero-Axiom Kernel Checks) -/

def hollowEq0 : FOTerm × FOTerm := (.var 0, .var 1)
def hollowEq1 : FOTerm × FOTerm := (.var 0, .app "1" [])
def hollowEq2 : FOTerm × FOTerm := (.var 1, .app "2" [])

theorem hollow_cube_pairwise_unifiable :
    (unifyFOAux 10 [hollowEq0, hollowEq1]).isSome = true ∧
    (unifyFOAux 10 [hollowEq0, hollowEq2]).isSome = true ∧
    (unifyFOAux 10 [hollowEq1, hollowEq2]).isSome = true := by
  decide

theorem hollow_cube_not_jointly_unifiable :
    (unifyFOAux 10 [hollowEq0, hollowEq1, hollowEq2]).isNone = true := by
  decide

theorem occurs_check_refuses_cycle :
    (unifyFOAux 10 [(.var 0, .app "f" [.var 0])]).isNone = true := by
  decide

theorem miller_scope_escape_refused :
    hoRename 2 [1] 0 (.bvar 0) = none := by
  rfl

theorem miller_projection_ok :
    hoRename 2 [1] 0 (.app (.cnst "f") (.bvar 1)) = some (.app (.cnst "f") (.bvar 0)) := by
  rfl

theorem residual_watch_controls :
    findResidual (.app "f" [.var 0, .app "1" []]) (.app "f" [.app "a" [], .app "2" []]) = .conflict ∧
    findResidual (.app "f" [.var 0, .var 1]) (.app "f" [.app "1" [], .app "2" []]) = .watch1 0 ∧
    findResidual (.var 0) (.var 1) = .watch2 0 1 := by
  decide

/-! ## 9. M2 Higher-Order Miller Patterns, Scope Levels, Function βη, and Pair βη Controls -/

/-- **Theorem 10a (Universal Bound-Variable Scope-Escape Refusal):**
    For EVERY binder depth `depth`, spine `ys`, inner binder count `extra`, and bound variable
    index `k` with `extra ≤ k < extra + depth`, if `k - extra` does not appear in `ys`, then
    `hoRename depth ys extra (.bvar k) = none` (including parameterless `ys = []`!). -/
theorem hoRename_escape_refused (depth : Nat) (ys : List Nat) (extra k : Nat)
    (hle : extra ≤ k) (hlt : k - extra < depth) (hnot : findSpinePos (k - extra) ys = none) :
    hoRename depth ys extra (.bvar k) = none := by
  have hnotlt : ¬ k < extra := by omega
  simp only [hoRename, hnotlt, hlt, hnot, ↓reduceIte]

private def m2Run (st : HOState) (f : HOFiring) : HOVerdict :=
  hoStepDecideFuel 64 true false st f

private def m2AdmittedState : HOVerdict → Option HOState
  | .admitted r => some r.nextState
  | _ => none

/-- **Theorem 10 (M2 Scope-Level Soundness — Eigenvariable Escape Refused, Equal/Higher Level Admitted):**
    A variable at scope level 0 cannot capture a generative name minted at level 1, while a
    variable at level 2 can. -/
theorem m2_scope_level_controls :
    (let fInit : HOFiring := {
      base := {
        locals := 2, fresh := 1,
        makes := [{ label := .app "keep" [.loc 0, .loc 1, .fresh 0] }]
      },
      localLevels := [0, 2], freshLevels := [1]
    }
    match m2AdmittedState (m2Run emptyHOState fInit) with
    | none => false
    | some st1 =>
        (m2Run st1 { base := { tells := [(.var 0, .name 0)] } } == .refused .rUnsolvable) &&
        hoIsAdmitted (m2Run st1 { base := { tells := [(.var 1, .name 0)], checks := [.cEqual (.var 1) (.name 0)] } })) = true := by
  decide

set_option maxHeartbeats 400000 in
/-- **Theorem 11 (M2 Scope-Level Lowering Persists Across Steps):**
    Unifying `?0` (level 0) with `(box $0)` where `$0` starts at level 2 lowers the promoted
    frame variable `?1` to level 0, so a subsequent step trying `?1 = @0` (level 1) refuses. -/
theorem m2_scope_lowering_persists :
    (let f0 : HOFiring := {
      base := {
        locals := 1, fresh := 1,
        makes := [{ label := .app "env" [.loc 0, .fresh 0] }]
      },
      localLevels := [0], freshLevels := [1]
    }
    match m2AdmittedState (m2Run emptyHOState f0) with
    | none => false
    | some st1 =>
        let f1 : HOFiring := {
          base := {
            locals := 1,
            tells := [(.var 0, .app "box" [.loc 0])],
            makes := [{ label := .app "inner" [.loc 0] }]
          },
          localLevels := [2]
        }
        match m2AdmittedState (m2Run st1 f1) with
        | none => false
        | some st2 =>
            m2Run st2 { base := { tells := [(.var 1, .name 0)] } } == .refused .rUnsolvable) = true := by
  decide

/-- **Theorem 12 (M2 Wide-Miller Flex-Flex Intersection & Two-Form Binder Controls):**
    Same-head and distinct-head flex-flex Miller equations solve to their exact spine intersection,
    Miller pruning drops forbidden bound variables from nested flexible heads, bare body variables
    `(lam $0) = (lam ^0)` conservatively admit de Bruijn bodies as data (matching `Core`), while
    parameterless 0-ary Miller holes `(lam (@apply $0)) = (lam ^0)` refuse dangling binder escape
    (`BinderBody.parameterless_no_model`) and admit closed bodies `(lam (@apply $0)) = (lam 7)`. -/
theorem m2_wide_miller_controls :
    (hoIsAdmitted (m2Run emptyHOState { base := { locals := 1, tells := [(.lam (.loc 0), .lam (.bvar 0))] } }) &&
    (m2Run emptyHOState { base := { locals := 1, tells := [(.lam (.app "@apply" [.loc 0]), .lam (.bvar 0))] } } == .refused .rUnsolvable) &&
    hoIsAdmitted (m2Run emptyHOState {
      base := {
        locals := 1,
        tells := [(.lam (.app "@apply" [.loc 0]), .lam (.code 7))],
        checks := [.cEqual (.loc 0) (.code 7), .cEqual (.app "@apply" [.loc 0]) (.code 7)]
      }
    }) &&
    hoIsAdmitted (m2Run emptyHOState {
      base := {
        locals := 1,
        tells := [
          (.lam (.lam (.app "@apply" [.loc 0, .bvar 0, .bvar 1])),
           .lam (.lam (.app "@apply" [.loc 0, .bvar 1, .bvar 0]))),
          (.app "@apply" [.loc 0, .code 1, .code 2], .code 42)
        ],
        checks := [.cEqual (.app "@apply" [.loc 0, .code 9, .code 8]) (.code 42)]
      }
    }) &&
    hoIsAdmitted (m2Run emptyHOState {
      base := {
        locals := 2,
        tells := [
          (.lam (.lam (.lam (.app "@apply" [.loc 0, .bvar 2, .bvar 1]))),
           .lam (.lam (.lam (.app "@apply" [.loc 1, .bvar 1, .bvar 0])))),
          (.lam (.app "@apply" [.loc 0, .code 10, .bvar 0]), .lam (.app "k" [.bvar 0]))
        ],
        checks := [.cEqual (.app "@apply" [.loc 1, .code 20, .code 99]) (.app "k" [.code 20])]
      }
    }) &&
    hoIsAdmitted (m2Run emptyHOState {
      base := {
        locals := 2,
        tells := [
          (.lam (.lam (.app "@apply" [.loc 0, .bvar 1])),
           .lam (.lam (.app "g" [.app "@apply" [.loc 1, .bvar 1, .bvar 0]]))),
          (.lam (.app "@apply" [.loc 1, .bvar 0, .code 1]), .lam (.app "tag" [.bvar 0]))
        ],
        checks := [
          .cEqual (.app "@apply" [.loc 1, .code 7, .code 2]) (.app "tag" [.code 7]),
          .cEqual (.app "@apply" [.loc 0, .code 7]) (.app "g" [.app "tag" [.code 7]])
        ]
      }
    })) = true := by
  decide

/-- **Theorem 13 (M2 Function βη and Pair βη Positive & Negative Controls):**
    Function η is opt-in (off refuses, on admits including self-η `$0 = (lam (@apply $0 ^0))`);
    pair βη is opt-in (off refuses, on admits including guarded split `$0 = (pair (snd $0) 7)`
    solving to `(pair 7 7)`), while bare cyclic occurs `$0 = (pair $0 7)` is STILL refused. -/
theorem m2_beta_eta_controls :
    (let stEta : HOState := { emptyHOState with etaEnabled := true }
    let stPair : HOState := { emptyHOState with pairEtaEnabled := true }
    (m2Run emptyHOState { base := { checks := [.cEqual (.lam (.app "@apply" [.app "f" [], .bvar 0])) (.app "f" [])] } }
      == .refused (.rGuard 0)) &&
    hoIsAdmitted (m2Run stEta { base := { checks := [.cEqual (.lam (.app "@apply" [.app "f" [], .bvar 0])) (.app "f" [])] } }) &&
    hoIsAdmitted (m2Run stEta {
      base := {
        locals := 1,
        tells := [
          (.loc 0, .lam (.app "@apply" [.loc 0, .bvar 0])),
          (.loc 0, .lam (.app "h" [.bvar 0]))
        ],
        checks := [.cEqual (.app "@apply" [.loc 0, .code 5]) (.app "h" [.code 5])]
      }
    }) &&
    (m2Run emptyHOState { base := { checks := [.cEqual (.app "pair" [.app "fst" [.app "p" []], .app "snd" [.app "p" []]]) (.app "p" [])] } }
      == .refused (.rGuard 0)) &&
    hoIsAdmitted (m2Run stPair {
      base := {
        locals := 1,
        tells := [(.loc 0, .app "pair" [.app "snd" [.loc 0], .code 7])],
        checks := [.cEqual (.loc 0) (.app "pair" [.code 7, .code 7])]
      }
    }) &&
    (m2Run stPair { base := { locals := 1, tells := [(.loc 0, .app "pair" [.loc 0, .code 7])] } }
      == .refused .rUnsolvable)) = true := by
  decide

private def m3Run (st : HOState) (f : HOFiring) : HOVerdict :=
  hoStepDecideFuel 16 true false st f

/-- **Theorem 14a (M3 Declarative Pure Region Queries & Aggregates):**
    Wildcard regions `(w _)` admit exact unsorted `QUERY` and `SIZE`/`SUM`/`MIN`/`MAX`/`BAG`
    aggregates, refuse incomplete queries / wrong sums, and refuse unbound local `(w $0)`
    under universal-over-all-solutions semantics. -/
theorem m3_query_agg_controls :
    (let wild := Term.app "_" []
     let fInit : HOFiring := {
       base := {
         makes := [
           { label := .app "w" [.code 4] },
           { label := .app "w" [.code 6] }
         ]
       }
     }
     match m2AdmittedState (m3Run emptyHOState fInit) with
     | none => false
     | some st1 =>
         let patW := Term.app "w" [wild]
         hoIsAdmitted (m3Run st1 { hoChecks := [.declQuery 0 patW [2, 1]] }) &&
         (m3Run st1 { hoChecks := [.declQuery 0 patW [1]] } == .refused (.rGuard 0)) &&
         (m3Run st1 { base := { locals := 1 }, hoChecks := [.declQuery 0 (.app "w" [.loc 0]) [1, 2]] } == .refused (.rGuard 0)) &&
         hoIsAdmitted (m3Run st1 {
           hoChecks := [
             .declAgg 0 patW (-1) (.aggSize 2),
             .declAgg 0 patW 0 (.aggSum 10),
             .declAgg 0 patW 0 (.aggMin 4),
             .declAgg 0 patW 0 (.aggMax 6),
             .declAgg 0 patW (-1) (.aggBag [.app "w" [.code 6], .app "w" [.code 4]])
           ]
         }) &&
         (m3Run st1 { hoChecks := [.declAgg 0 patW 0 (.aggSum 9)] } == .refused (.rGuard 0))) = true := by
  decide

private def m3Wild : Term := .app "_" []
private def m3PatW : Term := .app "w" [m3Wild]
private def m3PatTag : Term := .app "tag" [m3Wild, m3Wild]

private def m3BestInit1 : HOFiring := {
  base := {
    makes := [
      { label := .app "tag" [.app "a" [], .code 4] },
      { label := .app "tag" [.app "b" [], .code 6] }
    ]
  }
}

private def m3BestStep2 : HOFiring := {
  base := {
    makes := [
      { label := .app "tag" [.app "c" [], .code 6] },
      { label := .app "w" [.code 4] },
      { label := .app "w" [.code 9223372036854775807] }
    ]
  }
}

private def m3BestState1 : HOState :=
  match m2AdmittedState (m3Run emptyHOState m3BestInit1) with
  | some s => s
  | none => emptyHOState

private def m3BestState2 : HOState :=
  match m2AdmittedState (m3Run m3BestState1 m3BestStep2) with
  | some s => s
  | none => emptyHOState

/-- **Theorem 14b (M3 Live Maximality, Ties & Signed 64-bit Overflow):**
    `BEST` argmax admits unique winners, refuses dominated candidates, distinguishes non-strict
    vs `strict_unique` ties, and signed 64-bit `SUM` overflow declines with `noVerdict`. -/
theorem m3_best_tie_and_overflow_controls :
    (hoIsAdmitted (m3Run emptyHOState m3BestInit1) &&
     hoIsAdmitted (m3Run m3BestState1 { hoChecks := [.declBest 0 m3PatTag 2 1 true] }) &&
     (m3Run m3BestState1 { hoChecks := [.declBest 0 m3PatTag 1 1 false] } == .refused (.rGuard 0)) &&
     hoIsAdmitted (m3Run m3BestState1 m3BestStep2) &&
     hoIsAdmitted (m3Run m3BestState2 { hoChecks := [.declBest 0 m3PatTag 2 1 false] }) &&
     (m3Run m3BestState2 { hoChecks := [.declBest 0 m3PatTag 2 1 true] } == .refused (.rGuard 0)) &&
     (m3Run m3BestState2 { hoChecks := [.declAgg 0 m3PatW 0 (.aggSum 10)] } == .noVerdict)) = true := by
  decide

private def m3SchemaInit : HOFiring := {
  base := {
    makes := [
      { label := .app "tag" [.app "a" [], .code 4] },
      { label := .app "tag" [.app "b" [], .code 6] },
      { label := .app "tag" [.loc 0, .code 100], schemaLocals := 1 }
    ]
  }
}

private def m3SchemaState : HOState :=
  match m2AdmittedState (m3Run emptyHOState m3SchemaInit) with
  | some s => s
  | none => emptyHOState

/-- **Theorem 14c (M3 Stored-Schema Undetermined vs Definite `BEST` Loss Priority):**
    When a stored schema overlaps a `BEST` region, an undefeated candidate declines with `noVerdict`,
    while a candidate definitely dominated by another concrete row is still refused (`rGuard 0`). -/
theorem m3_schema_priority_controls :
    (hoIsAdmitted (m3Run emptyHOState m3SchemaInit) &&
     (m3Run m3SchemaState { hoChecks := [.declBest 0 m3PatTag 2 1 false] } == .noVerdict) &&
     (m3Run m3SchemaState { hoChecks := [.declBest 0 m3PatTag 1 1 false] } == .refused (.rGuard 0))) = true := by
  decide

/-! ## 15. Lawful `BEq Term`, Universal Two-Form Binders, and M4 Rational/EUF Laws -/

mutual
theorem termBeq_iff : ∀ s t : Term, Term.beq s t = true ↔ s = t
  | .app f as, .app g bs => by
      simp only [Term.beq, Bool.and_eq_true, beq_iff_eq, Term.app.injEq]
      exact and_congr Iff.rfl (termBeqList_iff as bs)
  | .code a, .code b => by simp [Term.beq]
  | .str a, .str b => by simp [Term.beq]
  | .name a, .name b => by simp [Term.beq]
  | .var a, .var b => by simp [Term.beq]
  | .loc a, .loc b => by simp [Term.beq]
  | .fresh a, .fresh b => by simp [Term.beq]
  | .bvar a, .bvar b => by simp [Term.beq]
  | .lam a, .lam b => by
      simp only [Term.beq, Term.lam.injEq]
      exact termBeq_iff a b
  | .app _ _, .code _ | .app _ _, .str _ | .app _ _, .name _ | .app _ _, .var _
  | .app _ _, .loc _ | .app _ _, .fresh _ | .app _ _, .bvar _ | .app _ _, .lam _
  | .code _, .app _ _ | .code _, .str _ | .code _, .name _ | .code _, .var _
  | .code _, .loc _ | .code _, .fresh _ | .code _, .bvar _ | .code _, .lam _
  | .str _, .app _ _ | .str _, .code _ | .str _, .name _ | .str _, .var _
  | .str _, .loc _ | .str _, .fresh _ | .str _, .bvar _ | .str _, .lam _
  | .name _, .app _ _ | .name _, .code _ | .name _, .str _ | .name _, .var _
  | .name _, .loc _ | .name _, .fresh _ | .name _, .bvar _ | .name _, .lam _
  | .var _, .app _ _ | .var _, .code _ | .var _, .str _ | .var _, .name _
  | .var _, .loc _ | .var _, .fresh _ | .var _, .bvar _ | .var _, .lam _
  | .loc _, .app _ _ | .loc _, .code _ | .loc _, .str _ | .loc _, .name _
  | .loc _, .var _ | .loc _, .fresh _ | .loc _, .bvar _ | .loc _, .lam _
  | .fresh _, .app _ _ | .fresh _, .code _ | .fresh _, .str _ | .fresh _, .name _
  | .fresh _, .var _ | .fresh _, .loc _ | .fresh _, .bvar _ | .fresh _, .lam _
  | .bvar _, .app _ _ | .bvar _, .code _ | .bvar _, .str _ | .bvar _, .name _
  | .bvar _, .var _ | .bvar _, .loc _ | .bvar _, .fresh _ | .bvar _, .lam _
  | .lam _, .app _ _ | .lam _, .code _ | .lam _, .str _ | .lam _, .name _
  | .lam _, .var _ | .lam _, .loc _ | .lam _, .fresh _ | .lam _, .bvar _ => by
      simp [Term.beq]

theorem termBeqList_iff : ∀ as bs : List Term, Term.beqList as bs = true ↔ as = bs
  | [], [] => by simp [Term.beqList]
  | [], _ :: _ => by simp [Term.beqList]
  | _ :: _, [] => by simp [Term.beqList]
  | a :: as, b :: bs => by
      simp only [Term.beqList, Bool.and_eq_true, List.cons.injEq]
      exact and_congr (termBeq_iff a b) (termBeqList_iff as bs)
end

private theorem term_beq_eq_iff (a b : Term) : (a == b) = true ↔ a = b :=
  termBeq_iff a b

private theorem term_beq_refl (a : Term) : (a == a) = true :=
  (term_beq_eq_iff a a).mpr rfl

/-- **Theorem 15a (Universal Core-Conservative Body-Variable Theorem):**
    For every de Bruijn index `n : Nat`, a bare body variable under a binder
    `(lam $0) = (lam ^n)` is admitted by `HigherOrder` (conservatively extending `Core`
    so de Bruijn syntax patterns match bodies as data without false refusal). -/
theorem ho_bodyVar_under_lam_admits_all_bvars (n : Nat) :
    hoIsAdmitted (m2Run emptyHOState { base := { locals := 1, tells := [(.lam (.loc 0), .lam (.bvar n))] } }) = true := by
  rfl

/-- **Theorem 15b (Universal 0-ary Parameterless Miller Hole Admission on Closed Codes):**
    For every closed integer code `c : Int`, the explicit 0-ary Miller hole
    `(lam (@apply $0)) = (lam c)` is admitted universally, and `hoDerefFuel` collapses
    `(@apply $0)` directly to `c` once `$0` is bound to `c`. -/
theorem ho_miller0_under_lam_admits_all_codes (c : Int) :
    hoIsAdmitted (m2Run emptyHOState {
      base := {
        locals := 1,
        tells := [(.lam (.app "@apply" [.loc 0]), .lam (.code c))]
      }
    }) = true := by
  rfl

theorem ho_miller0_deref_collapses_all_codes (c : Int) :
    ((hoDerefFuel 4 (.app "@apply" [.loc 0])).run).run { vbinds := [(.vLocal 0, .code c)] } =
      (.ok (.code c), { vbinds := [(.vLocal 0, .code c)] }) := by
  rfl

/-- **Theorem 15c (Parameterless Miller Escape Refusal — `BinderBody.parameterless_no_model`):**
    The explicit 0-ary Miller hole `(lam (@apply $0)) = (lam ^0)` refuses dangling binder escape. -/
theorem ho_miller0_parameterless_no_model :
    m2Run emptyHOState { base := { locals := 1, tells := [(.lam (.app "@apply" [.loc 0]), .lam (.bvar 0))] } }
      = .refused .rUnsolvable := by
  rfl

/-- **Theorem 16a (EUF Congruence-Closure Reflexivity):**
    For every term table `ts`, union-find array `uf`, and term `a`, `hoCCEquiv ts uf a a = true`. -/
theorem hoCCEquiv_refl (ts : Array Term) (uf : Array Nat) (a : Term) :
    hoCCEquiv ts uf a a = true := by
  simp [hoCCEquiv, term_beq_refl]

/-- **Theorem 16b (EUF Congruence-Closure Symmetry):**
    For every `ts`, `uf`, and terms `a, b`, `hoCCEquiv ts uf a b = true → hoCCEquiv ts uf b a = true`. -/
theorem hoCCEquiv_symm (ts : Array Term) (uf : Array Nat) (a b : Term)
    (h : hoCCEquiv ts uf a b = true) : hoCCEquiv ts uf b a = true := by
  unfold hoCCEquiv at h ⊢
  by_cases hab : (a == b) = true
  · have hEq : a = b := (term_beq_eq_iff a b).mp hab
    subst hEq
    simp [term_beq_refl]
  · simp [hab] at h
    have hba : (b == a) = false := by
      cases h' : (b == a) with
      | false => rfl
      | true =>
          have hEq : b = a := (term_beq_eq_iff b a).mp h'
          exact absurd ((term_beq_eq_iff a b).mpr hEq.symm) hab
    simp [hba]
    cases hia : hoIdxOf ts a <;> cases hib : hoIdxOf ts b <;> simp [hia, hib] at h ⊢
    exact h.symm

/-- **Theorem 16c (EUF Congruence-Closure Transitivity):**
    For every `ts`, `uf`, and terms `a, b, c`,
    `hoCCEquiv ts uf a b = true → hoCCEquiv ts uf b c = true → hoCCEquiv ts uf a c = true`. -/
theorem hoCCEquiv_trans (ts : Array Term) (uf : Array Nat) (a b c : Term)
    (hab : hoCCEquiv ts uf a b = true) (hbc : hoCCEquiv ts uf b c = true) :
    hoCCEquiv ts uf a c = true := by
  by_cases heq1 : (a == b) = true
  · have h1 : a = b := (term_beq_eq_iff a b).mp heq1
    subst h1; exact hbc
  · by_cases heq2 : (b == c) = true
    · have h2 : b = c := (term_beq_eq_iff b c).mp heq2
      subst h2; exact hab
    · unfold hoCCEquiv at hab hbc ⊢
      simp [heq1] at hab
      simp [heq2] at hbc
      by_cases heq3 : (a == c) = true
      · simp [heq3]
      · simp [heq3]
        cases hia : hoIdxOf ts a <;> cases hib : hoIdxOf ts b <;> cases hic : hoIdxOf ts c <;>
          simp [hia, hib, hic] at hab hbc ⊢
        exact hab.trans hbc

private def m4Run (st : HOState) (f : HOFiring) : HOVerdict :=
  hoStepDecideFuel 24 true false st f

private def m4RatState : HOState := { emptyHOState with rationalEnabled := true }

private def m4BubbleState : HOState := {
  emptyHOState with
  eqBubbles := [
    (.app "a" [], .app "b" []),
    (.app "b" [], .app "c" [])
  ]
}

/-- **Theorem 17 (M4 Rational-Tree Profile & Declarative Ground EUF Bubble Controls):**
    1. Finite default refuses cyclic `X = f(X)` and recursive type `A = arrow(A, B)`.
    2. Opt-in rational profile (`rationalEnabled = true`) admits `X = f(X)`, `Y = f(Y)` and
       proves unique-fixpoint bisimilarity `EQ X Y`, plus recursive type `A = arrow(A, B)`.
    3. Absence non-transfer witness: `NONE (f ?0)` is refused on a rational cycle.
    4. Ground EUF bubbles prove transitivity, symmetry, congruence `f(a, g(c)) = f(c, g(a))`,
       and lazy refresh after variable binding, while refusing unrelated `f(a) = f(d)`,
       preserving finite-profile acyclicity refusal under bubbles, and revoking inference on clear. -/
theorem m4_rational_and_euf_controls :
    (let fCyc : HOFiring := { base := { locals := 1, tells := [(.loc 0, .app "f" [.loc 0])] } }
     let fRecTy : HOFiring := {
       base := {
         locals := 2,
         tells := [(.loc 0, .app "arrow" [.loc 0, .loc 1]), (.loc 1, .app "int" [])],
         checks := [.cEqual (.loc 0) (.app "arrow" [.loc 0, .app "int" []])]
       }
     }
     let fBisim : HOFiring := {
       base := {
         locals := 2,
         tells := [(.loc 0, .app "f" [.loc 0]), (.loc 1, .app "f" [.loc 1])],
         checks := [.cEqual (.loc 0) (.loc 1)]
       }
     }
     let fAbsSetup : HOFiring := {
       base := {
         locals := 1,
         tells := [(.loc 0, .app "f" [.loc 0])],
         makes := [
           { label := .app "f" [.loc 0] },
           { label := .app "g" [.app "g" [.app "z" []]] }
         ]
       }
     }
     let stAbs := match m2AdmittedState (m4Run m4RatState fAbsSetup) with | some s => s | none => m4RatState
     let fAbsRef : HOFiring := {
       base := {
         locals := 1,
         tells := [(.loc 0, .app "f" [.loc 0])],
         checks := [.cNone 0 (.app "f" [.loc 0])]
       }
     }
     let fAbsDistinct : HOFiring := {
       base := {
         locals := 1,
         tells := [(.loc 0, .app "g" [.loc 0])],
         checks := [.cNone 0 (.app "g" [.loc 0])]
       }
     }
     let fEufPos : HOFiring := {
       base := {
         checks := [
           .cEqual (.app "a" []) (.app "c" []),
           .cEqual (.app "c" []) (.app "a" []),
           .cEqual (.app "f" [.app "a" [], .app "g" [.app "c" []]])
                   (.app "f" [.app "c" [], .app "g" [.app "a" []]]),
           .cDifferent (.app "f" [.app "a" []]) (.app "f" [.app "d" []])
         ]
       }
     }
     let fEufNeg : HOFiring := {
       base := { checks := [.cEqual (.app "f" [.app "a" []]) (.app "f" [.app "d" []])] }
     }
     let fLazyCC : HOFiring := {
       base := {
         locals := 1,
         tells := [(.loc 0, .app "a" []), (.app "h" [.loc 0], .app "h" [.app "b" []])],
         checks := [.cEqual (.app "h" [.loc 0]) (.app "h" [.app "c" []])]
       }
     }
     let fCleared : HOFiring := {
       base := { checks := [.cEqual (.app "a" []) (.app "c" [])] }
     }
     (m4Run emptyHOState fCyc == .refused .rUnsolvable) &&
     (m4Run emptyHOState fRecTy == .refused .rUnsolvable) &&
     hoIsAdmitted (m4Run m4RatState fCyc) &&
     hoIsAdmitted (m4Run m4RatState fBisim) &&
     hoIsAdmitted (m4Run m4RatState fRecTy) &&
     hoIsAdmitted (m4Run m4RatState fAbsSetup) &&
     (m4Run stAbs fAbsRef == .refused (.rGuard 0)) &&
     hoIsAdmitted (m4Run stAbs fAbsDistinct) &&
     hoIsAdmitted (m4Run m4BubbleState fEufPos) &&
     (m4Run m4BubbleState fEufNeg == .refused (.rGuard 0)) &&
     (m4Run m4BubbleState fCyc == .refused .rUnsolvable) &&
     hoIsAdmitted (m4Run m4BubbleState fLazyCC) &&
     (m4Run emptyHOState fCleared == .refused (.rGuard 0))) = true := by
  decide

#print axioms unifyFOAux_sound
#print axioms unifyFOAux_mgu
#print axioms disequation_consistency
#print axioms apart_entailed_of_refuted_extension
#print axioms evalArithSpec_sound
#print axioms round_perm_eq
#print axioms occurs_implies_no_finite_unifier
#print axioms findResidual_sound
#print axioms hoRename_beta_inverse
#print axioms hoApplySpine_injective
#print axioms hollow_cube_pairwise_unifiable
#print axioms hollow_cube_not_jointly_unifiable
#print axioms occurs_check_refuses_cycle
#print axioms miller_scope_escape_refused
#print axioms miller_projection_ok
#print axioms residual_watch_controls
#print axioms hoRename_escape_refused
#print axioms m2_scope_level_controls
#print axioms m2_scope_lowering_persists
#print axioms m2_wide_miller_controls
#print axioms m2_beta_eta_controls
#print axioms m3_query_agg_controls
#print axioms m3_best_tie_and_overflow_controls
#print axioms m3_schema_priority_controls
#print axioms termBeq_iff
#print axioms ho_bodyVar_under_lam_admits_all_bvars
#print axioms hoRename_eq_self_of_looseBound
#print axioms hoRename_empty_eq_self
#print axioms hoDeref_bound_head
#print axioms ho_miller0_under_lam_admits_all_codes
#print axioms ho_miller0_deref_collapses_all_codes
#print axioms ho_miller0_parameterless_no_model
#print axioms hoCCEquiv_refl
#print axioms hoCCEquiv_symm
#print axioms hoCCEquiv_trans
#print axioms m4_rational_and_euf_controls

end TCalcSpec.Theory
