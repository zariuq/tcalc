/-
  TCalcSpec.EngineV2Proofs: Machine-checked soundness, completeness, and
  invariant-preservation theorems directly on the shipped `TCalcSpec.EngineV2`
  executable functions.

  Zero sorries, zero custom axioms (verified via `#print axioms`):
    1. Huet Union-Find + Single 3-Color Cycle Check (`ufUnifyWorklist_sound_models`,
       `ufUnifyWorklist_complete_models`, `ufCycleCheckCert_yields_model`,
       `ufUnifyAcyclic_sound`)
    2. Trail-Marked Selective Disequation Waking (`findWatchVar_apart_sound`,
       `findWatchVar_watch_unbound`, `ufUnifyWorklist_trailCovers`,
       `wakeDiseqFromMark_sound_witness`)
    3. Reversible Trail Rewind & Multi-Argument Indexing (`ufRewind_after_bind`,
       `ufRewind_restores_binds`, `argIndexLookup_complete`)
    4. Incremental Post-Step Rematching (`occMatchesTrigger_complete`,
       `isRuleAffected_complete_takes_reads`, `isRuleAffected_complete_guards`)
    5. Certified positive & negative controls for all four algorithms
-/

import TCalcSpec.EngineV2

namespace TCalcSpec.EngineV2.Proofs

open TCalcSpec
open TCalcSpec.EngineV2

/-! ## 0. Lawful Equality for `Term` and Unified `VarId` Substitution Semantics -/

mutual
theorem termEq_iff : ∀ a b : Term, termEq a b = true ↔ a = b
  | .app f as, .app g bs => by
      simp only [termEq, Bool.and_eq_true, beq_iff_eq, Term.app.injEq]
      exact and_congr Iff.rfl (termListEq_iff as bs)
  | .code a, .code b => by simp [termEq]
  | .str a, .str b => by simp [termEq]
  | .name a, .name b => by simp [termEq]
  | .var a, .var b => by simp [termEq]
  | .loc a, .loc b => by simp [termEq]
  | .fresh a, .fresh b => by simp [termEq]
  | .bvar a, .bvar b => by simp [termEq]
  | .lam a, .lam b => by
      simp only [termEq, Term.lam.injEq]
      exact termEq_iff a b
  | .app _ _, .code _ | .app _ _, .str _ | .app _ _, .name _
  | .app _ _, .var _ | .app _ _, .loc _ | .app _ _, .fresh _
  | .app _ _, .bvar _ | .app _ _, .lam _
  | .code _, .app _ _ | .code _, .str _ | .code _, .name _
  | .code _, .var _ | .code _, .loc _ | .code _, .fresh _
  | .code _, .bvar _ | .code _, .lam _
  | .str _, .app _ _ | .str _, .code _ | .str _, .name _
  | .str _, .var _ | .str _, .loc _ | .str _, .fresh _
  | .str _, .bvar _ | .str _, .lam _
  | .name _, .app _ _ | .name _, .code _ | .name _, .str _
  | .name _, .var _ | .name _, .loc _ | .name _, .fresh _
  | .name _, .bvar _ | .name _, .lam _
  | .var _, .app _ _ | .var _, .code _ | .var _, .str _
  | .var _, .name _ | .var _, .loc _ | .var _, .fresh _
  | .var _, .bvar _ | .var _, .lam _
  | .loc _, .app _ _ | .loc _, .code _ | .loc _, .str _
  | .loc _, .name _ | .loc _, .var _ | .loc _, .fresh _
  | .loc _, .bvar _ | .loc _, .lam _
  | .fresh _, .app _ _ | .fresh _, .code _ | .fresh _, .str _
  | .fresh _, .name _ | .fresh _, .var _ | .fresh _, .loc _
  | .fresh _, .bvar _ | .fresh _, .lam _
  | .bvar _, .app _ _ | .bvar _, .code _ | .bvar _, .str _
  | .bvar _, .name _ | .bvar _, .var _ | .bvar _, .loc _
  | .bvar _, .fresh _ | .bvar _, .lam _
  | .lam _, .app _ _ | .lam _, .code _ | .lam _, .str _
  | .lam _, .name _ | .lam _, .var _ | .lam _, .loc _
  | .lam _, .fresh _ | .lam _, .bvar _ => by
      simp [termEq]

theorem termListEq_iff : ∀ as bs : List Term, termListEq as bs = true ↔ as = bs
  | [], [] => by simp [termListEq]
  | _ :: _, [] => by simp [termListEq]
  | [], _ :: _ => by simp [termListEq]
  | a :: as, b :: bs => by
      simp only [termListEq, Bool.and_eq_true, List.cons.injEq]
      exact and_congr (termEq_iff a b) (termListEq_iff as bs)
end

theorem substIdList_eq_map (nFrame : Nat) (σ : Nat → Term) :
    ∀ ts, substIdList nFrame σ ts = ts.map (substId nFrame σ)
  | [] => rfl
  | t :: ts => by simp [substIdList, substIdList_eq_map nFrame σ ts]

mutual
theorem substId_congr (nFrame : Nat) (σ τ : Nat → Term) :
    ∀ t, (∀ v ∈ termVarIds nFrame t, σ v = τ v) →
      substId nFrame σ t = substId nFrame τ t
  | .var i, h => by
      simp only [substId]
      split
      · rename_i hlt; exact h i (by simp [termVarIds, hlt])
      · rfl
  | .loc j, h => h (nFrame + j) (by simp [termVarIds])
  | .lam b, h => congrArg Term.lam (substId_congr nFrame σ τ b h)
  | .app f args, h => congrArg (Term.app f) (substIdList_congr nFrame σ τ args h)
  | .code _, _ | .str _, _ | .name _, _ | .fresh _, _ | .bvar _, _ => rfl

theorem substIdList_congr (nFrame : Nat) (σ τ : Nat → Term) :
    ∀ ts, (∀ v ∈ termVarIdsList nFrame ts, σ v = τ v) →
      substIdList nFrame σ ts = substIdList nFrame τ ts
  | [], _ => rfl
  | a :: as, h => by
      simp only [substIdList, List.cons.injEq]
      exact ⟨substId_congr nFrame σ τ a (fun v hv => h v (List.mem_append_left _ hv)),
             substIdList_congr nFrame σ τ as (fun v hv => h v (List.mem_append_right _ hv))⟩
end

mutual
theorem substId_id_of (nFrame : Nat) (σ : Nat → Term) :
    ∀ t, (∀ v ∈ termVarIds nFrame t, σ v = idToVar nFrame v) →
      substId nFrame σ t = t
  | .var i, h => by
      simp only [substId]
      split
      · rename_i hlt; rw [h i (by simp [termVarIds, hlt])]; simp [idToVar, hlt]
      · rfl
  | .loc j, h => by
      simp only [substId]
      rw [h (nFrame + j) (by simp [termVarIds])]
      have hge : ¬ (nFrame + j < nFrame) := by omega
      have hsub : nFrame + j - nFrame = j := by omega
      simp [idToVar, hge, hsub]
  | .lam b, h => congrArg Term.lam (substId_id_of nFrame σ b h)
  | .app f args, h => congrArg (Term.app f) (substIdList_id_of nFrame σ args h)
  | .code _, _ | .str _, _ | .name _, _ | .fresh _, _ | .bvar _, _ => rfl

theorem substIdList_id_of (nFrame : Nat) (σ : Nat → Term) :
    ∀ ts, (∀ v ∈ termVarIdsList nFrame ts, σ v = idToVar nFrame v) →
      substIdList nFrame σ ts = ts
  | [], _ => rfl
  | a :: as, h => by
      simp only [substIdList, List.cons.injEq]
      exact ⟨substId_id_of nFrame σ a (fun v hv => h v (List.mem_append_left _ hv)),
             substIdList_id_of nFrame σ as (fun v hv => h v (List.mem_append_right _ hv))⟩
end

/-- A substitution `σ` models a `UFEnv` when every bound variable equals the
    substituted image of its right-hand side. -/
def ModelsEnv (σ : Nat → Term) (env : UFEnv) : Prop :=
  ∀ v rhs, env.getBind v = some rhs → σ v = substId env.nFrame σ rhs

/-- A substitution `σ` unifies a list of term equations. -/
def UnifiesTerms (nFrame : Nat) (σ : Nat → Term) (eqs : List (Term × Term)) : Prop :=
  ∀ p ∈ eqs, substId nFrame σ p.1 = substId nFrame σ p.2

theorem substId_of_varToId {nFrame : Nat} {σ : Nat → Term} {t : Term} {v : Nat}
    (hv : varToId nFrame t = some v) :
    substId nFrame σ t = σ v := by
  cases t with
  | var i =>
      simp only [varToId] at hv
      split at hv
      · rename_i hlt; cases hv; simp [substId, hlt]
      · cases hv
  | loc j =>
      simp only [varToId, Option.some.injEq] at hv; subst hv; simp [substId]
  | app _ _ | code _ | str _ | name _ | fresh _ | bvar _ | lam _ =>
      simp [varToId] at hv

theorem substId_idToVar (nFrame : Nat) (σ : Nat → Term) (v : Nat) :
    substId nFrame σ (idToVar nFrame v) = σ v := by
  unfold idToVar
  split
  · rename_i hlt; simp [substId, hlt]
  · rename_i hge
    have hadd : nFrame + (v - nFrame) = v := Nat.add_sub_of_le (Nat.le_of_not_lt hge)
    simp [substId, hadd]

/-! ## 1. Soundness & Completeness of Huet Union-Find + Single 3-Color Cycle Check -/

theorem ufDeref_preserves_model {fuel : Nat} {env : UFEnv} {σ : Nat → Term}
    (hM : ModelsEnv σ env) :
    ∀ {t x : Term}, ufDeref fuel env t = some x →
      substId env.nFrame σ t = substId env.nFrame σ x := by
  induction fuel with
  | zero => intro t x h; simp [ufDeref] at h
  | succ k ih =>
      intro t x h
      unfold ufDeref at h
      cases hv : varToId env.nFrame t with
      | none => simp [hv] at h; subst h; rfl
      | some vid =>
          simp only [hv] at h
          cases hb : env.getBind vid with
          | none => simp [hb] at h; subst h; rfl
          | some rhs =>
              simp only [hb] at h
              rw [substId_of_varToId hv, hM vid rhs hb]
              exact ih h

theorem ufDeref_unbound {fuel : Nat} {env : UFEnv} :
    ∀ {t x : Term} {v : Nat},
      ufDeref fuel env t = some x → varToId env.nFrame x = some v →
      env.getBind v = none := by
  induction fuel with
  | zero => intro _ _ _ h _; simp [ufDeref] at h
  | succ k ih =>
      intro t x v h hv
      unfold ufDeref at h
      cases hvt : varToId env.nFrame t with
      | none => simp [hvt] at h; subst h; rw [hvt] at hv; cases hv
      | some vid =>
          simp only [hvt] at h
          cases hb : env.getBind vid with
          | none => simp [hb] at h; subst h; rw [hvt] at hv; cases hv; exact hb
          | some rhs => simp only [hb] at h; exact ih h hv

theorem ensureSize_getBind (env : UFEnv) (vid w : Nat) :
    (env.ensureSize vid).getBind w = env.getBind w := by
  unfold UFEnv.ensureSize
  split
  · rfl
  · rename_i hnot
    unfold UFEnv.getBind
    dsimp only
    by_cases hw : w < env.binds.size
    · rw [Array.getElem?_append_left hw]
    · rw [Array.getElem?_append_right (Nat.le_of_not_lt hw)]
      have hnone : env.binds[w]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hw)
      rw [hnone]
      by_cases hlt : w - env.binds.size < vid + 1 - env.binds.size
      · simp [hlt]
      · have hnone1 : (Array.replicate (vid + 1 - env.binds.size) (none : Option Term))[w - env.binds.size]? = none :=
          Array.getElem?_eq_none (by simp; omega)
        simp [hnone1]

theorem ensureSize_size_gt (env : UFEnv) (vid : Nat) :
    vid < (env.ensureSize vid).binds.size := by
  unfold UFEnv.ensureSize
  split
  · assumption
  · dsimp only; rw [Array.size_append, Array.size_replicate]; omega

theorem ensureSize_nFrame (env : UFEnv) (vid : Nat) :
    (env.ensureSize vid).nFrame = env.nFrame := by
  unfold UFEnv.ensureSize; split <;> rfl

theorem ensureSize_trail (env : UFEnv) (vid : Nat) :
    (env.ensureSize vid).trail = env.trail := by
  unfold UFEnv.ensureSize; split <;> rfl

theorem bind_nFrame (env : UFEnv) (vid : Nat) (rhs : Term) :
    (env.bind vid rhs).nFrame = env.nFrame := by
  simp [UFEnv.bind, ensureSize_nFrame]

theorem bind_getBind_self (env : UFEnv) (vid : Nat) (rhs : Term) :
    (env.bind vid rhs).getBind vid = some rhs := by
  have hlt : vid < (env.ensureSize vid).binds.size := ensureSize_size_gt env vid
  simp [UFEnv.bind, UFEnv.getBind, hlt]

theorem bind_getBind_ne (env : UFEnv) (vid w : Nat) (rhs : Term) (hne : w ≠ vid) :
    (env.bind vid rhs).getBind w = env.getBind w := by
  have hlt : vid < (env.ensureSize vid).binds.size := ensureSize_size_gt env vid
  have hset : ((env.ensureSize vid).binds.set vid (some rhs) hlt)[w]? =
      (env.ensureSize vid).binds[w]? :=
    Array.getElem?_set_ne hlt hne.symm
  have hbase := ensureSize_getBind env vid w
  simpa [UFEnv.bind, UFEnv.getBind, hlt, hset] using hbase

theorem bind_trail (env : UFEnv) (vid : Nat) (rhs : Term) :
    (env.bind vid rhs).trail = env.trail.push vid := by
  simp [UFEnv.bind, ensureSize_trail]

theorem modelsEnv_of_bind_fresh {env : UFEnv} {σ : Nat → Term} {v : Nat} {rhs : Term}
    (hfree : env.getBind v = none)
    (hM : ModelsEnv σ (env.bind v rhs)) :
    ModelsEnv σ env ∧ σ v = substId env.nFrame σ rhs := by
  constructor
  · intro w t hgw
    by_cases hw : w = v
    · subst hw; rw [hfree] at hgw; cases hgw
    · have := hM w t (by rw [bind_getBind_ne env v w rhs hw]; exact hgw)
      simpa [bind_nFrame] using this
  · have := hM v rhs (bind_getBind_self env v rhs)
    simpa [bind_nFrame] using this

theorem modelsEnv_bind_of_models {env : UFEnv} {σ : Nat → Term} {v : Nat} {rhs : Term}
    (hM : ModelsEnv σ env)
    (heq : σ v = substId env.nFrame σ rhs) :
    ModelsEnv σ (env.bind v rhs) := by
  intro w t hgw
  rw [bind_nFrame]
  by_cases hw : w = v
  · subst hw; rw [bind_getBind_self] at hgw; cases hgw; exact heq
  · rw [bind_getBind_ne env v w rhs hw] at hgw; exact hM w t hgw

theorem zipTerms?_sound {nFrame : Nat} {σ : Nat → Term}
    {as bs : List Term} {ps : List (Term × Term)}
    (hz : zipTerms? as bs = some ps)
    (hu : UnifiesTerms nFrame σ ps) :
    substIdList nFrame σ as = substIdList nFrame σ bs := by
  induction as generalizing bs ps with
  | nil => cases bs with | nil => rfl | cons _ _ => simp [zipTerms?] at hz
  | cons a as ih =>
      cases bs with
      | nil => simp [zipTerms?] at hz
      | cons b bs =>
          simp only [zipTerms?, Option.map_eq_some_iff] at hz
          rcases hz with ⟨r, hr, rfl⟩
          have h1 : substId nFrame σ a = substId nFrame σ b := hu (a, b) (by simp)
          have h2 : UnifiesTerms nFrame σ r := fun p hp => hu p (by simp [hp])
          simp [substIdList, h1, ih hr h2]

theorem zipTerms?_of_substIdList_eq {nFrame : Nat} {σ : Nat → Term}
    {as bs : List Term} {ps : List (Term × Term)}
    (hz : zipTerms? as bs = some ps)
    (heq : substIdList nFrame σ as = substIdList nFrame σ bs) :
    UnifiesTerms nFrame σ ps := by
  induction as generalizing bs ps with
  | nil =>
      cases bs with
      | nil => simp [zipTerms?] at hz; subst hz; intro p hp; cases hp
      | cons _ _ => simp [zipTerms?] at hz
  | cons a as ih =>
      cases bs with
      | nil => simp [zipTerms?] at hz
      | cons b bs =>
          simp only [zipTerms?, Option.map_eq_some_iff] at hz
          rcases hz with ⟨r, hr, rfl⟩
          simp only [substIdList, List.cons.injEq] at heq
          intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hmem
          · exact heq.1
          · exact ih hr heq.2 p hmem

theorem ufUnifyWorklist_nFrame {fuel : Nat} {env env' : UFEnv} {eqs : List (Term × Term)}
    (hu : ufUnifyWorklist fuel env eqs = .unified env') :
    env'.nFrame = env.nFrame := by
  induction fuel generalizing env eqs with
  | zero =>
      cases eqs with
      | nil => simp [ufUnifyWorklist] at hu; subst hu; rfl
      | cons _ _ => simp [ufUnifyWorklist] at hu
  | succ k ih =>
      cases eqs with
      | nil => simp [ufUnifyWorklist] at hu; subst hu; rfl
      | cons p rest =>
          rcases p with ⟨a, b⟩
          simp only [ufUnifyWorklist] at hu
          cases hda : ufDeref (k + 1) env a <;> simp only [hda] at hu
          · cases hu
          cases hdb : ufDeref (k + 1) env b <;> simp only [hdb] at hu
          · cases hu
          rename_i x y
          by_cases hxy : termEq x y = true
          · simp only [hxy, ↓reduceIte] at hu; exact ih hu
          · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at hu
            cases hvx : varToId env.nFrame x <;> cases hvy : varToId env.nFrame y <;>
              simp only [hvx, hvy] at hu
            · cases x <;> cases y <;> simp only at hu
              all_goals try cases hu
              · rename_i fx ax fy ay
                by_cases hfg : (fx == fy) = true
                · simp only [hfg, ↓reduceIte] at hu
                  cases hz : zipTerms? ax ay with
                  | none => simp only [hz] at hu; cases hu
                  | some ps => simp only [hz] at hu; exact ih hu
                · simp only [hfg, Bool.false_eq_true, ↓reduceIte] at hu; cases hu
              · exact ih hu
            · exact (ih hu).trans (bind_nFrame _ _ _)
            · exact (ih hu).trans (bind_nFrame _ _ _)
            · split at hu
              · exact ih hu
              · split at hu <;> exact (ih hu).trans (bind_nFrame _ _ _)

/-- **Theorem 1a (Huet Unification Model Soundness):**
    If `ufUnifyWorklist` succeeds with `env'`, then EVERY model `σ` of `env'`
    is a model of `env` AND unifies every equation in `eqs`. -/
theorem ufUnifyWorklist_sound_models {fuel : Nat} {env env' : UFEnv}
    {eqs : List (Term × Term)} {σ : Nat → Term}
    (hu : ufUnifyWorklist fuel env eqs = .unified env')
    (hM : ModelsEnv σ env') :
    ModelsEnv σ env ∧ UnifiesTerms env.nFrame σ eqs := by
  induction fuel generalizing env eqs with
  | zero =>
      cases eqs with
      | nil => simp [ufUnifyWorklist] at hu; subst hu; exact ⟨hM, fun _ h => by cases h⟩
      | cons _ _ => simp [ufUnifyWorklist] at hu
  | succ k ih =>
      cases eqs with
      | nil => simp [ufUnifyWorklist] at hu; subst hu; exact ⟨hM, fun _ h => by cases h⟩
      | cons p rest =>
          rcases p with ⟨a, b⟩
          simp only [ufUnifyWorklist] at hu
          cases hda : ufDeref (k + 1) env a <;> simp only [hda] at hu
          · cases hu
          cases hdb : ufDeref (k + 1) env b <;> simp only [hdb] at hu
          · cases hu
          rename_i x y
          by_cases hxy : termEq x y = true
          · simp only [hxy, ↓reduceIte] at hu
            have ⟨hMe, hU⟩ := ih hu
            have hxeq : x = y := (termEq_iff x y).mp hxy
            refine ⟨hMe, ?_⟩
            intro q hq
            simp only [List.mem_cons] at hq
            rcases hq with rfl | hm
            · rw [ufDeref_preserves_model hMe hda, ufDeref_preserves_model hMe hdb, hxeq]
            · exact hU q hm
          · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at hu
            cases hvx : varToId env.nFrame x <;> cases hvy : varToId env.nFrame y <;>
              simp only [hvx, hvy] at hu
            · cases x <;> cases y <;> simp only at hu
              all_goals try cases hu
              · rename_i fx ax fy ay
                by_cases hfg : (fx == fy) = true
                · simp only [hfg, ↓reduceIte] at hu
                  have hfeq : fx = fy := eq_of_beq hfg
                  cases hz : zipTerms? ax ay with
                  | none => simp only [hz] at hu; cases hu
                  | some ps =>
                      simp only [hz] at hu
                      have ⟨hMe, hU⟩ := ih hu
                      have hUps : UnifiesTerms env.nFrame σ ps := fun q hq =>
                        hU q (List.mem_append_left _ hq)
                      have hUrest : UnifiesTerms env.nFrame σ rest := fun q hq =>
                        hU q (List.mem_append_right _ hq)
                      refine ⟨hMe, ?_⟩
                      intro q hq
                      simp only [List.mem_cons] at hq
                      rcases hq with rfl | hm
                      · rw [ufDeref_preserves_model hMe hda, ufDeref_preserves_model hMe hdb]
                        simp [substId, hfeq, zipTerms?_sound hz hUps]
                      · exact hUrest q hm
                · simp only [hfg, Bool.false_eq_true, ↓reduceIte] at hu; cases hu
              · rename_i bx by_
                have ⟨hMe, hU⟩ := ih hu
                have hbody : substId env.nFrame σ bx = substId env.nFrame σ by_ :=
                  hU (bx, by_) (by simp)
                refine ⟨hMe, ?_⟩
                intro q hq
                simp only [List.mem_cons] at hq
                rcases hq with rfl | hm
                · rw [ufDeref_preserves_model hMe hda, ufDeref_preserves_model hMe hdb]
                  simp [substId, hbody]
                · exact hU q (by simp [hm])
            · rename_i vy
              have hfree : env.getBind vy = none := ufDeref_unbound hdb hvy
              have ⟨hMb, hU⟩ := ih hu
              have ⟨hMe, hvyEq⟩ := modelsEnv_of_bind_fresh hfree hMb
              rw [bind_nFrame] at hU
              refine ⟨hMe, ?_⟩
              intro q hq
              simp only [List.mem_cons] at hq
              rcases hq with rfl | hm
              · rw [ufDeref_preserves_model hMe hda, ufDeref_preserves_model hMe hdb,
                    substId_of_varToId hvy, hvyEq]
              · exact hU q hm
            · rename_i vx
              have hfree : env.getBind vx = none := ufDeref_unbound hda hvx
              have ⟨hMb, hU⟩ := ih hu
              have ⟨hMe, hvxEq⟩ := modelsEnv_of_bind_fresh hfree hMb
              rw [bind_nFrame] at hU
              refine ⟨hMe, ?_⟩
              intro q hq
              simp only [List.mem_cons] at hq
              rcases hq with rfl | hm
              · rw [ufDeref_preserves_model hMe hda, ufDeref_preserves_model hMe hdb,
                    substId_of_varToId hvx, hvxEq]
              · exact hU q hm
            · rename_i vx vy
              by_cases hveq : (vx == vy) = true
              · simp only [hveq, ↓reduceIte] at hu
                have hvv : vx = vy := eq_of_beq hveq
                have ⟨hMe, hU⟩ := ih hu
                refine ⟨hMe, ?_⟩
                intro q hq
                simp only [List.mem_cons] at hq
                rcases hq with rfl | hm
                · rw [ufDeref_preserves_model hMe hda, ufDeref_preserves_model hMe hdb,
                      substId_of_varToId hvx, substId_of_varToId hvy, hvv]
                · exact hU q hm
              · simp only [hveq, Bool.false_eq_true, ↓reduceIte] at hu
                by_cases hpref : preferBindFirst vx vy = true
                · simp only [hpref, ↓reduceIte] at hu
                  have hfree : env.getBind vx = none := ufDeref_unbound hda hvx
                  have ⟨hMb, hU⟩ := ih hu
                  have ⟨hMe, hvxEq⟩ := modelsEnv_of_bind_fresh hfree hMb
                  rw [bind_nFrame] at hU
                  refine ⟨hMe, ?_⟩
                  intro q hq
                  simp only [List.mem_cons] at hq
                  rcases hq with rfl | hm
                  · rw [ufDeref_preserves_model hMe hda, ufDeref_preserves_model hMe hdb,
                        substId_of_varToId hvx, hvxEq]
                  · exact hU q hm
                · simp only [hpref, Bool.false_eq_true, ↓reduceIte] at hu
                  have hfree : env.getBind vy = none := ufDeref_unbound hdb hvy
                  have ⟨hMb, hU⟩ := ih hu
                  have ⟨hMe, hvyEq⟩ := modelsEnv_of_bind_fresh hfree hMb
                  rw [bind_nFrame] at hU
                  refine ⟨hMe, ?_⟩
                  intro q hq
                  simp only [List.mem_cons] at hq
                  rcases hq with rfl | hm
                  · rw [ufDeref_preserves_model hMe hda, ufDeref_preserves_model hMe hdb,
                        substId_of_varToId hvy, hvyEq]
                  · exact hU q hm

/-- **Theorem 1b (Huet Unification Principal/MGU Completeness):**
    Every substitution `σ` that models `env` and unifies `eqs` also models `env'`. -/
theorem ufUnifyWorklist_complete_models {fuel : Nat} {env env' : UFEnv}
    {eqs : List (Term × Term)} {σ : Nat → Term}
    (hu : ufUnifyWorklist fuel env eqs = .unified env')
    (hM : ModelsEnv σ env)
    (hU : UnifiesTerms env.nFrame σ eqs) :
    ModelsEnv σ env' := by
  induction fuel generalizing env eqs with
  | zero =>
      cases eqs with
      | nil => simp [ufUnifyWorklist] at hu; subst hu; exact hM
      | cons _ _ => simp [ufUnifyWorklist] at hu
  | succ k ih =>
      cases eqs with
      | nil => simp [ufUnifyWorklist] at hu; subst hu; exact hM
      | cons p rest =>
          rcases p with ⟨a, b⟩
          have hab : substId env.nFrame σ a = substId env.nFrame σ b := hU (a, b) (by simp)
          have hUrest : UnifiesTerms env.nFrame σ rest := fun q hq => hU q (by simp [hq])
          simp only [ufUnifyWorklist] at hu
          cases hda : ufDeref (k + 1) env a <;> simp only [hda] at hu
          · cases hu
          cases hdb : ufDeref (k + 1) env b <;> simp only [hdb] at hu
          · cases hu
          rename_i x y
          have hxyEq : substId env.nFrame σ x = substId env.nFrame σ y := by
            rw [← ufDeref_preserves_model hM hda, ← ufDeref_preserves_model hM hdb, hab]
          by_cases hxy : termEq x y = true
          · simp only [hxy, ↓reduceIte] at hu; exact ih hu hM hUrest
          · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at hu
            cases hvx : varToId env.nFrame x <;> cases hvy : varToId env.nFrame y <;>
              simp only [hvx, hvy] at hu
            · cases x <;> cases y <;> simp only at hu
              all_goals try cases hu
              · rename_i fx ax fy ay
                by_cases hfg : (fx == fy) = true
                · simp only [hfg, ↓reduceIte] at hu
                  cases hz : zipTerms? ax ay with
                  | none => simp only [hz] at hu; cases hu
                  | some ps =>
                      simp only [hz] at hu
                      simp only [substId, Term.app.injEq] at hxyEq
                      have hUps := zipTerms?_of_substIdList_eq hz hxyEq.2
                      refine ih hu hM ?_
                      intro q hq
                      rcases List.mem_append.mp hq with h1 | h2
                      · exact hUps q h1
                      · exact hUrest q h2
                · simp only [hfg, Bool.false_eq_true, ↓reduceIte] at hu; cases hu
              · rename_i bx by_
                simp only [substId, Term.lam.injEq] at hxyEq
                refine ih hu hM ?_
                intro q hq
                simp only [List.mem_cons] at hq
                rcases hq with rfl | hm
                · exact hxyEq
                · exact hUrest q hm
            · rename_i vy
              rw [substId_of_varToId hvy] at hxyEq
              have hMb := modelsEnv_bind_of_models hM hxyEq.symm
              exact ih hu hMb (by simpa [bind_nFrame] using hUrest)
            · rename_i vx
              rw [substId_of_varToId hvx] at hxyEq
              have hMb := modelsEnv_bind_of_models hM hxyEq
              exact ih hu hMb (by simpa [bind_nFrame] using hUrest)
            · rename_i vx vy
              split at hu
              · exact ih hu hM hUrest
              · split at hu
                · rw [substId_of_varToId hvx] at hxyEq
                  have hMb := modelsEnv_bind_of_models hM hxyEq
                  exact ih hu hMb (by simpa [bind_nFrame] using hUrest)
                · rw [substId_of_varToId hvy] at hxyEq
                  have hMb := modelsEnv_bind_of_models hM hxyEq.symm
                  exact ih hu hMb (by simpa [bind_nFrame] using hUrest)

/-! ### Acyclicity Proof of the Single 3-Color + Height DFS (`ufCycleCheckCert`) -/

def ValidMarks (env : UFEnv) (marks : Array Nat) : Prop :=
  marks.size = env.binds.size ∧
  ∀ v h, marks.getD v 0 = h + 2 →
    match env.getBind v with
    | none => True
    | some rhs => ∀ u ∈ termVarIds env.nFrame rhs,
        (env.getBind u = none) ∨ (∃ hu, marks.getD u 0 = hu + 2 ∧ hu < h)

def BlackMono (m1 m2 : Array Nat) : Prop :=
  ∀ v h, m1.getD v 0 = h + 2 → m2.getD v 0 = h + 2

def GrayPreserved (m1 m2 : Array Nat) : Prop :=
  ∀ v, m1.getD v 0 = 1 → m2.getD v 0 = 1

private theorem getD_set_eq (a : Array Nat) (i v : Nat) (h : i < a.size) :
    (a.set i v h).getD i 0 = v := by
  simp [Array.getD, h]

private theorem getD_set_ne (a : Array Nat) (i j v : Nat) (h : i < a.size) (hne : j ≠ i) :
    (a.set i v h).getD j 0 = a.getD j 0 := by
  simp only [Array.getD, Array.size_set]
  split
  · rename_i hj
    exact Array.getElem_set_ne h hj hne.symm
  · rfl

private theorem getBind_none_of_ge (env : UFEnv) {i : Nat} (hge : env.binds.size ≤ i) :
    env.getBind i = none := by
  unfold UFEnv.getBind
  rw [Array.getElem?_eq_none hge]

private theorem validMarks_set_gray {env : UFEnv} {m : Array Nat} {v : Nat}
    (hV : ValidMarks env m) (hlt : v < m.size) (hwhite : m.getD v 0 = 0) :
    ValidMarks env (m.set v 1 hlt) := by
  refine ⟨by simp [hV.1], ?_⟩
  intro w h hw
  by_cases hwv : w = v
  · subst hwv; rw [getD_set_eq] at hw; omega
  · rw [getD_set_ne m v w 1 hlt hwv] at hw
    have orig := hV.2 w h hw
    cases hb : env.getBind w with
    | none => trivial
    | some rhs =>
        rw [hb] at orig
        intro u hu
        rcases orig u hu with hnone | ⟨hu', hmu, hlt'⟩
        · exact Or.inl hnone
        · right
          have huv : u ≠ v := by intro heq; subst heq; omega
          exact ⟨hu', by rw [getD_set_ne m v u 1 hlt huv]; exact hmu, hlt'⟩

private theorem dfsVisit_invariants (fuel : Nat) (env : UFEnv) :
    (∀ marks v marks' h,
      ValidMarks env marks →
      dfsVisitVar fuel env marks v = some (marks', h) →
      ValidMarks env marks' ∧
      BlackMono marks marks' ∧
      GrayPreserved marks marks' ∧
      (env.getBind v = none ∨ marks'.getD v 0 = h + 2)) ∧
    (∀ marks us maxH marks' resH,
      ValidMarks env marks →
      dfsVisitList fuel env marks us maxH = some (marks', resH) →
      ValidMarks env marks' ∧
      BlackMono marks marks' ∧
      GrayPreserved marks marks' ∧
      maxH ≤ resH ∧
      ∀ u ∈ us, env.getBind u = none ∨ ∃ hu, marks'.getD u 0 = hu + 2 ∧ hu ≤ resH) := by
  induction fuel with
  | zero =>
      constructor
      · intro marks v marks' h _ hd; simp [dfsVisitVar] at hd
      · intro marks us maxH marks' resH hV hd
        cases us with
        | nil =>
            simp only [dfsVisitList, Option.some.injEq, Prod.mk.injEq] at hd
            rcases hd with ⟨rfl, rfl⟩
            exact ⟨hV, fun _ _ h => h, fun _ h => h, Nat.le_refl _, fun _ hm => by cases hm⟩
        | cons _ _ => simp [dfsVisitList] at hd
  | succ k ih =>
      rcases ih with ⟨ihVar, ihList⟩
      constructor
      · intro marks v marks' h hV hd
        unfold dfsVisitVar at hd
        dsimp only at hd
        by_cases h1 : (marks.getD v 0 == 1) = true
        · simp only [h1, ↓reduceIte] at hd; cases hd
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hd
          by_cases h2 : marks.getD v 0 ≥ 2
          · simp only [h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hd
            rcases hd with ⟨rfl, rfl⟩
            refine ⟨hV, fun _ _ hm => hm, fun _ hm => hm, Or.inr ?_⟩
            omega
          · simp only [h2, ↓reduceIte] at hd
            have hwhite : marks.getD v 0 = 0 := by
              have hne1 : marks.getD v 0 ≠ 1 := fun heq => h1 (beq_iff_eq.mpr heq)
              omega
            cases hb : env.getBind v with
            | none =>
                rw [hb] at hd
                simp only [Option.some.injEq, Prod.mk.injEq] at hd
                rcases hd with ⟨rfl, rfl⟩
                by_cases hlt : v < marks.size
                · simp only [hlt, ↓reduceDIte]
                  refine ⟨⟨by simp [hV.1], ?_⟩, ?_, ?_, Or.inl (by simp)⟩
                  · intro w hw hmw
                    by_cases hwv : w = v
                    · subst hwv; rw [hb]; trivial
                    · rw [getD_set_ne marks v w 2 hlt hwv] at hmw
                      have orig := hV.2 w hw hmw
                      cases hbw : env.getBind w with
                      | none => trivial
                      | some rhs =>
                          rw [hbw] at orig
                          intro u hu
                          rcases orig u hu with hnu | ⟨hu', hmu, hlth⟩
                          · exact Or.inl hnu
                          · right
                            have huv : u ≠ v := by intro heq; subst heq; omega
                            exact ⟨hu', by rw [getD_set_ne marks v u 2 hlt huv]; exact hmu, hlth⟩
                  · intro w hw hmw
                    have hwv : w ≠ v := by intro heq; subst heq; omega
                    rw [getD_set_ne marks v w 2 hlt hwv]; exact hmw
                  · intro w hmw
                    have hwv : w ≠ v := by intro heq; subst heq; omega
                    rw [getD_set_ne marks v w 2 hlt hwv]; exact hmw
                · simp only [hlt, ↓reduceDIte]
                  exact ⟨hV, fun _ _ hm => hm, fun _ hm => hm, Or.inl (by simp)⟩
            | some rhs =>
                rw [hb] at hd
                have hvlt : v < marks.size := by
                  rw [hV.1]
                  exact Nat.lt_of_not_ge fun hge => by
                    have hnone := getBind_none_of_ge env hge
                    rw [hb] at hnone; cases hnone
                have hVgray : ValidMarks env (marks.set v 1 hvlt) :=
                  validMarks_set_gray hV hvlt hwhite
                simp only [hvlt, ↓reduceDIte] at hd
                cases hrec : dfsVisitList k env (marks.set v 1 hvlt) (termVarIds env.nFrame rhs) 0 with
                | none => rw [hrec] at hd; cases hd
                | some pair =>
                    rcases pair with ⟨marksDone, maxChildH⟩
                    rw [hrec] at hd
                    simp only [Option.some.injEq, Prod.mk.injEq] at hd
                    rcases hd with ⟨rfl, rfl⟩
                    have ⟨hVdone, hBdone, hGdone, _, hChildren⟩ :=
                      ihList (marks.set v 1 hvlt) (termVarIds env.nFrame rhs) 0 marksDone maxChildH hVgray hrec
                    have hvlt2 : v < marksDone.size := by rw [hVdone.1, ← hV.1]; exact hvlt
                    have hvGrayDone : marksDone.getD v 0 = 1 :=
                      hGdone v (getD_set_eq marks v 1 hvlt)
                    simp only [hvlt2, ↓reduceDIte]
                    refine ⟨⟨by simp [hVdone.1], ?_⟩, ?_, ?_, Or.inr (getD_set_eq marksDone v (maxChildH + 1 + 2) hvlt2)⟩
                    · intro w hw hmw
                      by_cases hwv : w = v
                      · subst hwv
                        rw [getD_set_eq] at hmw
                        have hheq : hw = maxChildH + 1 := by omega
                        subst hheq
                        rw [hb]
                        intro u hu
                        rcases hChildren u hu with hnu | ⟨hu', hmu, hle⟩
                        · exact Or.inl hnu
                        · right
                          have huv : u ≠ w := by intro heq; subst heq; omega
                          refine ⟨hu', ?_, by omega⟩
                          rw [getD_set_ne marksDone w u (maxChildH + 1 + 2) hvlt2 huv]
                          exact hmu
                      · rw [getD_set_ne marksDone v w (maxChildH + 1 + 2) hvlt2 hwv] at hmw
                        have orig := hVdone.2 w hw hmw
                        cases hbw : env.getBind w with
                        | none => trivial
                        | some rhs' =>
                            rw [hbw] at orig
                            intro u hu
                            rcases orig u hu with hnu | ⟨hu', hmu, hlth⟩
                            · exact Or.inl hnu
                            · right
                              have huv : u ≠ v := by intro heq; subst heq; omega
                              exact ⟨hu', by rw [getD_set_ne marksDone v u (maxChildH + 1 + 2) hvlt2 huv]; exact hmu, hlth⟩
                    · intro w hw hmw
                      have hwv : w ≠ v := by intro heq; subst heq; omega
                      rw [getD_set_ne marksDone v w (maxChildH + 1 + 2) hvlt2 hwv]
                      apply hBdone w hw
                      rw [getD_set_ne marks v w 1 hvlt hwv]
                      exact hmw
                    · intro w hmw
                      have hwv : w ≠ v := by intro heq; subst heq; omega
                      rw [getD_set_ne marksDone v w (maxChildH + 1 + 2) hvlt2 hwv]
                      apply hGdone w
                      rw [getD_set_ne marks v w 1 hvlt hwv]
                      exact hmw
      · intro marks us maxH marks' resH hV hd
        cases us with
        | nil =>
            simp only [dfsVisitList, Option.some.injEq, Prod.mk.injEq] at hd
            rcases hd with ⟨rfl, rfl⟩
            exact ⟨hV, fun _ _ hm => hm, fun _ hm => hm, Nat.le_refl _, fun _ hm => by cases hm⟩
        | cons u rest =>
            simp only [dfsVisitList] at hd
            cases h1 : dfsVisitVar k env marks u with
            | none => rw [h1] at hd; cases hd
            | some pair1 =>
                rcases pair1 with ⟨marks1, hu⟩
                rw [h1] at hd
                have ⟨hV1, hB1, hG1, huRes⟩ := ihVar marks u marks1 hu hV h1
                have ⟨hV2, hB2, hG2, hle, hRest⟩ :=
                  ihList marks1 rest (Nat.max maxH hu) marks' resH hV1 hd
                refine ⟨hV2,
                  fun w hw hm => hB2 w hw (hB1 w hw hm),
                  fun w hm => hG2 w (hG1 w hm),
                  Nat.le_trans (Nat.le_max_left maxH hu) hle, ?_⟩
                intro x hx
                simp only [List.mem_cons] at hx
                rcases hx with rfl | hmem
                · rcases huRes with hnone | hblk
                  · exact Or.inl hnone
                  · exact Or.inr ⟨hu, hB2 x hu hblk, Nat.le_trans (Nat.le_max_right maxH hu) hle⟩
                · exact hRest x hmem

/-- Every variable ID in `t` has height `< d` in `marks` (or is unbound). -/
def TermHeightLt (env : UFEnv) (marks : Array Nat) (d : Nat) (t : Term) : Prop :=
  ∀ u ∈ termVarIds env.nFrame t,
    env.getBind u = none ∨ ∃ hu, marks.getD u 0 = hu + 2 ∧ hu < d

/-- Height irrelevance for structurally recursive `ufResolve`:
    once `d1, d2` strictly exceed all variable heights in `t`,
    `ufResolve d1 env t = ufResolve d2 env t`. -/
theorem ufResolve_eq_of_height {env : UFEnv} {marks : Array Nat}
    (hV : ValidMarks env marks) :
    ∀ (d1 d2 : Nat) (t : Term),
      TermHeightLt env marks d1 t →
      TermHeightLt env marks d2 t →
      ufResolve d1 env t = ufResolve d2 env t := by
  intro d1
  induction d1 with
  | zero =>
      intro d2 t h1 _
      cases d2 with
      | zero => rfl
      | succ d2' =>
          unfold ufResolve
          symm
          apply substId_id_of
          intro u hu
          rcases h1 u hu with hn | ⟨_, _, hlt⟩
          · simp [hn]
          · omega
  | succ d1' ih =>
      intro d2 t h1 h2
      cases d2 with
      | zero =>
          unfold ufResolve
          apply substId_id_of
          intro u hu
          rcases h2 u hu with hn | ⟨_, _, hlt⟩
          · simp [hn]
          · omega
      | succ d2' =>
          unfold ufResolve
          apply substId_congr
          intro u hu
          cases hb : env.getBind u with
          | none => rfl
          | some rhs =>
              have ⟨hu1, hm1, hlt1⟩ : ∃ hu', marks.getD u 0 = hu' + 2 ∧ hu' < d1' + 1 := by
                rcases h1 u hu with hn | hex; rw [hb] at hn; cases hn; exact hex
              have ⟨hu2, hm2, hlt2⟩ : ∃ hu', marks.getD u 0 = hu' + 2 ∧ hu' < d2' + 1 := by
                rcases h2 u hu with hn | hex; rw [hb] at hn; cases hn; exact hex
              have hchild := hV.2 u hu1 hm1
              rw [hb] at hchild
              have heq : hu1 = hu2 := by omega
              have hr1 : TermHeightLt env marks d1' rhs := by
                intro w hw
                rcases hchild w hw with hn | ⟨hw', hmw, hltw⟩
                · exact Or.inl hn
                · exact Or.inr ⟨hw', hmw, by omega⟩
              have hr2 : TermHeightLt env marks d2' rhs := by
                intro w hw
                rcases hchild w hw with hn | ⟨hw', hmw, hltw⟩
                · exact Or.inl hn
                · exact Or.inr ⟨hw', hmw, by omega⟩
              exact ih d2' rhs hr1 hr2

private theorem ufCycleCheckGo_inv (fuel : Nat) (env : UFEnv) :
    ∀ (rem i : Nat) (marks : Array Nat) (maxH : Nat) (marks' : Array Nat) (resH : Nat),
      ValidMarks env marks →
      (∀ w, w < i → env.getBind w = none ∨ ∃ hw, marks.getD w 0 = hw + 2 ∧ hw ≤ maxH) →
      ufCycleCheckGo fuel env rem i marks maxH = some (marks', resH) →
      ValidMarks env marks' ∧
      ∀ w, w < i + rem → env.getBind w = none ∨ ∃ hw, marks'.getD w 0 = hw + 2 ∧ hw ≤ resH := by
  intro rem
  induction rem with
  | zero =>
      intro i marks maxH marks' resH hV hprev hgo
      simp only [ufCycleCheckGo, Option.some.injEq, Prod.mk.injEq] at hgo
      rcases hgo with ⟨rfl, rfl⟩
      exact ⟨hV, fun w hw => hprev w (by omega)⟩
  | succ r ih =>
      intro i marks maxH marks' resH hV hprev hgo
      simp only [ufCycleCheckGo] at hgo
      cases hv : dfsVisitVar fuel env marks i with
      | none => rw [hv] at hgo; cases hgo
      | some pair =>
          rcases pair with ⟨marks1, hi⟩
          rw [hv] at hgo
          have ⟨hV1, hB1, _, hiRes⟩ := (dfsVisit_invariants fuel env).1 marks i marks1 hi hV hv
          have hprev1 : ∀ w, w < i + 1 →
              env.getBind w = none ∨ ∃ hw, marks1.getD w 0 = hw + 2 ∧ hw ≤ Nat.max maxH hi := by
            intro w hw
            by_cases hwi : w = i
            · subst hwi
              rcases hiRes with hn | hblk
              · exact Or.inl hn
              · exact Or.inr ⟨hi, hblk, Nat.le_max_right maxH hi⟩
            · rcases hprev w (by omega) with hn | ⟨hw', hm, hle⟩
              · exact Or.inl hn
              · exact Or.inr ⟨hw', hB1 w hw' hm, Nat.le_trans hle (Nat.le_max_left maxH hi)⟩
          have ⟨hV', hAll⟩ := ih (i + 1) marks1 (Nat.max maxH hi) marks' resH hV1 hprev1 hgo
          exact ⟨hV', fun w hw => hAll w (by omega)⟩

/-- **Theorem 1c (3-Color Cycle Check Yields an Exact Finite Model):**
    If `ufCycleCheckCert fuel env = some (marks, maxH)`, then
    `σ v := ufResolve (maxH + 1) env (idToVar env.nFrame v)` is a finite model
    of `env`. -/
theorem ufCycleCheckCert_yields_model {fuel : Nat} {env : UFEnv}
    {marks : Array Nat} {maxH : Nat}
    (hcert : ufCycleCheckCert fuel env = some (marks, maxH)) :
    ModelsEnv (fun v => ufResolve (maxH + 1) env (idToVar env.nFrame v)) env := by
  have hV0 : ValidMarks env (Array.replicate env.binds.size 0) := by
    refine ⟨by simp, ?_⟩
    intro v h hm
    have hzero : (Array.replicate env.binds.size 0).getD v 0 = 0 := by
      simp only [Array.getD, Array.size_replicate]; split <;> simp
    omega
  have ⟨hV, hAll⟩ :=
    ufCycleCheckGo_inv fuel env env.binds.size 0 (Array.replicate env.binds.size 0) 0 marks maxH
      hV0 (fun w hw => by omega) hcert
  intro v rhs hb
  have hvlt : v < env.binds.size :=
    Nat.lt_of_not_ge fun hge => by
      have hnone := getBind_none_of_ge env hge
      rw [hb] at hnone; cases hnone
  have ⟨hv, hmv, hvle⟩ : ∃ hv, marks.getD v 0 = hv + 2 ∧ hv ≤ maxH := by
    rcases hAll v (by omega) with hn | hex
    · rw [hb] at hn; cases hn
    · exact hex
  have hchild := hV.2 v hv hmv
  rw [hb] at hchild
  have hrhsLtMax : TermHeightLt env marks maxH rhs := by
    intro u hu
    rcases hchild u hu with hn | ⟨hu', hmu, hlt⟩
    · exact Or.inl hn
    · exact Or.inr ⟨hu', hmu, by omega⟩
  have hrhsLtSucc : TermHeightLt env marks (maxH + 1) rhs := by
    intro u hu
    rcases hrhsLtMax u hu with hn | ⟨hu', hmu, hlt⟩
    · exact Or.inl hn
    · exact Or.inr ⟨hu', hmu, by omega⟩
  have hstep : ufResolve (maxH + 1) env (idToVar env.nFrame v) = ufResolve maxH env rhs := by
    conv => lhs; unfold ufResolve
    rw [substId_idToVar]
    simp [hb]
  dsimp only
  rw [hstep, ufResolve_eq_of_height hV maxH (maxH + 1) rhs hrhsLtMax hrhsLtSucc]
  conv => lhs; unfold ufResolve
  apply substId_congr
  intro u _
  conv => rhs; unfold ufResolve
  rw [substId_idToVar]

/-- **Theorem 1 (Main Huet Union-Find + Single Cycle Check Soundness & MGU):**
    If `ufUnifyAcyclic fuel env eqs = some env'`, then:
    (1) There exists a concrete finite substitution `σ` that models `env` and
        unifies every equation in `eqs`; and
    (2) Every substitution `τ` that models `env` and unifies `eqs` also models `env'`. -/
theorem ufUnifyAcyclic_sound {fuel : Nat} {env env' : UFEnv} {eqs : List (Term × Term)}
    (h : ufUnifyAcyclic fuel env eqs = some env') :
    (∃ σ : Nat → Term, ModelsEnv σ env ∧ UnifiesTerms env.nFrame σ eqs) ∧
    (∀ τ : Nat → Term, ModelsEnv τ env → UnifiesTerms env.nFrame τ eqs → ModelsEnv τ env') := by
  unfold ufUnifyAcyclic at h
  cases hu : ufUnifyWorklist fuel env eqs with
  | clash | exhausted => rw [hu] at h; cases h
  | unified env1 =>
      rw [hu] at h
      unfold ufCycleCheck at h
      cases hc : ufCycleCheckCert (fuel + env1.binds.size + 1) env1 with
      | none => simp [hc] at h
      | some pair =>
          rcases pair with ⟨marks, maxH⟩
          simp only [hc, Option.isSome_some, ↓reduceIte, Option.some.injEq] at h
          subst h
          constructor
          · let σ := fun v => ufResolve (maxH + 1) env1 (idToVar env1.nFrame v)
            have hM1 : ModelsEnv σ env1 := ufCycleCheckCert_yields_model hc
            exact ⟨σ, ufUnifyWorklist_sound_models hu hM1⟩
          · intro τ hM hU
            exact ufUnifyWorklist_complete_models hu hM hU

/-! ## 2. Soundness of Trail-Marked Selective Disequation Waking -/

private theorem findWatchVar_scan_sound {fuel : Nat} {env : UFEnv} {σ : Nat → Term}
    (hM : ModelsEnv σ env)
    (ih : ∀ a b, findWatchVar fuel env a b = .apart → substId env.nFrame σ a ≠ substId env.nFrame σ b) :
    ∀ {as bs : List Term},
      findWatchVar.scan env fuel as bs = .apart →
      substIdList env.nFrame σ as ≠ substIdList env.nFrame σ bs
  | [], [], h => by simp [findWatchVar.scan] at h
  | _ :: _, [], _ => by simp [substIdList]
  | [], _ :: _, _ => by simp [substIdList]
  | a :: as, b :: bs, h => by
      simp only [findWatchVar.scan] at h
      cases h1 : findWatchVar fuel env a b with
      | equal =>
          rw [h1] at h
          intro heq
          simp only [substIdList, List.cons.injEq] at heq
          exact findWatchVar_scan_sound hM ih h heq.2
      | apart =>
          intro heq
          simp only [substIdList, List.cons.injEq] at heq
          exact ih a b h1 heq.1
      | watch _ => rw [h1] at h; cases h

private theorem substId_of_varToId_none {nFrame : Nat} {σ : Nat → Term} {x : Term}
    (hx : varToId nFrame x = none) :
    match x with
    | .var i => substId nFrame σ (.var i) = .var i
    | .loc _ => False
    | _ => True := by
  cases x with
  | var i =>
      simp only [varToId] at hx
      by_cases hi : i < nFrame
      · simp [hi] at hx
      · simp [substId, hi]
  | loc _ => simp [varToId] at hx
  | app _ _ | code _ | str _ | name _ | fresh _ | bvar _ | lam _ => trivial

/-- **Theorem 2a (Permanent Structural Apartness):**
    If `findWatchVar` returns `.apart`, then NO model `σ` of `env` can unify `a` and `b`. -/
theorem findWatchVar_apart_sound {fuel : Nat} {env : UFEnv} {a b : Term} {σ : Nat → Term}
    (hM : ModelsEnv σ env)
    (hap : findWatchVar fuel env a b = .apart) :
    substId env.nFrame σ a ≠ substId env.nFrame σ b := by
  induction fuel generalizing a b with
  | zero => simp [findWatchVar] at hap
  | succ k ih =>
      unfold findWatchVar at hap
      cases hda : ufDeref (k + 1) env a with
      | none => rw [hda] at hap; cases hap
      | some x =>
          rw [hda] at hap
          cases hdb : ufDeref (k + 1) env b with
          | none => rw [hdb] at hap; cases hap
          | some y =>
              rw [hdb] at hap
              by_cases hxy : termEq x y = true
              · simp only [hxy, ↓reduceIte] at hap; cases hap
              · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at hap
                cases hvx : varToId env.nFrame x with
                | some _ => rw [hvx] at hap; cases hap
                | none =>
                    rw [hvx] at hap
                    cases hvy : varToId env.nFrame y with
                    | some _ => rw [hvy] at hap; cases hap
                    | none =>
                        rw [hvy] at hap
                        intro heq
                        have hxyEq : substId env.nFrame σ x = substId env.nFrame σ y := by
                          rw [← ufDeref_preserves_model hM hda, ← ufDeref_preserves_model hM hdb, heq]
                        have hnx := substId_of_varToId_none (σ := σ) hvx
                        have hny := substId_of_varToId_none (σ := σ) hvy
                        cases x <;> cases y
                        case app.app fx ax fy ay =>
                          simp only [substId, Term.app.injEq] at hxyEq
                          rcases hxyEq with ⟨rfl, hargs⟩
                          have hlen : ax.length = ay.length := by
                            have := congrArg List.length hargs
                            simpa [substIdList_eq_map] using this
                          simp only [bne_self_eq_false, hlen, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hap
                          exact findWatchVar_scan_sound hM (fun a' b' h' => ih h') hap hargs
                        case lam.lam bx by_ =>
                          simp only [substId, Term.lam.injEq] at hxyEq
                          simp only at hap
                          exact ih hap hxyEq
                        all_goals try exact hnx
                        all_goals try exact hny
                        all_goals (try (rw [hnx] at hxyEq))
                        all_goals (try (rw [hny] at hxyEq))
                        all_goals (try (simp only [substId] at hxyEq))
                        all_goals (cases hxyEq <;> exact hxy ((termEq_iff _ _).mpr rfl))

private theorem findWatchVar_scan_watch_unbound {fuel : Nat} {env : UFEnv}
    (ih : ∀ a b v, findWatchVar fuel env a b = .watch v → env.getBind v = none) :
    ∀ {as bs : List Term} {v : Nat},
      findWatchVar.scan env fuel as bs = .watch v → env.getBind v = none
  | [], [], _, h => by simp [findWatchVar.scan] at h
  | _ :: _, [], _, h => by simp [findWatchVar.scan] at h
  | [], _ :: _, _, h => by simp [findWatchVar.scan] at h
  | a :: as, b :: bs, v, h => by
      simp only [findWatchVar.scan] at h
      cases h1 : findWatchVar fuel env a b with
      | equal => rw [h1] at h; exact findWatchVar_scan_watch_unbound ih h
      | apart => rw [h1] at h; cases h
      | watch w =>
          rw [h1] at h
          cases h
          exact ih a b v h1

/-- **Theorem 2b (Watch Witness Unboundness):**
    If `findWatchVar` returns `.watch v`, then `v` is strictly unbound in `env`. -/
theorem findWatchVar_watch_unbound {fuel : Nat} {env : UFEnv} {a b : Term} {v : Nat}
    (hw : findWatchVar fuel env a b = .watch v) :
    env.getBind v = none := by
  induction fuel generalizing a b v with
  | zero => simp [findWatchVar] at hw
  | succ k ih =>
      unfold findWatchVar at hw
      cases hda : ufDeref (k + 1) env a with
      | none => rw [hda] at hw; cases hw
      | some x =>
          rw [hda] at hw
          cases hdb : ufDeref (k + 1) env b with
          | none => rw [hdb] at hw; cases hw
          | some y =>
              rw [hdb] at hw
              by_cases hxy : termEq x y = true
              · simp only [hxy, ↓reduceIte] at hw; cases hw
              · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at hw
                cases hvx : varToId env.nFrame x with
                | some vx =>
                    rw [hvx] at hw; cases hw
                    exact ufDeref_unbound hda hvx
                | none =>
                    rw [hvx] at hw
                    cases hvy : varToId env.nFrame y with
                    | some vy =>
                        rw [hvy] at hw; cases hw
                        exact ufDeref_unbound hdb hvy
                    | none =>
                        rw [hvy] at hw
                        cases x <;> cases y <;> simp only at hw
                        all_goals try cases hw
                        · rename_i fx ax fy ay
                          by_cases hne : (fx != fy || ax.length != ay.length) = true
                          · simp only [hne, ↓reduceIte] at hw; cases hw
                          · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hw
                            exact findWatchVar_scan_watch_unbound (fun a' b' w h' => ih h') hw
                        · exact ih hw

/-- Trail extension invariant: `TrailCovers env env' mark` says `mark ≤ env'.trail.size`
    and every variable whose binding changed from `env` to `env'` appears in
    `env'.trail[mark .. env'.trail.size)`. -/
def TrailCovers (env env' : UFEnv) (mark : Nat) : Prop :=
  mark ≤ env'.trail.size ∧
  ∀ v, env'.getBind v ≠ env.getBind v →
    ∃ k, mark ≤ k ∧ ∃ h : k < env'.trail.size, env'.trail[k] = v

theorem trailCovers_refl (env : UFEnv) :
    TrailCovers env env env.trail.size :=
  ⟨Nat.le_refl _, fun _ hne => absurd rfl hne⟩

theorem trailCovers_bind {env0 env : UFEnv} {mark v : Nat} {rhs : Term}
    (hc : TrailCovers env0 env mark) :
    TrailCovers env0 (env.bind v rhs) mark := by
  have hmk0 := hc.1
  refine ⟨by rw [bind_trail, Array.size_push]; omega, ?_⟩
  intro w hne
  by_cases hwv : w = v
  · subst hwv
    refine ⟨env.trail.size, hc.1, by rw [bind_trail, Array.size_push]; omega, ?_⟩
    simp [bind_trail]
  · rw [bind_getBind_ne env v w rhs hwv] at hne
    rcases hc.2 w hne with ⟨k, hmk, hk, heq⟩
    refine ⟨k, hmk, by rw [bind_trail, Array.size_push]; omega, ?_⟩
    simpa [bind_trail, Array.getElem_push_lt hk] using heq

/-- **Theorem 2c (Trail Coverage Across Full Huet Unification):**
    Every variable newly bound during `ufUnifyWorklist` appears on the trail at or above
    the saved mark `env.trail.size`. -/
theorem ufUnifyWorklist_trailCovers {fuel : Nat} {env env' : UFEnv} {eqs : List (Term × Term)}
    (hu : ufUnifyWorklist fuel env eqs = .unified env') :
    TrailCovers env env' env.trail.size := by
  suffices ∀ (env0 : UFEnv) (mark : Nat), TrailCovers env0 env mark →
      TrailCovers env0 env' mark from this env env.trail.size (trailCovers_refl env)
  intro env0 mark
  induction fuel generalizing env eqs with
  | zero =>
      cases eqs with
      | nil => simp [ufUnifyWorklist] at hu; subst hu; exact id
      | cons _ _ => simp [ufUnifyWorklist] at hu
  | succ k ih =>
      cases eqs with
      | nil => simp [ufUnifyWorklist] at hu; subst hu; exact id
      | cons p rest =>
          rcases p with ⟨a, b⟩
          intro hc
          simp only [ufUnifyWorklist] at hu
          cases hda : ufDeref (k + 1) env a <;> simp only [hda] at hu
          · cases hu
          cases hdb : ufDeref (k + 1) env b <;> simp only [hdb] at hu
          · cases hu
          rename_i x y
          by_cases hxy : termEq x y = true
          · simp only [hxy, ↓reduceIte] at hu; exact ih hu hc
          · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at hu
            cases hvx : varToId env.nFrame x <;> cases hvy : varToId env.nFrame y <;>
              simp only [hvx, hvy] at hu
            · cases x <;> cases y <;> simp only at hu
              all_goals try cases hu
              · rename_i fx ax fy ay
                by_cases hfg : (fx == fy) = true
                · simp only [hfg, ↓reduceIte] at hu
                  cases hz : zipTerms? ax ay with
                  | none => simp only [hz] at hu; cases hu
                  | some ps => simp only [hz] at hu; exact ih hu hc
                · simp only [hfg, Bool.false_eq_true, ↓reduceIte] at hu; cases hu
              · exact ih hu hc
            · exact ih hu (trailCovers_bind hc)
            · exact ih hu (trailCovers_bind hc)
            · split at hu
              · exact ih hu hc
              · split at hu <;> exact ih hu (trailCovers_bind hc)

def ValidWatchStore (env : UFEnv) (ws : WatchStore) : Prop :=
  ws.watchOf.size = ws.diseqs.size ∧
  ∀ i (hi : i < ws.diseqs.size),
    match ws.watchOf.getD i none with
    | none => ∀ σ, ModelsEnv σ env →
        substId env.nFrame σ (ws.diseqs[i]).1 ≠ substId env.nFrame σ (ws.diseqs[i]).2
    | some v => env.getBind v = none ∧ i ∈ ws.watchers.getD v []

theorem unwatched_var_stays_unbound {env env' : UFEnv} {mark v : Nat}
    (hc : TrailCovers env env' mark)
    (hunbound : env.getBind v = none)
    (hnotOnTrail : ∀ k (hk : k < env'.trail.size), mark ≤ k → env'.trail[k] ≠ v) :
    env'.getBind v = none := by
  cases h : env'.getBind v with
  | none => rfl
  | some rhs =>
      have hdiff : env'.getBind v ≠ env.getBind v := by rw [h, hunbound]; intro h'; cases h'
      rcases hc.2 v hdiff with ⟨k, hmk, hk, heq⟩
      exact absurd heq (hnotOnTrail k hk hmk)

/-- **Theorem 2d (Selective Trail-Mark Waking Soundness):**
    For any disequation `di` in a valid `WatchStore` on `env` watching `v`, either
    `v` was untouched on `env'.trail[mark..]` (and remains unbound, so skipping `di`
    is sound), or `v` appears on `env'.trail[mark..]` and `di ∈ ws.watchers[v]` is
    guaranteed to be woken by `wakeDiseqFromMark`. -/
theorem wakeDiseqFromMark_sound_witness {env env' : UFEnv} {ws : WatchStore}
    {mark di v : Nat}
    (hc : TrailCovers env env' mark)
    (hvalid : ValidWatchStore env ws)
    (hdi : di < ws.diseqs.size)
    (hw : ws.watchOf.getD di none = some v) :
    (env'.getBind v = none ∧
      (∀ k (hk : k < env'.trail.size), mark ≤ k → env'.trail[k] ≠ v)) ∨
    (∃ k, mark ≤ k ∧ ∃ hk : k < env'.trail.size, env'.trail[k] = v ∧ di ∈ ws.watchers.getD v []) := by
  have hinv := hvalid.2 di hdi
  rw [hw] at hinv
  by_cases hex : ∃ k, mark ≤ k ∧ ∃ hk : k < env'.trail.size, env'.trail[k] = v
  · rcases hex with ⟨k, hmk, hk, heq⟩
    exact Or.inr ⟨k, hmk, hk, heq, hinv.2⟩
  · left
    have hnot : ∀ k (hk : k < env'.trail.size), mark ≤ k → env'.trail[k] ≠ v := by
      intro k hk hmk heq
      exact hex ⟨k, hmk, hk, heq⟩
    exact ⟨unwatched_var_stays_unbound hc hinv.1 hnot, hnot⟩

/-! ## 3. Exactness of Reversible Trail Rewind & Completeness of `ArgIndex` -/

theorem ufRewind_after_bind (env : UFEnv) (v : Nat) (rhs : Term)
    (hfree : env.getBind v = none) :
    ∀ w, ((env.bind v rhs).rewind env.trail.size).getBind w = env.getBind w := by
  intro w
  have htr : (env.bind v rhs).trail = env.trail.push v := bind_trail env v rhs
  have hsz : (env.bind v rhs).trail.size = env.trail.size + 1 := by simp [htr]
  have hle : env.trail.size ≤ (env.bind v rhs).trail.size := by omega
  have hsub : (env.bind v rhs).trail.size - env.trail.size = 1 := by omega
  unfold UFEnv.rewind
  simp only [hle, ↓reduceIte, hsub, ufRewindAux]
  have hback : (env.bind v rhs).trail.back? = some v := by
    rw [htr, Array.back?_push]
  rw [hback]
  have hvlt : v < (env.bind v rhs).binds.size := by
    have hlt0 := ensureSize_size_gt env v
    simp [UFEnv.bind, hlt0]
  simp only [hvlt, ↓reduceDIte]
  by_cases hwv : w = v
  · subst hwv
    rw [hfree]
    simp [UFEnv.getBind, hvlt]
  · have hset : ((env.bind v rhs).binds.set v none hvlt)[w]? = (env.bind v rhs).binds[w]? :=
      Array.getElem?_set_ne hvlt (Ne.symm hwv)
    have hne := bind_getBind_ne env v w rhs hwv
    simpa [UFEnv.getBind, hset] using hne

inductive TrailSeq : UFEnv → UFEnv → Prop where
  | refl (env : UFEnv) : TrailSeq env env
  | step {e0 e1 : UFEnv} (v : Nat) (rhs : Term)
      (hprev : TrailSeq e0 e1)
      (hfree : e1.getBind v = none) :
      TrailSeq e0 (e1.bind v rhs)

private theorem ufRewindAux_add (a b : Nat) (env : UFEnv) :
    ufRewindAux (a + b) env = ufRewindAux b (ufRewindAux a env) := by
  induction a generalizing env with
  | zero => simp [ufRewindAux]
  | succ k ih =>
      have hsucc : (k + 1) + b = (k + b) + 1 := by omega
      rw [hsucc]
      conv => lhs; unfold ufRewindAux
      conv => rhs; arg 2; unfold ufRewindAux
      cases hback : env.trail.back? with
      | none =>
          have h0 : ∀ n, ufRewindAux n env = env := by
            intro n; cases n <;> simp [ufRewindAux, hback]
          rw [h0 b]
      | some vid =>
          exact ih _

private theorem trailSeq_size_le {e0 e1 : UFEnv} (hs : TrailSeq e0 e1) :
    e0.trail.size ≤ e1.trail.size := by
  induction hs with
  | refl => exact Nat.le_refl _
  | step v rhs _ _ ih => rw [bind_trail, Array.size_push]; omega

/-- **Theorem 3a (Exact Multi-Step Reversible Trail Rewind):**
    After ANY sequence `TrailSeq e0 e1` of fresh bindings, `e1.rewind e0.trail.size`
    restores EVERY variable binding of `e0` identically. -/
theorem ufRewind_restores_binds {e0 e1 : UFEnv} (hs : TrailSeq e0 e1) :
    ∀ w, (e1.rewind e0.trail.size).getBind w = e0.getBind w := by
  induction hs with
  | refl =>
      intro w; unfold UFEnv.rewind; simp [ufRewindAux]
  | step v rhs hprev hfree ih =>
      rename_i e1
      intro w
      have hle1 : e0.trail.size ≤ e1.trail.size := trailSeq_size_le hprev
      have htr : (e1.bind v rhs).trail = e1.trail.push v := bind_trail e1 v rhs
      have hsz : (e1.bind v rhs).trail.size = e1.trail.size + 1 := by simp [htr]
      have hle2 : e0.trail.size ≤ (e1.bind v rhs).trail.size := by omega
      have hsub : (e1.bind v rhs).trail.size - e0.trail.size = 1 + (e1.trail.size - e0.trail.size) := by omega
      unfold UFEnv.rewind
      simp only [hle2, ↓reduceIte, hsub]
      rw [ufRewindAux_add 1 (e1.trail.size - e0.trail.size) (e1.bind v rhs)]
      have hone_get : ∀ u, (ufRewindAux 1 (e1.bind v rhs)).getBind u = e1.getBind u := by
        intro u
        have h := ufRewind_after_bind e1 v rhs hfree u
        unfold UFEnv.rewind at h
        have h1 : (e1.bind v rhs).trail.size - e1.trail.size = 1 := by omega
        have h2 : e1.trail.size ≤ (e1.bind v rhs).trail.size := by omega
        simpa [h2, h1] using h
      have hone_tr : (ufRewindAux 1 (e1.bind v rhs)).trail = e1.trail := by
        unfold ufRewindAux
        rw [htr, Array.back?_push]
        simp [ufRewindAux]
      have hcong : ∀ (n : Nat) (a b : UFEnv),
          (∀ u, a.getBind u = b.getBind u) → a.trail = b.trail →
          ∀ u, (ufRewindAux n a).getBind u = (ufRewindAux n b).getBind u := by
        intro n
        induction n with
        | zero => intro a b hgb _ u; exact hgb u
        | succ m ihm =>
            intro a b hgb htr' u
            unfold ufRewindAux
            rw [htr']
            cases hb : b.trail.back? with
            | none => exact hgb u
            | some vid =>
                apply ihm
                · intro x
                  by_cases hxv : x = vid
                  · subst hxv
                    by_cases ha : x < a.binds.size <;> by_cases hb' : x < b.binds.size <;>
                      simp [UFEnv.getBind, ha, hb']
                  · have ha' : (if h : vid < a.binds.size then a.binds.set vid none h else a.binds)[x]? = a.binds[x]? := by
                      split
                      · rename_i h; exact Array.getElem?_set_ne h (Ne.symm hxv)
                      · rfl
                    have hb'' : (if h : vid < b.binds.size then b.binds.set vid none h else b.binds)[x]? = b.binds[x]? := by
                      split
                      · rename_i h; exact Array.getElem?_set_ne h (Ne.symm hxv)
                      · rfl
                    simpa [UFEnv.getBind, ha', hb''] using hgb x
                · rfl
      rw [hcong (e1.trail.size - e0.trail.size) (ufRewindAux 1 (e1.bind v rhs)) e1 hone_get hone_tr w]
      have hrew : (e1.rewind e0.trail.size).getBind w = (ufRewindAux (e1.trail.size - e0.trail.size) e1).getBind w := by
        unfold UFEnv.rewind; simp [hle1]
      rw [← hrew]
      exact ih w

/-! ### Completeness of Multi-Argument Indexing (`ArgIndex`) -/

private theorem mem_pushMap_self {K : Type} [BEq K] [Hashable K] [LawfulBEq K]
    (m : Std.HashMap K (Array OccEntry)) (k : K) (o : OccEntry) :
    o ∈ (pushMap m k o).getD k #[] := by
  unfold pushMap
  simp [Std.HashMap.getD_eq_getD_getElem?]

private theorem mem_pushMap_prev {K : Type} [BEq K] [Hashable K] [LawfulBEq K]
    (m : Std.HashMap K (Array OccEntry)) (k k' : K) (o o' : OccEntry)
    (hmem : o' ∈ m.getD k' #[]) :
    o' ∈ (pushMap m k o).getD k' #[] := by
  unfold pushMap
  simp only [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_insert]
  by_cases hk : (k == k') = true
  · have heq : k = k' := eq_of_beq hk
    subst heq
    simp only [beq_self_eq_true, ↓reduceIte, Option.getD_some, Array.mem_push]
    rw [Std.HashMap.getD_eq_getD_getElem?] at hmem
    exact Or.inl hmem
  · simp only [hk, Bool.false_eq_true, ↓reduceIte]
    simpa [Std.HashMap.getD_eq_getD_getElem?] using hmem

def IndexContains (idx : ArgIndex) (o : OccEntry) : Prop :=
  o ∈ idx.bySpace.getD o.space #[] ∧
  if o.schemaLocals > 0 then
    o ∈ idx.flexOccs.getD o.space #[]
  else
    match headKeyOf o.label with
    | none => o ∈ idx.flexOccs.getD o.space #[]
    | some (f, ar, none) =>
        o ∈ idx.byHead.getD (o.space, f, ar) #[] ∧
        (ar > 0 → o ∈ idx.byHeadFlexArg0.getD (o.space, f, ar) #[])
    | some (f, ar, some k0) =>
        o ∈ idx.byHead.getD (o.space, f, ar) #[] ∧
        o ∈ idx.byHeadArg0.getD (o.space, f, ar, k0) #[]

private theorem indexContains_insert_self (idx : ArgIndex) (o : OccEntry) :
    IndexContains (idx.insertOcc o) o := by
  unfold ArgIndex.insertOcc IndexContains
  dsimp only
  split
  · exact ⟨mem_pushMap_self _ _ _, mem_pushMap_self _ _ _⟩
  · cases hk : headKeyOf o.label with
    | none => exact ⟨mem_pushMap_self _ _ _, mem_pushMap_self _ _ _⟩
    | some triple =>
        rcases triple with ⟨f, ar, ak⟩
        cases ak with
        | none =>
            refine ⟨mem_pushMap_self _ _ _, mem_pushMap_self _ _ _, fun har => ?_⟩
            simp [har, mem_pushMap_self]
        | some k0 =>
            exact ⟨mem_pushMap_self _ _ _, mem_pushMap_self _ _ _, mem_pushMap_self _ _ _⟩

private theorem indexContains_insert_prev (idx : ArgIndex) (o o' : OccEntry)
    (h : IndexContains idx o') : IndexContains (idx.insertOcc o) o' := by
  unfold ArgIndex.insertOcc
  unfold IndexContains at h ⊢
  rcases h with ⟨hsp, hrest⟩
  by_cases hoSch : o.schemaLocals > 0
  · simp only [hoSch, ↓reduceIte]
    refine ⟨mem_pushMap_prev _ _ _ _ _ hsp, ?_⟩
    by_cases h'Sch : o'.schemaLocals > 0
    · simp only [h'Sch, ↓reduceIte] at hrest ⊢
      exact mem_pushMap_prev _ _ _ _ _ hrest
    · simp only [h'Sch, ↓reduceIte] at hrest ⊢
      cases hk : headKeyOf o'.label with
      | none => rw [hk] at hrest; exact mem_pushMap_prev _ _ _ _ _ hrest
      | some triple => rcases triple with ⟨f, ar, ak⟩; rw [hk] at hrest; cases ak <;> exact hrest
  · simp only [hoSch, ↓reduceIte]
    cases hko : headKeyOf o.label with
    | none =>
        refine ⟨mem_pushMap_prev _ _ _ _ _ hsp, ?_⟩
        by_cases h'Sch : o'.schemaLocals > 0
        · simp only [h'Sch, ↓reduceIte] at hrest ⊢
          exact mem_pushMap_prev _ _ _ _ _ hrest
        · simp only [h'Sch, ↓reduceIte] at hrest ⊢
          cases hk : headKeyOf o'.label with
          | none => rw [hk] at hrest; exact mem_pushMap_prev _ _ _ _ _ hrest
          | some triple => rcases triple with ⟨f, ar, ak⟩; rw [hk] at hrest; cases ak <;> exact hrest
    | some triple =>
        rcases triple with ⟨fo, aro, ako⟩
        cases ako with
        | none =>
            refine ⟨mem_pushMap_prev _ _ _ _ _ hsp, ?_⟩
            by_cases h'Sch : o'.schemaLocals > 0
            · simp only [h'Sch, ↓reduceIte] at hrest ⊢; exact hrest
            · simp only [h'Sch, ↓reduceIte] at hrest ⊢
              cases hk : headKeyOf o'.label with
              | none => rw [hk] at hrest; exact hrest
              | some t' =>
                  rcases t' with ⟨f', ar', ak'⟩
                  rw [hk] at hrest
                  cases ak' with
                  | none =>
                      refine ⟨mem_pushMap_prev _ _ _ _ _ hrest.1, fun har => ?_⟩
                      by_cases haro : aro > 0
                      · simp only [haro, ↓reduceIte]
                        exact mem_pushMap_prev _ _ _ _ _ (hrest.2 har)
                      · simp only [haro, ↓reduceIte]; exact hrest.2 har
                  | some k0' =>
                      exact ⟨mem_pushMap_prev _ _ _ _ _ hrest.1, hrest.2⟩
        | some k0 =>
            refine ⟨mem_pushMap_prev _ _ _ _ _ hsp, ?_⟩
            by_cases h'Sch : o'.schemaLocals > 0
            · simp only [h'Sch, ↓reduceIte] at hrest ⊢; exact hrest
            · simp only [h'Sch, ↓reduceIte] at hrest ⊢
              cases hk : headKeyOf o'.label with
              | none => rw [hk] at hrest; exact hrest
              | some t' =>
                  rcases t' with ⟨f', ar', ak'⟩
                  rw [hk] at hrest
                  cases ak' with
                  | none => exact ⟨mem_pushMap_prev _ _ _ _ _ hrest.1, hrest.2⟩
                  | some k0' => exact ⟨mem_pushMap_prev _ _ _ _ _ hrest.1, mem_pushMap_prev _ _ _ _ _ hrest.2⟩

private theorem indexContains_foldl (idx : ArgIndex) (occs : List OccEntry) :
    ∀ o, (IndexContains idx o ∨ o ∈ occs) → IndexContains (occs.foldl ArgIndex.insertOcc idx) o := by
  induction occs generalizing idx with
  | nil =>
      intro o h; rcases h with h1 | h2; exact h1; cases h2
  | cons x xs ih =>
      intro o h
      apply ih (idx.insertOcc x) o
      rcases h with h1 | h2
      · exact Or.inl (indexContains_insert_prev idx x o h1)
      · simp only [List.mem_cons] at h2
        rcases h2 with rfl | hmem
        · exact Or.inl (indexContains_insert_self idx o)
        · exact Or.inr hmem

private theorem argKeyOf_eq_of_substId_eq {nFrame : Nat} {σ : Nat → Term}
    {a b : Term} {ka kb : ArgKey}
    (ha : argKeyOf a = some ka) (hb : argKeyOf b = some kb)
    (heq : substId nFrame σ a = substId nFrame σ b) : ka = kb := by
  cases a <;> cases b
  case app.app f1 as1 f2 as2 =>
    simp only [argKeyOf] at ha hb
    by_cases h1 : (f1 == "@apply") = true
    · simp [h1] at ha
    · by_cases h2 : (f2 == "@apply") = true
      · simp [h2] at hb
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at ha hb
        subst ha; subst hb
        simp only [substId, Term.app.injEq] at heq
        rcases heq with ⟨rfl, hargs⟩
        have hlen : as1.length = as2.length := by
          have := congrArg List.length hargs
          simpa [substIdList_eq_map] using this
        rw [hlen]
  case lam.lam =>
    simp only [argKeyOf, Option.some.injEq] at ha hb; rw [← ha, ← hb]
  all_goals try (simp [argKeyOf] at ha; done)
  all_goals try (simp [argKeyOf] at hb; done)
  all_goals (simp only [substId] at heq; cases heq <;> (simp only [argKeyOf, Option.some.injEq] at ha hb; rw [← ha, ← hb]))

private theorem headKeyOf_eq_of_substId_eq {nFrame : Nat} {σ : Nat → Term}
    {a b : Term} {fa fb : String} {ara arb : Nat} {aka akb : Option ArgKey}
    (ha : headKeyOf a = some (fa, ara, aka))
    (hb : headKeyOf b = some (fb, arb, akb))
    (heq : substId nFrame σ a = substId nFrame σ b) :
    fa = fb ∧ ara = arb ∧ (∀ ka kb, aka = some ka → akb = some kb → ka = kb) := by
  cases a <;> cases b
  all_goals try (simp [headKeyOf] at ha; done)
  all_goals try (simp [headKeyOf] at hb; done)
  rename_i f1 as1 f2 as2
  simp only [headKeyOf] at ha hb
  split at ha <;> try cases ha
  split at hb <;> try cases hb
  simp only [substId, Term.app.injEq] at heq
  rcases heq with ⟨rfl, hargs⟩
  cases as1 with
  | nil =>
      cases as2 with
      | nil =>
          simp only [Option.some.injEq, Prod.mk.injEq] at ha hb
          rcases ha with ⟨rfl, rfl, rfl⟩
          rcases hb with ⟨rfl, rfl, rfl⟩
          exact ⟨rfl, rfl, fun _ _ h _ => by cases h⟩
      | cons _ _ => simp [substIdList] at hargs
  | cons x1 xs1 =>
      cases as2 with
      | nil => simp [substIdList] at hargs
      | cons x2 xs2 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at ha hb
          rcases ha with ⟨rfl, rfl, rfl⟩
          rcases hb with ⟨rfl, rfl, rfl⟩
          simp only [substIdList, List.cons.injEq] at hargs
          have hlen : xs1.length = xs2.length := by
            have := congrArg List.length hargs.2
            simpa [substIdList_eq_map] using this
          refine ⟨rfl, by simp [hlen], ?_⟩
          intro ka kb hka hkb
          exact argKeyOf_eq_of_substId_eq hka hkb hargs.1

private theorem mem_append_left_opt (a b : Array OccEntry) {o : OccEntry} (h : o ∈ a) :
    o ∈ (if b.isEmpty then a else a ++ b) := by
  split
  · exact h
  · exact Array.mem_append.mpr (Or.inl h)

private theorem mem_append_right_opt (a b : Array OccEntry) {o : OccEntry} (h : o ∈ b) :
    o ∈ (if b.isEmpty then a else a ++ b) := by
  split
  · rename_i hemp
    have hsz : b.size = 0 := Array.isEmpty_iff_size_eq_zero.mp hemp
    rcases Array.mem_iff_getElem.mp h with ⟨i, hi, _⟩
    omega
  · exact Array.mem_append.mpr (Or.inr h)

/-- **Theorem 3b (Unconditional Completeness of Multi-Argument `ArgIndex`):**
    For EVERY occurrence `o ∈ occs` in space `sp` that can unify with `pat`
    (either `o.schemaLocals > 0` or `∃ σ, substId nFrame σ pat = substId nFrame σ o.label`),
    `o` is guaranteed to be returned by `(ArgIndex.build occs).lookup sp pat`. -/
theorem argIndexLookup_complete {occs : List OccEntry} {o : OccEntry} {sp : SpaceId}
    {pat : Term} {nFrame : Nat}
    (hmem : o ∈ occs) (hsp : o.space = sp)
    (hunif : o.schemaLocals > 0 ∨ ∃ σ, substId nFrame σ pat = substId nFrame σ o.label) :
    o ∈ (ArgIndex.build occs).lookup sp pat := by
  have hc : IndexContains (ArgIndex.build occs) o :=
    indexContains_foldl {} occs o (Or.inr hmem)
  unfold IndexContains at hc
  rcases hc with ⟨hinSp, hinBucket⟩
  rw [hsp] at hinSp hinBucket
  unfold ArgIndex.lookup
  cases hpat : headKeyOf pat with
  | none => exact hinSp
  | some triple =>
      rcases triple with ⟨fp, arp, akp⟩
      cases akp with
      | none =>
          by_cases hsch : o.schemaLocals > 0
          · simp only [hsch, ↓reduceIte] at hinBucket
            exact mem_append_right_opt _ _ hinBucket
          · simp only [hsch, ↓reduceIte] at hinBucket
            cases ho : headKeyOf o.label with
            | none =>
                rw [ho] at hinBucket
                exact mem_append_right_opt _ _ hinBucket
            | some to_ =>
                rcases to_ with ⟨fo, aro, ako⟩
                rw [ho] at hinBucket
                rcases hunif with hsch' | ⟨σ, hσ⟩
                · exact absurd hsch' hsch
                · have ⟨hfeq, hareq, _⟩ := headKeyOf_eq_of_substId_eq hpat ho hσ
                  subst hfeq; subst hareq
                  cases ako <;> exact mem_append_left_opt _ _ hinBucket.1
      | some kp =>
          by_cases hsch : o.schemaLocals > 0
          · simp only [hsch, ↓reduceIte] at hinBucket
            exact mem_append_right_opt _ _ hinBucket
          · simp only [hsch, ↓reduceIte] at hinBucket
            cases ho : headKeyOf o.label with
            | none =>
                rw [ho] at hinBucket
                exact mem_append_right_opt _ _ hinBucket
            | some to_ =>
                rcases to_ with ⟨fo, aro, ako⟩
                rw [ho] at hinBucket
                rcases hunif with hsch' | ⟨σ, hσ⟩
                · exact absurd hsch' hsch
                · have ⟨hfeq, hareq, hkeq⟩ := headKeyOf_eq_of_substId_eq hpat ho hσ
                  subst hfeq; subst hareq
                  cases ako with
                  | none =>
                      have harpos : arp > 0 := by
                        cases pat
                        all_goals try (simp [headKeyOf] at hpat; done)
                        rename_i fn args
                        simp only [headKeyOf] at hpat
                        split at hpat <;> try cases hpat
                        cases args with
                        | nil => simp at hpat
                        | cons a0 as =>
                            simp only [Option.some.injEq, Prod.mk.injEq] at hpat
                            rcases hpat with ⟨_, rfl, _⟩
                            simp
                      exact mem_append_left_opt _ _ (mem_append_right_opt _ _ (hinBucket.2 harpos))
                  | some ko =>
                      have hk := hkeq kp ko rfl rfl
                      subst hk
                      exact mem_append_left_opt _ _ (mem_append_left_opt _ _ hinBucket.2)

/-! ## 4. Soundness & Completeness of Incremental Post-Step Rematching -/

/-- **Theorem 4a (Occurrence-Trigger Matching Completeness):**
    If occurrence `o` in space `sp` can unify with pattern `pat` (or is schematic),
    then `occMatchesTrigger o` returns `true` for the trigger generated by `(sp, pat)`. -/
theorem occMatchesTrigger_complete {o : OccEntry} {sp : SpaceId} {pat : Term} {nFrame : Nat}
    (hsp : o.space = sp)
    (hunif : o.schemaLocals > 0 ∨ ∃ σ, substId nFrame σ pat = substId nFrame σ o.label) :
    occMatchesTrigger o (sp, (headKeyOf pat).map fun (f, ar, _) => (f, ar)) = true := by
  unfold occMatchesTrigger
  simp only [hsp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  by_cases hsch : o.schemaLocals > 0
  · simp [hsch]
  · simp only [hsch, ↓reduceIte]
    cases hpat : headKeyOf pat with
    | none => simp
    | some tp =>
        rcases tp with ⟨fp, arp, akp⟩
        simp only [Option.map_some]
        cases ho : headKeyOf o.label with
        | none => simp
        | some to_ =>
            rcases to_ with ⟨fo, aro, ako⟩
            rcases hunif with hsch' | ⟨σ, hσ⟩
            · exact absurd hsch' hsch
            · have ⟨hfeq, hareq, _⟩ := headKeyOf_eq_of_substId_eq hpat ho hσ
              simp [hfeq, hareq]

/-- **Theorem 4b (Incremental Rematch Completeness — Take/Read Legs):**
    If `isRuleAffected (RuleFootprint.ofRule r) removedSpaces madeOccs false = false`,
    then NO newly made occurrence `o ∈ madeOccs` can unify with ANY take or read leg of `r`. -/
theorem isRuleAffected_complete_takes_reads {r : Rule} {removedSpaces : List SpaceId}
    {madeOccs : List OccEntry} {o : OccEntry} {sp : SpaceId} {pat : Term} {nFrame : Nat}
    (hnotAff : isRuleAffected (RuleFootprint.ofRule r) removedSpaces madeOccs false = false)
    (hmade : o ∈ madeOccs)
    (hleg : (sp, pat) ∈ r.takes ∨ (sp, pat) ∈ r.reads)
    (hsp : o.space = sp) :
    ¬ (o.schemaLocals > 0 ∨ ∃ σ, substId nFrame σ pat = substId nFrame σ o.label) := by
  intro hunif
  have htrig := occMatchesTrigger_complete (nFrame := nFrame) hsp hunif
  unfold isRuleAffected at hnotAff
  simp only [Bool.false_eq_true, ↓reduceIte] at hnotAff
  split at hnotAff
  · cases hnotAff
  · have hmemTrig : (sp, (headKeyOf pat).map fun (f, ar, _) => (f, ar)) ∈
        (RuleFootprint.ofRule r).takeReadTriggers := by
      unfold RuleFootprint.ofRule
      simp only [List.mem_append, List.mem_map]
      rcases hleg with ht | hr
      · left; exact ⟨(sp, pat), ht, by cases headKeyOf pat <;> rfl⟩
      · right; exact ⟨(sp, pat), hr, by cases headKeyOf pat <;> rfl⟩
    have hany : (madeOccs.any fun x => (RuleFootprint.ofRule r).takeReadTriggers.any (occMatchesTrigger x)) = true := by
      refine List.any_eq_true.mpr ⟨o, hmade, ?_⟩
      exact List.any_eq_true.mpr ⟨_, hmemTrig, htrig⟩
    rw [hany] at hnotAff
    cases hnotAff

/-- **Theorem 4c (Incremental Rematch Completeness — Guard Spaces):**
    If `isRuleAffected (RuleFootprint.ofRule r) removedSpaces madeOccs false = false`,
    then NO space queried by any space guard (`cAny`/`cNone`/`cCount`/`cCollect`) of `r`
    was touched by `removedSpaces` or `madeOccs`. -/
theorem isRuleAffected_complete_guards {r : Rule} {removedSpaces : List SpaceId}
    {madeOccs : List OccEntry} {chk : Check} {sp : SpaceId}
    (hnotAff : isRuleAffected (RuleFootprint.ofRule r) removedSpaces madeOccs false = false)
    (hchk : chk ∈ r.checks)
    (hsp : checkGuardSpace chk = some sp) :
    sp ∉ removedSpaces ∧ ∀ o ∈ madeOccs, o.space ≠ sp := by
  have hmemSp : sp ∈ (RuleFootprint.ofRule r).guardSpaces := by
    unfold RuleFootprint.ofRule
    exact List.mem_filterMap.mpr ⟨chk, hchk, hsp⟩
  unfold isRuleAffected at hnotAff
  simp only [Bool.false_eq_true, ↓reduceIte] at hnotAff
  by_cases hg : ((RuleFootprint.ofRule r).guardSpaces.any fun s =>
      removedSpaces.contains s || madeOccs.any (fun o => o.space == s)) = true
  · simp only [hg, ↓reduceIte] at hnotAff; cases hnotAff
  · constructor
    · intro hrem
      exfalso
      apply hg
      refine List.any_eq_true.mpr ⟨sp, hmemSp, ?_⟩
      simp [hrem]
    · intro o ho heq
      exfalso
      apply hg
      refine List.any_eq_true.mpr ⟨sp, hmemSp, ?_⟩
      have hmade : madeOccs.any (fun x => x.space == sp) = true :=
        List.any_eq_true.mpr ⟨o, ho, by simp [heq]⟩
      simp [hmade]

/-! ## 5. Certified Positive & Negative Controls -/

/-- Negative control: `x = f(x)` is rejected by the single 3-color cycle check. -/
theorem control_ufCycleCheck_rejects_cycle :
    ufUnifyAcyclic 64 (UFEnv.init 2 0 []) [(.var 0, .app "f" [.var 0])] = none := by
  decide

/-- Positive control: diamond DAG `x = f(y, y), y = g(z, z), z = a` succeeds in one pass. -/
theorem control_ufUnifyAcyclic_diamond :
    (ufUnifyAcyclic 64 (UFEnv.init 3 0 [])
      [(.var 0, .app "f" [.var 1, .var 1]),
       (.var 1, .app "g" [.var 2, .var 2]),
       (.var 2, .app "a" [])]).isSome = true := by
  decide

/-- Negative control: binding a watched variable to make `(x, a)` equal is caught on trail wake. -/
theorem control_wakeDiseq_catches_refutation :
    (match WatchStore.init 32 (UFEnv.init 2 0 []) [(.var 0, .app "a" [])] with
     | none => false
     | some ws0 =>
         let env0 := UFEnv.init 2 0 []
         let mark := env0.trail.size
         let env1 := env0.bind 0 (.app "a" [])
         (wakeDiseqFromMark 32 env1 ws0 mark).isNone) = true := by
  simp [WatchStore.init, WatchStore.initGo, WatchStore.addWatch, WatchStore.ensureVar,
        UFEnv.init, UFEnv.bind, UFEnv.ensureSize, UFEnv.getBind,
        findWatchVar, ufDeref, varToId, termEq, termListEq,
        wakeDiseqFromMark, wakeDiseqFromMarkGo, wakeDiseqIndices]

/-- Positive control: binding an unwatched variable keeps the disequation asleep and valid. -/
theorem control_wakeDiseq_skips_unwatched :
    (match WatchStore.init 32 (UFEnv.init 2 0 []) [(.var 0, .app "a" [])] with
     | none => false
     | some ws0 =>
         let env0 := UFEnv.init 2 0 []
         let mark := env0.trail.size
         let env1 := env0.bind 1 (.app "b" [])
         (wakeDiseqFromMark 32 env1 ws0 mark).isSome) = true := by
  simp [WatchStore.init, WatchStore.initGo, WatchStore.addWatch, WatchStore.ensureVar,
        UFEnv.init, UFEnv.bind, UFEnv.ensureSize, UFEnv.getBind,
        findWatchVar, ufDeref, varToId, termEq,
        wakeDiseqFromMark, wakeDiseqFromMarkGo, wakeDiseqIndices]

/-- Positive control: multi-argument `ArgIndex` skips mismatched arg0 buckets while
    retaining exact matches and schematic occurrences. -/
theorem control_argIndex_prunes_mismatched_arg0 :
    let o1 : OccEntry := { id := 1, space := 0, label := .app "f" [.code 1, .str "hit"], schemaLocals := 0 }
    let o2 : OccEntry := { id := 2, space := 0, label := .app "f" [.code 2, .str "miss"], schemaLocals := 0 }
    let o3 : OccEntry := { id := 3, space := 0, label := .app "g" [.code 1, .str "miss"], schemaLocals := 0 }
    let cands := (ArgIndex.build [o1, o2, o3]).lookup 0 (.app "f" [.code 1, .loc 0])
    o1 ∈ cands := by
  intro o1 o2 o3 cands
  exact argIndexLookup_complete (nFrame := 0) (by simp) rfl
    (Or.inr ⟨fun _ => .str "hit", by simp [o1, substId, substIdList]⟩)

/-- Positive control: incremental footprint marks untouched rules as unaffected. -/
theorem control_incRematch_skips_unrelated_rule :
    let r : Rule := {
      name := "r_foo", locals := 1,
      takes := [(0, .app "foo" [.loc 0])],
      makes := [(0, .app "done" [.loc 0], 0)]
    }
    let made : OccEntry := { id := 10, space := 0, label := .app "bar" [.code 7], schemaLocals := 0 }
    isRuleAffected (RuleFootprint.ofRule r) [] [made] false = false := by
  decide

/-- **Theorem 1d (Clash Soundness — Fuel Exhaustion Never Masquerades as Clash):**
    Whenever `ufUnifyWorklist fuel env eqs = .clash`, NO substitution `σ` can
    simultaneously model `env` and unify `eqs`. In particular, a unifiable
    equation set NEVER returns `.clash`, regardless of fuel or term depth. -/
theorem ufUnifyWorklist_clash_sound {fuel : Nat} {env : UFEnv} {eqs : List (Term × Term)}
    (hclash : ufUnifyWorklist fuel env eqs = .clash) :
    ∀ σ : Nat → Term, ModelsEnv σ env → ¬ UnifiesTerms env.nFrame σ eqs := by
  induction fuel generalizing env eqs with
  | zero =>
      cases eqs with
      | nil => simp [ufUnifyWorklist] at hclash
      | cons _ _ => simp [ufUnifyWorklist] at hclash
  | succ k ih =>
      cases eqs with
      | nil => simp [ufUnifyWorklist] at hclash
      | cons p rest =>
          rcases p with ⟨a, b⟩
          intro σ hM hU
          have hab : substId env.nFrame σ a = substId env.nFrame σ b := hU (a, b) (by simp)
          have hUrest : UnifiesTerms env.nFrame σ rest := fun q hq => hU q (by simp [hq])
          simp only [ufUnifyWorklist] at hclash
          cases hda : ufDeref (k + 1) env a with
          | none => rw [hda] at hclash; cases hclash
          | some x =>
              rw [hda] at hclash
              cases hdb : ufDeref (k + 1) env b with
              | none => rw [hdb] at hclash; cases hclash
              | some y =>
                  rw [hdb] at hclash
                  have hxyEq : substId env.nFrame σ x = substId env.nFrame σ y := by
                    rw [← ufDeref_preserves_model hM hda, ← ufDeref_preserves_model hM hdb, hab]
                  by_cases hxy : termEq x y = true
                  · simp only [hxy, ↓reduceIte] at hclash
                    exact ih hclash σ hM hUrest
                  · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at hclash
                    cases hvx : varToId env.nFrame x with
                    | some vx =>
                        rw [hvx] at hclash
                        cases hvy : varToId env.nFrame y with
                        | some vy =>
                            rw [hvy] at hclash
                            by_cases hveq : (vx == vy) = true
                            · simp only [hveq, ↓reduceIte] at hclash
                              exact ih hclash σ hM hUrest
                            · simp only [hveq, Bool.false_eq_true, ↓reduceIte] at hclash
                              by_cases hpref : preferBindFirst vx vy = true
                              · simp only [hpref, ↓reduceIte] at hclash
                                rw [substId_of_varToId hvx] at hxyEq
                                have hMb := modelsEnv_bind_of_models hM hxyEq
                                exact ih hclash σ hMb (by simpa [bind_nFrame] using hUrest)
                              · simp only [hpref, Bool.false_eq_true, ↓reduceIte] at hclash
                                rw [substId_of_varToId hvy] at hxyEq
                                have hMb := modelsEnv_bind_of_models hM hxyEq.symm
                                exact ih hclash σ hMb (by simpa [bind_nFrame] using hUrest)
                        | none =>
                            rw [hvy] at hclash
                            rw [substId_of_varToId hvx] at hxyEq
                            have hMb := modelsEnv_bind_of_models hM hxyEq
                            exact ih hclash σ hMb (by simpa [bind_nFrame] using hUrest)
                    | none =>
                        rw [hvx] at hclash
                        cases hvy : varToId env.nFrame y with
                        | some vy =>
                            rw [hvy] at hclash
                            rw [substId_of_varToId hvy] at hxyEq
                            have hMb := modelsEnv_bind_of_models hM hxyEq.symm
                            exact ih hclash σ hMb (by simpa [bind_nFrame] using hUrest)
                        | none =>
                            rw [hvy] at hclash
                            have hnx := substId_of_varToId_none (σ := σ) hvx
                            have hny := substId_of_varToId_none (σ := σ) hvy
                            cases x <;> cases y
                            case app.app fx ax fy ay =>
                              simp only [substId, Term.app.injEq] at hxyEq
                              rcases hxyEq with ⟨rfl, hargs⟩
                              simp only [beq_self_eq_true, ↓reduceIte] at hclash
                              cases hz : zipTerms? ax ay with
                              | none =>
                                  have hlen : ax.length = ay.length := by
                                    have := congrArg List.length hargs
                                    simpa [substIdList_eq_map] using this
                                  have hsome : ∀ (l1 l2 : List Term), l1.length = l2.length →
                                      (zipTerms? l1 l2).isSome = true := by
                                    intro l1
                                    induction l1 with
                                    | nil => intro l2 hl; cases l2 <;> simp [zipTerms?] at hl ⊢
                                    | cons _ t1 ih1 =>
                                        intro l2 hl
                                        cases l2 with
                                        | nil => simp at hl
                                        | cons _ t2 =>
                                            simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
                                            have hs := ih1 t2 hl
                                            cases hzt : zipTerms? t1 t2 with
                                            | none => rw [hzt] at hs; cases hs
                                            | some _ => simp [zipTerms?, hzt]
                                  have hs := hsome ax ay hlen
                                  rw [hz] at hs; cases hs
                              | some ps =>
                                  rw [hz] at hclash
                                  have hUps := zipTerms?_of_substIdList_eq hz hargs
                                  refine ih hclash σ hM ?_
                                  intro q hq
                                  rcases List.mem_append.mp hq with h1 | h2
                                  · exact hUps q h1
                                  · exact hUrest q h2
                            case lam.lam bx by_ =>
                              simp only [substId, Term.lam.injEq] at hxyEq
                              refine ih hclash σ hM ?_
                              intro q hq
                              simp only [List.mem_cons] at hq
                              rcases hq with rfl | hm
                              · exact hxyEq
                              · exact hUrest q hm
                            all_goals try exact hnx
                            all_goals try exact hny
                            all_goals (try (rw [hnx] at hxyEq))
                            all_goals (try (rw [hny] at hxyEq))
                            all_goals (try (simp only [substId] at hxyEq))
                            all_goals (cases hxyEq <;> exact hxy ((termEq_iff _ _).mpr rfl))

private theorem mem_foldl_step {α β : Type} (arr : Array α)
    (step : List β → α → List β) (body : α → List β)
    (hstep : ∀ acc x, step acc x = acc ++ body x)
    {a : α} {b : β} (ha : a ∈ arr) (hb : b ∈ body a) :
    b ∈ arr.foldl step [] := by
  have heq : step = fun acc x => acc ++ body x := by funext acc x; exact hstep acc x
  rw [heq]
  suffices ∀ init, b ∈ arr.foldl (fun acc x => acc ++ body x) init from this []
  cases arr with
  | mk l =>
      have haList : a ∈ l := Array.mem_toList_iff.mpr ha
      clear ha
      have hmono : ∀ (xs : List α) (init : List β), b ∈ init → b ∈ xs.foldl (fun acc x => acc ++ body x) init := by
        intro xs
        induction xs with
        | nil => intro init h; exact h
        | cons x xs ih => intro init h; exact ih (init ++ body x) (List.mem_append_left _ h)
      intro init
      rw [← Array.foldl_toList]
      change b ∈ l.foldl (fun acc x => acc ++ body x) init
      induction l generalizing init with
      | nil => cases haList
      | cons x xs ih =>
          simp only [List.foldl_cons]
          simp only [List.mem_cons] at haList
          rcases haList with rfl | hmem
          · exact hmono xs (init ++ body a) (List.mem_append_right _ hb)
          · exact ih hmem (init ++ body x)

/-- Specification of valid matched legs: each leg `(sp, pat)` matches an occurrence `o ∈ st.occs`
    in space `sp` whose label unifies with `pat` under `σ` (or is schematic). -/
def ValidLegs (nFrame : Nat) (st : State) (σ : Nat → Term) :
    List (SpaceId × Term) → List OccId → Prop
  | [], [] => True
  | (sp, pat) :: legs, oid :: oids =>
      (∃ o ∈ st.occs, o.id = oid ∧ o.space = sp ∧
        (o.schemaLocals > 0 ∨ substId nFrame σ pat = substId nFrame σ o.label)) ∧
      ValidLegs nFrame st σ legs oids
  | _, _ => False

/-- Helper: completeness of `trialMatchRule.matchReads` under any witness `σ` modeling `env`. -/
theorem trialMatchRule_matchReads_complete (ignoreGuards : Bool) (st : State) (r : Rule)
    (tids : List OccId) (σ : Nat → Term) :
    ∀ (legs : List (SpaceId × Term)) (rids ridsRev : List OccId) (env : UFEnv),
      env.nFrame = st.nvars →
      ModelsEnv σ env →
      ValidLegs st.nvars st σ legs rids →
      (∀ id ∈ rids, tids.contains id = false) →
      isAdmitted (admits st (let f := instantiateRule r tids (ridsRev.reverse ++ rids);
        if ignoreGuards then { f with checks := [] } else f)) = true →
      (tids, ridsRev.reverse ++ rids) ∈
        trialMatchRule.matchReads ignoreGuards st (ArgIndex.build st.occs) r
          (256 + st.binds.length * 4 + r.locals * 4)
          (ruleIsFirstOrder r &&
            st.occs.all (fun o => o.schemaLocals == 0 && termIsFirstOrder o.label) &&
            st.binds.all (fun (_, rhs) => termIsFirstOrder rhs))
          env tids ridsRev legs := by
  intro legs
  induction legs with
  | nil =>
      intro rids ridsRev env _ _ hvalid _ hadm
      cases rids with
      | nil =>
          simp only [List.append_nil] at hadm ⊢
          unfold trialMatchRule.matchReads
          simp [hadm]
      | cons _ _ => exact False.elim hvalid
  | cons leg rest ih =>
      rcases leg with ⟨sp, pat⟩
      intro rids ridsRev env hnf hM hvalid hdisj hadm
      cases rids with
      | nil => exact False.elim hvalid
      | cons oid rids' =>
          rcases hvalid with ⟨⟨o, hoMem, hoId, hoSp, hoUnif⟩, hvalidRest⟩
          subst hoId
          let useFO :=
            ruleIsFirstOrder r &&
            st.occs.all (fun o => o.schemaLocals == 0 && termIsFirstOrder o.label) &&
            st.binds.all (fun (_, rhs) => termIsFirstOrder rhs)
          have hoInIdx : o ∈ (if useFO then (ArgIndex.build st.occs).lookup sp pat
                              else (ArgIndex.build st.occs).bySpace.getD sp #[]) := by
            by_cases hfo : useFO = true
            · simp only [hfo, ↓reduceIte]
              exact argIndexLookup_complete (nFrame := st.nvars) hoMem hoSp
                (hoUnif.imp id fun heq => ⟨σ, heq⟩)
            · simp only [hfo, Bool.false_eq_true, ↓reduceIte]
              have hc := (indexContains_foldl {} st.occs o (Or.inr hoMem)).1
              simpa [ArgIndex.build, hoSp] using hc
          have hnotTaken : tids.contains o.id = false := hdisj o.id (by simp)
          have hdisjRest : ∀ id ∈ rids', tids.contains id = false := fun id hid =>
            hdisj id (by simp [hid])
          have hrevEq : (o.id :: ridsRev).reverse ++ rids' = ridsRev.reverse ++ (o.id :: rids') := by
            simp [List.append_assoc]
          have hadm' : isAdmitted (admits st (let f := instantiateRule r tids ((o.id :: ridsRev).reverse ++ rids');
              if ignoreGuards then { f with checks := [] } else f)) = true := by
            rw [hrevEq]; exact hadm
          unfold trialMatchRule.matchReads
          dsimp only
          let baseFuel := 256 + st.binds.length * 4 + r.locals * 4
          let bodyFn (x : OccEntry) : List (List OccId × List OccId) :=
            if tids.contains x.id then []
            else if !useFO then
              trialMatchRule.matchReads ignoreGuards st (ArgIndex.build st.occs) r baseFuel useFO env tids (x.id :: ridsRev) rest
            else
              match ufUnifyWorklist (baseFuel + termSize pat + termSize x.label + env.binds.size * 2) env [(pat, x.label)] with
              | .clash => []
              | .exhausted =>
                  trialMatchRule.matchReads ignoreGuards st (ArgIndex.build st.occs) r baseFuel useFO env tids (x.id :: ridsRev) rest
              | .unified env' =>
                  trialMatchRule.matchReads ignoreGuards st (ArgIndex.build st.occs) r baseFuel useFO env' tids (x.id :: ridsRev) rest
          refine mem_foldl_step (if useFO then (ArgIndex.build st.occs).lookup sp pat else (ArgIndex.build st.occs).bySpace.getD sp #[]) _ bodyFn ?_ hoInIdx ?_
          · intro acc x
            dsimp only [bodyFn, useFO, baseFuel]
            split
            · simp
            · split
              · rfl
              · cases ufUnifyWorklist (256 + st.binds.length * 4 + r.locals * 4 + termSize pat + termSize x.label + env.binds.size * 2) env [(pat, x.label)] <;> simp
          dsimp only [bodyFn]
          rw [hnotTaken]; simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hfo : useFO = true
          · simp only [hfo, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hsch0 : o.schemaLocals = 0 := by
              have hall : st.occs.all (fun x => x.schemaLocals == 0 && termIsFirstOrder x.label) = true := by
                dsimp only [useFO] at hfo
                exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hfo).1).2
              have hox := List.all_eq_true.mp hall o hoMem
              exact eq_of_beq ((Bool.and_eq_true _ _).mp hox).1
            have hUnifEq : substId env.nFrame σ pat = substId env.nFrame σ o.label := by
              rcases hoUnif with hpos | heq
              · omega
              · rw [hnf]; exact heq
            have hUleg : UnifiesTerms env.nFrame σ [(pat, o.label)] := by
              intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact hUnifEq
            cases hu : ufUnifyWorklist (baseFuel + termSize pat + termSize o.label + env.binds.size * 2) env [(pat, o.label)] with
            | clash =>
                exact False.elim (ufUnifyWorklist_clash_sound hu σ hM hUleg)
            | exhausted =>
                simpa [hrevEq, useFO, hfo] using ih rids' (o.id :: ridsRev) env hnf hM hvalidRest hdisjRest hadm'
            | unified env' =>
                have hnf' : env'.nFrame = st.nvars := (ufUnifyWorklist_nFrame hu).trans hnf
                have hM' : ModelsEnv σ env' := ufUnifyWorklist_complete_models hu hM hUleg
                simpa [hrevEq, useFO, hfo] using ih rids' (o.id :: ridsRev) env' hnf' hM' hvalidRest hdisjRest hadm'
          · have hfoFalse : useFO = false := Bool.eq_false_iff.mpr hfo
            simp only [hfoFalse, Bool.not_false, ↓reduceIte]
            simpa [hrevEq, useFO, hfoFalse] using ih rids' (o.id :: ridsRev) env hnf hM hvalidRest hdisjRest hadm'

/-- Helper: completeness of `trialMatchRule.matchTakes` under any witness `σ` modeling `env`. -/
theorem trialMatchRule_matchTakes_complete (ignoreGuards : Bool) (st : State) (r : Rule)
    (rids : List OccId) (σ : Nat → Term) :
    ∀ (legs : List (SpaceId × Term)) (tids usedRev : List OccId) (env : UFEnv),
      env.nFrame = st.nvars →
      ModelsEnv σ env →
      ValidLegs st.nvars st σ legs tids →
      ValidLegs st.nvars st σ r.reads rids →
      (∀ id ∈ tids, usedRev.contains id = false) →
      tids.Nodup →
      (∀ id ∈ rids, (usedRev.reverse ++ tids).contains id = false) →
      isAdmitted (admits st (let f := instantiateRule r (usedRev.reverse ++ tids) rids;
        if ignoreGuards then { f with checks := [] } else f)) = true →
      (usedRev.reverse ++ tids, rids) ∈
        trialMatchRule.matchTakes ignoreGuards st (ArgIndex.build st.occs) r
          (256 + st.binds.length * 4 + r.locals * 4)
          (ruleIsFirstOrder r &&
            st.occs.all (fun o => o.schemaLocals == 0 && termIsFirstOrder o.label) &&
            st.binds.all (fun (_, rhs) => termIsFirstOrder rhs))
          env usedRev legs := by
  intro legs
  induction legs with
  | nil =>
      intro tids usedRev env hnf hM hvalidT hvalidR _ _ hdisjR hadm
      cases tids with
      | nil =>
          simp only [List.append_nil] at hdisjR hadm ⊢
          unfold trialMatchRule.matchTakes
          simpa using trialMatchRule_matchReads_complete ignoreGuards st r usedRev.reverse σ
            r.reads rids [] env hnf hM hvalidR hdisjR (by simpa using hadm)
      | cons _ _ => exact False.elim hvalidT
  | cons leg rest ih =>
      rcases leg with ⟨sp, pat⟩
      intro tids usedRev env hnf hM hvalidT hvalidR hnotUsed hnodup hdisjR hadm
      cases tids with
      | nil => exact False.elim hvalidT
      | cons oid tids' =>
          rcases hvalidT with ⟨⟨o, hoMem, hoId, hoSp, hoUnif⟩, hvalidRest⟩
          subst hoId
          let useFO :=
            ruleIsFirstOrder r &&
            st.occs.all (fun o => o.schemaLocals == 0 && termIsFirstOrder o.label) &&
            st.binds.all (fun (_, rhs) => termIsFirstOrder rhs)
          have hoInIdx : o ∈ (if useFO then (ArgIndex.build st.occs).lookup sp pat
                              else (ArgIndex.build st.occs).bySpace.getD sp #[]) := by
            by_cases hfo : useFO = true
            · simp only [hfo, ↓reduceIte]
              exact argIndexLookup_complete (nFrame := st.nvars) hoMem hoSp
                (hoUnif.imp id fun heq => ⟨σ, heq⟩)
            · simp only [hfo, Bool.false_eq_true, ↓reduceIte]
              have hc := (indexContains_foldl {} st.occs o (Or.inr hoMem)).1
              simpa [ArgIndex.build, hoSp] using hc
          have hnotUsedO : usedRev.contains o.id = false := hnotUsed o.id (by simp)
          have hnodupCons := List.nodup_cons.mp hnodup
          have hnotUsedRest : ∀ id ∈ tids', (o.id :: usedRev).contains id = false := by
            intro id hid
            have hne : id ≠ o.id := fun h => hnodupCons.1 (h ▸ hid)
            have hprev := hnotUsed id (by simp [hid])
            have hprevNotMem : id ∉ usedRev := fun hm => by
              have hc : usedRev.contains id = true := List.contains_iff_mem.mpr hm
              rw [hprev] at hc; cases hc
            have hnotMem : id ∉ (o.id :: usedRev) := fun hm => by
              rcases List.mem_cons.mp hm with rfl | h2
              · exact hne rfl
              · exact hprevNotMem h2
            exact Bool.eq_false_iff.mpr fun hc => hnotMem (List.contains_iff_mem.mp hc)
          have hrevEq : (o.id :: usedRev).reverse ++ tids' = usedRev.reverse ++ (o.id :: tids') := by
            simp [List.append_assoc]
          have hdisjR' : ∀ id ∈ rids, ((o.id :: usedRev).reverse ++ tids').contains id = false := by
            rw [hrevEq]; exact hdisjR
          have hadm' : isAdmitted (admits st (let f := instantiateRule r ((o.id :: usedRev).reverse ++ tids') rids;
              if ignoreGuards then { f with checks := [] } else f)) = true := by
            rw [hrevEq]; exact hadm
          unfold trialMatchRule.matchTakes
          dsimp only
          let baseFuel := 256 + st.binds.length * 4 + r.locals * 4
          let bodyFn (x : OccEntry) : List (List OccId × List OccId) :=
            if usedRev.contains x.id then []
            else if !useFO then
              trialMatchRule.matchTakes ignoreGuards st (ArgIndex.build st.occs) r baseFuel useFO env (x.id :: usedRev) rest
            else
              match ufUnifyWorklist (baseFuel + termSize pat + termSize x.label + env.binds.size * 2) env [(pat, x.label)] with
              | .clash => []
              | .exhausted =>
                  trialMatchRule.matchTakes ignoreGuards st (ArgIndex.build st.occs) r baseFuel useFO env (x.id :: usedRev) rest
              | .unified env' =>
                  trialMatchRule.matchTakes ignoreGuards st (ArgIndex.build st.occs) r baseFuel useFO env' (x.id :: usedRev) rest
          refine mem_foldl_step (if useFO then (ArgIndex.build st.occs).lookup sp pat else (ArgIndex.build st.occs).bySpace.getD sp #[]) _ bodyFn ?_ hoInIdx ?_
          · intro acc x
            dsimp only [bodyFn, useFO, baseFuel]
            split
            · simp
            · split
              · rfl
              · cases ufUnifyWorklist (256 + st.binds.length * 4 + r.locals * 4 + termSize pat + termSize x.label + env.binds.size * 2) env [(pat, x.label)] <;> simp
          dsimp only [bodyFn]
          rw [hnotUsedO]; simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hfo : useFO = true
          · simp only [hfo, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hsch0 : o.schemaLocals = 0 := by
              have hall : st.occs.all (fun x => x.schemaLocals == 0 && termIsFirstOrder x.label) = true := by
                dsimp only [useFO] at hfo
                exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hfo).1).2
              have hox := List.all_eq_true.mp hall o hoMem
              exact eq_of_beq ((Bool.and_eq_true _ _).mp hox).1
            have hUnifEq : substId env.nFrame σ pat = substId env.nFrame σ o.label := by
              rcases hoUnif with hpos | heq
              · omega
              · rw [hnf]; exact heq
            have hUleg : UnifiesTerms env.nFrame σ [(pat, o.label)] := by
              intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact hUnifEq
            cases hu : ufUnifyWorklist (baseFuel + termSize pat + termSize o.label + env.binds.size * 2) env [(pat, o.label)] with
            | clash =>
                exact False.elim (ufUnifyWorklist_clash_sound hu σ hM hUleg)
            | exhausted =>
                simpa [hrevEq, useFO, hfo] using ih tids' (o.id :: usedRev) env hnf hM hvalidRest hvalidR hnotUsedRest hnodupCons.2 hdisjR' hadm'
            | unified env' =>
                have hnf' : env'.nFrame = st.nvars := (ufUnifyWorklist_nFrame hu).trans hnf
                have hM' : ModelsEnv σ env' := ufUnifyWorklist_complete_models hu hM hUleg
                simpa [hrevEq, useFO, hfo] using ih tids' (o.id :: usedRev) env' hnf' hM' hvalidRest hvalidR hnotUsedRest hnodupCons.2 hdisjR' hadm'
          · have hfoFalse : useFO = false := Bool.eq_false_iff.mpr hfo
            simp only [hfoFalse, Bool.not_false, ↓reduceIte]
            simpa [hrevEq, useFO, hfoFalse] using ih tids' (o.id :: usedRev) env hnf hM hvalidRest hvalidR hnotUsedRest hnodupCons.2 hdisjR' hadm'

/-- **Theorem 3c (`trialMatchRule` Completeness under Witness `σ`):**
    For EVERY admitted firing `(tids, rids)` of rule `r` in state `st` whose take/read legs
    are satisfied by some substitution `σ` modeling `UFEnv.init st.nvars (r.locals + 64) st.binds`
    (with distinct takes and reads disjoint from takes), `trialMatchRule` is GUARANTEED to
    return `(tids, rids)` — regardless of term depth or unification fuel. -/
theorem trialMatchRule_complete_of_unifiable {ignoreGuards : Bool} {st : State} {r : Rule}
    {tids rids : List OccId} {σ : Nat → Term}
    (hM : ModelsEnv σ (UFEnv.init st.nvars (r.locals + 64) st.binds))
    (hvalidT : ValidLegs st.nvars st σ r.takes tids)
    (hvalidR : ValidLegs st.nvars st σ r.reads rids)
    (hnodup : tids.Nodup)
    (hdisjR : ∀ id ∈ rids, tids.contains id = false)
    (hadm : isAdmitted (admits st (let f := instantiateRule r tids rids;
      if ignoreGuards then { f with checks := [] } else f)) = true) :
    (tids, rids) ∈ trialMatchRule ignoreGuards st (ArgIndex.build st.occs) r := by
  unfold trialMatchRule
  simpa using trialMatchRule_matchTakes_complete ignoreGuards st r rids σ
    r.takes tids [] (UFEnv.init st.nvars (r.locals + 64) st.binds)
    rfl hM hvalidT hvalidR (fun _ _ => rfl) hnodup (by simpa using hdisjR) (by simpa using hadm)

/-! ## 6. End-to-End Unconditional Completeness from `Core.admits` (Both FO & Higher-Order!) -/

/-- Space well-formedness of a rule's matched occurrence IDs (since `instantiateRule`
    erases space IDs from `takes`/`reads`, only occurrences in the rule's requested spaces
    belong to `ruleCandidateFirings`). -/
def LegSpaces (st : State) : List (SpaceId × Term) → List OccId → Prop
  | [], [] => True
  | (sp, _) :: legs, oid :: oids =>
      (∃ o ∈ st.occs, o.id = oid ∧ o.space = sp) ∧ LegSpaces st legs oids
  | _, _ => False

/-- Completeness of the non-FO branch (`useFOFilter = false`): requires NO syntactic
    unifier `σ` at all, covering higher-order `@apply` / beta-reducible and schematic firings! -/
private theorem trialMatchRule_matchReads_complete_nonFO (ignoreGuards : Bool) (st : State) (r : Rule)
    (tids : List OccId) (baseFuel : Nat) :
    ∀ (legs : List (SpaceId × Term)) (rids ridsRev : List OccId) (env : UFEnv),
      LegSpaces st legs rids →
      (∀ id ∈ rids, tids.contains id = false) →
      isAdmitted (admits st (let f := instantiateRule r tids (ridsRev.reverse ++ rids);
        if ignoreGuards then { f with checks := [] } else f)) = true →
      (tids, ridsRev.reverse ++ rids) ∈
        trialMatchRule.matchReads ignoreGuards st (ArgIndex.build st.occs) r
          baseFuel false env tids ridsRev legs := by
  intro legs
  induction legs with
  | nil =>
      intro rids ridsRev env hsp _ hadm
      cases rids with
      | nil =>
          simp only [List.append_nil] at hadm ⊢
          unfold trialMatchRule.matchReads
          simp [hadm]
      | cons _ _ => exact False.elim hsp
  | cons leg rest ih =>
      rcases leg with ⟨sp, pat⟩
      intro rids ridsRev env hsp hdisj hadm
      cases rids with
      | nil => exact False.elim hsp
      | cons oid rids' =>
          rcases hsp with ⟨⟨o, hoMem, hoId, hoSp⟩, hspRest⟩
          subst hoId
          have hoInSp : o ∈ (ArgIndex.build st.occs).bySpace.getD sp #[] := by
            have hc := (indexContains_foldl {} st.occs o (Or.inr hoMem)).1
            simpa [ArgIndex.build, hoSp] using hc
          have hnotTaken : tids.contains o.id = false := hdisj o.id (by simp)
          have hdisjRest : ∀ id ∈ rids', tids.contains id = false := fun id hid =>
            hdisj id (by simp [hid])
          have hrevEq : (o.id :: ridsRev).reverse ++ rids' = ridsRev.reverse ++ (o.id :: rids') := by
            simp [List.append_assoc]
          have hadm' : isAdmitted (admits st (let f := instantiateRule r tids ((o.id :: ridsRev).reverse ++ rids');
              if ignoreGuards then { f with checks := [] } else f)) = true := by
            rw [hrevEq]; exact hadm
          unfold trialMatchRule.matchReads
          dsimp only
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
          let bodyFn (x : OccEntry) : List (List OccId × List OccId) :=
            if tids.contains x.id then []
            else trialMatchRule.matchReads ignoreGuards st (ArgIndex.build st.occs) r baseFuel false env tids (x.id :: ridsRev) rest
          refine mem_foldl_step ((ArgIndex.build st.occs).bySpace.getD sp #[]) _ bodyFn ?_ hoInSp ?_
          · intro acc x; dsimp only [bodyFn]; split <;> simp
          dsimp only [bodyFn]
          rw [hnotTaken]; simp only [Bool.false_eq_true, ↓reduceIte]
          simpa [hrevEq] using ih rids' (o.id :: ridsRev) env hspRest hdisjRest hadm'

private theorem trialMatchRule_matchTakes_complete_nonFO (ignoreGuards : Bool) (st : State) (r : Rule)
    (rids : List OccId) (baseFuel : Nat) :
    ∀ (legs : List (SpaceId × Term)) (tids usedRev : List OccId) (env : UFEnv),
      LegSpaces st legs tids →
      LegSpaces st r.reads rids →
      (∀ id ∈ tids, usedRev.contains id = false) →
      tids.Nodup →
      (∀ id ∈ rids, (usedRev.reverse ++ tids).contains id = false) →
      isAdmitted (admits st (let f := instantiateRule r (usedRev.reverse ++ tids) rids;
        if ignoreGuards then { f with checks := [] } else f)) = true →
      (usedRev.reverse ++ tids, rids) ∈
        trialMatchRule.matchTakes ignoreGuards st (ArgIndex.build st.occs) r
          baseFuel false env usedRev legs := by
  intro legs
  induction legs with
  | nil =>
      intro tids usedRev env hspT hspR _ _ hdisjR hadm
      cases tids with
      | nil =>
          simp only [List.append_nil] at hdisjR hadm ⊢
          unfold trialMatchRule.matchTakes
          simpa using trialMatchRule_matchReads_complete_nonFO ignoreGuards st r usedRev.reverse baseFuel
            r.reads rids [] env hspR hdisjR (by simpa using hadm)
      | cons _ _ => exact False.elim hspT
  | cons leg rest ih =>
      rcases leg with ⟨sp, pat⟩
      intro tids usedRev env hspT hspR hnotUsed hnodup hdisjR hadm
      cases tids with
      | nil => exact False.elim hspT
      | cons oid tids' =>
          rcases hspT with ⟨⟨o, hoMem, hoId, hoSp⟩, hspRest⟩
          subst hoId
          have hoInSp : o ∈ (ArgIndex.build st.occs).bySpace.getD sp #[] := by
            have hc := (indexContains_foldl {} st.occs o (Or.inr hoMem)).1
            simpa [ArgIndex.build, hoSp] using hc
          have hnotUsedO : usedRev.contains o.id = false := hnotUsed o.id (by simp)
          have hnodupCons := List.nodup_cons.mp hnodup
          have hnotUsedRest : ∀ id ∈ tids', (o.id :: usedRev).contains id = false := by
            intro id hid
            have hne : id ≠ o.id := fun h => hnodupCons.1 (h ▸ hid)
            have hprev := hnotUsed id (by simp [hid])
            have hprevNotMem : id ∉ usedRev := fun hm => by
              have hc : usedRev.contains id = true := List.contains_iff_mem.mpr hm
              rw [hprev] at hc; cases hc
            have hnotMem : id ∉ (o.id :: usedRev) := fun hm => by
              rcases List.mem_cons.mp hm with rfl | h2
              · exact hne rfl
              · exact hprevNotMem h2
            exact Bool.eq_false_iff.mpr fun hc => hnotMem (List.contains_iff_mem.mp hc)
          have hrevEq : (o.id :: usedRev).reverse ++ tids' = usedRev.reverse ++ (o.id :: tids') := by
            simp [List.append_assoc]
          have hdisjR' : ∀ id ∈ rids, ((o.id :: usedRev).reverse ++ tids').contains id = false := by
            rw [hrevEq]; exact hdisjR
          have hadm' : isAdmitted (admits st (let f := instantiateRule r ((o.id :: usedRev).reverse ++ tids') rids;
              if ignoreGuards then { f with checks := [] } else f)) = true := by
            rw [hrevEq]; exact hadm
          unfold trialMatchRule.matchTakes
          dsimp only
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
          let bodyFn (x : OccEntry) : List (List OccId × List OccId) :=
            if usedRev.contains x.id then []
            else trialMatchRule.matchTakes ignoreGuards st (ArgIndex.build st.occs) r baseFuel false env (x.id :: usedRev) rest
          refine mem_foldl_step ((ArgIndex.build st.occs).bySpace.getD sp #[]) _ bodyFn ?_ hoInSp ?_
          · intro acc x; dsimp only [bodyFn]; split <;> simp
          dsimp only [bodyFn]
          rw [hnotUsedO]; simp only [Bool.false_eq_true, ↓reduceIte]
          simpa [hrevEq] using ih tids' (o.id :: usedRev) env hspRest hspR hnotUsedRest hnodupCons.2 hdisjR' hadm'

/-- Robinson substitution primitives over `Core.VarKey`. -/
def keyToTerm : VarKey → Term
  | .vFrame i => .var i
  | .vLocal i => .loc i

mutual
def substKey (σ : VarKey → Term) : Term → Term
  | .var i => σ (.vFrame i)
  | .loc i => σ (.vLocal i)
  | .lam b => .lam (substKey σ b)
  | .app f args => .app f (substKeyList σ args)
  | t => t

def substKeyList (σ : VarKey → Term) : List Term → List Term
  | [] => []
  | x :: xs => substKey σ x :: substKeyList σ xs
end

mutual
def substSingle (k : VarKey) (r : Term) : Term → Term
  | .var i => if k == .vFrame i then r else .var i
  | .loc i => if k == .vLocal i then r else .loc i
  | .lam b => .lam (substSingle k r b)
  | .app f args => .app f (substSingleList k r args)
  | t => t

def substSingleList (k : VarKey) (r : Term) : List Term → List Term
  | [] => []
  | x :: xs => substSingle k r x :: substSingleList k r xs
end

mutual
def keyOccursIn (k : VarKey) : Term → Bool
  | .var i => k == .vFrame i
  | .loc i => k == .vLocal i
  | .lam b => keyOccursIn k b
  | .app _ args => keyOccursInList k args
  | _ => false

def keyOccursInList (k : VarKey) : List Term → Bool
  | [] => false
  | x :: xs => keyOccursIn k x || keyOccursInList k xs
end

mutual
def varsInRange (nFrame : Nat) : Term → Bool
  | .var i => decide (i < nFrame)
  | .lam b => varsInRange nFrame b
  | .app _ args => varsInRangeList nFrame args
  | _ => true

def varsInRangeList (nFrame : Nat) : List Term → Bool
  | [] => true
  | x :: xs => varsInRange nFrame x && varsInRangeList nFrame xs
end

/-- Robinson unifier invariant on `Core.Env.vbinds`: `σ` models every binding
    and fixes every unbound `VarKey`. -/
def IsUnifierEnv (vbinds : List (VarKey × Term)) (σ : VarKey → Term) : Prop :=
  (∀ k rhs, lookupVar k vbinds = some rhs → σ k = substKey σ rhs) ∧
  (∀ u, lookupVar u vbinds = none → σ u = keyToTerm u)

/-- Every bound RHS in `vbinds` is first-order. -/
def EnvFO (vbinds : List (VarKey × Term)) : Prop :=
  ∀ k rhs, lookupVar k vbinds = some rhs → termIsFirstOrder rhs = true

/-- Reachable-state well-formedness for `TCalcSpec.State`:
    distinct frame bindings in range, occurrence labels in range, unique occurrence IDs,
    and consistent (unifiable) frame bindings. Holds trivially for `emptyState`. -/
def StateWF (st : State) : Prop :=
  (st.binds.map Prod.fst).Nodup ∧
  (∀ v rhs, (v, rhs) ∈ st.binds → v < st.nvars ∧ varsInRange st.nvars rhs = true) ∧
  (∀ o ∈ st.occs, varsInRange st.nvars o.label = true) ∧
  (st.occs.map (·.id)).Nodup ∧
  (∃ σ0, IsUnifierEnv (st.binds.map fun (v, t) => (.vFrame v, t)) σ0)

mutual
private theorem substSingle_of_not_occurs (k : VarKey) (r : Term) :
    ∀ t, keyOccursIn k t = false → substSingle k r t = t
  | .var i, h => by simp [keyOccursIn] at h; simp [substSingle, h]
  | .loc i, h => by simp [keyOccursIn] at h; simp [substSingle, h]
  | .lam b, h => by simp [substSingle, substSingle_of_not_occurs k r b h]
  | .app f args, h => by simp [substSingle, substSingleList_of_not_occurs k r args h]
  | .code _, _ | .str _, _ | .name _, _ | .fresh _, _ | .bvar _, _ => rfl

private theorem substSingleList_of_not_occurs (k : VarKey) (r : Term) :
    ∀ ts, keyOccursInList k ts = false → substSingleList k r ts = ts
  | [], _ => rfl
  | x :: xs, h => by
      simp only [keyOccursInList, Bool.or_eq_false_iff] at h
      simp [substSingleList, substSingle_of_not_occurs k r x h.1, substSingleList_of_not_occurs k r xs h.2]
end

mutual
private theorem substSingle_substKey (k : VarKey) (r : Term) (σ : VarKey → Term) :
    ∀ t, substSingle k r (substKey σ t) = substKey (fun w => substSingle k r (σ w)) t
  | .var _ => rfl
  | .loc _ => rfl
  | .lam b => by simp [substKey, substSingle, substSingle_substKey k r σ b]
  | .app f args => by simp [substKey, substSingle, substSingleList_substKeyList k r σ args]
  | .code _ | .str _ | .name _ | .fresh _ | .bvar _ => rfl

private theorem substSingleList_substKeyList (k : VarKey) (r : Term) (σ : VarKey → Term) :
    ∀ ts, substSingleList k r (substKeyList σ ts) = substKeyList (fun w => substSingle k r (σ w)) ts
  | [] => rfl
  | x :: xs => by
      simp [substKeyList, substSingleList, substSingle_substKey k r σ x,
            substSingleList_substKeyList k r σ xs]
end

mutual
theorem substKey_substKey (τ σ : VarKey → Term) :
    ∀ t, substKey τ (substKey σ t) = substKey (fun w => substKey τ (σ w)) t
  | .var _ => rfl
  | .loc _ => rfl
  | .lam b => by simp [substKey, substKey_substKey τ σ b]
  | .app f args => by simp [substKey, substKeyList_substKeyList τ σ args]
  | .code _ | .str _ | .name _ | .fresh _ | .bvar _ => rfl

theorem substKeyList_substKeyList (τ σ : VarKey → Term) :
    ∀ ts, substKeyList τ (substKeyList σ ts) = substKeyList (fun w => substKey τ (σ w)) ts
  | [] => rfl
  | x :: xs => by
      simp [substKeyList, substKey_substKey τ σ x, substKeyList_substKeyList τ σ xs]
end

mutual
private theorem substSingle_eq_substKey (k : VarKey) (r : Term) :
    ∀ t, substSingle k r t = substKey (fun w => if k == w then r else keyToTerm w) t
  | .var i => by simp [substSingle, substKey, keyToTerm]
  | .loc i => by simp [substSingle, substKey, keyToTerm]
  | .lam b => by simp [substSingle, substKey, substSingle_eq_substKey k r b]
  | .app f args => by simp [substSingle, substKey, substSingleList_eq_substKeyList k r args]
  | .code _ | .str _ | .name _ | .fresh _ | .bvar _ => rfl

private theorem substSingleList_eq_substKeyList (k : VarKey) (r : Term) :
    ∀ ts, substSingleList k r ts = substKeyList (fun w => if k == w then r else keyToTerm w) ts
  | [] => rfl
  | x :: xs => by
      simp [substSingleList, substKeyList, substSingle_eq_substKey k r x,
            substSingleList_eq_substKeyList k r xs]
end

mutual
theorem substKey_id_keyToTerm : ∀ t, substKey keyToTerm t = t
  | .var _ => rfl
  | .loc _ => rfl
  | .lam b => by simp [substKey, substKey_id_keyToTerm b]
  | .app f args => by simp [substKey, substKeyList_id_keyToTerm args]
  | .code _ | .str _ | .name _ | .fresh _ | .bvar _ => rfl

theorem substKeyList_id_keyToTerm : ∀ ts, substKeyList keyToTerm ts = ts
  | [] => rfl
  | x :: xs => by simp [substKeyList, substKey_id_keyToTerm x, substKeyList_id_keyToTerm xs]
end

theorem substKey_keyToTerm (k : VarKey) (σ : VarKey → Term) :
    substKey σ (keyToTerm k) = σ k := by
  cases k <;> rfl

theorem substKeyList_eq_map (σ : VarKey → Term) :
    ∀ ts, substKeyList σ ts = ts.map (substKey σ)
  | [] => rfl
  | x :: xs => by simp [substKeyList, substKeyList_eq_map σ xs]

mutual
theorem substKey_congr (σ τ : VarKey → Term) :
    ∀ t, (∀ k, keyOccursIn k t = true → σ k = τ k) → substKey σ t = substKey τ t
  | .var i, h => h (.vFrame i) (by simp [keyOccursIn])
  | .loc i, h => h (.vLocal i) (by simp [keyOccursIn])
  | .lam b, h => congrArg Term.lam (substKey_congr σ τ b h)
  | .app f args, h => congrArg (Term.app f) (substKeyList_congr σ τ args h)
  | .code _, _ | .str _, _ | .name _, _ | .fresh _, _ | .bvar _, _ => rfl

theorem substKeyList_congr (σ τ : VarKey → Term) :
    ∀ ts, (∀ k, keyOccursInList k ts = true → σ k = τ k) → substKeyList σ ts = substKeyList τ ts
  | [], _ => rfl
  | x :: xs, h => by
      simp only [substKeyList, List.cons.injEq]
      exact ⟨substKey_congr σ τ x (fun k hk => h k (by simp [keyOccursInList, hk])),
             substKeyList_congr σ τ xs (fun k hk => h k (by simp [keyOccursInList, hk]))⟩
end

mutual
private theorem keyOccursIn_frame_lt (n v : Nat) :
    ∀ t, keyOccursIn (.vFrame v) t = true → varsInRange n t = true → v < n
  | .var i, hk, hvr => by
      simp only [keyOccursIn, beq_iff_eq, VarKey.vFrame.injEq] at hk
      subst hk
      simp only [varsInRange, decide_eq_true_eq] at hvr
      exact hvr
  | .lam b, hk, hvr => keyOccursIn_frame_lt n v b hk hvr
  | .app _ args, hk, hvr => keyOccursInList_frame_lt n v args hk hvr
  | .loc _, hk, _ | .code _, hk, _ | .str _, hk, _ | .name _, hk, _ | .fresh _, hk, _ | .bvar _, hk, _ => by
      simp [keyOccursIn] at hk

private theorem keyOccursInList_frame_lt (n v : Nat) :
    ∀ ts, keyOccursInList (.vFrame v) ts = true → varsInRangeList n ts = true → v < n
  | [], hk, _ => by simp [keyOccursInList] at hk
  | x :: xs, hk, hvr => by
      simp only [keyOccursInList, Bool.or_eq_true] at hk
      simp only [varsInRangeList, Bool.and_eq_true] at hvr
      rcases hk with h1 | h2
      · exact keyOccursIn_frame_lt n v x h1 hvr.1
      · exact keyOccursInList_frame_lt n v xs h2 hvr.2
end

private theorem substKey_agree_frame_lt {n : Nat} {σ τ : VarKey → Term} {t : Term}
    (hAgree : ∀ v, v < n → σ (.vFrame v) = τ (.vFrame v))
    (hVR : varsInRange n t = true)
    (hNoLoc : ∀ i, keyOccursIn (.vLocal i) t = false) :
    substKey σ t = substKey τ t := by
  apply substKey_congr σ τ t
  intro k hk
  cases k with
  | vLocal i => rw [hNoLoc i] at hk; cases hk
  | vFrame v => exact hAgree v (keyOccursIn_frame_lt n v t hk hVR)

/-- Extending a Robinson unifier with a single acyclic binding `(k, rhs)` where `k` is
    unbound and `keyOccursIn k (substKey σ rhs) = false`. -/
private theorem isUnifierEnv_cons {vbinds : List (VarKey × Term)} {σ : VarKey → Term}
    {k : VarKey} {rhs : Term}
    (hU : IsUnifierEnv vbinds σ)
    (hunb : lookupVar k vbinds = none)
    (hnocc : keyOccursIn k (substKey σ rhs) = false) :
    let tStar := substKey σ rhs
    let τ : VarKey → Term := fun w => if k == w then tStar else keyToTerm w
    let σ' : VarKey → Term := fun w => substKey τ (σ w)
    IsUnifierEnv ((k, rhs) :: vbinds) σ' ∧
    (∀ t, substKey σ' t = substKey τ (substKey σ t)) ∧
    σ' k = substKey σ' rhs := by
  intro tStar τ σ'
  have hcomp : ∀ t, substKey σ' t = substKey τ (substKey σ t) := fun t =>
    (substKey_substKey τ σ t).symm
  have hsingle : ∀ t, substKey τ t = substSingle k tStar t := fun t =>
    (substSingle_eq_substKey k tStar t).symm
  have hσk : σ k = keyToTerm k := hU.2 k hunb
  have hσ'k : σ' k = tStar := by
    dsimp only [σ']
    rw [hσk, substKey_keyToTerm]
    simp [τ]
  have hrhsFix : substKey σ' rhs = tStar := by
    rw [hcomp rhs, hsingle tStar]
    exact substSingle_of_not_occurs k tStar tStar hnocc
  refine ⟨⟨?_, ?_⟩, hcomp, by rw [hσ'k, hrhsFix]⟩
  · intro w r hlk
    simp only [lookupVar] at hlk
    by_cases hwk : (w == k) = true
    · simp only [hwk, ↓reduceIte, Option.some.injEq] at hlk
      have heq : w = k := eq_of_beq hwk
      subst heq; subst hlk
      rw [hσ'k, hrhsFix]
    · simp only [hwk, Bool.false_eq_true, ↓reduceIte] at hlk
      dsimp only [σ']
      rw [hU.1 w r hlk, hcomp r]
  · intro u hlk
    simp only [lookupVar] at hlk
    by_cases huk : (u == k) = true
    · simp only [huk, ↓reduceIte] at hlk; cases hlk
    · simp only [huk, Bool.false_eq_true, ↓reduceIte] at hlk
      have hne : k ≠ u := fun h => huk (by rw [h]; exact beq_self_eq_true u)
      dsimp only [σ']
      rw [hU.2 u hlk, substKey_keyToTerm]
      simp [τ, hne]

private theorem envFO_cons {vbinds : List (VarKey × Term)} {k : VarKey} {rhs : Term}
    (hFO : EnvFO vbinds) (hrhs : termIsFirstOrder rhs = true) :
    EnvFO ((k, rhs) :: vbinds) := by
  intro w r hlk
  simp only [lookupVar] at hlk
  by_cases hwk : (w == k) = true
  · simp only [hwk, ↓reduceIte, Option.some.injEq] at hlk; subst hlk; exact hrhs
  · simp only [hwk, Bool.false_eq_true, ↓reduceIte] at hlk; exact hFO w r hlk

private theorem varKey_beq_self (k : VarKey) : (k == k) = true := by
  cases k <;> simp

private theorem evalM_run_pure {α : Type} (a : α) (e : Env) :
    ((pure a : EvalM α).run).run e = (.ok a, e) := rfl

private theorem evalM_run_throw {α : Type} (e : Env) :
    ((throw () : EvalM α).run).run e = (.error (), e) := rfl

private theorem evalM_run_get (e : Env) :
    ((get : EvalM Env).run).run e = (.ok e, e) := rfl

private theorem evalM_run_set (e' e : Env) :
    ((set e' : EvalM Unit).run).run e = (.ok (), e') := rfl

private theorem evalM_run_modify (f : Env → Env) (e : Env) :
    ((modify f : EvalM Unit).run).run e = (.ok (), f e) := rfl

private theorem evalM_run_bind {α β : Type} (m : EvalM α) (f : α → EvalM β) (e : Env) :
    (((m >>= f) : EvalM β).run).run e =
      match (m.run).run e with
      | (Except.error u, e1) => (Except.error u, e1)
      | (Except.ok a, e1) => ((f a).run).run e1 := by
  simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, StateT.bind, StateT.run, pure]
  cases m e with
  | mk r e1 => cases r <;> rfl

private theorem visM_run_pure {α : Type} (a : α) (vis : List VarKey) (e : Env) :
    ((((pure a : StateT (List VarKey) EvalM α).run vis).run).run e) = (.ok (a, vis), e) := rfl

private theorem visM_run_getVis (vis : List VarKey) (e : Env) :
    ((((get : StateT (List VarKey) EvalM (List VarKey)).run vis).run).run e) = (.ok (vis, vis), e) := rfl

private theorem visM_run_modifyVis (f : List VarKey → List VarKey) (vis : List VarKey) (e : Env) :
    ((((modify f : StateT (List VarKey) EvalM Unit).run vis).run).run e) = (.ok ((), f vis), e) := rfl

private theorem visM_run_lift {α : Type} (m : EvalM α) (vis : List VarKey) (e : Env) :
    ((((liftM m : StateT (List VarKey) EvalM α).run vis).run).run e) =
      match (m.run).run e with
      | (Except.error u, e1) => (Except.error u, e1)
      | (Except.ok a, e1) => (Except.ok (a, vis), e1) := by
  simp only [liftM, monadLift, MonadLift.monadLift, StateT.lift, StateT.run,
             bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk,
             StateT.bind, pure, ExceptT.pure]
  cases m e with
  | mk r e1 => cases r <;> rfl

private theorem visM_run_bind {α β : Type} (m : StateT (List VarKey) EvalM α)
    (f : α → StateT (List VarKey) EvalM β) (vis : List VarKey) (e : Env) :
    ((((m >>= f) : StateT (List VarKey) EvalM β).run vis).run).run e =
      match ((m.run vis).run).run e with
      | (Except.error u, e1) => (Except.error u, e1)
      | (Except.ok (a, vis1), e1) => (((f a).run vis1).run).run e1 := by
  simp only [bind, StateT.bind, StateT.run, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, pure]
  cases m vis e with
  | mk r e1 => cases r <;> rfl

private theorem tick_vbinds {env env' : Env} {r : Except Unit Unit}
    (ht : (tick.run).run env = (r, env')) : env'.vbinds = env.vbinds := by
  unfold tick at ht
  rw [evalM_run_bind, evalM_run_get] at ht; dsimp only at ht
  cases hf : env.fuel with
  | none =>
      rw [hf] at ht; rw [evalM_run_pure] at ht
      cases ht; rfl
  | some n =>
      cases n with
      | zero =>
          rw [hf] at ht; rw [evalM_run_throw] at ht
          cases ht; rfl
      | succ m =>
          rw [hf] at ht; rw [evalM_run_set] at ht
          cases ht; rfl

/-- Every bound RHS in `vbinds` has all frame variables `< nFrame`. -/
def EnvVarsInRange (nFrame : Nat) (vbinds : List (VarKey × Term)) : Prop :=
  ∀ k rhs, lookupVar k vbinds = some rhs → varsInRange nFrame rhs = true

private theorem envVarsInRange_cons {nFrame : Nat} {vbinds : List (VarKey × Term)}
    {k : VarKey} {rhs : Term}
    (hVR : EnvVarsInRange nFrame vbinds) (hrhs : varsInRange nFrame rhs = true) :
    EnvVarsInRange nFrame ((k, rhs) :: vbinds) := by
  intro w r hlk
  simp only [lookupVar] at hlk
  by_cases hwk : (w == k) = true
  · simp only [hwk, ↓reduceIte, Option.some.injEq] at hlk; subst hlk; exact hrhs
  · simp only [hwk, Bool.false_eq_true, ↓reduceIte] at hlk; exact hVR w r hlk

/-- Directed binding dependency edge: `a` is bound to a term in which `b` occurs. -/
def VarStep (vbinds : List (VarKey × Term)) (a b : VarKey) : Prop :=
  ∃ rhs, lookupVar a vbinds = some rhs ∧ keyOccursIn b rhs = true

/-- Transitive closure of `VarStep`. -/
inductive VarReach (vbinds : List (VarKey × Term)) : VarKey → VarKey → Prop where
  | single {a b} : VarStep vbinds a b → VarReach vbinds a b
  | trans {a b c} : VarStep vbinds a b → VarReach vbinds b c → VarReach vbinds a c

/-- Acyclicity of a `Core.Env.vbinds` substitution graph. -/
def AcyclicVbinds (vbinds : List (VarKey × Term)) : Prop :=
  ∀ a, ¬ VarReach vbinds a a

mutual
private theorem keyOccursIn_substKey_trans (σ : VarKey → Term) (b u : VarKey)
    (hu : keyOccursIn u (σ b) = true) :
    ∀ t, keyOccursIn b t = true → keyOccursIn u (substKey σ t) = true
  | .var i, h => by
      simp only [keyOccursIn, beq_iff_eq] at h; subst h; simpa [substKey] using hu
  | .loc i, h => by
      simp only [keyOccursIn, beq_iff_eq] at h; subst h; simpa [substKey] using hu
  | .lam body, h => by
      simp only [keyOccursIn] at h
      simp only [substKey, keyOccursIn]
      exact keyOccursIn_substKey_trans σ b u hu body h
  | .app _ args, h => by
      simp only [keyOccursIn] at h
      simp only [substKey, keyOccursIn]
      exact keyOccursInList_substKeyList_trans σ b u hu args h
  | .code _, h | .str _, h | .name _, h | .fresh _, h | .bvar _, h => by simp [keyOccursIn] at h

private theorem keyOccursInList_substKeyList_trans (σ : VarKey → Term) (b u : VarKey)
    (hu : keyOccursIn u (σ b) = true) :
    ∀ ts, keyOccursInList b ts = true → keyOccursInList u (substKeyList σ ts) = true
  | [], h => by simp [keyOccursInList] at h
  | x :: xs, h => by
      simp only [keyOccursInList, Bool.or_eq_true] at h
      simp only [substKeyList, keyOccursInList, Bool.or_eq_true]
      rcases h with hx | hxs
      · exact Or.inl (keyOccursIn_substKey_trans σ b u hu x hx)
      · exact Or.inr (keyOccursInList_substKeyList_trans σ b u hu xs hxs)
end

private theorem keyOccursIn_keyToTerm_self (u : VarKey) : keyOccursIn u (keyToTerm u) = true := by
  cases u <;> simp [keyToTerm, keyOccursIn]

private theorem keyOccursIn_substKey_of_unbound {vbinds : List (VarKey × Term)} {σ : VarKey → Term}
    {u : VarKey} (hU : IsUnifierEnv vbinds σ) (hunb : lookupVar u vbinds = none)
    {t : Term} (hocc : keyOccursIn u t = true) :
    keyOccursIn u (substKey σ t) = true :=
  keyOccursIn_substKey_trans σ u u (by rw [hU.2 u hunb]; exact keyOccursIn_keyToTerm_self u) t hocc

private theorem keyOccursIn_of_varReach_unbound {vbinds : List (VarKey × Term)} {σ : VarKey → Term}
    {a u : VarKey} (hU : IsUnifierEnv vbinds σ) (hunb : lookupVar u vbinds = none)
    (hR : VarReach vbinds a u) :
    keyOccursIn u (σ a) = true := by
  induction hR with
  | @single a b hstep =>
      rcases hstep with ⟨rhs, hlk, hocc⟩
      rw [hU.1 a rhs hlk]
      exact keyOccursIn_substKey_of_unbound hU hunb hocc
  | @trans a b c hstep _ ih =>
      rcases hstep with ⟨rhs, hlk, hocc⟩
      rw [hU.1 a rhs hlk]
      exact keyOccursIn_substKey_trans σ b c (ih hunb) rhs hocc

private theorem varReach_cons_split {vbinds : List (VarKey × Term)} {k : VarKey} {rhs : Term}
    (hunb : lookupVar k vbinds = none) {a b : VarKey}
    (hR : VarReach ((k, rhs) :: vbinds) a b) :
    VarReach vbinds a b ∨
      ((a = k ∨ VarReach vbinds a k) ∧
       ∃ w, keyOccursIn w rhs = true ∧ (w = b ∨ VarReach vbinds w b)) := by
  induction hR with
  | @single a b hstep =>
      rcases hstep with ⟨r, hlk, hocc⟩
      simp only [lookupVar] at hlk
      by_cases hak : (a == k) = true
      · simp only [hak, ↓reduceIte, Option.some.injEq] at hlk
        have haeq : a = k := eq_of_beq hak
        subst haeq; subst hlk
        exact Or.inr ⟨Or.inl rfl, b, hocc, Or.inl rfl⟩
      · simp only [hak, Bool.false_eq_true, ↓reduceIte] at hlk
        exact Or.inl (VarReach.single ⟨r, hlk, hocc⟩)
  | @trans a b c hstep _ ih =>
      rcases hstep with ⟨r, hlk, hocc⟩
      simp only [lookupVar] at hlk
      by_cases hak : (a == k) = true
      · simp only [hak, ↓reduceIte, Option.some.injEq] at hlk
        have haeq : a = k := eq_of_beq hak
        subst haeq; subst hlk
        rcases ih with hbc | ⟨_, w, hw, hwc⟩
        · exact Or.inr ⟨Or.inl rfl, b, hocc, Or.inr hbc⟩
        · exact Or.inr ⟨Or.inl rfl, w, hw, hwc⟩
      · simp only [hak, Bool.false_eq_true, ↓reduceIte] at hlk
        have hs : VarStep vbinds a b := ⟨r, hlk, hocc⟩
        rcases ih with hbc | ⟨hbk, w, hw, hwc⟩
        · exact Or.inl (VarReach.trans hs hbc)
        · have hak' : VarReach vbinds a k := by
            rcases hbk with rfl | hbk'
            · exact VarReach.single hs
            · exact VarReach.trans hs hbk'
          exact Or.inr ⟨Or.inr hak', w, hw, hwc⟩

private theorem acyclic_cons_of_unifier {vbinds : List (VarKey × Term)} {σ : VarKey → Term}
    {k : VarKey} {rhs : Term}
    (hU : IsUnifierEnv vbinds σ) (hunb : lookupVar k vbinds = none)
    (hnocc : keyOccursIn k (substKey σ rhs) = false)
    (hAcyc : AcyclicVbinds vbinds) :
    AcyclicVbinds ((k, rhs) :: vbinds) := by
  have hnoPath : ∀ w, keyOccursIn w rhs = true → w ≠ k ∧ ¬ VarReach vbinds w k := by
    intro w hw
    constructor
    · intro hwk; subst hwk
      have := keyOccursIn_substKey_of_unbound hU hunb hw
      rw [hnocc] at this; cases this
    · intro hR
      have h1 := keyOccursIn_of_varReach_unbound hU hunb hR
      have h2 := keyOccursIn_substKey_trans σ w k h1 rhs hw
      rw [hnocc] at h2; cases h2
  intro a hRa
  rcases varReach_cons_split hunb hRa with hOld | ⟨hak, w, hw, hwa⟩
  · exact hAcyc a hOld
  · have ⟨hne, hnr⟩ := hnoPath w hw
    rcases hak with rfl | hak'
    · rcases hwa with rfl | hwk
      · exact hne rfl
      · exact hnr hwk
    · rcases hwa with rfl | hwa'
      · exact hnr hak'
      · -- Transitivity of VarReach: w ->* a and a ->* k implies w ->* k
        have htrans : ∀ {x y z}, VarReach vbinds x y → VarReach vbinds y z → VarReach vbinds x z := by
          intro x y z hxy hyz
          induction hxy with
          | single hs => exact VarReach.trans hs hyz
          | trans hs _ ih => exact VarReach.trans hs (ih hyz)
        exact hnr (htrans hwa' hak')

private theorem derefFuel_vbinds {fuel : Nat} {env env' : Env} {t x : Term}
    (hd : ((derefFuel fuel t).run).run env = (.ok x, env')) :
    env'.vbinds = env.vbinds := by
  induction fuel generalizing t env x env' with
  | zero => unfold derefFuel at hd; rw [evalM_run_throw] at hd; cases hd
  | succ k ih =>
      unfold derefFuel at hd
      rw [evalM_run_bind] at hd
      cases htk : (tick.run).run env with
      | mk rt env1 =>
          have hv1 := tick_vbinds htk
          rw [htk] at hd
          cases rt with
          | error _ => cases hd
          | ok _ =>
              dsimp only at hd
              rw [evalM_run_bind, evalM_run_get] at hd; dsimp only at hd
              cases t with
              | var i =>
                  dsimp only at hd
                  cases hlk : lookupVar (.vFrame i) env1.vbinds with
                  | none => rw [hlk, evalM_run_pure] at hd; cases hd; exact hv1
                  | some rhs => rw [hlk] at hd; exact (ih hd).trans hv1
              | loc i =>
                  dsimp only at hd
                  cases hlk : lookupVar (.vLocal i) env1.vbinds with
                  | none => rw [hlk, evalM_run_pure] at hd; cases hd; exact hv1
                  | some rhs => rw [hlk] at hd; exact (ih hd).trans hv1
              | app fn args =>
                  split at hd
                  · rename_i h1; cases h1
                  · rename_i h1; cases h1
                  · rename_i fn0 rest _
                    rw [evalM_run_bind] at hd
                    cases hf : ((derefFuel k fn0).run).run env1 with
                    | mk rfn env2 =>
                        rw [hf] at hd
                        cases rfn with
                        | error _ => cases hd
                        | ok fn' =>
                            dsimp only at hd
                            have hv2 := ih hf
                            cases fn' with
                            | lam b => exact (ih hd).trans (hv2.trans hv1)
                            | _ => rw [evalM_run_pure] at hd; cases hd; exact hv2.trans hv1
                  · rw [evalM_run_pure] at hd; cases hd; exact hv1
              | code _ | str _ | name _ | fresh _ | bvar _ | lam _ =>
                  dsimp only at hd; rw [evalM_run_pure] at hd; cases hd; exact hv1

private theorem derefFuel_varsInRange {fuel n : Nat} {env env' : Env} {t x : Term}
    (hFO : EnvFO env.vbinds) (htFO : termIsFirstOrder t = true)
    (hVR : EnvVarsInRange n env.vbinds) (htVR : varsInRange n t = true)
    (hd : ((derefFuel fuel t).run).run env = (.ok x, env')) :
    varsInRange n x = true := by
  induction fuel generalizing t env with
  | zero => unfold derefFuel at hd; rw [evalM_run_throw] at hd; cases hd
  | succ k ih =>
      unfold derefFuel at hd
      rw [evalM_run_bind] at hd
      cases htk : (tick.run).run env with
      | mk rt env1 =>
          have hv1 := tick_vbinds htk
          rw [htk] at hd
          cases rt with
          | error _ => cases hd
          | ok _ =>
              dsimp only at hd
              rw [evalM_run_bind, evalM_run_get] at hd; dsimp only at hd
              cases t with
              | var i =>
                  dsimp only at hd
                  cases hlk : lookupVar (.vFrame i) env1.vbinds with
                  | none => rw [hlk, evalM_run_pure] at hd; cases hd; exact htVR
                  | some rhs =>
                      rw [hlk] at hd
                      have hlk0 : lookupVar (.vFrame i) env.vbinds = some rhs := by rwa [← hv1]
                      exact ih (by rwa [hv1]) (hFO _ _ hlk0) (by rwa [hv1]) (hVR _ _ hlk0) hd
              | loc i =>
                  dsimp only at hd
                  cases hlk : lookupVar (.vLocal i) env1.vbinds with
                  | none => rw [hlk, evalM_run_pure] at hd; cases hd; exact htVR
                  | some rhs =>
                      rw [hlk] at hd
                      have hlk0 : lookupVar (.vLocal i) env.vbinds = some rhs := by rwa [← hv1]
                      exact ih (by rwa [hv1]) (hFO _ _ hlk0) (by rwa [hv1]) (hVR _ _ hlk0) hd
              | app fn args =>
                  by_cases hfn : fn = "@apply"
                  · subst hfn; simp [termIsFirstOrder] at htFO
                  · split at hd
                    · rename_i h1; cases h1
                    · rename_i h1; cases h1
                    · rename_i h1; cases h1; exact False.elim (hfn rfl)
                    · rw [evalM_run_pure] at hd; cases hd; exact htVR
              | code _ | str _ | name _ | fresh _ | bvar _ | lam _ =>
                  dsimp only at hd; rw [evalM_run_pure] at hd; cases hd; exact htVR

private theorem derefFuel_fo {fuel : Nat} {env env' : Env} {t x : Term} {σ : VarKey → Term}
    (hFO : EnvFO env.vbinds) (htFO : termIsFirstOrder t = true) (hU : IsUnifierEnv env.vbinds σ)
    (hd : ((derefFuel fuel t).run).run env = (.ok x, env')) :
    env'.vbinds = env.vbinds ∧
    termIsFirstOrder x = true ∧
    substKey σ x = substKey σ t ∧
    (∀ i, x = .var i → lookupVar (.vFrame i) env.vbinds = none) ∧
    (∀ i, x = .loc i → lookupVar (.vLocal i) env.vbinds = none) := by
  induction fuel generalizing t env with
  | zero =>
      unfold derefFuel at hd
      rw [evalM_run_throw] at hd; cases hd
  | succ k ih =>
      unfold derefFuel at hd
      rw [evalM_run_bind] at hd
      cases htk : (tick.run).run env with
      | mk rt env1 =>
          have hv1 : env1.vbinds = env.vbinds := tick_vbinds htk
          rw [htk] at hd
          cases rt with
          | error u => cases hd
          | ok _ =>
              dsimp only at hd
              rw [evalM_run_bind, evalM_run_get] at hd; dsimp only at hd
              cases t with
              | var i =>
                  dsimp only at hd
                  cases hlk : lookupVar (.vFrame i) env1.vbinds with
                  | none =>
                      rw [hlk, evalM_run_pure] at hd
                      cases hd
                      rw [hv1] at hlk
                      refine ⟨hv1, rfl, rfl, fun j hj => by cases hj; exact hlk, fun _ h => by cases h⟩
                  | some rhs =>
                      rw [hlk] at hd
                      have hlk0 : lookupVar (.vFrame i) env.vbinds = some rhs := by rwa [← hv1]
                      have hU1 : IsUnifierEnv env1.vbinds σ := by rwa [hv1]
                      have hFO1 : EnvFO env1.vbinds := by rwa [hv1]
                      have hrhsFO : termIsFirstOrder rhs = true := hFO (.vFrame i) rhs hlk0
                      have ⟨hv', hxFO, hsub, hunv, hunl⟩ := ih hFO1 hrhsFO hU1 hd
                      rw [hv1] at hv' hunv hunl
                      refine ⟨hv', hxFO, ?_, hunv, hunl⟩
                      rw [hsub]; exact (hU.1 (.vFrame i) rhs hlk0).symm
              | loc i =>
                  dsimp only at hd
                  cases hlk : lookupVar (.vLocal i) env1.vbinds with
                  | none =>
                      rw [hlk, evalM_run_pure] at hd
                      cases hd
                      rw [hv1] at hlk
                      refine ⟨hv1, rfl, rfl, (fun _ h => by cases h), (fun j hj => by cases hj; exact hlk)⟩
                  | some rhs =>
                      rw [hlk] at hd
                      have hlk0 : lookupVar (.vLocal i) env.vbinds = some rhs := by rwa [← hv1]
                      have hU1 : IsUnifierEnv env1.vbinds σ := by rwa [hv1]
                      have hFO1 : EnvFO env1.vbinds := by rwa [hv1]
                      have hrhsFO : termIsFirstOrder rhs = true := hFO (.vLocal i) rhs hlk0
                      have ⟨hv', hxFO, hsub, hunv, hunl⟩ := ih hFO1 hrhsFO hU1 hd
                      rw [hv1] at hv' hunv hunl
                      refine ⟨hv', hxFO, ?_, hunv, hunl⟩
                      rw [hsub]; exact (hU.1 (.vLocal i) rhs hlk0).symm
              | app fn args =>
                  by_cases hfn : fn = "@apply"
                  · subst hfn; simp [termIsFirstOrder] at htFO
                  · split at hd
                    · rename_i h1; cases h1
                    · rename_i h1; cases h1
                    · rename_i h1; cases h1; exact False.elim (hfn rfl)
                    · rw [evalM_run_pure] at hd
                      cases hd
                      exact ⟨hv1, htFO, rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
              | code _ | str _ | name _ | fresh _ | bvar _ | lam _ =>
                  dsimp only at hd
                  rw [evalM_run_pure] at hd
                  cases hd
                  exact ⟨hv1, htFO, rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩

mutual
private theorem termEq_of_beq_true : ∀ (x y : Term), Term.beq x y = true → x = y
  | .app f1 a1, .app f2 a2, h => by
      simp only [Term.beq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, termList_of_beq_true a1 a2 h.2]
  | .code a, .code b, h => by simp only [Term.beq, beq_iff_eq] at h; rw [h]
  | .str a, .str b, h => by simp only [Term.beq, beq_iff_eq] at h; rw [h]
  | .name a, .name b, h => by simp only [Term.beq, beq_iff_eq] at h; rw [h]
  | .var a, .var b, h => by simp only [Term.beq, beq_iff_eq] at h; rw [h]
  | .loc a, .loc b, h => by simp only [Term.beq, beq_iff_eq] at h; rw [h]
  | .fresh a, .fresh b, h => by simp only [Term.beq, beq_iff_eq] at h; rw [h]
  | .bvar a, .bvar b, h => by simp only [Term.beq, beq_iff_eq] at h; rw [h]
  | .lam a, .lam b, h => by simp only [Term.beq] at h; rw [termEq_of_beq_true a b h]
  | .app _ _, .code _, h | .app _ _, .str _, h | .app _ _, .name _, h | .app _ _, .var _, h
  | .app _ _, .loc _, h | .app _ _, .fresh _, h | .app _ _, .bvar _, h | .app _ _, .lam _, h
  | .code _, .app _ _, h | .code _, .str _, h | .code _, .name _, h | .code _, .var _, h
  | .code _, .loc _, h | .code _, .fresh _, h | .code _, .bvar _, h | .code _, .lam _, h
  | .str _, .app _ _, h | .str _, .code _, h | .str _, .name _, h | .str _, .var _, h
  | .str _, .loc _, h | .str _, .fresh _, h | .str _, .bvar _, h | .str _, .lam _, h
  | .name _, .app _ _, h | .name _, .code _, h | .name _, .str _, h | .name _, .var _, h
  | .name _, .loc _, h | .name _, .fresh _, h | .name _, .bvar _, h | .name _, .lam _, h
  | .var _, .app _ _, h | .var _, .code _, h | .var _, .str _, h | .var _, .name _, h
  | .var _, .loc _, h | .var _, .fresh _, h | .var _, .bvar _, h | .var _, .lam _, h
  | .loc _, .app _ _, h | .loc _, .code _, h | .loc _, .str _, h | .loc _, .name _, h
  | .loc _, .var _, h | .loc _, .fresh _, h | .loc _, .bvar _, h | .loc _, .lam _, h
  | .fresh _, .app _ _, h | .fresh _, .code _, h | .fresh _, .str _, h | .fresh _, .name _, h
  | .fresh _, .var _, h | .fresh _, .loc _, h | .fresh _, .bvar _, h | .fresh _, .lam _, h
  | .bvar _, .app _ _, h | .bvar _, .code _, h | .bvar _, .str _, h | .bvar _, .name _, h
  | .bvar _, .var _, h | .bvar _, .loc _, h | .bvar _, .fresh _, h | .bvar _, .lam _, h
  | .lam _, .app _ _, h | .lam _, .code _, h | .lam _, .str _, h | .lam _, .name _, h
  | .lam _, .var _, h | .lam _, .loc _, h | .lam _, .fresh _, h | .lam _, .bvar _, h =>
      by simp [Term.beq] at h

private theorem termList_of_beq_true : ∀ (xs ys : List Term), Term.beqList xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [Term.beqList, Bool.and_eq_true] at h
      rw [termEq_of_beq_true x y h.1, termList_of_beq_true xs ys h.2]
  | [], _ :: _, h => by simp [Term.beqList] at h
  | _ :: _, [], h => by simp [Term.beqList] at h
end

mutual
private theorem termBeq_refl : ∀ t : Term, Term.beq t t = true
  | .app f as => by simp [Term.beq, termBeqList_refl as]
  | .code _ | .str _ | .name _ | .var _ | .loc _ | .fresh _ | .bvar _ => by simp [Term.beq]
  | .lam b => by simp [Term.beq, termBeq_refl b]

private theorem termBeqList_refl : ∀ ts : List Term, Term.beqList ts ts = true
  | [] => rfl
  | x :: xs => by simp [Term.beqList, termBeq_refl x, termBeqList_refl xs]
end

private theorem occursVisFuel_fo_false (key : VarKey) :
    ∀ (fuel : Nat),
      (∀ (t : Term) (vis vis' : List VarKey) (env env' : Env) (σ : VarKey → Term),
        EnvFO env.vbinds → termIsFirstOrder t = true → IsUnifierEnv env.vbinds σ →
        (∀ w ∈ vis, keyOccursIn key (σ w) = false) →
        (((occursVisFuel key fuel t).run vis).run).run env = (.ok (false, vis'), env') →
        env'.vbinds = env.vbinds ∧
        keyOccursIn key (substKey σ t) = false ∧
        (∀ w ∈ vis', keyOccursIn key (σ w) = false)) ∧
      (∀ (ts : List Term) (vis vis' : List VarKey) (env env' : Env) (σ : VarKey → Term),
        EnvFO env.vbinds → termIsFirstOrderList ts = true → IsUnifierEnv env.vbinds σ →
        (∀ w ∈ vis, keyOccursIn key (σ w) = false) →
        (((occursVisListFuel key fuel ts).run vis).run).run env = (.ok (false, vis'), env') →
        env'.vbinds = env.vbinds ∧
        keyOccursInList key (substKeyList σ ts) = false ∧
        (∀ w ∈ vis', keyOccursIn key (σ w) = false)) := by
  intro fuel
  induction fuel with
  | zero =>
      constructor
      · intro t vis vis' env env' σ _ _ _ _ h
        unfold occursVisFuel at h; rw [visM_run_pure] at h; cases h
      · intro ts
        induction ts with
        | nil =>
            intro vis vis' env env' σ _ _ _ Hvis h
            unfold occursVisListFuel at h; rw [visM_run_pure] at h; cases h
            exact ⟨rfl, rfl, Hvis⟩
        | cons a rest _ =>
            intro vis vis' env env' σ _ _ _ _ h
            unfold occursVisListFuel occursVisFuel at h
            rw [visM_run_bind, visM_run_pure] at h
            simp only [↓reduceIte] at h; rw [visM_run_pure] at h; cases h
  | succ k ih =>
      -- Helper for both `.var i` and `.loc i` branches
      have hVarBranch : ∀ (vk : VarKey) (vis vis' : List VarKey) (env env' : Env) (σ : VarKey → Term),
          EnvFO env.vbinds → IsUnifierEnv env.vbinds σ →
          (∀ w ∈ vis, keyOccursIn key (σ w) = false) →
          ((((do
              if env.fuel.isSome then (liftM (tick : EvalM Unit) : StateT (List VarKey) EvalM Unit)
              else do
                let vis0 ← get
                if vis0.contains vk then return false
              match lookupVar vk env.vbinds with
              | some t' => do
                  let found ← occursVisFuel key k t'
                  if !found && !env.fuel.isSome then modify fun s => vk :: s
                  return found
              | none =>
                  if key == vk then return true
                  else do
                    if !env.fuel.isSome then modify fun s => vk :: s
                    return false : StateT (List VarKey) EvalM Bool).run vis).run).run env = (.ok (false, vis'), env')) →
          env'.vbinds = env.vbinds ∧
          keyOccursIn key (σ vk) = false ∧
          (∀ w ∈ vis', keyOccursIn key (σ w) = false) := by
        intro vk vis vis' env env' σ hFO hU Hvis h
        have finishLookup : ∀ (env1 : Env), env1.vbinds = env.vbinds →
            ((((match lookupVar vk env.vbinds with
                | some t' => do
                    let found ← occursVisFuel key k t'
                    if !found && !env.fuel.isSome then modify fun s => vk :: s
                    return found
                | none =>
                    if key == vk then return true
                    else do
                      if !env.fuel.isSome then modify fun s => vk :: s
                      return false : StateT (List VarKey) EvalM Bool).run vis).run).run env1 = (.ok (false, vis'), env')) →
            env'.vbinds = env.vbinds ∧
            keyOccursIn key (σ vk) = false ∧
            (∀ w ∈ vis', keyOccursIn key (σ w) = false) := by
          intro env1 hv1 hm
          cases hlk : lookupVar vk env.vbinds with
          | some rhs =>
              rw [hlk] at hm
              rw [visM_run_bind] at hm
              cases hrec : (((occursVisFuel key k rhs).run vis).run).run env1 with
              | mk r1 env2 =>
                  rw [hrec] at hm
                  cases r1 with
                  | error _ => cases hm
                  | ok p1 =>
                      rcases p1 with ⟨b1, vis1⟩
                      cases b1 with
                      | true =>
                          dsimp only at hm
                          simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hm
                          rw [visM_run_pure] at hm; cases hm
                      | false =>
                          dsimp only at hm
                          have hFO1 : EnvFO env1.vbinds := by rwa [hv1]
                          have hU1 : IsUnifierEnv env1.vbinds σ := by rwa [hv1]
                          have ⟨hv2, hocc, Hvis1⟩ := ih.1 rhs vis vis1 env1 env2 σ hFO1 (hFO vk rhs hlk) hU1 Hvis hrec
                          have hσk : keyOccursIn key (σ vk) = false := by rw [hU.1 vk rhs hlk]; exact hocc
                          by_cases hf : env.fuel.isSome = true
                          · simp only [hf, Bool.not_true, Bool.not_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hm
                            rw [visM_run_pure] at hm; cases hm
                            exact ⟨hv2.trans hv1, hσk, Hvis1⟩
                          · have hf' : env.fuel.isSome = false := Bool.eq_false_iff.mpr hf
                            simp only [hf', Bool.not_false, Bool.and_true, ↓reduceIte] at hm
                            rw [visM_run_bind, visM_run_modifyVis] at hm; dsimp only at hm
                            rw [visM_run_pure] at hm; cases hm
                            refine ⟨hv2.trans hv1, hσk, fun w hw => ?_⟩
                            rcases List.mem_cons.mp hw with rfl | hw'
                            · exact hσk
                            · exact Hvis1 w hw'
          | none =>
              rw [hlk] at hm
              by_cases hkeq : (key == vk) = true
              · simp only [hkeq, ↓reduceIte] at hm; rw [visM_run_pure] at hm; cases hm
              · have hkf : (key == vk) = false := Bool.eq_false_iff.mpr hkeq
                have hσk : keyOccursIn key (σ vk) = false := by
                  rw [hU.2 vk hlk]; cases vk <;> simp [keyToTerm, keyOccursIn, hkf]
                simp only [hkf, Bool.false_eq_true, ↓reduceIte] at hm
                by_cases hf : env.fuel.isSome = true
                · simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hm
                  rw [visM_run_pure] at hm; cases hm
                  exact ⟨hv1, hσk, Hvis⟩
                · have hf' : env.fuel.isSome = false := Bool.eq_false_iff.mpr hf
                  simp only [hf', Bool.not_false, ↓reduceIte] at hm
                  rw [visM_run_bind, visM_run_modifyVis] at hm; dsimp only at hm
                  rw [visM_run_pure] at hm; cases hm
                  refine ⟨hv1, hσk, fun w hw => ?_⟩
                  rcases List.mem_cons.mp hw with rfl | hw'
                  · exact hσk
                  · exact Hvis w hw'
        by_cases hf : env.fuel.isSome = true
        · simp only [hf, ↓reduceIte] at h
          rw [visM_run_bind, visM_run_lift] at h
          cases htk : (tick.run).run env with
          | mk rt env1 =>
              rw [htk] at h
              cases rt with
              | error _ => cases h
              | ok _ =>
                  dsimp only at h
                  have hv1 : env1.vbinds = env.vbinds := tick_vbinds htk
                  exact finishLookup env1 hv1 (by simpa [hf] using h)
        · have hf' : env.fuel.isSome = false := Bool.eq_false_iff.mpr hf
          simp only [hf', Bool.false_eq_true, ↓reduceIte] at h
          rw [visM_run_bind, visM_run_getVis] at h; dsimp only at h
          by_cases hcon : vis.contains vk = true
          · simp only [hcon, ↓reduceIte] at h
            rw [visM_run_pure] at h; cases h
            exact ⟨rfl, Hvis vk (List.contains_iff_mem.mp hcon), Hvis⟩
          · simp only [hcon, Bool.false_eq_true, ↓reduceIte] at h
            exact finishLookup env rfl (by simpa [hf'] using h)
      have hTerm : ∀ (t : Term) (vis vis' : List VarKey) (env env' : Env) (σ : VarKey → Term),
          EnvFO env.vbinds → termIsFirstOrder t = true → IsUnifierEnv env.vbinds σ →
          (∀ w ∈ vis, keyOccursIn key (σ w) = false) →
          (((occursVisFuel key (k + 1) t).run vis).run).run env = (.ok (false, vis'), env') →
          env'.vbinds = env.vbinds ∧
          keyOccursIn key (substKey σ t) = false ∧
          (∀ w ∈ vis', keyOccursIn key (σ w) = false) := by
        intro t vis vis' env env' σ hFO htFO hU Hvis h
        unfold occursVisFuel at h
        rw [visM_run_bind, visM_run_lift, evalM_run_get] at h; dsimp only at h
        cases t with
        | var i =>
            exact hVarBranch (.vFrame i) vis vis' env env' σ hFO hU Hvis h
        | loc i =>
            exact hVarBranch (.vLocal i) vis vis' env env' σ hFO hU Hvis h
        | lam _ => simp [termIsFirstOrder] at htFO
        | app fn args =>
            by_cases hfn : fn = "@apply"
            · subst hfn; simp [termIsFirstOrder] at htFO
            · have hargsFO : termIsFirstOrderList args = true := by
                unfold termIsFirstOrder at htFO
                cases hmatch : (Term.app fn args) with
                | _ =>
                    split at htFO
                    · rename_i heq; cases heq; exact False.elim (hfn rfl)
                    · rename_i heq; cases heq
                    · rename_i heq; cases heq
                    · rename_i heq; cases heq
                    · rename_i heq; cases heq; exact htFO
                    · rename_i _ _ _ _ hne; exact False.elim (hne fn args rfl)
              split at h
              · rename_i h1; cases h1
              · rename_i h1; cases h1
              · rename_i h1; cases h1; exact False.elim (hfn rfl)
              · rename_i h1; cases h1
                by_cases hf : env.fuel.isSome = true
                · simp only [hf, ↓reduceIte] at h
                  rw [visM_run_bind, visM_run_lift] at h
                  cases htk : (tick.run).run env with
                  | mk rt env1 =>
                      rw [htk] at h
                      cases rt with
                      | error _ => cases h
                      | ok _ =>
                          dsimp only at h
                          have hv1 := tick_vbinds htk
                          have ⟨hv2, hocc, Hvis'⟩ := ih.2 args vis vis' env1 env' σ (by rwa [hv1]) hargsFO (by rwa [hv1]) Hvis h
                          exact ⟨hv2.trans hv1, by simpa [substKey, keyOccursIn] using hocc, Hvis'⟩
                · simp only [hf] at h
                  have ⟨hv2, hocc, Hvis'⟩ := ih.2 args vis vis' env env' σ hFO hargsFO hU Hvis h
                  exact ⟨hv2, by simpa [substKey, keyOccursIn] using hocc, Hvis'⟩
              · rename_i h1; cases h1
              · rename_i _ _ _ h1 _; exact False.elim (h1 fn args rfl)
        | code _ | str _ | name _ | fresh _ | bvar _ =>
            by_cases hf : env.fuel.isSome = true
            · simp only [hf, ↓reduceIte] at h
              rw [visM_run_bind, visM_run_lift] at h
              cases htk : (tick.run).run env with
              | mk rt env1 =>
                  rw [htk] at h
                  cases rt with
                  | error _ => cases h
                  | ok _ =>
                      dsimp only at h
                      rw [visM_run_pure] at h; cases h
                      exact ⟨tick_vbinds htk, rfl, Hvis⟩
            · have hf' : env.fuel.isSome = false := Bool.eq_false_iff.mpr hf
              simp only [hf', Bool.false_eq_true, ↓reduceIte] at h
              rw [visM_run_pure] at h; cases h
              exact ⟨rfl, rfl, Hvis⟩
      refine ⟨hTerm, ?_⟩
      intro ts
      induction ts with
      | nil =>
          intro vis vis' env env' σ _ _ _ Hvis h
          unfold occursVisListFuel at h; rw [visM_run_pure] at h; cases h
          exact ⟨rfl, rfl, Hvis⟩
      | cons a rest ihr =>
          intro vis vis' env env' σ hFO htsFO hU Hvis h
          simp only [termIsFirstOrderList, Bool.and_eq_true] at htsFO
          unfold occursVisListFuel at h
          rw [visM_run_bind] at h
          cases h1 : (((occursVisFuel key (k + 1) a).run vis).run).run env with
          | mk r1 env1 =>
              rw [h1] at h
              cases r1 with
              | error _ => cases h
              | ok p1 =>
                  rcases p1 with ⟨b1, vis1⟩
                  dsimp only at h
                  cases b1 with
                  | true => simp only [↓reduceIte] at h; rw [visM_run_pure] at h; cases h
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at h
                      have ⟨hv1, hocc1, Hvis1⟩ := hTerm a vis vis1 env env1 σ hFO htsFO.1 hU Hvis h1
                      have ⟨hv2, hocc2, Hvis2⟩ := ihr vis1 vis' env1 env' σ (by rwa [hv1]) htsFO.2 (by rwa [hv1]) Hvis1 h
                      exact ⟨hv2.trans hv1, by simp [substKeyList, keyOccursInList, hocc1, hocc2], Hvis2⟩

private theorem occurs_fo_false {key : VarKey} {t : Term} {env env' : Env} {σ : VarKey → Term}
    (hFO : EnvFO env.vbinds) (htFO : termIsFirstOrder t = true) (hU : IsUnifierEnv env.vbinds σ)
    (ho : ((occurs key t).run).run env = (.ok false, env')) :
    env'.vbinds = env.vbinds ∧ keyOccursIn key (substKey σ t) = false := by
  unfold occurs occursVis at ho
  rw [evalM_run_bind] at ho
  cases h1 : (((occursVisFuel key defaultEvalFuel t).run []).run).run env with
  | mk r1 env1 =>
      rw [h1] at ho
      cases r1 with
      | error _ => cases ho
      | ok p1 =>
          rcases p1 with ⟨b1, vis1⟩
          dsimp only at ho
          rw [evalM_run_pure] at ho; cases ho
          have ⟨hv, hocc, _⟩ := (occursVisFuel_fo_false key defaultEvalFuel).1 t [] vis1 env env' σ
            hFO htFO hU (fun _ h => by cases h) h1
          exact ⟨hv, hocc⟩

private def EnvExtends (bs1 bs2 : List (VarKey × Term)) : Prop :=
  ∀ k rhs, lookupVar k bs1 = some rhs → lookupVar k bs2 = some rhs

private theorem envExtends_refl (bs : List (VarKey × Term)) : EnvExtends bs bs :=
  fun _ _ h => h

private theorem envExtends_trans {a b c : List (VarKey × Term)}
    (h1 : EnvExtends a b) (h2 : EnvExtends b c) : EnvExtends a c :=
  fun k r h => h2 k r (h1 k r h)

private theorem envExtends_cons {bs : List (VarKey × Term)} {k : VarKey} {rhs : Term}
    (hunb : lookupVar k bs = none) : EnvExtends bs ((k, rhs) :: bs) := by
  intro k' r' hlk
  simp only [lookupVar]
  by_cases h : (k' == k) = true
  · have heq := eq_of_beq h; subst heq; rw [hunb] at hlk; cases hlk
  · simp [h, hlk]

/-- Robinson soundness for `Core.unifyDepthFuel` on first-order terms,
    including preservation of `EnvVarsInRange`, `AcyclicVbinds`, and `EnvExtends`. -/
private theorem unifyDepthFuel_fo_sound :
    ∀ (k : Nat),
      (∀ (depth : Nat) (a b : Term) (env env' : Env) (σ : VarKey → Term),
        EnvFO env.vbinds → termIsFirstOrder a = true → termIsFirstOrder b = true →
        IsUnifierEnv env.vbinds σ →
        ((unifyDepthFuel k depth a b).run).run env = (.ok true, env') →
        EnvFO env'.vbinds ∧
        (∀ n, EnvVarsInRange n env.vbinds → varsInRange n a = true → varsInRange n b = true →
          EnvVarsInRange n env'.vbinds) ∧
        (AcyclicVbinds env.vbinds → AcyclicVbinds env'.vbinds) ∧
        EnvExtends env.vbinds env'.vbinds ∧
        ∃ (σ' τ : VarKey → Term),
          IsUnifierEnv env'.vbinds σ' ∧
          (∀ t, substKey σ' t = substKey τ (substKey σ t)) ∧
          substKey σ' a = substKey σ' b) ∧
      (∀ (depth : Nat) (as bs : List Term) (env env' : Env) (σ : VarKey → Term),
        EnvFO env.vbinds → termIsFirstOrderList as = true → termIsFirstOrderList bs = true →
        IsUnifierEnv env.vbinds σ →
        ((unifyListFuel k depth as bs).run).run env = (.ok true, env') →
        EnvFO env'.vbinds ∧
        (∀ n, EnvVarsInRange n env.vbinds → varsInRangeList n as = true → varsInRangeList n bs = true →
          EnvVarsInRange n env'.vbinds) ∧
        (AcyclicVbinds env.vbinds → AcyclicVbinds env'.vbinds) ∧
        EnvExtends env.vbinds env'.vbinds ∧
        ∃ (σ' τ : VarKey → Term),
          IsUnifierEnv env'.vbinds σ' ∧
          (∀ t, substKey σ' t = substKey τ (substKey σ t)) ∧
          substKeyList σ' as = substKeyList σ' bs) := by
  intro k
  induction k with
  | zero =>
      constructor
      · intro _ _ _ _ _ _ _ _ _ _ h
        unfold unifyDepthFuel at h; rw [evalM_run_pure] at h; cases h
      · intro depth as bs
        induction as generalizing bs with
        | nil =>
            intro env env' σ hFO _ _ hU h
            cases bs with
            | nil =>
                unfold unifyListFuel at h; rw [evalM_run_pure] at h; cases h
                exact ⟨hFO, fun _ hVR _ _ => hVR, id, envExtends_refl _, σ, keyToTerm, hU,
                  fun t => (substKey_id_keyToTerm (substKey σ t)).symm, rfl⟩
            | cons _ _ => unfold unifyListFuel at h; rw [evalM_run_pure] at h; cases h
        | cons _ _ _ =>
            intro env env' σ _ _ _ _ h
            cases bs with
            | nil => unfold unifyListFuel at h; rw [evalM_run_pure] at h; cases h
            | cons _ _ =>
                unfold unifyListFuel unifyDepthFuel at h
                rw [evalM_run_bind, evalM_run_pure] at h
                simp only [Bool.not_false, ↓reduceIte] at h
                rw [evalM_run_pure] at h; cases h
  | succ m ih =>
      have hStep : ∀ (depth : Nat) (a b : Term) (env env' : Env) (σ : VarKey → Term),
          EnvFO env.vbinds → termIsFirstOrder a = true → termIsFirstOrder b = true →
          IsUnifierEnv env.vbinds σ →
          ((unifyDepthFuel (m + 1) depth a b).run).run env = (.ok true, env') →
          EnvFO env'.vbinds ∧
          (∀ n, EnvVarsInRange n env.vbinds → varsInRange n a = true → varsInRange n b = true →
            EnvVarsInRange n env'.vbinds) ∧
          (AcyclicVbinds env.vbinds → AcyclicVbinds env'.vbinds) ∧
          EnvExtends env.vbinds env'.vbinds ∧
          ∃ (σ' τ : VarKey → Term),
            IsUnifierEnv env'.vbinds σ' ∧
            (∀ t, substKey σ' t = substKey τ (substKey σ t)) ∧
            substKey σ' a = substKey σ' b := by
        intro depth a b env env' σ hFO haFO hbFO hU h
        unfold unifyDepthFuel at h
        rw [evalM_run_bind] at h
        cases hda : ((deref a).run).run env with
        | mk rx env1 =>
            rw [hda] at h
            cases rx with
            | error _ => cases h
            | ok x =>
                dsimp only at h
                have ⟨hv1, hxFO, hsubX, hunvx, hunlx⟩ := derefFuel_fo hFO haFO hU hda
                have hxVR : ∀ n, EnvVarsInRange n env.vbinds → varsInRange n a = true → varsInRange n x = true :=
                  fun n hVR haVR => derefFuel_varsInRange hFO haFO hVR haVR hda
                have hFO1 : EnvFO env1.vbinds := by rwa [hv1]
                have hU1 : IsUnifierEnv env1.vbinds σ := by rwa [hv1]
                rw [evalM_run_bind] at h
                cases hdb : ((deref b).run).run env1 with
                | mk ry env2 =>
                    rw [hdb] at h
                    cases ry with
                    | error _ => cases h
                    | ok y =>
                        dsimp only at h
                        have ⟨hv2, hyFO, hsubY, hunvy, hunly⟩ := derefFuel_fo hFO1 hbFO hU1 hdb
                        have hv20 : env2.vbinds = env.vbinds := hv2.trans hv1
                        have hyVR : ∀ n, EnvVarsInRange n env.vbinds → varsInRange n b = true → varsInRange n y = true :=
                          fun n hVR hbVR => derefFuel_varsInRange hFO1 hbFO (by rwa [hv1]) hbVR hdb
                        have hFO2 : EnvFO env2.vbinds := by rwa [hv20]
                        have hU2 : IsUnifierEnv env2.vbinds σ := by rwa [hv20]
                        by_cases hxy : (x == y) = true
                        · simp only [hxy, ↓reduceIte] at h
                          rw [evalM_run_pure] at h; cases h
                          have hxe : x = y := termEq_of_beq_true x y hxy
                          refine ⟨hFO2, fun _ hVR _ _ => by rwa [hv20], fun hAc => by rwa [hv20],
                            by rw [hv20]; exact envExtends_refl _,
                            σ, keyToTerm, hU2, fun t => (substKey_id_keyToTerm (substKey σ t)).symm, ?_⟩
                          rw [← hsubX, ← hsubY, hxe]
                        · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at h
                          have hneXY : x ≠ y := fun heq => by subst heq; exact hxy (termBeq_refl x)
                          have hStruct : ((unifyStructuralFuel m depth x y).run).run env2 = (.ok true, env') := by
                            split at h
                            · simp [termIsFirstOrder] at hxFO
                            · simp [termIsFirstOrder] at hyFO
                            · exact h
                          have finishBind : ∀ (k : VarKey) (rhs : Term) (envB : Env),
                              envB.vbinds = env2.vbinds →
                              lookupVar k env2.vbinds = none →
                              termIsFirstOrder rhs = true →
                              (∀ n, EnvVarsInRange n env.vbinds → varsInRange n a = true → varsInRange n b = true →
                                varsInRange n rhs = true) →
                              keyOccursIn k (substKey σ rhs) = false →
                              (substKey σ x = σ k ∧ substKey σ y = substKey σ rhs ∨
                               substKey σ y = σ k ∧ substKey σ x = substKey σ rhs) →
                              env' = { envB with vbinds := (k, rhs) :: envB.vbinds } →
                              EnvFO env'.vbinds ∧
                              (∀ n, EnvVarsInRange n env.vbinds → varsInRange n a = true → varsInRange n b = true →
                                EnvVarsInRange n env'.vbinds) ∧
                              (AcyclicVbinds env.vbinds → AcyclicVbinds env'.vbinds) ∧
                              EnvExtends env.vbinds env'.vbinds ∧
                              ∃ (σ' τ : VarKey → Term),
                                IsUnifierEnv env'.vbinds σ' ∧
                                (∀ t, substKey σ' t = substKey τ (substKey σ t)) ∧
                                substKey σ' a = substKey σ' b := by
                            intro k rhs envB hvB hunb hrhsFO hrhsVR hnocc hpair henv'
                            subst henv'
                            have hvB2 : envB.vbinds = env2.vbinds := hvB
                            rw [hvB2]
                            have hFO' := envFO_cons (k := k) hFO2 hrhsFO
                            have ⟨hU', hcomp, hkeq⟩ := isUnifierEnv_cons hU2 hunb hnocc
                            refine ⟨hFO',
                              fun n hVR haVR hbVR => envVarsInRange_cons (by rwa [hv20]) (hrhsVR n hVR haVR hbVR),
                              fun hAc => acyclic_cons_of_unifier hU2 hunb hnocc (by rwa [hv20]),
                              by rw [← hv20]; exact envExtends_cons hunb,
                              _, _, hU', hcomp, ?_⟩
                            rw [hcomp a, hcomp b, ← hsubX, ← hsubY, ← hcomp x, ← hcomp y]
                            rcases hpair with ⟨hxk, hyr⟩ | ⟨hyk, hxr⟩
                            · have h1 : substKey (fun w => substKey (fun w => if k == w then substKey σ rhs else keyToTerm w) (σ w)) x =
                                  (fun w => substKey (fun w => if k == w then substKey σ rhs else keyToTerm w) (σ w)) k := by
                                rw [hcomp x, hxk, ← substKey_keyToTerm k σ, ← hcomp (keyToTerm k), substKey_keyToTerm]
                              have h2 : substKey (fun w => substKey (fun w => if k == w then substKey σ rhs else keyToTerm w) (σ w)) y =
                                  substKey (fun w => substKey (fun w => if k == w then substKey σ rhs else keyToTerm w) (σ w)) rhs := by
                                rw [hcomp y, hyr, ← hcomp rhs]
                              rw [h1, h2, hkeq]
                            · have h1 : substKey (fun w => substKey (fun w => if k == w then substKey σ rhs else keyToTerm w) (σ w)) y =
                                  (fun w => substKey (fun w => if k == w then substKey σ rhs else keyToTerm w) (σ w)) k := by
                                rw [hcomp y, hyk, ← substKey_keyToTerm k σ, ← hcomp (keyToTerm k), substKey_keyToTerm]
                              have h2 : substKey (fun w => substKey (fun w => if k == w then substKey σ rhs else keyToTerm w) (σ w)) x =
                                  substKey (fun w => substKey (fun w => if k == w then substKey σ rhs else keyToTerm w) (σ w)) rhs := by
                                rw [hcomp x, hxr, ← hcomp rhs]
                              rw [h1, h2, hkeq]
                          have handleOccurs : ∀ (k : VarKey) (rhs : Term),
                              lookupVar k env2.vbinds = none →
                              termIsFirstOrder rhs = true →
                              (∀ n, EnvVarsInRange n env.vbinds → varsInRange n a = true → varsInRange n b = true →
                                varsInRange n rhs = true) →
                              (substKey σ x = σ k ∧ substKey σ y = substKey σ rhs ∨
                               substKey σ y = σ k ∧ substKey σ x = substKey σ rhs) →
                              ((do if (← occurs k rhs) then return false
                                   modify fun e => { e with vbinds := (k, rhs) :: e.vbinds }
                                   return true : EvalM Bool).run).run env2 = (.ok true, env') →
                              EnvFO env'.vbinds ∧
                              (∀ n, EnvVarsInRange n env.vbinds → varsInRange n a = true → varsInRange n b = true →
                                EnvVarsInRange n env'.vbinds) ∧
                              (AcyclicVbinds env.vbinds → AcyclicVbinds env'.vbinds) ∧
                              EnvExtends env.vbinds env'.vbinds ∧
                              ∃ (σ' τ : VarKey → Term),
                                IsUnifierEnv env'.vbinds σ' ∧
                                (∀ t, substKey σ' t = substKey τ (substKey σ t)) ∧
                                substKey σ' a = substKey σ' b := by
                            intro k rhs hunb hrhsFO hrhsVR hpair hdo
                            rw [evalM_run_bind] at hdo
                            cases ho : ((occurs k rhs).run).run env2 with
                            | mk ro env3 =>
                                rw [ho] at hdo
                                cases ro with
                                | error _ => cases hdo
                                | ok bocc =>
                                    dsimp only at hdo
                                    cases bocc with
                                    | true => simp only [↓reduceIte] at hdo; rw [evalM_run_pure] at hdo; cases hdo
                                    | false =>
                                        simp only [Bool.false_eq_true, ↓reduceIte] at hdo
                                        rw [evalM_run_bind, evalM_run_modify] at hdo; dsimp only at hdo
                                        rw [evalM_run_pure] at hdo; cases hdo
                                        have ⟨hv3, hnoc⟩ := occurs_fo_false hFO2 hrhsFO hU2 ho
                                        exact finishBind k rhs env3 hv3 hunb hrhsFO hrhsVR hnoc hpair rfl
                          unfold unifyStructuralFuel at hStruct
                          cases x with
                          | var i =>
                              have hunbi : lookupVar (.vFrame i) env2.vbinds = none := by rw [hv20]; exact hunvx i rfl
                              cases y with
                              | var j =>
                                  have hunbj : lookupVar (.vFrame j) env2.vbinds = none := by rw [hv2]; exact hunvy j rfl
                                  have hij : i ≠ j := fun h => hneXY (by rw [h])
                                  by_cases hbf : bindFirst (.vFrame i) (.vFrame j) = true
                                  · simp only [hbf, ↓reduceIte] at hStruct
                                    rw [evalM_run_bind, evalM_run_modify] at hStruct; dsimp only at hStruct
                                    rw [evalM_run_pure] at hStruct; cases hStruct
                                    have hnoc : keyOccursIn (.vFrame i) (substKey σ (.var j)) = false := by
                                      simp only [substKey]; rw [hU2.2 (.vFrame j) hunbj]
                                      simp [keyToTerm, keyOccursIn]; omega
                                    exact finishBind (.vFrame i) (.var j) env2 rfl hunbi rfl (fun n hVR _ hb => hyVR n hVR hb) hnoc (Or.inl ⟨rfl, rfl⟩) rfl
                                  · simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hStruct
                                    rw [evalM_run_bind, evalM_run_modify] at hStruct; dsimp only at hStruct
                                    rw [evalM_run_pure] at hStruct; cases hStruct
                                    have hnoc : keyOccursIn (.vFrame j) (substKey σ (.var i)) = false := by
                                      simp only [substKey]; rw [hU2.2 (.vFrame i) hunbi]
                                      simp [keyToTerm, keyOccursIn]; omega
                                    exact finishBind (.vFrame j) (.var i) env2 rfl hunbj rfl (fun n hVR ha _ => hxVR n hVR ha) hnoc (Or.inr ⟨rfl, rfl⟩) rfl
                              | loc j =>
                                  have hunbj : lookupVar (.vLocal j) env2.vbinds = none := by rw [hv2]; exact hunly j rfl
                                  rw [evalM_run_bind, evalM_run_modify] at hStruct; dsimp only at hStruct
                                  rw [evalM_run_pure] at hStruct; cases hStruct
                                  have hnoc : keyOccursIn (.vLocal j) (substKey σ (.var i)) = false := by
                                    simp only [substKey]; rw [hU2.2 (.vFrame i) hunbi]; simp [keyToTerm, keyOccursIn]
                                  exact finishBind (.vLocal j) (.var i) env2 rfl hunbj rfl (fun n hVR ha _ => hxVR n hVR ha) hnoc (Or.inr ⟨rfl, rfl⟩) rfl
                              | app _ _ | code _ | str _ | name _ | fresh _ | bvar _ | lam _ =>
                                  exact handleOccurs (.vFrame i) _ hunbi hyFO (fun n hVR _ hb => hyVR n hVR hb) (Or.inl ⟨rfl, rfl⟩) hStruct
                          | loc i =>
                              have hunbi : lookupVar (.vLocal i) env2.vbinds = none := by rw [hv20]; exact hunlx i rfl
                              cases y with
                              | loc j =>
                                  have hunbj : lookupVar (.vLocal j) env2.vbinds = none := by rw [hv2]; exact hunly j rfl
                                  have hij : i ≠ j := fun h => hneXY (by rw [h])
                                  by_cases hbf : bindFirst (.vLocal i) (.vLocal j) = true
                                  · simp only [hbf, ↓reduceIte] at hStruct
                                    rw [evalM_run_bind, evalM_run_modify] at hStruct; dsimp only at hStruct
                                    rw [evalM_run_pure] at hStruct; cases hStruct
                                    have hnoc : keyOccursIn (.vLocal i) (substKey σ (.loc j)) = false := by
                                      simp only [substKey]; rw [hU2.2 (.vLocal j) hunbj]
                                      simp [keyToTerm, keyOccursIn]; omega
                                    exact finishBind (.vLocal i) (.loc j) env2 rfl hunbi rfl (fun n hVR _ hb => hyVR n hVR hb) hnoc (Or.inl ⟨rfl, rfl⟩) rfl
                                  · simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hStruct
                                    rw [evalM_run_bind, evalM_run_modify] at hStruct; dsimp only at hStruct
                                    rw [evalM_run_pure] at hStruct; cases hStruct
                                    have hnoc : keyOccursIn (.vLocal j) (substKey σ (.loc i)) = false := by
                                      simp only [substKey]; rw [hU2.2 (.vLocal i) hunbi]
                                      simp [keyToTerm, keyOccursIn]; omega
                                    exact finishBind (.vLocal j) (.loc i) env2 rfl hunbj rfl (fun n hVR ha _ => hxVR n hVR ha) hnoc (Or.inr ⟨rfl, rfl⟩) rfl
                              | var j =>
                                  have hunbj : lookupVar (.vFrame j) env2.vbinds = none := by rw [hv2]; exact hunvy j rfl
                                  rw [evalM_run_bind, evalM_run_modify] at hStruct; dsimp only at hStruct
                                  rw [evalM_run_pure] at hStruct; cases hStruct
                                  have hnoc : keyOccursIn (.vLocal i) (substKey σ (.var j)) = false := by
                                    simp only [substKey]; rw [hU2.2 (.vFrame j) hunbj]; simp [keyToTerm, keyOccursIn]
                                  exact finishBind (.vLocal i) (.var j) env2 rfl hunbi rfl (fun n hVR _ hb => hyVR n hVR hb) hnoc (Or.inl ⟨rfl, rfl⟩) rfl
                              | app _ _ | code _ | str _ | name _ | fresh _ | bvar _ | lam _ =>
                                  exact handleOccurs (.vLocal i) _ hunbi hyFO (fun n hVR _ hb => hyVR n hVR hb) (Or.inl ⟨rfl, rfl⟩) hStruct
                          | lam _ => simp [termIsFirstOrder] at hxFO
                          | app fx ax =>
                              cases y with
                              | var j =>
                                  have hunbj : lookupVar (.vFrame j) env2.vbinds = none := by rw [hv2]; exact hunvy j rfl
                                  exact handleOccurs (.vFrame j) (.app fx ax) hunbj hxFO (fun n hVR ha _ => hxVR n hVR ha) (Or.inr ⟨rfl, rfl⟩) hStruct
                              | loc j =>
                                  have hunbj : lookupVar (.vLocal j) env2.vbinds = none := by rw [hv2]; exact hunly j rfl
                                  exact handleOccurs (.vLocal j) (.app fx ax) hunbj hxFO (fun n hVR ha _ => hxVR n hVR ha) (Or.inr ⟨rfl, rfl⟩) hStruct
                              | app fy ay =>
                                  by_cases hcond : (fx == fy && ax.length == ay.length) = true
                                  · simp only [hcond, ↓reduceIte] at hStruct
                                    have hfeq : fx = fy := eq_of_beq ((Bool.and_eq_true _ _).mp hcond).1
                                    subst hfeq
                                    have haxFO : termIsFirstOrderList ax = true := by
                                      unfold termIsFirstOrder at hxFO
                                      split at hxFO
                                      · cases hxFO
                                      · rename_i h; cases h
                                      · rename_i h; cases h
                                      · rename_i h; cases h
                                      · rename_i h; cases h; exact hxFO
                                      · rename_i _ _ _ _ h; exact False.elim (h fx ax rfl)
                                    have hayFO : termIsFirstOrderList ay = true := by
                                      unfold termIsFirstOrder at hyFO
                                      split at hyFO
                                      · cases hyFO
                                      · rename_i h; cases h
                                      · rename_i h; cases h
                                      · rename_i h; cases h
                                      · rename_i h; cases h; exact hyFO
                                      · rename_i _ _ _ _ h; exact False.elim (h fx ay rfl)
                                    have ⟨hFO', hVR', hAc', hExt', σ', τ, hU', hcomp, hlistEq⟩ := ih.2 depth ax ay env2 env' σ hFO2 haxFO hayFO hU2 hStruct
                                    refine ⟨hFO',
                                      fun n hVR haVR hbVR => hVR' n (by rwa [hv20]) (hxVR n hVR haVR) (hyVR n hVR hbVR),
                                      fun hAc => hAc' (by rwa [hv20]),
                                      by rw [← hv20]; exact hExt',
                                      σ', τ, hU', hcomp, ?_⟩
                                    rw [hcomp a, hcomp b, ← hsubX, ← hsubY, ← hcomp (.app fx ax), ← hcomp (.app fx ay)]
                                    simp [substKey, hlistEq]
                                  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hStruct
                                    rw [evalM_run_pure] at hStruct; cases hStruct
                              | code _ | str _ | name _ | fresh _ | bvar _ | lam _ =>
                                  rw [evalM_run_pure] at hStruct; cases hStruct
                          | code _ | str _ | name _ | fresh _ | bvar _ =>
                              cases y with
                              | var j =>
                                  have hunbj : lookupVar (.vFrame j) env2.vbinds = none := by rw [hv2]; exact hunvy j rfl
                                  exact handleOccurs (.vFrame j) _ hunbj hxFO (fun n hVR ha _ => hxVR n hVR ha) (Or.inr ⟨rfl, rfl⟩) hStruct
                              | loc j =>
                                  have hunbj : lookupVar (.vLocal j) env2.vbinds = none := by rw [hv2]; exact hunly j rfl
                                  exact handleOccurs (.vLocal j) _ hunbj hxFO (fun n hVR ha _ => hxVR n hVR ha) (Or.inr ⟨rfl, rfl⟩) hStruct
                              | app _ _ | code _ | str _ | name _ | fresh _ | bvar _ | lam _ =>
                                  rw [evalM_run_pure] at hStruct; cases hStruct
      refine ⟨hStep, ?_⟩
      intro depth as bs
      induction as generalizing bs with
      | nil =>
          intro env env' σ hFO _ _ hU h
          cases bs with
          | nil =>
              unfold unifyListFuel at h; rw [evalM_run_pure] at h; cases h
              exact ⟨hFO, fun _ hVR _ _ => hVR, id, envExtends_refl _, σ, keyToTerm, hU,
                fun t => (substKey_id_keyToTerm (substKey σ t)).symm, rfl⟩
          | cons _ _ => unfold unifyListFuel at h; rw [evalM_run_pure] at h; cases h
      | cons a rest iha =>
          intro env env' σ hFO hasFO hbsFO hU h
          cases bs with
          | nil => unfold unifyListFuel at h; rw [evalM_run_pure] at h; cases h
          | cons b restb =>
              simp only [termIsFirstOrderList, Bool.and_eq_true] at hasFO hbsFO
              unfold unifyListFuel at h
              rw [evalM_run_bind] at h
              cases h1 : ((unifyDepthFuel (m + 1) depth a b).run).run env with
              | mk r1 env1 =>
                  rw [h1] at h
                  cases r1 with
                  | error _ => cases h
                  | ok b1 =>
                      cases b1 with
                      | false => simp only [Bool.not_false, ↓reduceIte] at h; rw [evalM_run_pure] at h; cases h
                      | true =>
                          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                          have ⟨hFO1, hVR1, hAc1, hExt1, σ1, τ1, hU1, hcomp1, heq1⟩ := hStep depth a b env env1 σ hFO hasFO.1 hbsFO.1 hU h1
                          have ⟨hFO2, hVR2, hAc2, hExt2, σ2, τ2, hU2, hcomp2, hlist2⟩ := iha restb env1 env' σ1 hFO1 hasFO.2 hbsFO.2 hU1 h
                          refine ⟨hFO2,
                            fun n hVR hasVR hbsVR => by
                              simp only [varsInRangeList, Bool.and_eq_true] at hasVR hbsVR
                              exact hVR2 n (hVR1 n hVR hasVR.1 hbsVR.1) hasVR.2 hbsVR.2,
                            fun hAc => hAc2 (hAc1 hAc),
                            envExtends_trans hExt1 hExt2,
                            σ2, fun w => substKey τ2 (τ1 w), hU2, ?_, ?_⟩
                          · intro t; rw [hcomp2 t, hcomp1 t, substKey_substKey]
                          · simp only [substKeyList, List.cons.injEq]
                            exact ⟨by rw [hcomp2 a, hcomp2 b, heq1], hlist2⟩

private theorem unifyPairs_fo_sound (pairs : List (Term × Term)) :
    ∀ (env env' : Env) (σ : VarKey → Term),
      EnvFO env.vbinds →
      (∀ p ∈ pairs, termIsFirstOrder p.1 = true ∧ termIsFirstOrder p.2 = true) →
      IsUnifierEnv env.vbinds σ →
      ((unifyPairs pairs).run).run env = (.ok true, env') →
      EnvFO env'.vbinds ∧
      (∀ n, EnvVarsInRange n env.vbinds →
        (∀ p ∈ pairs, varsInRange n p.1 = true ∧ varsInRange n p.2 = true) →
        EnvVarsInRange n env'.vbinds) ∧
      (AcyclicVbinds env.vbinds → AcyclicVbinds env'.vbinds) ∧
      EnvExtends env.vbinds env'.vbinds ∧
      ∃ (σ' τ : VarKey → Term),
        IsUnifierEnv env'.vbinds σ' ∧
        (∀ t, substKey σ' t = substKey τ (substKey σ t)) ∧
        (∀ p ∈ pairs, substKey σ' p.1 = substKey σ' p.2) := by
  induction pairs with
  | nil =>
      intro env env' σ hFO _ hU h
      unfold unifyPairs at h; rw [evalM_run_pure] at h; cases h
      exact ⟨hFO, fun _ hVR _ => hVR, id, envExtends_refl _, σ, keyToTerm, hU,
        fun t => (substKey_id_keyToTerm (substKey σ t)).symm, fun _ hm => by cases hm⟩
  | cons p rest ih =>
      rcases p with ⟨a, b⟩
      intro env env' σ hFO hpFO hU h
      have habFO := hpFO (a, b) (by simp)
      have hrestFO : ∀ q ∈ rest, termIsFirstOrder q.1 = true ∧ termIsFirstOrder q.2 = true :=
        fun q hq => hpFO q (by simp [hq])
      unfold unifyPairs at h
      rw [evalM_run_bind] at h
      cases h1 : ((unify a b).run).run env with
      | mk r1 env1 =>
          rw [h1] at h
          cases r1 with
          | error _ => cases h
          | ok b1 =>
              cases b1 with
              | false => simp only [Bool.not_false, ↓reduceIte] at h; rw [evalM_run_pure] at h; cases h
              | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                  have ⟨hFO1, hVR1, hAc1, hExt1, σ1, τ1, hU1, hcomp1, heq1⟩ :=
                    (unifyDepthFuel_fo_sound defaultEvalFuel).1 0 a b env env1 σ hFO habFO.1 habFO.2 hU h1
                  have ⟨hFO2, hVR2, hAc2, hExt2, σ2, τ2, hU2, hcomp2, hrestEq⟩ := ih env1 env' σ1 hFO1 hrestFO hU1 h
                  refine ⟨hFO2,
                    fun n hVR hpVR =>
                      hVR2 n (hVR1 n hVR (hpVR (a, b) (by simp)).1 (hpVR (a, b) (by simp)).2)
                        (fun q hq => hpVR q (by simp [hq])),
                    fun hAc => hAc2 (hAc1 hAc),
                    envExtends_trans hExt1 hExt2,
                    σ2, fun w => substKey τ2 (τ1 w), hU2, ?_, ?_⟩
                  · intro t; rw [hcomp2 t, hcomp1 t, substKey_substKey]
                  · intro q hq
                    simp only [List.mem_cons] at hq
                    rcases hq with rfl | hqr
                    · rw [hcomp2 a, hcomp2 b, heq1]
                    · exact hrestEq q hqr

private theorem termIsFirstOrder_app_args {fn : String} {args : List Term}
    (h : termIsFirstOrder (.app fn args) = true) : termIsFirstOrderList args = true := by
  unfold termIsFirstOrder at h
  split at h
  · cases h
  · rename_i heq; cases heq
  · rename_i heq; cases heq
  · rename_i heq; cases heq
  · rename_i heq; cases heq; exact h
  · rename_i _ _ _ _ hne; exact False.elim (hne fn args rfl)

mutual
private theorem openTerm_fo_self (st : State) (f : Firing) (bn ml : Nat) :
    ∀ (t t' : Term), termIsFirstOrder t = true → openTerm st f bn ml t = some t' →
      t' = t ∧ varsInRange st.nvars t = true
  | .var i, t', _, h => by
      unfold openTerm at h; split at h
      · cases h; exact ⟨rfl, by simp [varsInRange, *]⟩
      · cases h
  | .name i, t', _, h => by
      unfold openTerm at h; split at h
      · cases h; exact ⟨rfl, rfl⟩
      · cases h
  | .loc i, t', _, h => by
      unfold openTerm at h; split at h
      · cases h; exact ⟨rfl, rfl⟩
      · cases h
  | .fresh _, _, hfo, _ => by simp [termIsFirstOrder] at hfo
  | .lam _, _, hfo, _ => by simp [termIsFirstOrder] at hfo
  | .bvar _, _, hfo, _ => by simp [termIsFirstOrder] at hfo
  | .code _, t', _, h | .str _, t', _, h => by cases h; exact ⟨rfl, rfl⟩
  | .app fn args, t', hfo, h => by
      have hargsFO : termIsFirstOrderList args = true := termIsFirstOrder_app_args hfo
      unfold openTerm at h
      cases hl : openTermList st f bn ml args with
      | none => rw [hl] at h; cases h
      | some args' =>
          rw [hl] at h; simp only [Option.map_some, Option.some.injEq] at h
          subst h
          have ⟨heq, hvr⟩ := openTermList_fo_self st f bn ml args args' hargsFO hl
          subst heq
          exact ⟨rfl, hvr⟩

private theorem openTermList_fo_self (st : State) (f : Firing) (bn ml : Nat) :
    ∀ (ts ts' : List Term), termIsFirstOrderList ts = true → openTermList st f bn ml ts = some ts' →
      ts' = ts ∧ varsInRangeList st.nvars ts = true
  | [], ts', _, h => by cases h; exact ⟨rfl, rfl⟩
  | x :: xs, ts', hfo, h => by
      simp only [termIsFirstOrderList, Bool.and_eq_true] at hfo
      unfold openTermList at h
      cases hx : openTerm st f bn ml x with
      | none => rw [hx] at h; cases h
      | some x' =>
          cases hxs : openTermList st f bn ml xs with
          | none => rw [hx, hxs] at h; cases h
          | some xs' =>
              rw [hx, hxs] at h; simp only [Option.some.injEq] at h; subst h
              have ⟨h1, v1⟩ := openTerm_fo_self st f bn ml x x' hfo.1 hx
              have ⟨h2, v2⟩ := openTermList_fo_self st f bn ml xs xs' hfo.2 hxs
              subst h1; subst h2
              exact ⟨rfl, by simp [varsInRangeList, v1, v2]⟩
end

/-- Bridge between `Core.substKey σ` and `EngineV2.substId nFrame (toNatSubst nFrame σ)`. -/
def toNatSubst (nFrame : Nat) (σ : VarKey → Term) (v : Nat) : Term :=
  if v < nFrame then σ (.vFrame v) else σ (.vLocal (v - nFrame))

mutual
private theorem substId_toNatSubst (nFrame : Nat) (σ : VarKey → Term) :
    ∀ t, varsInRange nFrame t = true → substId nFrame (toNatSubst nFrame σ) t = substKey σ t
  | .var i, h => by
      simp only [varsInRange, decide_eq_true_eq] at h
      simp [substId, substKey, toNatSubst, h]
  | .loc i, _ => by
      have hge : ¬ (nFrame + i < nFrame) := by omega
      simp [substId, substKey, toNatSubst, hge]
  | .lam b, h => by simp [substId, substKey, substId_toNatSubst nFrame σ b h]
  | .app f args, h => by simp [substId, substKey, substIdList_toNatSubst nFrame σ args h]
  | .code _, _ | .str _, _ | .name _, _ | .fresh _, _ | .bvar _, _ => rfl

private theorem substIdList_toNatSubst (nFrame : Nat) (σ : VarKey → Term) :
    ∀ ts, varsInRangeList nFrame ts = true → substIdList nFrame (toNatSubst nFrame σ) ts = substKeyList σ ts
  | [], _ => rfl
  | x :: xs, h => by
      simp only [varsInRangeList, Bool.and_eq_true] at h
      simp [substIdList, substKeyList, substId_toNatSubst nFrame σ x h.1, substIdList_toNatSubst nFrame σ xs h.2]
end

private theorem hasDupNat_go_false {seen xs : List Nat} (h : hasDupNat.go seen xs = false) :
    xs.Nodup ∧ ∀ x ∈ xs, x ∉ seen := by
  induction xs generalizing seen with
  | nil => exact ⟨List.nodup_nil, fun _ hm => by cases hm⟩
  | cons x rest ih =>
      unfold hasDupNat.go at h
      by_cases hc : seen.contains x = true
      · simp only [hc, ↓reduceIte] at h; cases h
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        have ⟨hnod, hnot⟩ := ih h
        have hxNotSeen : x ∉ seen := fun hm => hc (List.contains_iff_mem.mpr hm)
        have hxNotRest : x ∉ rest := fun hm => (hnot x hm) (by simp)
        refine ⟨List.nodup_cons.mpr ⟨hxNotRest, hnod⟩, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hyr
        · exact hxNotSeen
        · exact fun hm => hnot y hyr (by simp [hm])

private theorem hasDupNat_false_nodup {xs : List Nat} (h : hasDupNat xs = false) : xs.Nodup :=
  (hasDupNat_go_false h).1

private theorem list_find_unique {occs : List OccEntry} (hnod : (occs.map (·.id)).Nodup)
    {o : OccEntry} (hmem : o ∈ occs) :
    occs.find? (·.id == o.id) = some o := by
  induction occs with
  | nil => cases hmem
  | cons x rest ih =>
      simp only [List.map_cons, List.nodup_cons] at hnod
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · simp
      · have hne : (x.id == o.id) = false := by
          apply Bool.eq_false_iff.mpr
          intro heq
          have hxe : x.id = o.id := eq_of_beq heq
          exact hnod.1 (List.mem_map.mpr ⟨o, hrest, hxe.symm⟩)
        simp [List.find?, hne, ih hnod.2 hrest]

private theorem lookupVar_map_frame {binds : List (Nat × Term)} {v : Nat} {rhs : Term}
    (hnod : (binds.map Prod.fst).Nodup) (hmem : (v, rhs) ∈ binds) :
    lookupVar (.vFrame v) (binds.map fun (w, t) => (.vFrame w, t)) = some rhs := by
  induction binds with
  | nil => cases hmem
  | cons p rest ih =>
      rcases p with ⟨w, t⟩
      simp only [List.map_cons, List.nodup_cons] at hnod
      simp only [List.mem_cons] at hmem
      rcases hmem with hhead | htail
      · cases hhead; simp [lookupVar]
      · have hne : ((VarKey.vFrame v) == (VarKey.vFrame w)) = false := by
          apply Bool.eq_false_iff.mpr
          intro heq
          have hvw : v = w := by have := eq_of_beq heq; cases this; rfl
          subst hvw
          exact hnod.1 (List.mem_map.mpr ⟨(v, rhs), htail, rfl⟩)
        simp [lookupVar, hne, ih hnod.2 htail]

private theorem modelsEnv_init_of_subst {nFrame extra : Nat} {binds : List (Nat × Term)}
    {σ : VarKey → Term}
    (hRange : ∀ v rhs, (v, rhs) ∈ binds → v < nFrame ∧ varsInRange nFrame rhs = true)
    (hModel : ∀ v rhs, (v, rhs) ∈ binds → σ (.vFrame v) = substKey σ rhs) :
    ModelsEnv (toNatSubst nFrame σ) (UFEnv.init nFrame extra binds) := by
  unfold UFEnv.init
  suffices ∀ (arr : Array (Option Term)) (bs : List (Nat × Term)),
      (∀ v rhs, arr[v]? = some (some rhs) → toNatSubst nFrame σ v = substId nFrame (toNatSubst nFrame σ) rhs) →
      (∀ v rhs, (v, rhs) ∈ bs → v < nFrame ∧ varsInRange nFrame rhs = true) →
      (∀ v rhs, (v, rhs) ∈ bs → σ (.vFrame v) = substKey σ rhs) →
      ∀ v rhs, (bs.foldl (fun a (v, t) => if h : v < a.size then a.set v (some t) h else a) arr)[v]? = some (some rhs) →
        toNatSubst nFrame σ v = substId nFrame (toNatSubst nFrame σ) rhs by
    intro v rhs hb
    dsimp only [UFEnv.getBind] at hb
    cases hg : (binds.foldl (fun a (v, t) => if h : v < a.size then a.set v (some t) h else a)
        (Array.replicate (nFrame + extra) none))[v]? with
    | none => rw [hg] at hb; cases hb
    | some opt =>
        rw [hg] at hb
        cases opt with
        | none => cases hb
        | some t =>
            cases hb
            apply this (Array.replicate (nFrame + extra) none) binds _ hRange hModel v rhs hg
            intro w r hget
            by_cases hw : w < nFrame + extra
            · rw [Array.getElem?_eq_getElem (by simp [hw]), Array.getElem_replicate] at hget; cases hget
            · rw [Array.getElem?_eq_none (by simp; omega)] at hget; cases hget
  intro arr bs
  induction bs generalizing arr with
  | nil => intro hM _ _; exact hM
  | cons p rest ih =>
      rcases p with ⟨w, t⟩
      intro hM hR hMod
      apply ih _ _ (fun u r hu => hR u r (by simp [hu])) (fun u r hu => hMod u r (by simp [hu]))
      intro v rhs hget
      by_cases hlt : w < arr.size
      · simp only [hlt, ↓reduceDIte] at hget
        by_cases hvw : v = w
        · subst hvw
          rw [Array.getElem?_set_self hlt] at hget
          cases hget
          have ⟨hvlt, hvr⟩ := hR v t (by simp)
          rw [toNatSubst, if_pos hvlt, substId_toNatSubst nFrame σ t hvr]
          exact hMod v t (by simp)
        · rw [Array.getElem?_set_ne hlt (Ne.symm hvw)] at hget
          exact hM v rhs hget
      · simp only [hlt, ↓reduceDIte] at hget
        exact hM v rhs hget

private theorem zip_map_snd_eq {α β : Type} (xs : List α) (ys : List β) (hlen : xs.length = ys.length) :
    ((xs.zip ys).map fun (_, id) => id) = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at hlen
  | cons _ xt ih =>
      cases ys with
      | nil => simp at hlen
      | cons _ yt =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          simp [List.zip_cons_cons, ih yt hlen]

private theorem legSpaces_length {st : State} {legs : List (SpaceId × Term)} {ids : List OccId}
    (h : LegSpaces st legs ids) : legs.length = ids.length := by
  induction legs generalizing ids with
  | nil => cases ids with | nil => rfl | cons _ _ => exact False.elim h
  | cons _ rest ih =>
      cases ids with
      | nil => exact False.elim h
      | cons _ ids' => simp [ih h.2]

private theorem open_legs_fo_eq {st : State} {f : Firing} {bn ml : Nat}
    (legs : List (SpaceId × Term)) (ids : List OccId)
    (hlen : legs.length = ids.length)
    (hfo : legs.all (fun (_, p) => termIsFirstOrder p) = true)
    {opened : List (Term × OccId)}
    (hopen : (((legs.zip ids).map fun ((_, p), id) => (p, id)).mapM
      fun (p, id) => do pure (← openTerm st f bn ml p, id)) = some opened) :
    opened = ((legs.zip ids).map fun ((_, p), id) => (p, id)) ∧
    ∀ p ∈ legs, varsInRange st.nvars p.2 = true := by
  induction legs generalizing ids opened with
  | nil =>
      cases ids with
      | nil =>
          simp only [List.zip_nil_left, List.map_nil, List.mapM_nil] at hopen
          cases hopen
          exact ⟨rfl, fun _ h => by cases h⟩
      | cons _ _ => simp at hlen
  | cons leg rest ih =>
      rcases leg with ⟨sp, pat⟩
      cases ids with
      | nil => simp at hlen
      | cons oid ids' =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          simp only [List.all_cons, Bool.and_eq_true] at hfo
          rw [List.zip_cons_cons, List.map_cons, List.mapM_cons] at hopen
          dsimp only at hopen
          have hpair : (do pure (← openTerm st f bn ml pat, oid) : Option (Term × OccId)) =
              (openTerm st f bn ml pat).map (·, oid) := by
            cases openTerm st f bn ml pat <;> rfl
          rw [hpair] at hopen
          cases hp : openTerm st f bn ml pat with
          | none => rw [hp] at hopen; cases hopen
          | some pat' =>
              rw [hp] at hopen
              cases hrest : (((rest.zip ids').map fun ((_, p), id) => (p, id)).mapM
                fun (p, id) => do pure (← openTerm st f bn ml p, id)) with
              | none => rw [hrest] at hopen; cases hopen
              | some rest' =>
                  rw [hrest] at hopen
                  simp only [Option.map_some, bind, Option.bind, pure, Option.some.injEq] at hopen
                  subst hopen
                  have ⟨hpatEq, hpatVR⟩ := openTerm_fo_self st f bn ml pat pat' hfo.1 hp
                  have ⟨hrestEq, hrestVR⟩ := ih ids' hlen hfo.2 hrest
                  subst hpatEq; subst hrestEq
                  refine ⟨rfl, fun q hq => ?_⟩
                  simp only [List.mem_cons] at hq
                  rcases hq with rfl | hqr
                  · exact hpatVR
                  · exact hrestVR q hqr

private theorem filterMap_findOcc_entries {st : State} (hnod : (st.occs.map (·.id)).Nodup)
    (legs : List (SpaceId × Term)) (ids : List OccId) (hsp : LegSpaces st legs ids)
    (σ : VarKey → Term) (hVR : ∀ p ∈ legs, varsInRange st.nvars p.2 = true)
    (hOccVR : ∀ o ∈ st.occs, varsInRange st.nvars o.label = true)
    (hEq : ∀ p ∈ (((legs.zip ids).map fun ((_, p), id) => (p, id)).filterMap
      fun (p, id) => (st.occs.find? (·.id == id)).map (p, ·)).map (fun (p, o) => (p, o.label)),
      substKey σ p.1 = substKey σ p.2) :
    ValidLegs st.nvars st (toNatSubst st.nvars σ) legs ids := by
  induction legs generalizing ids with
  | nil =>
      cases ids with
      | nil => trivial
      | cons _ _ => exact False.elim hsp
  | cons leg rest ih =>
      rcases leg with ⟨sp, pat⟩
      cases ids with
      | nil => exact False.elim hsp
      | cons oid ids' =>
          rcases hsp with ⟨⟨o, hoMem, hoId, hoSp⟩, hspRest⟩
          subst hoId
          have hfind : st.occs.find? (·.id == o.id) = some o := list_find_unique hnod hoMem
          simp only [List.zip_cons_cons, List.map_cons, List.filterMap_cons, hfind, Option.map_some] at hEq
          have hpairEq : substKey σ pat = substKey σ o.label := hEq (pat, o.label) (by simp)
          have hpatVR : varsInRange st.nvars pat = true := hVR (sp, pat) (by simp)
          have hoVR : varsInRange st.nvars o.label = true := hOccVR o hoMem
          have hsubEq : substId st.nvars (toNatSubst st.nvars σ) pat =
              substId st.nvars (toNatSubst st.nvars σ) o.label := by
            rw [substId_toNatSubst st.nvars σ pat hpatVR, substId_toNatSubst st.nvars σ o.label hoVR]
            exact hpairEq
          refine ⟨⟨o, hoMem, rfl, hoSp, Or.inr hsubEq⟩, ?_⟩
          exact ih ids' hspRest (fun p hp => hVR p (by simp [hp]))
            (fun p hp => hEq p (List.mem_cons_of_mem _ hp))

private theorem foldl_pairs_noSchema (entries : List (Term × OccEntry))
    (hsch0 : ∀ p ∈ entries, p.2.schemaLocals = 0) :
    ∀ (acc : List (Term × Term)) (nl : Nat),
      (entries.foldl (fun (acc, nl) (p, o) =>
        if o.schemaLocals > 0 then ((p, openSchema nl o.label) :: acc, nl + o.schemaLocals)
        else ((p, o.label) :: acc, nl)) (acc, nl)).1 =
      (entries.map fun (p, o) => (p, o.label)).reverse ++ acc := by
  induction entries with
  | nil => intro acc nl; simp
  | cons e rest ih =>
      rcases e with ⟨p, o⟩
      intro acc nl
      have ho0 : o.schemaLocals = 0 := hsch0 (p, o) (by simp)
      simp only [List.foldl_cons, ho0, Nat.lt_irrefl, ↓reduceIte, List.map_cons, List.reverse_cons, List.append_assoc]
      exact ih (fun q hq => hsch0 q (by simp [hq])) ((p, o.label) :: acc) nl

private theorem mapM_open_preserves_snd (st : State) (f : Firing) (bn ml : Nat) :
    ∀ (xs ys : List (Term × OccId)),
      (xs.mapM fun (p, id) => do pure (← openTerm st f bn ml p, id)) = some ys →
      ys.map Prod.snd = xs.map Prod.snd
  | [], ys, h => by simp only [List.mapM_nil] at h; cases h; rfl
  | (p, id) :: rest, ys, h => by
      rw [List.mapM_cons] at h
      dsimp only at h
      have hpair : (do pure (← openTerm st f bn ml p, id) : Option (Term × OccId)) =
          (openTerm st f bn ml p).map (·, id) := by
        cases openTerm st f bn ml p <;> rfl
      rw [hpair] at h
      cases hp : openTerm st f bn ml p with
      | none => rw [hp] at h; cases h
      | some p' =>
          rw [hp] at h
          cases hr : rest.mapM (fun (p, id) => do pure (← openTerm st f bn ml p, id)) with
          | none => rw [hr] at h; cases h
          | some ys' =>
              rw [hr] at h
              simp only [Option.map_some, bind, Option.bind, pure, Option.some.injEq] at h
              subst h
              simp [mapM_open_preserves_snd st f bn ml rest ys' hr]

private theorem option_bind_eq_some {α β : Type} {x : Option α} {g : α → Option β} {y : β}
    (h : (x >>= g) = some y) : ∃ a, x = some a ∧ g a = some y := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

/-- Direct extraction of shapes, fits, opened legs, and `unifyPairs = ok true`
    from `isAdmitted (admits st f) = true` for ANY firing `f`. -/
private theorem admits_witness {st : State} {f : Firing}
    (hadm : isAdmitted (admits st f) = true) :
    (f.takes.map Prod.snd).Nodup ∧
    (∃ otakes oreads,
      (f.takes.mapM fun (p, id) => do pure (← openTerm st f st.nnames f.locals p, id)) = some otakes ∧
      (f.reads.mapM fun (p, id) => do pure (← openTerm st f st.nnames f.locals p, id)) = some oreads ∧
      (∀ id ∈ f.reads.map Prod.snd, (f.takes.map Prod.snd).contains id = false) ∧
      (let takeEntries := otakes.filterMap fun (p, id) => (st.occs.find? (·.id == id)).map (p, ·)
       let readEntries := oreads.filterMap fun (p, id) => (st.occs.find? (·.id == id)).map (p, ·)
       let (takePairs, nl1) := takeEntries.foldl (fun (acc, nl) (p, o) =>
         if o.schemaLocals > 0 then ((p, openSchema nl o.label) :: acc, nl + o.schemaLocals)
         else ((p, o.label) :: acc, nl)) ([], f.locals)
       let (readPairs, _) := readEntries.foldl (fun (acc, nl) (p, o) =>
         if o.schemaLocals > 0 then ((p, openSchema nl o.label) :: acc, nl + o.schemaLocals)
         else ((p, o.label) :: acc, nl)) ([], nl1)
       let usePairs := takePairs.reverse ++ readPairs.reverse
       let initEnv : Env := { vbinds := st.binds.map fun (v, t) => (.vFrame v, t), fuel := f.budget }
       ∃ env1, ((unifyPairs usePairs).run).run initEnv = (.ok true, env1))) := by
  unfold admits stepDecide at hadm
  dsimp only at hadm
  by_cases hbad : (hasDupNat (f.takes.map Prod.snd) || (f.takes.map Prod.snd).any (· == 0) ||
      hasDupNat (f.makes.filterMap (·.id)) || (f.makes.filterMap (·.id)).any (· == 0)) = true
  · simp only [hbad, ↓reduceIte, isAdmitted] at hadm; cases hadm
  · have hnod : (f.takes.map Prod.snd).Nodup := by
      apply hasDupNat_false_nodup
      apply Bool.eq_false_iff.mpr; intro hd; exact hbad (by simp [hd])
    simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hadm
    cases hopen : (do
      let otakes ← f.takes.mapM fun ((p, id) : Term × OccId) => do pure (← openTerm st f st.nnames f.locals p, id)
      let oreads ← f.reads.mapM fun ((p, id) : Term × OccId) => do pure (← openTerm st f st.nnames f.locals p, id)
      let omakes ← f.makes.mapM fun (m : MakeSpec) => do
        let lim := if m.schemaLocals > 0 then m.schemaLocals else f.locals
        pure { m with label := ← openTerm st f st.nnames lim m.label }
      let otells ← f.tells.mapM fun ((a, b) : Term × Term) => do pure (← openTerm st f st.nnames f.locals a, ← openTerm st f st.nnames f.locals b)
      let oapart ← f.apart.mapM fun ((a, b) : Term × Term) => do pure (← openTerm st f st.nnames f.locals a, ← openTerm st f st.nnames f.locals b)
      let ochecks ← f.checks.mapM (openCheck st f st.nnames)
      pure (otakes, oreads, omakes, otells, oapart, ochecks) : Option _) with
    | none => rw [hopen] at hadm; simp [isAdmitted] at hadm
    | some tup =>
        rcases tup with ⟨otakes, oreads, omakes, otells, oapart, ochecks⟩
        rw [hopen] at hadm
        dsimp only at hadm
        have ⟨ot1, hot1, h2⟩ := option_bind_eq_some hopen
        have ⟨or1, hor1, h3⟩ := option_bind_eq_some h2
        have ⟨_, _, h4⟩ := option_bind_eq_some h3
        have ⟨_, _, h5⟩ := option_bind_eq_some h4
        have ⟨_, _, h6⟩ := option_bind_eq_some h5
        have ⟨_, _, h7⟩ := option_bind_eq_some h6
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at h7
        rcases h7 with ⟨hEq1, hEq2, _, _, _, _⟩
        have hot : (f.takes.mapM fun (p, id) => do pure (← openTerm st f st.nnames f.locals p, id)) = some otakes := by
          rw [← hEq1]; exact hot1
        have hor : (f.reads.mapM fun (p, id) => do pure (← openTerm st f st.nnames f.locals p, id)) = some oreads := by
          rw [← hEq2]; exact hor1
        split at hadm
        · simp [isAdmitted] at hadm
        · simp [isAdmitted] at hadm
        · by_cases hfits : ((otakes.filterMap fun (p, id) => (st.occs.find? (·.id == id)).map (p, ·)).length != otakes.length ||
              (oreads.filterMap fun (p, id) => (st.occs.find? (·.id == id)).map (p, ·)).length != oreads.length ||
              oreads.any (fun (_, id) => (otakes.map Prod.snd).contains id) ||
              (omakes.filterMap (·.id)).any (fun id => st.born.contains id)) = true
          · simp only [hfits, ↓reduceIte, isAdmitted] at hadm; cases hadm
          · simp only [hfits, Bool.false_eq_true, ↓reduceIte] at hadm
            have hdisj : ∀ id ∈ f.reads.map Prod.snd, (f.takes.map Prod.snd).contains id = false := by
              have hts := mapM_open_preserves_snd st f st.nnames f.locals f.takes otakes hot
              have hrs := mapM_open_preserves_snd st f st.nnames f.locals f.reads oreads hor
              intro id hid
              apply Bool.eq_false_iff.mpr; intro hcon; apply hfits
              have hov : oreads.any (fun (_, i) => (otakes.map Prod.snd).contains i) = true := by
                rw [hts]
                rcases List.mem_map.mp (hrs ▸ hid) with ⟨⟨t0, id0⟩, hpMem, hpSnd⟩
                dsimp only at hpSnd; subst hpSnd
                exact List.any_eq_true.mpr ⟨(t0, id0), hpMem, hcon⟩
              simp only [hov, Bool.or_true, Bool.true_or]
            refine ⟨hnod, otakes, oreads, hot, hor, hdisj, ?_⟩
            dsimp only
            let takeEntries := otakes.filterMap fun (p, id) => (st.occs.find? (·.id == id)).map (p, ·)
            let readEntries := oreads.filterMap fun (p, id) => (st.occs.find? (·.id == id)).map (p, ·)
            let p1 := takeEntries.foldl (fun (acc, nl) (p, o) =>
              if o.schemaLocals > 0 then ((p, openSchema nl o.label) :: acc, nl + o.schemaLocals)
              else ((p, o.label) :: acc, nl)) ([], f.locals)
            let p2 := readEntries.foldl (fun (acc, nl) (p, o) =>
              if o.schemaLocals > 0 then ((p, openSchema nl o.label) :: acc, nl + o.schemaLocals)
              else ((p, o.label) :: acc, nl)) ([], p1.2)
            let usePairs := p1.1.reverse ++ p2.1.reverse
            let initEnv : Env := { vbinds := st.binds.map fun (v, t) => (.vFrame v, t), fuel := f.budget }
            cases hup : ((unifyPairs usePairs).run).run initEnv with
            | mk r1 env1 =>
                cases r1 with
                | error _ =>
                    rw [evalM_run_bind, hup] at hadm
                    simp [isAdmitted] at hadm
                | ok b1 =>
                    cases b1 with
                    | false =>
                        rw [evalM_run_bind, hup] at hadm
                        dsimp only at hadm
                        simp only [Bool.not_false, ↓reduceIte] at hadm
                        rw [evalM_run_pure] at hadm
                        simp [isAdmitted] at hadm
                    | true => exact ⟨env1, rfl⟩

/-- **Theorem 3d (End-to-End Unconditional Completeness of `trialMatchRule`):**
    For EVERY well-formed state `st`, EVERY rule `r` (whether first-order OR higher-order
    with `@apply`/Miller patterns/schematic occurrences), and EVERY admitted firing `(tids, rids)`
    whose occurrence IDs live in the spaces requested by `r.takes` and `r.reads`,
    `trialMatchRule` is GUARANTEED to find `(tids, rids)`.
    Zero external unifier `σ` or `ValidLegs` hypotheses are required! -/
theorem trialMatchRule_complete {ignoreGuards : Bool} {st : State} {r : Rule}
    {tids rids : List OccId}
    (hWF : StateWF st)
    (hSpacesT : LegSpaces st r.takes tids)
    (hSpacesR : LegSpaces st r.reads rids)
    (hadm : isAdmitted (admits st (let f := instantiateRule r tids rids;
      if ignoreGuards then { f with checks := [] } else f)) = true) :
    (tids, rids) ∈ trialMatchRule ignoreGuards st (ArgIndex.build st.occs) r := by
  have hlenT := legSpaces_length hSpacesT
  have hlenR := legSpaces_length hSpacesR
  let fTry := let f := instantiateRule r tids rids; if ignoreGuards then { f with checks := [] } else f
  have htakeSnd : fTry.takes.map Prod.snd = tids := by
    have hft : fTry.takes = (r.takes.zip tids).map fun ((_, p), id) => (p, id) := by
      dsimp only [fTry]; cases ignoreGuards <;> rfl
    rw [hft, List.map_map]
    exact zip_map_snd_eq r.takes tids hlenT
  have hreadSnd : fTry.reads.map Prod.snd = rids := by
    have hfr : fTry.reads = (r.reads.zip rids).map fun ((_, p), id) => (p, id) := by
      dsimp only [fTry]; cases ignoreGuards <;> rfl
    rw [hfr, List.map_map]
    exact zip_map_snd_eq r.reads rids hlenR
  have ⟨hnod0, otakes, oreads, hot, hor, hdisj0, env1, hupOk⟩ := admits_witness (f := fTry) hadm
  have hnod : tids.Nodup := by rwa [← htakeSnd]
  have hdisjR : ∀ id ∈ rids, tids.contains id = false := by rwa [← htakeSnd, ← hreadSnd]
  let useFO :=
    ruleIsFirstOrder r &&
    st.occs.all (fun o => o.schemaLocals == 0 && termIsFirstOrder o.label) &&
    st.binds.all (fun (_, rhs) => termIsFirstOrder rhs)
  by_cases hfo : useFO = true
  · -- First-order branch: derive a concrete Robinson model `σ` directly from `Core.admits`!
    have hruleFO : ruleIsFirstOrder r = true :=
      ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hfo).1).1
    have hoccsFO : st.occs.all (fun o => o.schemaLocals == 0 && termIsFirstOrder o.label) = true :=
      ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hfo).1).2
    have hbindsFO : st.binds.all (fun (_, rhs) => termIsFirstOrder rhs) = true :=
      ((Bool.and_eq_true _ _).mp hfo).2
    have htakesFO : r.takes.all (fun (_, p) => termIsFirstOrder p) = true := by
      unfold ruleIsFirstOrder at hruleFO
      exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hruleFO).1).1).2
    have hreadsFO : r.reads.all (fun (_, p) => termIsFirstOrder p) = true := by
      unfold ruleIsFirstOrder at hruleFO
      exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hruleFO).1).2
    have hsch0 : ∀ o ∈ st.occs, o.schemaLocals = 0 := fun o ho =>
      eq_of_beq ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hoccsFO o ho)).1
    have hoccLabFO : ∀ o ∈ st.occs, termIsFirstOrder o.label = true := fun o ho =>
      ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hoccsFO o ho)).2
    rcases hWF with ⟨hBindsNod, hBindsRange, hOccsVR, hOccsNod, ⟨σ0, hU0⟩⟩
    have hEnvFO0 : EnvFO (st.binds.map fun (v, t) => (.vFrame v, t)) := by
      suffices ∀ (bs : List (Nat × Term)),
          bs.all (fun (_, rhs) => termIsFirstOrder rhs) = true →
          ∀ k rhs, lookupVar k (bs.map fun (v, t) => (.vFrame v, t)) = some rhs →
          termIsFirstOrder rhs = true from this st.binds hbindsFO
      intro bs
      induction bs with
      | nil => intro _ _ _ h; simp [lookupVar] at h
      | cons p rest ih =>
          rcases p with ⟨v, t⟩
          intro hall k' r' hlk'
          simp only [List.all_cons, Bool.and_eq_true] at hall
          simp only [List.map_cons, lookupVar] at hlk'
          split at hlk'
          · cases hlk'; exact hall.1
          · exact ih hall.2 k' r' hlk'
    have hot' : (((r.takes.zip tids).map fun ((_, p), id) => (p, id)).mapM
        fun (p, id) => do pure (← openTerm st fTry st.nnames fTry.locals p, id)) = some otakes := by
      have hft : fTry.takes = (r.takes.zip tids).map fun ((_, p), id) => (p, id) := by
        dsimp only [fTry]; cases ignoreGuards <;> rfl
      rwa [← hft]
    have hor' : (((r.reads.zip rids).map fun ((_, p), id) => (p, id)).mapM
        fun (p, id) => do pure (← openTerm st fTry st.nnames fTry.locals p, id)) = some oreads := by
      have hfr : fTry.reads = (r.reads.zip rids).map fun ((_, p), id) => (p, id) := by
        dsimp only [fTry]; cases ignoreGuards <;> rfl
      rwa [← hfr]
    have ⟨hotakesEq, hTakesVR⟩ := open_legs_fo_eq r.takes tids hlenT htakesFO hot'
    have ⟨horeadsEq, hReadsVR⟩ := open_legs_fo_eq r.reads rids hlenR hreadsFO hor'
    let takeEntries := otakes.filterMap fun (p, id) => (st.occs.find? (·.id == id)).map (p, ·)
    let readEntries := oreads.filterMap fun (p, id) => (st.occs.find? (·.id == id)).map (p, ·)
    have hteSch0 : ∀ e ∈ takeEntries, e.2.schemaLocals = 0 := by
      intro e he
      rcases List.mem_filterMap.mp he with ⟨⟨p, id⟩, _, hmap⟩
      dsimp only at hmap
      cases hf : st.occs.find? (·.id == id) with
      | none => rw [hf] at hmap; cases hmap
      | some o =>
          rw [hf] at hmap; simp only [Option.map_some, Option.some.injEq] at hmap
          subst hmap; exact hsch0 o (List.mem_of_find?_eq_some hf)
    have hreSch0 : ∀ e ∈ readEntries, e.2.schemaLocals = 0 := by
      intro e he
      rcases List.mem_filterMap.mp he with ⟨⟨p, id⟩, _, hmap⟩
      dsimp only at hmap
      cases hf : st.occs.find? (·.id == id) with
      | none => rw [hf] at hmap; cases hmap
      | some o =>
          rw [hf] at hmap; simp only [Option.map_some, Option.some.injEq] at hmap
          subst hmap; exact hsch0 o (List.mem_of_find?_eq_some hf)
    have htpEq : (takeEntries.foldl (fun (acc, nl) (p, o) =>
        if o.schemaLocals > 0 then ((p, openSchema nl o.label) :: acc, nl + o.schemaLocals)
        else ((p, o.label) :: acc, nl)) ([], fTry.locals)).1.reverse =
        takeEntries.map (fun (p, o) => (p, o.label)) := by
      rw [foldl_pairs_noSchema takeEntries hteSch0 [] _]; simp
    have hrpEq : (readEntries.foldl (fun (acc, nl) (p, o) =>
        if o.schemaLocals > 0 then ((p, openSchema nl o.label) :: acc, nl + o.schemaLocals)
        else ((p, o.label) :: acc, nl)) ([], (takeEntries.foldl (fun (acc, nl) (p, o) =>
          if o.schemaLocals > 0 then ((p, openSchema nl o.label) :: acc, nl + o.schemaLocals)
          else ((p, o.label) :: acc, nl)) ([], fTry.locals)).2)).1.reverse =
        readEntries.map (fun (p, o) => (p, o.label)) := by
      rw [foldl_pairs_noSchema readEntries hreSch0 [] _]; simp
    dsimp only at hupOk
    rw [show (takeEntries.foldl (fun (acc, nl) (p, o) =>
          if o.schemaLocals > 0 then ((p, openSchema nl o.label) :: acc, nl + o.schemaLocals)
          else ((p, o.label) :: acc, nl)) ([], fTry.locals)).1.reverse =
          takeEntries.map (fun (p, o) => (p, o.label)) from htpEq] at hupOk
    rw [show (readEntries.foldl (fun (acc, nl) (p, o) =>
          if o.schemaLocals > 0 then ((p, openSchema nl o.label) :: acc, nl + o.schemaLocals)
          else ((p, o.label) :: acc, nl)) ([], (takeEntries.foldl (fun (acc, nl) (p, o) =>
            if o.schemaLocals > 0 then ((p, openSchema nl o.label) :: acc, nl + o.schemaLocals)
            else ((p, o.label) :: acc, nl)) ([], fTry.locals)).2)).1.reverse =
          readEntries.map (fun (p, o) => (p, o.label)) from hrpEq] at hupOk
    have hupFO : ∀ p ∈ takeEntries.map (fun (p, o) => (p, o.label)) ++ readEntries.map (fun (p, o) => (p, o.label)),
        termIsFirstOrder p.1 = true ∧ termIsFirstOrder p.2 = true := by
      intro p hp
      rcases List.mem_append.mp hp with ht | hr
      · rcases List.mem_map.mp ht with ⟨⟨pat, o⟩, hmem, rfl⟩
        rcases List.mem_filterMap.mp hmem with ⟨⟨pat', id⟩, hmemOt, hmap⟩
        dsimp only at hmap
        cases hf : st.occs.find? (·.id == id) with
        | none => rw [hf] at hmap; cases hmap
        | some o' =>
            rw [hf] at hmap; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
            rcases hmap with ⟨rfl, rfl⟩
            rw [hotakesEq] at hmemOt
            rcases List.mem_map.mp hmemOt with ⟨⟨⟨sp, p0⟩, id0⟩, hzip, hpeq⟩
            cases hpeq
            exact ⟨List.all_eq_true.mp htakesFO (sp, pat') (List.of_mem_zip hzip).1,
                   hoccLabFO o' (List.mem_of_find?_eq_some hf)⟩
      · rcases List.mem_map.mp hr with ⟨⟨pat, o⟩, hmem, rfl⟩
        rcases List.mem_filterMap.mp hmem with ⟨⟨pat', id⟩, hmemOr, hmap⟩
        dsimp only at hmap
        cases hf : st.occs.find? (·.id == id) with
        | none => rw [hf] at hmap; cases hmap
        | some o' =>
            rw [hf] at hmap; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
            rcases hmap with ⟨rfl, rfl⟩
            rw [horeadsEq] at hmemOr
            rcases List.mem_map.mp hmemOr with ⟨⟨⟨sp, p0⟩, id0⟩, hzip, hpeq⟩
            cases hpeq
            exact ⟨List.all_eq_true.mp hreadsFO (sp, pat') (List.of_mem_zip hzip).1,
                   hoccLabFO o' (List.mem_of_find?_eq_some hf)⟩
    have ⟨_, _, _, _, σ', τ, _, hcomp, hPairsEq⟩ :=
      unifyPairs_fo_sound _ _ env1 σ0 hEnvFO0 hupFO hU0 hupOk
    have hModelBinds : ∀ v rhs, (v, rhs) ∈ st.binds → σ' (.vFrame v) = substKey σ' rhs := by
      intro v rhs hmem
      have hlk := lookupVar_map_frame hBindsNod hmem
      have h0 := hU0.1 (.vFrame v) rhs hlk
      rw [hcomp rhs, ← h0, ← substKey_keyToTerm (.vFrame v) σ0, ← hcomp (keyToTerm (.vFrame v)), substKey_keyToTerm]
    have hM : ModelsEnv (toNatSubst st.nvars σ') (UFEnv.init st.nvars (r.locals + 64) st.binds) :=
      modelsEnv_init_of_subst hBindsRange hModelBinds
    have hVT : ValidLegs st.nvars st (toNatSubst st.nvars σ') r.takes tids := by
      apply filterMap_findOcc_entries hOccsNod r.takes tids hSpacesT σ' hTakesVR hOccsVR
      intro p hp
      apply hPairsEq p (List.mem_append_left _ ?_)
      dsimp only [takeEntries]; rw [hotakesEq]; exact hp
    have hVR' : ValidLegs st.nvars st (toNatSubst st.nvars σ') r.reads rids := by
      apply filterMap_findOcc_entries hOccsNod r.reads rids hSpacesR σ' hReadsVR hOccsVR
      intro p hp
      apply hPairsEq p (List.mem_append_right _ ?_)
      dsimp only [readEntries]; rw [horeadsEq]; exact hp
    exact trialMatchRule_complete_of_unifiable hM hVT hVR' hnod hdisjR hadm
  · -- Non-FO branch (higher-order / Miller / schematic): ZERO unifier `σ` needed!
    have hfoFalse : useFO = false := Bool.eq_false_iff.mpr hfo
    unfold trialMatchRule
    dsimp only
    rw [show (ruleIsFirstOrder r &&
        st.occs.all (fun o => o.schemaLocals == 0 && termIsFirstOrder o.label) &&
        st.binds.all (fun (_, rhs) => termIsFirstOrder rhs)) = false from hfoFalse]
    simpa using trialMatchRule_matchTakes_complete_nonFO ignoreGuards st r rids
      (256 + st.binds.length * 4 + r.locals * 4) r.takes tids []
      (UFEnv.init st.nvars (r.locals + 64) st.binds)
      hSpacesT hSpacesR (fun _ _ => rfl) hnod (by simpa using hdisjR) (by simpa using hadm)

/-! ## 5. Inductive Preservation of `StateWF` Under `Core.fire` -/

private theorem list_length_filter_lt {α : Type} (p q : α → Bool) (xs : List α)
    (himp : ∀ x, q x = true → p x = true)
    (hwit : ∃ a ∈ xs, p a = true ∧ q a = false) :
    (xs.filter q).length < (xs.filter p).length := by
  induction xs with
  | nil => rcases hwit with ⟨_, hm, _⟩; cases hm
  | cons x rest ih =>
      rcases hwit with ⟨a, ha, hpa, hqa⟩
      simp only [List.filter_cons]
      have hle : ∀ ys : List α, (ys.filter q).length ≤ (ys.filter p).length := by
        intro ys
        induction ys with
        | nil => simp
        | cons y ys' ihy =>
            simp only [List.filter_cons]
            cases hqy : q y with
            | false => cases p y <;> simp <;> omega
            | true => simp [himp y hqy]; omega
      simp only [List.mem_cons] at ha
      rcases ha with rfl | hrest
      · simp [hpa, hqa]; have := hle rest; omega
      · have hlt := ih ⟨a, hrest, hpa, hqa⟩
        cases hqx : q x with
        | false => cases p x <;> simp <;> omega
        | true => simp [himp x hqx]; omega

private theorem freshAutoIdAux_not_mem_of_le (born : List OccId) :
    ∀ (k n : Nat), (born.filter (fun x => decide (n ≤ x))).length ≤ k →
      freshAutoIdAux born k n ∉ born
  | 0, n, hle => by
      intro hmem
      have hlen : (born.filter (fun x => decide (n ≤ x))).length = 0 := Nat.eq_zero_of_le_zero hle
      have hnil : born.filter (fun x => decide (n ≤ x)) = [] := List.eq_nil_of_length_eq_zero hlen
      have hin : n ∈ born.filter (fun x => decide (n ≤ x)) :=
        List.mem_filter.mpr ⟨hmem, decide_eq_true (Nat.le_refl n)⟩
      rw [hnil] at hin; cases hin
  | k + 1, n, hle => by
      unfold freshAutoIdAux
      by_cases hc : born.contains n = true
      · simp only [hc, ↓reduceIte]
        have hmem : n ∈ born := List.contains_iff_mem.mp hc
        have hlt : (born.filter (fun x => decide (n + 1 ≤ x))).length <
            (born.filter (fun x => decide (n ≤ x))).length := by
          apply list_length_filter_lt _ _ born
          · intro x hx; exact decide_eq_true (by have := of_decide_eq_true hx; omega)
          · exact ⟨n, hmem, decide_eq_true (Nat.le_refl n), decide_eq_false (by omega)⟩
        exact freshAutoIdAux_not_mem_of_le born k (n + 1) (by omega)
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact fun hm => hc (List.contains_iff_mem.mpr hm)

/-- **Theorem 5a (Constructive Pigeonhole for `Core.freshAutoId`):**
    `freshAutoId born n` is unconditionally fresh (`∉ born`). -/
theorem freshAutoId_not_mem (born : List OccId) (n : OccId) :
    freshAutoId born n ∉ born :=
  freshAutoIdAux_not_mem_of_le born born.length n (List.length_filter_le _ _)

/-- Every live occurrence ID in `st.occs` is recorded in `st.born`. -/
def BornCovers (st : State) : Prop :=
  ∀ o ∈ st.occs, o.id ∈ st.born

/-- First-order state invariant: all frame RHS terms are first-order with no local
    variables remaining, and all occurrence labels are non-schematic first-order terms. -/
def StateFO (st : State) : Prop :=
  (∀ v rhs, (v, rhs) ∈ st.binds → termIsFirstOrder rhs = true ∧ ∀ i, keyOccursIn (.vLocal i) rhs = false) ∧
  (∀ o ∈ st.occs, o.schemaLocals = 0 ∧ termIsFirstOrder o.label = true)

/-- Self-inductive well-formedness invariant on reachable first-order `TCalcSpec.State`s. -/
def ReachableStateWF (st : State) : Prop :=
  StateWF st ∧
  AcyclicVbinds (st.binds.map fun (v, t) => (.vFrame v, t)) ∧
  BornCovers st ∧
  StateFO st

/-- **Theorem 5b (Base Case):** `emptyState` satisfies both `ReachableStateWF` and `StateWF`. -/
theorem reachableStateWF_empty : ReachableStateWF emptyState := by
  refine ⟨⟨List.nodup_nil, (fun _ _ h => by cases h), (fun _ h => by cases h), List.nodup_nil,
    ⟨keyToTerm, (fun _ _ h => by simp [emptyState, lookupVar] at h), (fun _ _ => rfl)⟩⟩, ?_, ?_, ?_⟩
  · intro a hR
    cases hR with
    | single hs => rcases hs with ⟨_, hlk, _⟩; simp [emptyState, lookupVar] at hlk
    | trans hs _ => rcases hs with ⟨_, hlk, _⟩; simp [emptyState, lookupVar] at hlk
  · intro _ h; cases h
  · exact ⟨(fun _ _ h => by cases h), (fun _ h => by cases h)⟩

theorem stateWF_empty : StateWF emptyState := reachableStateWF_empty.1

/-- Explicit `make` IDs (if any) precede auto-allocated (`id = none`) makes.
    Holds automatically for every rule firing (`instantiateRule`), every explicit-only
    firing, and every mixed firing placing explicit IDs before auto IDs. -/
inductive NoExplicitAfterAuto : List MakeSpec → Prop where
  | nil : NoExplicitAfterAuto []
  | consSome {m ms} : m.id.isSome = true → NoExplicitAfterAuto ms → NoExplicitAfterAuto (m :: ms)
  | consNone {m ms} : (∀ x ∈ m :: ms, x.id = none) → NoExplicitAfterAuto (m :: ms)

theorem instantiateRule_noExplicitAfterAuto (r : Rule) (tids rids : List OccId) :
    NoExplicitAfterAuto (instantiateRule r tids rids).makes := by
  dsimp only [instantiateRule]
  cases h : r.makes with
  | nil => exact .nil
  | cons hd tl =>
      apply NoExplicitAfterAuto.consNone
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hrest
      · rfl
      · rcases List.mem_map.mp hrest with ⟨⟨sp, l, sl⟩, _, rfl⟩; rfl

mutual
/-- First-order terms that may still contain `.fresh i` before `openTerm` mints names. -/
def termIsOpenableFO : Term → Bool
  | .app "@apply" _ => false
  | .lam _ => false
  | .bvar _ => false
  | .app _ args => termIsOpenableFOList args
  | _ => true

def termIsOpenableFOList : List Term → Bool
  | [] => true
  | x :: xs => termIsOpenableFO x && termIsOpenableFOList xs
end

/-- First-order firing invariant (permits `.fresh i` terms which `openTerm` opens to `.name`). -/
def FiringOpenFO (f : Firing) : Prop :=
  (∀ p ∈ f.takes, termIsOpenableFO p.1 = true) ∧
  (∀ p ∈ f.reads, termIsOpenableFO p.1 = true) ∧
  (∀ m ∈ f.makes, m.schemaLocals = 0 ∧ termIsOpenableFO m.label = true) ∧
  (∀ p ∈ f.tells, termIsOpenableFO p.1 = true ∧ termIsOpenableFO p.2 = true)

mutual
private theorem openTerm_openableFO (st : State) (f : Firing) (bn ml : Nat) :
    ∀ (t t' : Term), termIsOpenableFO t = true → openTerm st f bn ml t = some t' →
      termIsFirstOrder t' = true ∧ varsInRange st.nvars t' = true
  | .var i, t', _, h => by
      unfold openTerm at h; split at h
      · cases h; exact ⟨rfl, by simp [varsInRange, *]⟩
      · cases h
  | .name i, t', _, h => by
      unfold openTerm at h; split at h
      · cases h; exact ⟨rfl, rfl⟩
      · cases h
  | .loc i, t', _, h => by
      unfold openTerm at h; split at h
      · cases h; exact ⟨rfl, rfl⟩
      · cases h
  | .fresh i, t', _, h => by
      unfold openTerm at h; split at h
      · cases h; exact ⟨rfl, rfl⟩
      · cases h
  | .lam _, _, hfo, _ => by simp [termIsOpenableFO] at hfo
  | .bvar _, _, hfo, _ => by simp [termIsOpenableFO] at hfo
  | .code _, t', _, h | .str _, t', _, h => by cases h; exact ⟨rfl, rfl⟩
  | .app fn args, t', hfo, h => by
      by_cases hfn : fn = "@apply"
      · subst hfn; simp [termIsOpenableFO] at hfo
      · have hargsFO : termIsOpenableFOList args = true := by
          unfold termIsOpenableFO at hfo
          split at hfo
          · rename_i heq; cases heq; exact False.elim (hfn rfl)
          · rename_i heq; cases heq
          · rename_i heq; cases heq
          · rename_i heq; cases heq; exact hfo
          · rename_i _ _ _ hne; exact False.elim (hne fn args rfl)
        unfold openTerm at h
        cases hl : openTermList st f bn ml args with
        | none => rw [hl] at h; cases h
        | some args' =>
            rw [hl] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
            have ⟨h1, h2⟩ := openTermList_openableFO st f bn ml args args' hargsFO hl
            refine ⟨?_, h2⟩
            unfold termIsFirstOrder
            split
            · rename_i heq; cases heq; exact False.elim (hfn rfl)
            · rename_i heq; cases heq
            · rename_i heq; cases heq
            · rename_i heq; cases heq
            · rename_i heq; cases heq; exact h1
            · rename_i _ _ _ _ hne; exact False.elim (hne fn args' rfl)

private theorem openTermList_openableFO (st : State) (f : Firing) (bn ml : Nat) :
    ∀ (ts ts' : List Term), termIsOpenableFOList ts = true → openTermList st f bn ml ts = some ts' →
      termIsFirstOrderList ts' = true ∧ varsInRangeList st.nvars ts' = true
  | [], ts', _, h => by cases h; exact ⟨rfl, rfl⟩
  | x :: xs, ts', hfo, h => by
      simp only [termIsOpenableFOList, Bool.and_eq_true] at hfo
      unfold openTermList at h
      cases hx : openTerm st f bn ml x with
      | none => rw [hx] at h; cases h
      | some x' =>
          cases hxs : openTermList st f bn ml xs with
          | none => rw [hx, hxs] at h; cases h
          | some xs' =>
              rw [hx, hxs] at h; simp only [Option.some.injEq] at h; subst h
              have ⟨h1, v1⟩ := openTerm_openableFO st f bn ml x x' hfo.1 hx
              have ⟨h2, v2⟩ := openTermList_openableFO st f bn ml xs xs' hfo.2 hxs
              exact ⟨by simp [termIsFirstOrderList, h1, h2], by simp [varsInRangeList, v1, v2]⟩
end

/-! ### `vbinds` invariance of read-only `EvalM` primitives -/

private theorem list_forIn'_loop_evalM_yield {α β : Type}
    (PY PD : List (VarKey × Term) → β → Prop)
    (orig : List α) (body : (a : α) → a ∈ orig → β → EvalM (ForInStep β))
    (hbody : ∀ a (ha : a ∈ orig) b env r env', PY env.vbinds b →
      ((body a ha b).run).run env = (.ok r, env') →
      match r with
      | .done b' => PD env'.vbinds b'
      | .yield b' => PY env'.vbinds b') :
    ∀ (xs : List α) (init : β) (hsub : ∃ bs, bs ++ xs = orig) {env env' : Env} {res : β},
      PY env.vbinds init →
      ((List.forIn'.loop orig body xs init hsub).run).run env = (.ok res, env') →
      PY env'.vbinds res ∨ PD env'.vbinds res := by
  intro xs
  induction xs with
  | nil =>
      intro init hsub env env' res hP h
      unfold List.forIn'.loop at h; rw [evalM_run_pure] at h; cases h; exact Or.inl hP
  | cons x rest ih =>
      intro init hsub env env' res hP h
      unfold List.forIn'.loop at h
      rw [evalM_run_bind] at h
      have hxMem : x ∈ orig := by
        rcases hsub with ⟨bs, rfl⟩
        exact List.mem_append_right bs (by simp)
      cases h1 : ((body x hxMem init).run).run env with
      | mk r1 env1 =>
          rw [h1] at h
          cases r1 with
          | error _ => cases h
          | ok step =>
              dsimp only at h
              have hP1 := hbody x hxMem init env step env1 hP h1
              cases step with
              | done b => rw [evalM_run_pure] at h; cases h; exact Or.inr hP1
              | yield b =>
                  have hsub' : ∃ bs, bs ++ rest = orig := by
                    rcases hsub with ⟨bs, rfl⟩
                    exact ⟨bs ++ [x], by simp⟩
                  exact ih b hsub' hP1 h

private theorem list_forIn_evalM_yield {α β : Type}
    (PY PD : List (VarKey × Term) → β → Prop)
    (xs : List α) (init : β) (body : α → β → EvalM (ForInStep β))
    (hbody : ∀ a ∈ xs, ∀ b env r env', PY env.vbinds b →
      ((body a b).run).run env = (.ok r, env') →
      match r with
      | .done b' => PD env'.vbinds b'
      | .yield b' => PY env'.vbinds b')
    {env env' : Env} {res : β} (hP : PY env.vbinds init)
    (h : ((forIn xs init body).run).run env = (.ok res, env')) :
    PY env'.vbinds res ∨ PD env'.vbinds res :=
  list_forIn'_loop_evalM_yield PY PD xs (fun a _ b => body a b) (fun a ha => hbody a ha) xs init ⟨[], rfl⟩ hP h

private theorem list_forIn_evalM_inv {α β : Type} (P : List (VarKey × Term) → Prop)
    (xs : List α) (init : β) (body : α → β → EvalM (ForInStep β))
    (hbody : ∀ a ∈ xs, ∀ b env r env', P env.vbinds →
      ((body a b).run).run env = (.ok r, env') → P env'.vbinds)
    {env env' : Env} {res : β} (hP : P env.vbinds)
    (h : ((forIn xs init body).run).run env = (.ok res, env')) :
    P env'.vbinds := by
  have := list_forIn_evalM_yield (fun vb _ => P vb) (fun vb _ => P vb) xs init body
    (fun a ha b env r env' hP1 hb => by cases r <;> exact hbody a ha b env _ env' hP1 hb) hP h
  rcases this with h1 | h2 <;> assumption

private theorem list_forIn'_loop_stateM_irrel {α β σ : Type}
    (f : α → β → StateM σ (ForInStep β)) :
    ∀ (xs orig1 orig2 : List α) (init : β)
      (h1 : ∃ bs, bs ++ xs = orig1) (h2 : ∃ bs, bs ++ xs = orig2) (s : σ),
      (List.forIn'.loop orig1 (fun a _ => f a) xs init h1).run s =
      (List.forIn'.loop orig2 (fun a _ => f a) xs init h2).run s
  | [], _, _, _, _, _, _ => rfl
  | x :: rest, orig1, orig2, init, h1, h2, s => by
      unfold List.forIn'.loop
      dsimp only [StateT.run, bind, StateT.bind, pure, StateT.pure]
      cases hfx : (f x init).run s with
      | mk step s1 =>
          dsimp only [StateT.run] at hfx
          rw [hfx]
          cases step with
          | done b => rfl
          | yield b =>
              have h1' : ∃ bs, bs ++ rest = orig1 := by rcases h1 with ⟨bs, rfl⟩; exact ⟨bs ++ [x], by simp⟩
              have h2' : ∃ bs, bs ++ rest = orig2 := by rcases h2 with ⟨bs, rfl⟩; exact ⟨bs ++ [x], by simp⟩
              exact list_forIn'_loop_stateM_irrel f rest orig1 orig2 b h1' h2' s1

private theorem list_forIn_stateM_nil {α β σ : Type}
    (init : β) (f : α → β → StateM σ (ForInStep β)) (s : σ) :
    (forIn ([] : List α) init f).run s = (init, s) := rfl

private theorem list_forIn_stateM_cons {α β σ : Type}
    (x : α) (xs : List α) (init : β) (f : α → β → StateM σ (ForInStep β)) (s : σ) :
    (forIn (x :: xs) init f).run s =
      match (f x init).run s with
      | (.done b, s') => (b, s')
      | (.yield b, s') => (forIn xs b f).run s' := by
  change (List.forIn'.loop (x :: xs) (fun a _ => f a) (x :: xs) init ⟨[], rfl⟩).run s = _
  unfold List.forIn'.loop
  dsimp only [StateT.run, bind, StateT.bind, pure, StateT.pure]
  cases hfx : (f x init).run s with
  | mk step s1 =>
      dsimp only [StateT.run] at hfx
      rw [hfx]
      cases step with
      | done b => rfl
      | yield b =>
          exact list_forIn'_loop_stateM_irrel f xs (x :: xs) xs b ⟨[x], rfl⟩ ⟨[], rfl⟩ s1

private theorem evalM_bind_vbinds {α β : Type} {m : EvalM α} {f : α → EvalM β}
    {env env' : Env} {res : β}
    (hm : ∀ e r e', (m.run).run e = (.ok r, e') → e'.vbinds = e.vbinds)
    (hf : ∀ a e r e', ((f a).run).run e = (.ok r, e') → e'.vbinds = e.vbinds)
    (h : ((m >>= f).run).run env = (.ok res, env')) : env'.vbinds = env.vbinds := by
  rw [evalM_run_bind] at h
  cases h1 : (m.run).run env with
  | mk r1 env1 =>
      rw [h1] at h
      cases r1 with
      | error _ => cases h
      | ok a => exact (hf a env1 res env' h).trans (hm env a env1 h1)

private theorem evalM_pure_vbinds {α : Type} {a : α} {env env' : Env} {res : α}
    (h : ((pure a : EvalM α).run).run env = (.ok res, env')) : env'.vbinds = env.vbinds := by
  rw [evalM_run_pure] at h; cases h; rfl

private theorem evalM_forIn_vbinds {α β : Type} {xs : List α} {init : β}
    {body : α → β → EvalM (ForInStep β)}
    (hbody : ∀ a ∈ xs, ∀ b e r e', ((body a b).run).run e = (.ok r, e') → e'.vbinds = e.vbinds) :
    ∀ e r e', ((forIn xs init body).run).run e = (.ok r, e') → e'.vbinds = e.vbinds :=
  fun e _ _ h =>
    list_forIn_evalM_inv (fun vb => vb = e.vbinds) xs init body
      (fun a ha b e1 r1 e2 hP hb => (hbody a ha b e1 r1 e2 hb).trans hP) rfl h

private theorem sameFuel_vbinds :
    ∀ (k : Nat),
      (∀ (a b : Term) (env env' : Env) (res : Bool),
        ((sameFuel k a b).run).run env = (.ok res, env') → env'.vbinds = env.vbinds) ∧
      (∀ (as bs : List Term) (env env' : Env) (res : Bool),
        ((sameListFuel k as bs).run).run env = (.ok res, env') → env'.vbinds = env.vbinds) := by
  intro k
  induction k with
  | zero =>
      constructor
      · intro _ _ _ _ _ h; unfold sameFuel at h; rw [evalM_run_throw] at h; cases h
      · intro as bs
        induction as generalizing bs with
        | nil =>
            intro env env' res h
            cases bs with
            | nil => unfold sameListFuel at h; rw [evalM_run_pure] at h; cases h; rfl
            | cons _ _ => unfold sameListFuel at h; rw [evalM_run_pure] at h; cases h; rfl
        | cons a rest _ =>
            intro env env' res h
            cases bs with
            | nil => unfold sameListFuel at h; rw [evalM_run_pure] at h; cases h; rfl
            | cons b restb =>
                unfold sameListFuel sameFuel at h
                rw [evalM_run_bind, evalM_run_throw] at h; cases h
  | succ m ih =>
      have hTerm : ∀ (a b : Term) (env env' : Env) (res : Bool),
          ((sameFuel (m + 1) a b).run).run env = (.ok res, env') → env'.vbinds = env.vbinds := by
        intro a b env env' res h
        unfold sameFuel at h
        rw [evalM_run_bind] at h
        cases hda : ((deref a).run).run env with
        | mk rx env1 =>
            rw [hda] at h
            cases rx with
            | error _ => cases h
            | ok x =>
                dsimp only at h
                have hv1 := derefFuel_vbinds hda
                rw [evalM_run_bind] at h
                cases hdb : ((deref b).run).run env1 with
                | mk ry env2 =>
                    rw [hdb] at h
                    cases ry with
                    | error _ => cases h
                    | ok y =>
                        dsimp only at h
                        have hv2 := (derefFuel_vbinds hdb).trans hv1
                        by_cases hxy : (x == y) = true
                        · simp only [hxy, ↓reduceIte] at h; rw [evalM_run_pure] at h; cases h; exact hv2
                        · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at h
                          cases x <;> cases y
                          all_goals try (rw [evalM_run_pure] at h; cases h; exact hv2)
                          · rename_i fx ax fy ay
                            dsimp only at h
                            split at h
                            · exact (ih.2 ax ay env2 env' res h).trans hv2
                            · rw [evalM_run_pure] at h; cases h; exact hv2
                          · exact (ih.1 _ _ env2 env' res h).trans hv2
      refine ⟨hTerm, ?_⟩
      intro as bs
      induction as generalizing bs with
      | nil =>
          intro env env' res h
          cases bs <;> (unfold sameListFuel at h; rw [evalM_run_pure] at h; cases h; rfl)
      | cons a rest iha =>
          intro env env' res h
          cases bs with
          | nil => unfold sameListFuel at h; rw [evalM_run_pure] at h; cases h; rfl
          | cons b restb =>
              unfold sameListFuel at h
              rw [evalM_run_bind] at h
              cases h1 : ((sameFuel (m + 1) a b).run).run env with
              | mk r1 env1 =>
                  rw [h1] at h
                  cases r1 with
                  | error _ => cases h
                  | ok b1 =>
                      have hv1 := hTerm a b env env1 b1 h1
                      dsimp only at h
                      cases b1 with
                      | false => simp only [Bool.not_false, ↓reduceIte] at h; rw [evalM_run_pure] at h; cases h; exact hv1
                      | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h; exact (iha restb env1 env' res h).trans hv1

private theorem same_vbinds {a b : Term} {env env' : Env} {res : Bool}
    (h : ((same a b).run).run env = (.ok res, env')) : env'.vbinds = env.vbinds :=
  (sameFuel_vbinds defaultEvalFuel).1 a b env env' res h

private theorem separated_vbinds {apartList : List (Term × Term)} {env env' : Env} {res : Bool}
    (h : ((separated apartList).run).run env = (.ok res, env')) : env'.vbinds = env.vbinds := by
  unfold separated at h
  refine evalM_bind_vbinds (evalM_forIn_vbinds fun p _ _ e r e' hb => ?_) (fun a e r e' ha => ?_) h
  · rcases p with ⟨l, r0⟩
    refine evalM_bind_vbinds (fun _ _ _ hs => same_vbinds hs) (fun b _ _ _ hbp => ?_) hb
    split at hbp <;> exact evalM_pure_vbinds hbp
  · dsimp only at ha; split at ha <;> exact evalM_pure_vbinds ha

private theorem possible_vbinds {apartList : List (Term × Term)} {a b : Term} {env env' : Env} {res : Bool}
    (h : ((possible apartList a b).run).run env = (.ok res, env')) : env'.vbinds = env.vbinds := by
  unfold possible at h
  rw [evalM_run_bind, evalM_run_get] at h; dsimp only at h
  rw [evalM_run_bind] at h
  cases hu : ((unify a b).run).run env with
  | mk ru e1 =>
      rw [hu] at h; cases ru with
      | error _ => cases h
      | ok bu =>
          dsimp only at h
          cases bu with
          | true =>
              simp only [↓reduceIte] at h
              rw [evalM_run_bind] at h
              cases hs : ((separated apartList).run).run e1 with
              | mk rs e2 =>
                  rw [hs] at h; cases rs with
                  | error _ => cases h
                  | ok okVal =>
                      dsimp only at h; rw [evalM_run_bind, evalM_run_modify] at h
                      dsimp only at h; rw [evalM_run_pure] at h; cases h; rfl
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              rw [evalM_run_bind, evalM_run_pure] at h; dsimp only at h
              rw [evalM_run_bind, evalM_run_modify] at h; dsimp only at h
              rw [evalM_run_pure] at h; cases h; rfl

private theorem evalArith_vbinds {t : Term} {env env' : Env} {res : ArithResult}
    (h : ((evalArith t).run).run env = (.ok res, env')) : env'.vbinds = env.vbinds := by
  have hatom : ∀ (x : Term) (e e' : Env) (r : ArithResult),
      ((do match (← deref x) with | .code v => pure (.ok v) | _ => pure .notInt : EvalM ArithResult).run).run e = (.ok r, e') →
      e'.vbinds = e.vbinds := fun x e e' r hm =>
    evalM_bind_vbinds (fun _ _ _ hd => derefFuel_vbinds hd)
      (fun v _ _ _ hp => by cases v <;> exact evalM_pure_vbinds hp) hm
  unfold evalArith at h
  dsimp only at h
  split at h
  · rename_i a b
    refine evalM_bind_vbinds (fun e r e' ha => hatom a e e' r ha) (fun va e1 r1 e2 hb => ?_) h
    refine evalM_bind_vbinds (fun e r e' hb1 => hatom b e e' r hb1) (fun vb _ _ _ hc => ?_) hb
    cases va <;> cases vb <;> (try exact evalM_pure_vbinds hc)
    dsimp only at hc; split at hc <;> exact evalM_pure_vbinds hc
  · exact hatom t env env' res h

private theorem classifyOcc_vbinds {apartList : List (Term × Term)} {scratch : Nat} {pat : Term}
    {o : OccEntry} {env env' : Env} {res : MatchClass}
    (h : ((classifyOcc apartList scratch pat o).run).run env = (.ok res, env')) :
    env'.vbinds = env.vbinds := by
  unfold classifyOcc at h
  by_cases hs : o.schemaLocals > 0
  · simp only [hs, ↓reduceIte] at h
    exact evalM_bind_vbinds (fun _ _ _ hp => possible_vbinds hp)
      (fun b _ _ _ hbp => by cases b <;> exact evalM_pure_vbinds hbp) h
  · simp only [hs, ↓reduceIte] at h
    refine evalM_bind_vbinds (fun _ _ _ hsm => same_vbinds hsm) (fun b1 _ _ _ hb1 => ?_) h
    cases b1 with
    | true => simp only [↓reduceIte] at hb1; exact evalM_pure_vbinds hb1
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hb1
        exact evalM_bind_vbinds (fun _ _ _ hp => possible_vbinds hp)
          (fun b2 _ _ _ hb2 => by cases b2 <;> exact evalM_pure_vbinds hb2) hb1

private theorem checkEntailed_vbinds {st : State} {apartList : List (Term × Term)} {scratch : Nat}
    {c : Check} {env env' : Env} {res : Tri}
    (h : ((checkEntailed st apartList scratch c).run).run env = (.ok res, env')) :
    env'.vbinds = env.vbinds := by
  cases c with
  | cEqual a b =>
      unfold checkEntailed at h
      exact evalM_bind_vbinds (fun _ _ _ hs => same_vbinds hs)
        (fun b0 _ _ _ hb => by cases b0 <;> exact evalM_pure_vbinds hb) h
  | cDifferent a b =>
      unfold checkEntailed at h
      exact evalM_bind_vbinds (fun _ _ _ hp => possible_vbinds hp)
        (fun b0 _ _ _ hb => by cases b0 <;> exact evalM_pure_vbinds hb) h
  | cLess a b =>
      unfold checkEntailed at h
      refine evalM_bind_vbinds (fun _ _ _ ha => evalArith_vbinds ha) (fun va _ _ _ hb => ?_) h
      cases va with
      | notInt | overflow => exact evalM_pure_vbinds hb
      | ok za =>
          exact evalM_bind_vbinds (fun _ _ _ h2 => evalArith_vbinds h2)
            (fun vb _ _ _ hc => by cases vb <;> exact evalM_pure_vbinds hc) hb
  | cLessEq a b =>
      unfold checkEntailed at h
      refine evalM_bind_vbinds (fun _ _ _ ha => evalArith_vbinds ha) (fun va _ _ _ hb => ?_) h
      cases va with
      | notInt | overflow => exact evalM_pure_vbinds hb
      | ok za =>
          exact evalM_bind_vbinds (fun _ _ _ h2 => evalArith_vbinds h2)
            (fun vb _ _ _ hc => by cases vb <;> exact evalM_pure_vbinds hc) hb
  | cAny sp pat =>
      unfold checkEntailed at h; dsimp only at h
      refine evalM_bind_vbinds (evalM_forIn_vbinds fun o _ _ _ _ _ hb => ?_) (fun a _ _ _ ha => ?_) h
      · exact evalM_bind_vbinds (fun _ _ _ hc => classifyOcc_vbinds hc)
          (fun mc _ _ _ hmc => by split at hmc <;> exact evalM_pure_vbinds hmc) hb
      · split at ha <;> exact evalM_pure_vbinds ha
  | cNone sp pat =>
      unfold checkEntailed at h; dsimp only at h
      refine evalM_bind_vbinds (evalM_forIn_vbinds fun o _ _ _ _ _ hb => ?_) (fun a _ _ _ ha => ?_) h
      · exact evalM_bind_vbinds (fun _ _ _ hc => classifyOcc_vbinds hc)
          (fun mc _ _ _ hmc => by cases mc <;> exact evalM_pure_vbinds hmc) hb
      · split at ha <;> exact evalM_pure_vbinds ha
  | cCount sp pat expected =>
      unfold checkEntailed at h; dsimp only at h
      refine evalM_bind_vbinds (evalM_forIn_vbinds fun o _ _ _ _ _ hb => ?_) (fun a _ _ _ ha => ?_) h
      · exact evalM_bind_vbinds (fun _ _ _ hc => classifyOcc_vbinds hc)
          (fun mc _ _ _ hmc => by cases mc <;> exact evalM_pure_vbinds hmc) hb
      · split at ha
        · exact evalM_pure_vbinds ha
        · split at ha <;> exact evalM_pure_vbinds ha
  | cCollect sp pat seen =>
      unfold checkEntailed at h; dsimp only at h
      refine evalM_bind_vbinds (evalM_forIn_vbinds fun o _ _ _ _ _ hb => ?_) (fun a _ _ _ ha => ?_) h
      · exact evalM_bind_vbinds (fun _ _ _ hc => classifyOcc_vbinds hc)
          (fun mc _ _ _ hmc => by cases mc <;> exact evalM_pure_vbinds hmc) hb
      · split at ha
        · exact evalM_pure_vbinds ha
        · split at ha <;> exact evalM_pure_vbinds ha

/-! ### Settlement soundness & idempotence on acyclic FO environments -/

private theorem list_nodup_subset_length {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: rest, ys, hnod, hsub => by
      have hnod' := List.nodup_cons.mp hnod
      have hx : x ∈ ys := hsub x (by simp)
      have hrest : ∀ y ∈ rest, y ∈ ys.erase x := by
        intro y hy
        have hne : y ≠ x := fun heq => hnod'.1 (heq ▸ hy)
        exact List.mem_erase_of_ne hne |>.mpr (hsub y (by simp [hy]))
      have hih := list_nodup_subset_length rest (ys.erase x) hnod'.2 hrest
      have her : (ys.erase x).length + 1 = ys.length := by
        have h1 := List.length_erase_of_mem hx
        have hpos : 0 < ys.length := List.length_pos_of_mem hx
        omega
      simp only [List.length_cons]
      omega

private theorem lookupVar_mem_keys {k : VarKey} {rhs : Term} {vbinds : List (VarKey × Term)}
    (hlk : lookupVar k vbinds = some rhs) : k ∈ vbinds.map Prod.fst := by
  induction vbinds with
  | nil => simp [lookupVar] at hlk
  | cons p rest ih =>
      rcases p with ⟨k', v⟩
      simp only [lookupVar] at hlk
      by_cases h : (k == k') = true
      · have heq : k = k' := eq_of_beq h; subst heq; simp
      · simp only [h, Bool.false_eq_true, ↓reduceIte] at hlk
        exact List.mem_cons_of_mem _ (ih hlk)

private def PromWF (nFrame : Nat) (vbinds : List (VarKey × Term))
    (prom : List (Nat × Nat)) (nv : Nat) : Prop :=
  nFrame ≤ nv ∧
  (∀ i w, prom.find? (·.1 == i) = some (i, w) →
    nFrame ≤ w ∧ w < nv ∧ lookupVar (.vLocal i) vbinds = none) ∧
  (∀ p ∈ prom, nFrame ≤ p.2 ∧ p.2 < nv ∧ lookupVar (.vLocal p.1) vbinds = none)

private def PromExt (p1 p2 : List (Nat × Nat)) : Prop :=
  ∀ i w, p1.find? (·.1 == i) = some (i, w) → p2.find? (·.1 == i) = some (i, w)

private theorem promExt_refl (p : List (Nat × Nat)) : PromExt p p := fun _ _ h => h

private theorem promExt_trans {p1 p2 p3 : List (Nat × Nat)}
    (h1 : PromExt p1 p2) (h2 : PromExt p2 p3) : PromExt p1 p3 :=
  fun i w hm => h2 i w (h1 i w hm)

private def πFwd (promFinal : List (Nat × Nat)) : VarKey → Term
  | .vLocal i =>
      match promFinal.find? (·.1 == i) with
      | some (_, w) => .var w
      | none => .loc i
  | .vFrame v => .var v

private def σNext (nFrame : Nat) (σ1 : VarKey → Term) (promFinal : List (Nat × Nat)) : VarKey → Term
  | .vFrame v => if v < nFrame then substKey (πFwd promFinal) (σ1 (.vFrame v)) else .var v
  | .vLocal i => .loc i

private def ResolvedVars (nFrame : Nat) (vbinds : List (VarKey × Term)) (t : Term) : Prop :=
  ∀ u, keyOccursIn u t = true →
    ∃ w, u = .vFrame w ∧ (w < nFrame → lookupVar (.vFrame w) vbinds = none)

mutual
private theorem varsInRange_mono_term {n1 n2 : Nat} (hle : n1 ≤ n2) :
    ∀ t, varsInRange n1 t = true → varsInRange n2 t = true
  | .var i, h => by simp only [varsInRange, decide_eq_true_eq] at h ⊢; omega
  | .lam b, h => varsInRange_mono_term hle b h
  | .app _ args, h => varsInRange_mono_list hle args h
  | .code _, _ | .str _, _ | .name _, _ | .loc _, _ | .fresh _, _ | .bvar _, _ => rfl

private theorem varsInRange_mono_list {n1 n2 : Nat} (hle : n1 ≤ n2) :
    ∀ ts, varsInRangeList n1 ts = true → varsInRangeList n2 ts = true
  | [], _ => rfl
  | x :: xs, h => by
      simp only [varsInRangeList, Bool.and_eq_true] at h ⊢
      exact ⟨varsInRange_mono_term hle x h.1, varsInRange_mono_list hle xs h.2⟩
end

private theorem varsInRange_mono {n1 n2 : Nat} (hle : n1 ≤ n2) :
    (∀ t, varsInRange n1 t = true → varsInRange n2 t = true) ∧
    (∀ ts, varsInRangeList n1 ts = true → varsInRangeList n2 ts = true) :=
  ⟨varsInRange_mono_term hle, varsInRange_mono_list hle⟩

private theorem keyOccursInList_exists {u : VarKey} :
    ∀ ts, keyOccursInList u ts = true → ∃ x ∈ ts, keyOccursIn u x = true
  | [], h => by simp [keyOccursInList] at h
  | y :: ys, h => by
      simp only [keyOccursInList, Bool.or_eq_true] at h
      rcases h with hy | hys
      · exact ⟨y, by simp, hy⟩
      · rcases keyOccursInList_exists ys hys with ⟨z, hz, hzu⟩
        exact ⟨z, by simp [hz], hzu⟩

/-- Pure functional twin of `settleTermAux` parameterized by the final promotion map
    `promFinal`, used to pull arbitrary post-step models back to pre-step bindings. -/
private def resolveFixed (vbinds : List (VarKey × Term)) (promFinal : List (Nat × Nat)) :
    Nat → Term → Term
  | 0, t => substKey (fun k =>
      match k with
      | .vLocal i =>
          match lookupVar (.vLocal i) vbinds with
          | some _ => .loc i
          | none =>
              match promFinal.find? (·.1 == i) with
              | some (_, w) => .var w
              | none => .loc i
      | .vFrame i => .var i) t
  | rem + 1, t => substKey (fun k =>
      match lookupVar k vbinds with
      | some rhs => resolveFixed vbinds promFinal rem rhs
      | none =>
          match k with
          | .vLocal i =>
              match promFinal.find? (·.1 == i) with
              | some (_, w) => .var w
              | none => .loc i
          | .vFrame i => .var i) t

private theorem resolveFixed_app (vbinds : List (VarKey × Term)) (promFinal : List (Nat × Nat))
    (rem : Nat) (fn : String) (args : List Term) :
    resolveFixed vbinds promFinal rem (.app fn args) =
      .app fn (args.map (resolveFixed vbinds promFinal rem)) := by
  cases rem <;> simp [resolveFixed, substKey, substKeyList_eq_map]

private theorem resolveFixed_fuel_irrel
    (vbinds : List (VarKey × Term)) (promFinal : List (Nat × Nat))
    (hAc : AcyclicVbinds vbinds) :
    ∀ (r1 r2 : Nat) (t : Term) (vis : List VarKey),
      vis.Nodup →
      (∀ x ∈ vis, x ∈ vbinds.map Prod.fst) →
      vbinds.length ≤ r1 + vis.length →
      vbinds.length ≤ r2 + vis.length →
      (∀ u, keyOccursIn u t = true → ∀ v ∈ vis, u ≠ v ∧ ¬ VarReach vbinds u v) →
      resolveFixed vbinds promFinal r1 t = resolveFixed vbinds promFinal r2 t := by
  intro r1
  induction r1 with
  | zero =>
      intro r2 t vis hnod hsub hlen1 _ hvis
      cases r2 with
      | zero => rfl
      | succ r2' =>
          unfold resolveFixed
          apply substKey_congr
          intro k hk
          cases hlk : lookupVar k vbinds with
          | none => cases k <;> simp [hlk]
          | some rhs =>
              have hkMem : k ∈ vbinds.map Prod.fst := lookupVar_mem_keys hlk
              have hkNotVis : k ∉ vis := fun hm => (hvis k hk k hm).1 rfl
              have hnod1 : (k :: vis).Nodup := List.nodup_cons.mpr ⟨hkNotVis, hnod⟩
              have hsub1 : ∀ x ∈ k :: vis, x ∈ vbinds.map Prod.fst := by
                intro x hx; simp only [List.mem_cons] at hx
                rcases hx with rfl | hx'
                · exact hkMem
                · exact hsub x hx'
              have hlen := list_nodup_subset_length (k :: vis) (vbinds.map Prod.fst) hnod1 hsub1
              simp only [List.length_cons, List.length_map] at hlen
              omega
  | succ r1' ih =>
      intro r2 t vis hnod hsub hlen1 hlen2 hvis
      cases r2 with
      | zero =>
          unfold resolveFixed
          apply substKey_congr
          intro k hk
          cases hlk : lookupVar k vbinds with
          | none => cases k <;> simp [hlk]
          | some rhs =>
              have hkMem : k ∈ vbinds.map Prod.fst := lookupVar_mem_keys hlk
              have hkNotVis : k ∉ vis := fun hm => (hvis k hk k hm).1 rfl
              have hnod1 : (k :: vis).Nodup := List.nodup_cons.mpr ⟨hkNotVis, hnod⟩
              have hsub1 : ∀ x ∈ k :: vis, x ∈ vbinds.map Prod.fst := by
                intro x hx; simp only [List.mem_cons] at hx
                rcases hx with rfl | hx'
                · exact hkMem
                · exact hsub x hx'
              have hlen := list_nodup_subset_length (k :: vis) (vbinds.map Prod.fst) hnod1 hsub1
              simp only [List.length_cons, List.length_map] at hlen
              omega
      | succ r2' =>
          unfold resolveFixed
          apply substKey_congr
          intro k hk
          cases hlk : lookupVar k vbinds with
          | none => rfl
          | some rhs =>
              dsimp only
              have hkMem : k ∈ vbinds.map Prod.fst := lookupVar_mem_keys hlk
              have hkNotVis : k ∉ vis := fun hm => (hvis k hk k hm).1 rfl
              have hnod1 : (k :: vis).Nodup := List.nodup_cons.mpr ⟨hkNotVis, hnod⟩
              have hsub1 : ∀ x ∈ k :: vis, x ∈ vbinds.map Prod.fst := by
                intro x hx; simp only [List.mem_cons] at hx
                rcases hx with rfl | hx'
                · exact hkMem
                · exact hsub x hx'
              have hvis1 : ∀ u, keyOccursIn u rhs = true → ∀ v ∈ k :: vis, u ≠ v ∧ ¬ VarReach vbinds u v := by
                intro u hu v hv
                have hstepKU : VarStep vbinds k u := ⟨rhs, hlk, hu⟩
                simp only [List.mem_cons] at hv
                rcases hv with rfl | hv'
                · constructor
                  · intro huk; subst huk; exact hAc _ (VarReach.single hstepKU)
                  · intro hR; exact hAc _ (VarReach.trans hstepKU hR)
                · have ⟨_, hnr⟩ := hvis k hk v hv'
                  constructor
                  · intro huv; subst huv; exact hnr (VarReach.single hstepKU)
                  · intro hR; exact hnr (VarReach.trans hstepKU hR)
              exact ih r2' rhs (k :: vis) hnod1 hsub1 (by simp; omega) (by simp; omega) hvis1

private theorem resolveFixed_fuel_irrel_top
    {vbinds : List (VarKey × Term)} {promFinal : List (Nat × Nat)}
    (hAc : AcyclicVbinds vbinds) {r1 r2 : Nat}
    (hr1 : vbinds.length ≤ r1) (hr2 : vbinds.length ≤ r2) (t : Term) :
    resolveFixed vbinds promFinal r1 t = resolveFixed vbinds promFinal r2 t :=
  resolveFixed_fuel_irrel vbinds promFinal hAc r1 r2 t []
    List.nodup_nil (fun _ h => by cases h) (by simpa using hr1) (by simpa using hr2)
    (fun _ _ _ h => by cases h)

private theorem substKey_resolveFixed
    {vbinds : List (VarKey × Term)} {promFinal : List (Nat × Nat)}
    (hAc : AcyclicVbinds vbinds) {rem0 : Nat} (hrem : vbinds.length ≤ rem0)
    (σ : VarKey → Term) (t : Term) :
    let ρ : VarKey → Term := fun k => substKey σ (resolveFixed vbinds promFinal (rem0 + 1) (keyToTerm k))
    substKey σ (resolveFixed vbinds promFinal rem0 t) = substKey ρ t := by
  intro ρ
  rw [resolveFixed_fuel_irrel_top hAc hrem (Nat.le_succ_of_le hrem) t]
  unfold resolveFixed
  rw [substKey_substKey]
  apply substKey_congr
  intro k _
  cases k <;> rfl

mutual
private theorem settleTermAux_step_term
    (nFrame : Nat) (finalEnv : Env) (derefPure : Term → Term) (σ1 : VarKey → Term)
    (hU : IsUnifierEnv finalEnv.vbinds σ1)
    (rem : Nat)
    (hBound : ∀ (k : VarKey) (rhs : Term) (vis : List VarKey) (prom : List (Nat × Nat)) (nv : Nat),
      vis.Nodup →
      (∀ x ∈ vis, x ∈ finalEnv.vbinds.map Prod.fst) →
      finalEnv.vbinds.length ≤ rem + vis.length →
      (∀ v ∈ vis, k ≠ v ∧ ¬ VarReach finalEnv.vbinds k v) →
      lookupVar k finalEnv.vbinds = some rhs →
      PromWF nFrame finalEnv.vbinds prom nv →
      ∃ rem', rem = rem' + 1 ∧
        let (t', (prom', nv')) := (settleTermAux finalEnv derefPure false rem' rhs).run (prom, nv)
        PromWF nFrame finalEnv.vbinds prom' nv' ∧
        nv ≤ nv' ∧
        PromExt prom prom' ∧
        termIsFirstOrder t' = true ∧
        varsInRange nv' t' = true ∧
        ResolvedVars nFrame finalEnv.vbinds t' ∧
        (∀ promFinal, PromExt prom' promFinal →
          substKey (σNext nFrame σ1 promFinal) t' = substKey (πFwd promFinal) (substKey σ1 rhs)) ∧
        (∀ promFinal, PromExt prom' promFinal →
          t' = resolveFixed finalEnv.vbinds promFinal rem' rhs)) :
    ∀ (t : Term) (vis : List VarKey) (prom : List (Nat × Nat)) (nv : Nat),
      vis.Nodup →
      (∀ x ∈ vis, x ∈ finalEnv.vbinds.map Prod.fst) →
      finalEnv.vbinds.length ≤ rem + vis.length →
      (∀ u, keyOccursIn u t = true → ∀ v ∈ vis, u ≠ v ∧ ¬ VarReach finalEnv.vbinds u v) →
      termIsFirstOrder t = true →
      varsInRange nFrame t = true →
      PromWF nFrame finalEnv.vbinds prom nv →
      let (t', (prom', nv')) := (settleTermAux finalEnv derefPure false rem t).run (prom, nv)
      PromWF nFrame finalEnv.vbinds prom' nv' ∧
      nv ≤ nv' ∧
      PromExt prom prom' ∧
      termIsFirstOrder t' = true ∧
      varsInRange nv' t' = true ∧
      ResolvedVars nFrame finalEnv.vbinds t' ∧
      (∀ promFinal, PromExt prom' promFinal →
        substKey (σNext nFrame σ1 promFinal) t' = substKey (πFwd promFinal) (substKey σ1 t)) ∧
      (∀ promFinal, PromExt prom' promFinal →
        t' = resolveFixed finalEnv.vbinds promFinal rem t)
  | .loc i, vis, prom, nv, hnod, hsub, hlen, hvis, _, _, hPWF => by
      unfold settleTermAux
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hlk : lookupVar (.vLocal i) finalEnv.vbinds with
      | some rhs =>
          have ⟨rem', hrem, hrec⟩ := hBound (.vLocal i) rhs vis prom nv hnod hsub hlen
            (hvis (.vLocal i) (by simp [keyOccursIn])) hlk hPWF
          subst hrem
          dsimp only
          refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, ?_, ?_⟩
          · intro promFinal hExt
            rw [hrec.2.2.2.2.2.2.1 promFinal hExt]
            simp only [substKey, hU.1 (.vLocal i) rhs hlk]
          · intro promFinal hExt
            rw [hrec.2.2.2.2.2.2.2 promFinal hExt]
            simp [resolveFixed, substKey, hlk]
      | none =>
          dsimp only [StateT.run, bind, StateT.bind, get, MonadState.get, getThe,
            MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set, pure, StateT.pure, Id.run]
          cases hfind : prom.find? (·.1 == i) with
          | some pw =>
              rcases pw with ⟨i0, w⟩
              have hi0 : i0 = i := by
                clear hPWF hvis hlk
                induction prom with
                | nil => simp [List.find?] at hfind
                | cons hd tl ihp =>
                    simp only [List.find?] at hfind
                    by_cases hc : (hd.1 == i) = true
                    · simp only [hc, Option.some.injEq] at hfind
                      subst hfind; exact eq_of_beq hc
                    · simp only [hc] at hfind
                      exact ihp hfind
              subst hi0
              dsimp only [StateT.pure]
              have ⟨hwGe, hwLt, _⟩ := hPWF.2.1 i0 w hfind
              refine ⟨hPWF, Nat.le_refl _, promExt_refl _, rfl, by simp [varsInRange, hwLt], ?_, ?_, ?_⟩
              · intro u hu
                simp only [keyOccursIn, beq_iff_eq] at hu; subst hu
                exact ⟨w, rfl, fun hlt => by omega⟩
              · intro promFinal hExt
                have hf2 := hExt i0 w hfind
                have hnotlt : ¬ (w < nFrame) := by omega
                simp only [substKey, σNext, hnotlt, ↓reduceIte, hU.2 (.vLocal i0) hlk, keyToTerm, πFwd, hf2]
              · intro promFinal hExt
                have hf2 := hExt i0 w hfind
                cases rem <;> simp [resolveFixed, substKey, hlk, hf2]
          | none =>
              dsimp only [StateT.bind, StateT.set, StateT.pure]
              have hPWF' : PromWF nFrame finalEnv.vbinds ((i, nv) :: prom) (nv + 1) := by
                refine ⟨by have := hPWF.1; omega, ?_, ?_⟩
                · intro j w hfj
                  simp only [List.find?] at hfj
                  by_cases hji : (i == j) = true
                  · simp only [hji, Option.some.injEq, Prod.mk.injEq] at hfj
                    have heq : i = j := eq_of_beq hji
                    rcases hfj with ⟨_, rfl⟩; subst heq
                    exact ⟨hPWF.1, by omega, hlk⟩
                  · have hjf : (i == j) = false := Bool.eq_false_iff.mpr hji
                    simp only [hjf] at hfj
                    have ⟨h1, h2, h3⟩ := hPWF.2.1 j w hfj
                    exact ⟨h1, by omega, h3⟩
                · intro p hp
                  simp only [List.mem_cons] at hp
                  rcases hp with rfl | hpm
                  · exact ⟨hPWF.1, by omega, hlk⟩
                  · have ⟨h1, h2, h3⟩ := hPWF.2.2 p hpm
                    exact ⟨h1, by omega, h3⟩
              have hExt0 : PromExt prom ((i, nv) :: prom) := by
                intro j w hfj
                have hne : (i == j) = false := by
                  apply Bool.eq_false_iff.mpr; intro heq
                  have : i = j := eq_of_beq heq; subst this
                  rw [hfind] at hfj; cases hfj
                simp [List.find?, hne, hfj]
              refine ⟨hPWF', by omega, hExt0, rfl, by simp [varsInRange], ?_, ?_, ?_⟩
              · intro u hu
                simp only [keyOccursIn, beq_iff_eq] at hu; subst hu
                exact ⟨nv, rfl, fun hlt => by have := hPWF.1; omega⟩
              · intro promFinal hExt
                have hf2 : promFinal.find? (·.1 == i) = some (i, nv) :=
                  hExt i nv (by simp [List.find?])
                have hnotlt : ¬ (nv < nFrame) := by have := hPWF.1; omega
                simp only [substKey, σNext, hnotlt, ↓reduceIte, hU.2 (.vLocal i) hlk, keyToTerm, πFwd, hf2]
              · intro promFinal hExt
                have hf2 : promFinal.find? (·.1 == i) = some (i, nv) :=
                  hExt i nv (by simp [List.find?])
                cases rem <;> simp [resolveFixed, substKey, hlk, hf2]
  | .var i, vis, prom, nv, hnod, hsub, hlen, hvis, _, htVR, hPWF => by
      have hilt : i < nFrame := by simp [varsInRange] at htVR; exact htVR
      unfold settleTermAux
      cases hlk : lookupVar (.vFrame i) finalEnv.vbinds with
      | some rhs =>
          have ⟨rem', hrem, hrec⟩ := hBound (.vFrame i) rhs vis prom nv hnod hsub hlen
            (hvis (.vFrame i) (by simp [keyOccursIn])) hlk hPWF
          subst hrem
          dsimp only
          refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, ?_, ?_⟩
          · intro promFinal hExt
            rw [hrec.2.2.2.2.2.2.1 promFinal hExt]
            simp only [substKey, hU.1 (.vFrame i) rhs hlk]
          · intro promFinal hExt
            rw [hrec.2.2.2.2.2.2.2 promFinal hExt]
            simp [resolveFixed, substKey, hlk]
      | none =>
          dsimp only [StateT.run, pure, StateT.pure, Id.run]
          have hlt' : i < nv := by have := hPWF.1; omega
          refine ⟨hPWF, Nat.le_refl _, promExt_refl _, rfl, by simp [varsInRange, hlt'], ?_, ?_, ?_⟩
          · intro u hu
            simp only [keyOccursIn, beq_iff_eq] at hu; subst hu
            exact ⟨i, rfl, fun _ => hlk⟩
          · intro promFinal _
            simp only [substKey, σNext, hilt, ↓reduceIte]
          · intro promFinal _
            cases rem <;> simp [resolveFixed, substKey, hlk]
  | .lam _, _, _, _, _, _, _, _, hfo, _, _ => by simp [termIsFirstOrder] at hfo
  | .app fn args, vis, prom, nv, hnod, hsub, hlen, hvis, hfo, htVR, hPWF => by
      by_cases hfn : fn = "@apply"
      · subst hfn; simp [termIsFirstOrder] at hfo
      · have hargsFO : termIsFirstOrderList args = true := termIsFirstOrder_app_args hfo
        have hfnNe : (fn == "@apply") = false := Bool.eq_false_iff.mpr fun h => hfn (eq_of_beq h)
        unfold settleTermAux
        simp only [Bool.not_false, Bool.true_and, hfnNe, Bool.false_eq_true, ↓reduceIte]
        have hrec := settleTermAux_step_list nFrame finalEnv derefPure σ1 hU rem hBound
          args vis prom nv hnod hsub hlen hvis hargsFO htVR hPWF
        dsimp only [StateT.run, bind, StateT.bind, pure, StateT.pure, Id.run] at hrec ⊢
        generalize hrun : settleTermListAux finalEnv derefPure false rem args (prom, nv) = res at hrec ⊢
        rcases res with ⟨args', prom', nv'⟩
        dsimp only at hrec ⊢
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_, hrec.2.2.2.2.1, ?_, ?_, ?_⟩
        · unfold termIsFirstOrder
          split
          · rename_i heq; cases heq; exact False.elim (hfn rfl)
          · rename_i heq; cases heq
          · rename_i heq; cases heq
          · rename_i heq; cases heq
          · rename_i heq; cases heq; exact hrec.2.2.2.1
          · rename_i _ _ _ _ hne; exact False.elim (hne fn args' rfl)
        · intro u hu
          simp only [keyOccursIn] at hu
          rcases keyOccursInList_exists args' hu with ⟨x, hx, hxu⟩
          exact hrec.2.2.2.2.2.1 x hx u hxu
        · intro promFinal hExt
          simp only [substKey, hrec.2.2.2.2.2.2.1 promFinal hExt]
        · intro promFinal hExt
          rw [resolveFixed_app, hrec.2.2.2.2.2.2.2 promFinal hExt]
  | .code _, _, prom, nv, _, _, _, _, _, _, hPWF => by
      unfold settleTermAux; dsimp only [StateT.run, pure, StateT.pure, Id.run]
      exact ⟨hPWF, Nat.le_refl _, promExt_refl _, rfl, rfl, (fun _ h => by simp [keyOccursIn] at h),
        (fun _ _ => rfl), fun _ _ => by cases rem <;> rfl⟩
  | .str _, _, prom, nv, _, _, _, _, _, _, hPWF => by
      unfold settleTermAux; dsimp only [StateT.run, pure, StateT.pure, Id.run]
      exact ⟨hPWF, Nat.le_refl _, promExt_refl _, rfl, rfl, (fun _ h => by simp [keyOccursIn] at h),
        (fun _ _ => rfl), fun _ _ => by cases rem <;> rfl⟩
  | .name _, _, prom, nv, _, _, _, _, _, _, hPWF => by
      unfold settleTermAux; dsimp only [StateT.run, pure, StateT.pure, Id.run]
      exact ⟨hPWF, Nat.le_refl _, promExt_refl _, rfl, rfl, (fun _ h => by simp [keyOccursIn] at h),
        (fun _ _ => rfl), fun _ _ => by cases rem <;> rfl⟩
  | .fresh _, _, _, _, _, _, _, _, hfo, _, _ => by simp [termIsFirstOrder] at hfo
  | .bvar _, _, _, _, _, _, _, _, hfo, _, _ => by simp [termIsFirstOrder] at hfo

private theorem settleTermAux_step_list
    (nFrame : Nat) (finalEnv : Env) (derefPure : Term → Term) (σ1 : VarKey → Term)
    (hU : IsUnifierEnv finalEnv.vbinds σ1)
    (rem : Nat)
    (hBound : ∀ (k : VarKey) (rhs : Term) (vis : List VarKey) (prom : List (Nat × Nat)) (nv : Nat),
      vis.Nodup →
      (∀ x ∈ vis, x ∈ finalEnv.vbinds.map Prod.fst) →
      finalEnv.vbinds.length ≤ rem + vis.length →
      (∀ v ∈ vis, k ≠ v ∧ ¬ VarReach finalEnv.vbinds k v) →
      lookupVar k finalEnv.vbinds = some rhs →
      PromWF nFrame finalEnv.vbinds prom nv →
      ∃ rem', rem = rem' + 1 ∧
        let (t', (prom', nv')) := (settleTermAux finalEnv derefPure false rem' rhs).run (prom, nv)
        PromWF nFrame finalEnv.vbinds prom' nv' ∧
        nv ≤ nv' ∧
        PromExt prom prom' ∧
        termIsFirstOrder t' = true ∧
        varsInRange nv' t' = true ∧
        ResolvedVars nFrame finalEnv.vbinds t' ∧
        (∀ promFinal, PromExt prom' promFinal →
          substKey (σNext nFrame σ1 promFinal) t' = substKey (πFwd promFinal) (substKey σ1 rhs)) ∧
        (∀ promFinal, PromExt prom' promFinal →
          t' = resolveFixed finalEnv.vbinds promFinal rem' rhs)) :
    ∀ (ts : List Term) (vis : List VarKey) (prom : List (Nat × Nat)) (nv : Nat),
      vis.Nodup →
      (∀ x ∈ vis, x ∈ finalEnv.vbinds.map Prod.fst) →
      finalEnv.vbinds.length ≤ rem + vis.length →
      (∀ u, keyOccursInList u ts = true → ∀ v ∈ vis, u ≠ v ∧ ¬ VarReach finalEnv.vbinds u v) →
      termIsFirstOrderList ts = true →
      varsInRangeList nFrame ts = true →
      PromWF nFrame finalEnv.vbinds prom nv →
      let (ts', (prom', nv')) := (settleTermListAux finalEnv derefPure false rem ts).run (prom, nv)
      PromWF nFrame finalEnv.vbinds prom' nv' ∧
      nv ≤ nv' ∧
      PromExt prom prom' ∧
      termIsFirstOrderList ts' = true ∧
      varsInRangeList nv' ts' = true ∧
      (∀ x ∈ ts', ResolvedVars nFrame finalEnv.vbinds x) ∧
      (∀ promFinal, PromExt prom' promFinal →
        substKeyList (σNext nFrame σ1 promFinal) ts' = substKeyList (πFwd promFinal) (substKeyList σ1 ts)) ∧
      (∀ promFinal, PromExt prom' promFinal →
        ts' = ts.map (resolveFixed finalEnv.vbinds promFinal rem))
  | [], _, prom, nv, _, _, _, _, _, _, hPWF => by
      unfold settleTermListAux; dsimp only [StateT.run, pure, StateT.pure, Id.run]
      exact ⟨hPWF, Nat.le_refl _, promExt_refl _, rfl, rfl, (fun _ h => by cases h),
        (fun _ _ => rfl), fun _ _ => rfl⟩
  | x :: xs, vis, prom, nv, hnod, hsub, hlen, hvis, hfo, htVR, hPWF => by
      simp only [termIsFirstOrderList, Bool.and_eq_true] at hfo
      simp only [varsInRangeList, Bool.and_eq_true] at htVR
      unfold settleTermListAux
      have h1 := settleTermAux_step_term nFrame finalEnv derefPure σ1 hU rem hBound
        x vis prom nv hnod hsub hlen
        (fun u hu => hvis u (by simp [keyOccursInList, hu])) hfo.1 htVR.1 hPWF
      dsimp only [StateT.run, bind, StateT.bind, pure, StateT.pure, Id.run] at h1 ⊢
      generalize hr1 : settleTermAux finalEnv derefPure false rem x (prom, nv) = res1 at h1 ⊢
      rcases res1 with ⟨x', prom1, nv1⟩
      dsimp only at h1 ⊢
      have h2 := settleTermAux_step_list nFrame finalEnv derefPure σ1 hU rem hBound
        xs vis prom1 nv1 hnod hsub hlen
        (fun u hu => hvis u (by simp [keyOccursInList, hu])) hfo.2 htVR.2 h1.1
      dsimp only [StateT.run] at h2
      generalize hr2 : settleTermListAux finalEnv derefPure false rem xs (prom1, nv1) = res2 at h2 ⊢
      rcases res2 with ⟨xs', prom2, nv2⟩
      dsimp only at h2 ⊢
      refine ⟨h2.1, Nat.le_trans h1.2.1 h2.2.1, promExt_trans h1.2.2.1 h2.2.2.1,
        by simp [termIsFirstOrderList, h1.2.2.2.1, h2.2.2.2.1],
        by simp [varsInRangeList, varsInRange_mono_term h2.2.1 x' h1.2.2.2.2.1, h2.2.2.2.2.1], ?_, ?_, ?_⟩
      · intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hyr
        · exact h1.2.2.2.2.2.1
        · exact h2.2.2.2.2.2.1 y hyr
      · intro promFinal hExt
        simp only [substKeyList, List.cons.injEq]
        exact ⟨h1.2.2.2.2.2.2.1 promFinal (promExt_trans h2.2.2.1 hExt),
               h2.2.2.2.2.2.2.1 promFinal hExt⟩
      · intro promFinal hExt
        simp only [List.map_cons, List.cons.injEq]
        exact ⟨h1.2.2.2.2.2.2.2 promFinal (promExt_trans h2.2.2.1 hExt),
               h2.2.2.2.2.2.2.2 promFinal hExt⟩
end

private theorem settleTermAux_fo_sound
    (nFrame : Nat) (finalEnv : Env) (derefPure : Term → Term) (σ1 : VarKey → Term)
    (hFO : EnvFO finalEnv.vbinds)
    (hVR : EnvVarsInRange nFrame finalEnv.vbinds)
    (hU : IsUnifierEnv finalEnv.vbinds σ1)
    (hAc : AcyclicVbinds finalEnv.vbinds) :
    ∀ (rem : Nat) (t : Term) (vis : List VarKey) (prom : List (Nat × Nat)) (nv : Nat),
      vis.Nodup →
      (∀ x ∈ vis, x ∈ finalEnv.vbinds.map Prod.fst) →
      finalEnv.vbinds.length ≤ rem + vis.length →
      (∀ u, keyOccursIn u t = true → ∀ v ∈ vis, u ≠ v ∧ ¬ VarReach finalEnv.vbinds u v) →
      termIsFirstOrder t = true →
      varsInRange nFrame t = true →
      PromWF nFrame finalEnv.vbinds prom nv →
      let (t', (prom', nv')) := (settleTermAux finalEnv derefPure false rem t).run (prom, nv)
      PromWF nFrame finalEnv.vbinds prom' nv' ∧
      nv ≤ nv' ∧
      PromExt prom prom' ∧
      termIsFirstOrder t' = true ∧
      varsInRange nv' t' = true ∧
      ResolvedVars nFrame finalEnv.vbinds t' ∧
      (∀ promFinal, PromExt prom' promFinal →
        substKey (σNext nFrame σ1 promFinal) t' = substKey (πFwd promFinal) (substKey σ1 t)) ∧
      (∀ promFinal, PromExt prom' promFinal →
        t' = resolveFixed finalEnv.vbinds promFinal rem t) := by
  intro rem
  induction rem with
  | zero =>
      apply settleTermAux_step_term nFrame finalEnv derefPure σ1 hU 0
      intro k rhs vis prom nv hnod hsub hlen hvis hlk _
      have hkMem : k ∈ finalEnv.vbinds.map Prod.fst := lookupVar_mem_keys hlk
      have hkNotVis : k ∉ vis := fun hm => (hvis k hm).1 rfl
      have hnod1 : (k :: vis).Nodup := List.nodup_cons.mpr ⟨hkNotVis, hnod⟩
      have hsub1 : ∀ x ∈ k :: vis, x ∈ finalEnv.vbinds.map Prod.fst := by
        intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact hkMem
        · exact hsub x hx'
      have hlen1 := list_nodup_subset_length (k :: vis) (finalEnv.vbinds.map Prod.fst) hnod1 hsub1
      simp only [List.length_cons, List.length_map] at hlen1
      omega
  | succ rem' ih =>
      apply settleTermAux_step_term nFrame finalEnv derefPure σ1 hU (rem' + 1)
      intro k rhs vis prom nv hnod hsub hlen hvis hlk hPWF
      have hkMem : k ∈ finalEnv.vbinds.map Prod.fst := lookupVar_mem_keys hlk
      have hkNotVis : k ∉ vis := fun hm => (hvis k hm).1 rfl
      have hnod1 : (k :: vis).Nodup := List.nodup_cons.mpr ⟨hkNotVis, hnod⟩
      have hsub1 : ∀ x ∈ k :: vis, x ∈ finalEnv.vbinds.map Prod.fst := by
        intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact hkMem
        · exact hsub x hx'
      have hvis1 : ∀ u, keyOccursIn u rhs = true → ∀ v ∈ k :: vis, u ≠ v ∧ ¬ VarReach finalEnv.vbinds u v := by
        intro u hu v hv
        have hstepKU : VarStep finalEnv.vbinds k u := ⟨rhs, hlk, hu⟩
        simp only [List.mem_cons] at hv
        rcases hv with rfl | hv'
        · constructor
          · intro huk; subst huk; exact hAc _ (VarReach.single hstepKU)
          · intro hR; exact hAc _ (VarReach.trans hstepKU hR)
        · have ⟨_, hnr⟩ := hvis v hv'
          constructor
          · intro huv; subst huv; exact hnr (VarReach.single hstepKU)
          · intro hR; exact hnr (VarReach.trans hstepKU hR)
      exact ⟨rem', rfl, ih rhs (k :: vis) prom nv hnod1 hsub1 (by simp; omega) hvis1
        (hFO k rhs hlk) (hVR k rhs hlk) hPWF⟩

private theorem settleTerm_fo_sound
    {nFrame : Nat} {finalEnv : Env} {derefPure : Term → Term} {σ1 : VarKey → Term}
    (hFO : EnvFO finalEnv.vbinds)
    (hVR : EnvVarsInRange nFrame finalEnv.vbinds)
    (hU : IsUnifierEnv finalEnv.vbinds σ1)
    (hAc : AcyclicVbinds finalEnv.vbinds)
    {t : Term} {prom : List (Nat × Nat)} {nv : Nat}
    (htFO : termIsFirstOrder t = true) (htVR : varsInRange nFrame t = true)
    (hPWF : PromWF nFrame finalEnv.vbinds prom nv) :
    let (t', (prom', nv')) := (settleTerm finalEnv derefPure false t).run (prom, nv)
    PromWF nFrame finalEnv.vbinds prom' nv' ∧
    nv ≤ nv' ∧
    PromExt prom prom' ∧
    termIsFirstOrder t' = true ∧
    varsInRange nv' t' = true ∧
    ResolvedVars nFrame finalEnv.vbinds t' ∧
    (∀ promFinal, PromExt prom' promFinal →
      substKey (σNext nFrame σ1 promFinal) t' = substKey (πFwd promFinal) (substKey σ1 t)) ∧
    (∀ promFinal, PromExt prom' promFinal →
      t' = resolveFixed finalEnv.vbinds promFinal (Nat.max defaultEvalFuel finalEnv.vbinds.length) t) :=
  settleTermAux_fo_sound nFrame finalEnv derefPure σ1 hFO hVR hU hAc
    (Nat.max defaultEvalFuel finalEnv.vbinds.length) t [] prom nv
    List.nodup_nil (fun _ h => by cases h) (by simp [Nat.le_max_right])
    (fun _ _ _ h => by cases h) htFO htVR hPWF

mutual
private theorem settleMono_step_term (finalEnv : Env) (derefPure : Term → Term) (rem : Nat)
    (hRec : ∀ (rem' : Nat), rem = rem' + 1 → ∀ (t0 : Term) (prom : List (Nat × Nat)) (nv : Nat),
      let (_, (prom', nv')) := (settleTermAux finalEnv derefPure false rem' t0).run (prom, nv)
      nv ≤ nv' ∧ PromExt prom prom') :
    ∀ (t0 : Term) (prom : List (Nat × Nat)) (nv : Nat),
      let (_, (prom', nv')) := (settleTermAux finalEnv derefPure false rem t0).run (prom, nv)
      nv ≤ nv' ∧ PromExt prom prom'
  | .loc i, prom, nv => by
      unfold settleTermAux; simp only [Bool.false_eq_true, ↓reduceIte]
      cases lookupVar (.vLocal i) finalEnv.vbinds with
      | some rhs =>
          cases rem with
          | zero => dsimp only [StateT.run, pure, StateT.pure, Id.run]; exact ⟨Nat.le_refl _, promExt_refl _⟩
          | succ rem' => exact hRec rem' rfl rhs prom nv
      | none =>
          dsimp only [StateT.run, bind, StateT.bind, get, MonadState.get, getThe,
            MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set, pure, StateT.pure, Id.run]
          cases hf : prom.find? (·.1 == i) with
          | some _ => dsimp only [StateT.pure]; exact ⟨Nat.le_refl _, promExt_refl _⟩
          | none =>
              dsimp only [StateT.bind, StateT.set, StateT.pure]
              refine ⟨by omega, fun j w hfj => ?_⟩
              have hne : (i == j) = false := by
                apply Bool.eq_false_iff.mpr; intro h; have : i = j := eq_of_beq h; subst this
                rw [hf] at hfj; cases hfj
              simp [List.find?, hne, hfj]
  | .var i, prom, nv => by
      unfold settleTermAux
      cases lookupVar (.vFrame i) finalEnv.vbinds with
      | some rhs =>
          cases rem with
          | zero => dsimp only [StateT.run, pure, StateT.pure, Id.run]; exact ⟨Nat.le_refl _, promExt_refl _⟩
          | succ rem' => exact hRec rem' rfl rhs prom nv
      | none => dsimp only [StateT.run, pure, StateT.pure, Id.run]; exact ⟨Nat.le_refl _, promExt_refl _⟩
  | .lam b, prom, nv => by
      unfold settleTermAux
      have hm := settleMono_step_term finalEnv derefPure rem hRec b prom nv
      dsimp only [StateT.run, bind, StateT.bind, pure, StateT.pure, Id.run] at hm ⊢
      exact hm
  | .app fn args, prom, nv => by
      unfold settleTermAux
      by_cases hcond : (!false && fn == "@apply") = true
      · simp only [hcond, ↓reduceIte]
        cases args with
        | nil => dsimp only [StateT.run, pure, StateT.pure, Id.run]; exact ⟨Nat.le_refl _, promExt_refl _⟩
        | cons f0 rest =>
            cases hdp : derefPure f0 with
            | lam b =>
                simp only [hdp]
                cases rem with
                | zero => dsimp only [StateT.run, pure, StateT.pure, Id.run]; exact ⟨Nat.le_refl _, promExt_refl _⟩
                | succ rem' => exact hRec rem' rfl (betaApply (.lam b) rest) prom nv
            | _ =>
                simp only [hdp]
                have hm := settleMono_step_list finalEnv derefPure rem hRec (f0 :: rest) prom nv
                dsimp only [StateT.run, bind, StateT.bind, pure, StateT.pure, Id.run] at hm ⊢
                generalize hrl : settleTermListAux finalEnv derefPure false rem (f0 :: rest) (prom, nv) = res at hm ⊢
                rcases res with ⟨args', p', nv'⟩
                dsimp only at hm ⊢
                cases args' with
                | nil => exact hm
                | cons a as => cases a <;> exact hm
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        have hm := settleMono_step_list finalEnv derefPure rem hRec args prom nv
        dsimp only [StateT.run, bind, StateT.bind, pure, StateT.pure, Id.run] at hm ⊢
        generalize hrl : settleTermListAux finalEnv derefPure false rem args (prom, nv) = res at hm ⊢
        rcases res with ⟨args', p', nv'⟩
        dsimp only at hm ⊢
        by_cases hfn : (fn == "@apply") = true
        · simp only [hfn, ↓reduceIte]
          cases args' with
          | nil => exact hm
          | cons a as => cases a <;> exact hm
        · simp only [hfn, Bool.false_eq_true, ↓reduceIte]; exact hm
  | .code _, _, _ | .str _, _, _ | .name _, _, _ | .fresh _, _, _ | .bvar _, _, _ => by
      unfold settleTermAux; dsimp only [StateT.run, pure, StateT.pure, Id.run]
      exact ⟨Nat.le_refl _, promExt_refl _⟩

private theorem settleMono_step_list (finalEnv : Env) (derefPure : Term → Term) (rem : Nat)
    (hRec : ∀ (rem' : Nat), rem = rem' + 1 → ∀ (t0 : Term) (prom : List (Nat × Nat)) (nv : Nat),
      let (_, (prom', nv')) := (settleTermAux finalEnv derefPure false rem' t0).run (prom, nv)
      nv ≤ nv' ∧ PromExt prom prom') :
    ∀ (ts0 : List Term) (prom : List (Nat × Nat)) (nv : Nat),
      let (_, (prom', nv')) := (settleTermListAux finalEnv derefPure false rem ts0).run (prom, nv)
      nv ≤ nv' ∧ PromExt prom prom'
  | [], _, _ => by
      unfold settleTermListAux; dsimp only [StateT.run, pure, StateT.pure, Id.run]
      exact ⟨Nat.le_refl _, promExt_refl _⟩
  | x :: xs, prom, nv => by
      unfold settleTermListAux
      have h1 := settleMono_step_term finalEnv derefPure rem hRec x prom nv
      dsimp only [StateT.run, bind, StateT.bind, pure, StateT.pure, Id.run] at h1 ⊢
      generalize hr1 : settleTermAux finalEnv derefPure false rem x (prom, nv) = r1 at h1 ⊢
      rcases r1 with ⟨_, p1, nv1⟩
      dsimp only at h1 ⊢
      have h2 := settleMono_step_list finalEnv derefPure rem hRec xs p1 nv1
      dsimp only [StateT.run] at h2
      generalize hr2 : settleTermListAux finalEnv derefPure false rem xs (p1, nv1) = r2 at h2 ⊢
      rcases r2 with ⟨_, p2, nv2⟩
      exact ⟨Nat.le_trans h1.1 h2.1, promExt_trans h1.2 h2.2⟩
end

private theorem settleTermAux_mono (finalEnv : Env) (derefPure : Term → Term) :
    ∀ (rem : Nat) (t0 : Term) (prom : List (Nat × Nat)) (nv : Nat),
      let (_, (prom', nv')) := (settleTermAux finalEnv derefPure false rem t0).run (prom, nv)
      nv ≤ nv' ∧ PromExt prom prom'
  | 0 => settleMono_step_term finalEnv derefPure 0 (fun _ h => by cases h)
  | rem' + 1 => settleMono_step_term finalEnv derefPure (rem' + 1) (fun r hr => by
      cases hr; exact settleTermAux_mono finalEnv derefPure rem')

private theorem list_nodup_range_aux (n start : Nat) :
    ((List.range n).map (· + start)).Nodup := by
  induction n generalizing start with
  | zero => simp
  | succ k ih =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      apply List.nodup_cons.mpr
      constructor
      · intro hm
        rcases List.mem_map.mp hm with ⟨x, _, hx⟩
        dsimp only [Function.comp] at hx; omega
      · have heq : ((fun x => x + start) ∘ Nat.succ) = (fun x => x + (start + 1)) := by
          funext x; dsimp only [Function.comp]; omega
        rw [heq]; exact ih (start + 1)

private theorem list_nodup_range (n : Nat) : (List.range n).Nodup := by
  have := list_nodup_range_aux n 0
  simpa using this

private theorem list_nodup_append {α : Type} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hdisj : ∀ a ∈ xs, a ∉ ys) :
    (xs ++ ys).Nodup := by
  induction xs with
  | nil => simpa using hy
  | cons x rest ih =>
      have hxc := List.nodup_cons.mp hx
      simp only [List.cons_append, List.nodup_cons]
      refine ⟨fun hm => ?_, ih hxc.2 (fun a ha => hdisj a (by simp [ha]))⟩
      rcases List.mem_append.mp hm with h1 | h2
      · exact hxc.1 h1
      · exact hdisj x (by simp) h2

private theorem list_nodup_filter {α : Type} (p : α → Bool) {xs : List α} (h : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      have hxc := List.nodup_cons.mp h
      simp only [List.filter_cons]
      cases p x with
      | false => exact ih hxc.2
      | true =>
          apply List.nodup_cons.mpr
          exact ⟨fun hm => hxc.1 (List.mem_filter.mp hm).1, ih hxc.2⟩

private theorem list_nodup_reverse {α : Type} {xs : List α} (h : xs.Nodup) :
    xs.reverse.Nodup := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      have hxc := List.nodup_cons.mp h
      rw [List.reverse_cons]
      apply list_nodup_append (ih hxc.2) (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)
      intro a ha hm
      simp only [List.mem_singleton] at hm; subst hm
      exact hxc.1 (List.mem_reverse.mp ha)

private theorem filterMap_id_eq_nil : ∀ (ms : List MakeSpec),
    (∀ x ∈ ms, x.id = none) → ms.filterMap (·.id) = []
  | [], _ => rfl
  | y :: ys, hall => by
      simp [hall y (by simp),
        filterMap_id_eq_nil ys (fun z hz => hall z (by simp [hz]))]

private theorem forIn_apart_mono
    (settleF : Term → StateM (List (Nat × Nat) × Nat) Term)
    (hMono : ∀ (t : Term) (prom : List (Nat × Nat)) (nv : Nat),
      let (_, (prom', nv')) := (settleF t).run (prom, nv)
      nv ≤ nv' ∧ PromExt prom prom')
    (aps : List (Term × Term)) :
    ∀ (acc : List (Term × Term)) (prom : List (Nat × Nat)) (nv : Nat),
      let (_, (prom', nv')) :=
        (ForIn.forIn (m := StateM (List (Nat × Nat) × Nat)) aps acc fun (p : Term × Term) settledApart => do
          let l' ← settleF p.1
          let r' ← settleF p.2
          if (hasVar l' || hasVar r') && !structurallyApart l' r' then
            pure (ForInStep.yield (settledApart ++ [(l', r')]))
          else pure (ForInStep.yield settledApart)).run (prom, nv)
      nv ≤ nv' ∧ PromExt prom prom' := by
  induction aps with
  | nil =>
      intro acc prom nv
      rw [list_forIn_stateM_nil]
      exact ⟨Nat.le_refl _, promExt_refl _⟩
  | cons p rest ih =>
      intro acc prom nv
      rw [list_forIn_stateM_cons]
      have h1 := hMono p.1 prom nv
      dsimp only [StateT.run, bind, StateT.bind, pure, StateT.pure] at h1 ⊢
      generalize hr1 : settleF p.1 (prom, nv) = r1 at h1 ⊢
      rcases r1 with ⟨l', p1, nv1⟩
      dsimp only at h1 ⊢
      have h2 := hMono p.2 p1 nv1
      dsimp only [StateT.run] at h2
      generalize hr2 : settleF p.2 (p1, nv1) = r2 at h2 ⊢
      rcases r2 with ⟨r', p2, nv2⟩
      dsimp only at h2 ⊢
      by_cases hcond : ((hasVar l' || hasVar r') && !structurallyApart l' r') = true
      · simp only [hcond, ↓reduceIte]
        have h3 := ih (acc ++ [(l', r')]) p2 nv2
        exact ⟨Nat.le_trans h1.1 (Nat.le_trans h2.1 h3.1), promExt_trans h1.2 (promExt_trans h2.2 h3.2)⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        have h3 := ih acc p2 nv2
        exact ⟨Nat.le_trans h1.1 (Nat.le_trans h2.1 h3.1), promExt_trans h1.2 (promExt_trans h2.2 h3.2)⟩

private theorem lookupVar_map_frame_exists {bs : List (Nat × Term)} {k : VarKey} {rhs : Term}
    (hlk : lookupVar k (bs.map fun (v, t) => (.vFrame v, t)) = some rhs) :
    ∃ v, k = .vFrame v ∧ (v, rhs) ∈ bs := by
  induction bs with
  | nil => simp [lookupVar] at hlk
  | cons p rest ih =>
      rcases p with ⟨v, t⟩; simp only [List.map_cons, lookupVar] at hlk
      by_cases h : (k == .vFrame v) = true
      · simp only [h, ↓reduceIte, Option.some.injEq] at hlk
        exact ⟨v, eq_of_beq h, by subst hlk; simp⟩
      · simp only [h, Bool.false_eq_true, ↓reduceIte] at hlk
        rcases ih hlk with ⟨w, rfl, hw⟩
        exact ⟨w, rfl, by simp [hw]⟩

private theorem open_makes_fo {st : State} {f : Firing} {bn : Nat}
    (ms : List MakeSpec)
    (hfo : ∀ m ∈ ms, m.schemaLocals = 0 ∧ termIsOpenableFO m.label = true)
    {oms : List MakeSpec}
    (hopen : (ms.mapM fun (m : MakeSpec) => do
      let lim := if m.schemaLocals > 0 then m.schemaLocals else f.locals
      pure { m with label := ← openTerm st f bn lim m.label }) = some oms) :
    oms.map (·.id) = ms.map (·.id) ∧
    oms.filterMap (·.id) = ms.filterMap (·.id) ∧
    (NoExplicitAfterAuto ms → NoExplicitAfterAuto oms) ∧
    (∀ m ∈ oms, m.schemaLocals = 0 ∧ termIsFirstOrder m.label = true ∧ varsInRange st.nvars m.label = true) := by
  induction ms generalizing oms with
  | nil =>
      simp only [List.mapM_nil, pure, Option.some.injEq] at hopen
      subst hopen
      exact ⟨rfl, rfl, fun _ => .nil, fun _ h => by cases h⟩
  | cons m rest ih =>
      have hm := hfo m (by simp)
      rw [List.mapM_cons] at hopen
      dsimp only at hopen
      have hbind : (do
          let __do_lift ← openTerm st f bn (if m.schemaLocals > 0 then m.schemaLocals else f.locals) m.label
          pure { m with label := __do_lift } : Option MakeSpec) =
          (openTerm st f bn (if m.schemaLocals > 0 then m.schemaLocals else f.locals) m.label).map
            (fun l => { m with label := l }) := by
        cases openTerm st f bn (if m.schemaLocals > 0 then m.schemaLocals else f.locals) m.label <;> rfl
      rw [hbind] at hopen
      cases hl : openTerm st f bn (if m.schemaLocals > 0 then m.schemaLocals else f.locals) m.label with
      | none => rw [hl] at hopen; cases hopen
      | some lbl' =>
          rw [hl] at hopen
          cases hr : rest.mapM (fun (m : MakeSpec) => do
              let lim := if m.schemaLocals > 0 then m.schemaLocals else f.locals
              pure { m with label := ← openTerm st f bn lim m.label }) with
          | none => rw [hr] at hopen; cases hopen
          | some oms' =>
              rw [hr] at hopen
              simp only [Option.map_some, bind, Option.bind, pure, Option.some.injEq] at hopen
              subst hopen
              have ⟨h1, h2⟩ := openTerm_openableFO st f bn _ m.label lbl' hm.2 hl
              have ⟨hmap, hfm, hnea, hall⟩ := ih (fun x hx => hfo x (by simp [hx])) hr
              refine ⟨by simp [hmap], by simp [List.filterMap_cons, hfm], ?_, ?_⟩
              · intro hno
                cases hno with
                | consSome his htail => exact .consSome his (hnea htail)
                | consNone hallNone =>
                    apply NoExplicitAfterAuto.consNone
                    intro x hx
                    simp only [List.mem_cons] at hx
                    rcases hx with rfl | hx'
                    · exact hallNone m (by simp)
                    · -- Every element of oms' came from rest, whose ids are none
                      have hfmNil : rest.filterMap (·.id) = [] :=
                        filterMap_id_eq_nil rest (fun y hy => hallNone y (by simp [hy]))
                      rw [hfmNil] at hfm
                      cases hxi : x.id with
                      | none => rfl
                      | some eid =>
                          have : eid ∈ oms'.filterMap (·.id) :=
                            List.mem_filterMap.mpr ⟨x, hx', hxi⟩
                          rw [hfm] at this; cases this
              · intro x hx
                simp only [List.mem_cons] at hx
                rcases hx with rfl | hx'
                · exact ⟨hm.1, h1, h2⟩
                · exact hall x hx'

private theorem open_pairs_fo {st : State} {f : Firing} {bn ml : Nat}
    (ps : List (Term × Term))
    (hfo : ∀ p ∈ ps, termIsOpenableFO p.1 = true ∧ termIsOpenableFO p.2 = true)
    {ops : List (Term × Term)}
    (hopen : (ps.mapM fun ((a, b) : Term × Term) => do
      pure (← openTerm st f bn ml a, ← openTerm st f bn ml b)) = some ops) :
    ∀ p ∈ ops, termIsFirstOrder p.1 = true ∧ termIsFirstOrder p.2 = true ∧
      varsInRange st.nvars p.1 = true ∧ varsInRange st.nvars p.2 = true := by
  induction ps generalizing ops with
  | nil => simp only [List.mapM_nil, pure, Option.some.injEq] at hopen; subst hopen; intro _ h; cases h
  | cons p rest ih =>
      rcases p with ⟨a, b⟩
      have hab := hfo (a, b) (by simp)
      rw [List.mapM_cons] at hopen; dsimp only at hopen
      cases ha : openTerm st f bn ml a with
      | none =>
          have : (do pure (← openTerm st f bn ml a, ← openTerm st f bn ml b) : Option (Term × Term)) = none := by
            simp [ha]
          rw [this] at hopen; cases hopen
      | some a' =>
          cases hb : openTerm st f bn ml b with
          | none =>
              have : (do pure (← openTerm st f bn ml a, ← openTerm st f bn ml b) : Option (Term × Term)) = none := by
                simp [ha, hb]
              rw [this] at hopen; cases hopen
          | some b' =>
              have hpair : (do pure (← openTerm st f bn ml a, ← openTerm st f bn ml b) : Option (Term × Term)) = some (a', b') := by
                simp [ha, hb]
              rw [hpair] at hopen
              cases hr : rest.mapM (fun ((a, b) : Term × Term) => do
                  pure (← openTerm st f bn ml a, ← openTerm st f bn ml b)) with
              | none => rw [hr] at hopen; cases hopen
              | some ops' =>
                  rw [hr] at hopen
                  simp only [bind, Option.bind, pure, Option.some.injEq] at hopen
                  subst hopen
                  have ⟨ha1, ha2⟩ := openTerm_openableFO st f bn ml a a' hab.1 ha
                  have ⟨hb1, hb2⟩ := openTerm_openableFO st f bn ml b b' hab.2 hb
                  intro q hq
                  simp only [List.mem_cons] at hq
                  rcases hq with rfl | hqr
                  · exact ⟨ha1, hb1, ha2, hb2⟩
                  · exact ih (fun x hx => hfo x (by simp [hx])) hr q hqr

private theorem open_occ_pairs_fo {st : State} {f : Firing} {bn ml : Nat}
    (ps : List (Term × OccId))
    (hfo : ∀ p ∈ ps, termIsOpenableFO p.1 = true)
    {ops : List (Term × OccId)}
    (hopen : (ps.mapM fun ((p, id) : Term × OccId) => do
      pure (← openTerm st f bn ml p, id)) = some ops) :
    ops.map Prod.snd = ps.map Prod.snd ∧
    (∀ p ∈ ops, termIsFirstOrder p.1 = true ∧ varsInRange st.nvars p.1 = true) := by
  induction ps generalizing ops with
  | nil => simp only [List.mapM_nil, pure, Option.some.injEq] at hopen; subst hopen; exact ⟨rfl, fun _ h => by cases h⟩
  | cons p rest ih =>
      rcases p with ⟨pat, id⟩
      have hp := hfo (pat, id) (by simp)
      rw [List.mapM_cons] at hopen; dsimp only at hopen
      have hpair : (do pure (← openTerm st f bn ml pat, id) : Option (Term × OccId)) =
          (openTerm st f bn ml pat).map (·, id) := by
        cases openTerm st f bn ml pat <;> rfl
      rw [hpair] at hopen
      cases ha : openTerm st f bn ml pat with
      | none => rw [ha] at hopen; cases hopen
      | some pat' =>
          rw [ha] at hopen
          cases hr : rest.mapM (fun ((p, id) : Term × OccId) => do pure (← openTerm st f bn ml p, id)) with
          | none => rw [hr] at hopen; cases hopen
          | some ops' =>
              rw [hr] at hopen
              simp only [Option.map_some, bind, Option.bind, pure, Option.some.injEq] at hopen
              subst hopen
              have ⟨h1, h2⟩ := openTerm_openableFO st f bn ml pat pat' hp ha
              have ⟨hsnd, hall⟩ := ih (fun x hx => hfo x (by simp [hx])) hr
              refine ⟨by simp [hsnd], ?_⟩
              intro q hq
              simp only [List.mem_cons] at hq
              rcases hq with rfl | hqr
              · exact ⟨h1, h2⟩
              · exact hall q hqr

/-- Pure prediction of the occurrence IDs minted by `Core.fire` for a list of `MakeSpec`s,
    computed strictly from `(st.nextId, st.born, f.makes)` without invoking `fire`. -/
def computeMadeIds (nid : OccId) (brn : List OccId) (ms : List MakeSpec) : List OccId :=
  let reserved := ms.filterMap (·.id)
  (ms.foldl (fun (mids, nid, brn) m =>
    let id := match m.id with | some eid => eid | none => freshAutoId (reserved ++ brn) nid
    let nid' := if id ≥ nid then id + 1 else nid
    (id :: mids, nid', id :: brn)) ([], nid, brn)).1.reverse

private theorem foldl_make_occs_ids_eq (reserved : List OccId) :
    ∀ (ms : List MakeSpec) (os : List OccEntry) (mids : List OccId) (nid : OccId) (brn : List OccId),
      os.map (·.id) = mids →
      let fl := ms.foldl (fun (os, mids, nid, brn) m =>
        let id := match m.id with | some eid => eid | none => freshAutoId (reserved ++ brn) nid
        let nid' := if id ≥ nid then id + 1 else nid
        let entry : OccEntry := { id, space := m.space, label := m.label, schemaLocals := m.schemaLocals }
        (entry :: os, id :: mids, nid', id :: brn)) (os, mids, nid, brn)
      fl.1.map (·.id) = fl.2.1
  | [], _, _, _, _, h => h
  | m :: rest, os, mids, nid, brn, h => by
      simp only [List.foldl_cons]
      exact foldl_make_occs_ids_eq reserved rest _ _ _ _ (by simp [h])

private theorem foldl_make_ids_only (reserved : List OccId) :
    ∀ (ms1 ms2 : List MakeSpec) (os : List OccEntry) (mids : List OccId) (nid : OccId) (brn : List OccId),
      ms1.map (·.id) = ms2.map (·.id) →
      (ms1.foldl (fun (os, mids, nid, brn) m =>
        let id := match m.id with | some eid => eid | none => freshAutoId (reserved ++ brn) nid
        let nid' := if id ≥ nid then id + 1 else nid
        let entry : OccEntry := { id, space := m.space, label := m.label, schemaLocals := m.schemaLocals }
        (entry :: os, id :: mids, nid', id :: brn)) (os, mids, nid, brn)).2 =
      ms2.foldl (fun (mids, nid, brn) m =>
        let id := match m.id with | some eid => eid | none => freshAutoId (reserved ++ brn) nid
        let nid' := if id ≥ nid then id + 1 else nid
        (id :: mids, nid', id :: brn)) (mids, nid, brn)
  | [], [], _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _, h => by cases h
  | [], _ :: _, _, _, _, _, h => by cases h
  | m1 :: r1, m2 :: r2, os, mids, nid, brn, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.foldl_cons, h.1]
      exact foldl_make_ids_only reserved r1 r2 _ _ _ _ h.2

private theorem filterMap_length_eq_implies_isSome {α β : Type} (g : α → Option β) :
    ∀ (xs : List α), (xs.filterMap g).length = xs.length → ∀ x ∈ xs, (g x).isSome = true
  | [], _, _, h => by cases h
  | a :: rest, hlen, x, hx => by
      cases hga : g a with
      | none =>
          simp only [List.filterMap_cons, hga, List.length_cons] at hlen
          have hle := List.length_filterMap_le g rest
          omega
      | some b =>
          simp only [List.filterMap_cons, hga, List.length_cons, Nat.add_right_cancel_iff] at hlen
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hr
          · simp [hga]
          · exact filterMap_length_eq_implies_isSome g rest hlen x hr

/-- Full refinement specification of an admitted first-order `Core.fire` step:
    inductive well-formedness, occurrence-commit enabling and exact post-step occurrence
    set, deterministic made-ID prediction, and arbitrary-model equational pullback. -/
structure FireStepSpec (st : State) (f : Firing) (res : StepResult) : Prop where
  wf : ReachableStateWF res.nextState
  takesPresent : ∀ id ∈ f.takes.map Prod.snd, id ∈ st.occs.map (·.id)
  readsPresent : ∀ id ∈ f.reads.map Prod.snd, id ∈ st.occs.map (·.id)
  takeReadDisj : ∀ id ∈ f.takes.map Prod.snd, id ∉ f.reads.map Prod.snd
  madeIdsEq : res.madeIds = computeMadeIds st.nextId st.born f.makes
  madeFresh : ∀ id ∈ computeMadeIds st.nextId st.born f.makes, id ∉ st.occs.map (·.id)
  occsMemIff : ∀ id : OccId, id ∈ res.nextState.occs.map (·.id) ↔
    (id ∈ st.occs.map (·.id) ∧ id ∉ f.takes.map Prod.snd) ∨
    id ∈ computeMadeIds st.nextId st.born f.makes
  modelsPullback : ∀ σ : VarKey → Term,
    (∀ v rhs, (v, rhs) ∈ res.nextState.binds → σ (.vFrame v) = substKey σ rhs) →
    (∀ v rhs, (v, rhs) ∈ st.binds → σ (.vFrame v) = substKey σ rhs)

/-- **Theorem 5c (Full Refinement & Inductive Preservation of `ReachableStateWF` under `Core.fire`):**
    If a first-order firing `f` of a well-formed store is admitted by
    `Core.fire st f = .admitted res`, then `FireStepSpec st f res` holds:
    `res.nextState` satisfies `ReachableStateWF`, the occurrence commit is enabled and exact,
    and every post-step model of `res.nextState.binds` pulls back to a model of `st.binds`. -/
theorem reachableStateWF_fire_spec_unrestricted {st : State} {f : Firing} {res : StepResult}
    (hWF : ReachableStateWF st)
    (hFiringFO : FiringOpenFO f)
    (hfire : fire st f = .admitted res) :
    FireStepSpec st f res := by
  rcases hWF with ⟨⟨hBindsNod, hBindsRange, hOccsVR, hOccsNod, ⟨σ0, hU0⟩⟩, hAc0, hBornCov, ⟨hBindsFO, hOccsFO⟩⟩
  rcases hFiringFO with ⟨hTakesFO, hReadsFO, hMakesFO, hTellsFO⟩
  let reserved := f.makes.filterMap (·.id)
  unfold fire stepDecide at hfire
  dsimp only at hfire
  by_cases hbad : (hasDupNat (f.takes.map Prod.snd) || (f.takes.map Prod.snd).any (· == 0) ||
      hasDupNat (f.makes.filterMap (·.id)) || (f.makes.filterMap (·.id)).any (· == 0)) = true
  · simp only [hbad, ↓reduceIte] at hfire; cases hfire
  · have hExpNod0 : (f.makes.filterMap (·.id)).Nodup := by
      apply hasDupNat_false_nodup
      apply Bool.eq_false_iff.mpr; intro hd; exact hbad (by simp [hd])
    simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hfire
    cases hopen : (do
      let otakes ← f.takes.mapM fun ((p, id) : Term × OccId) => do pure (← openTerm st f st.nnames f.locals p, id)
      let oreads ← f.reads.mapM fun ((p, id) : Term × OccId) => do pure (← openTerm st f st.nnames f.locals p, id)
      let omakes ← f.makes.mapM fun (m : MakeSpec) => do
        let lim := if m.schemaLocals > 0 then m.schemaLocals else f.locals
        pure { m with label := ← openTerm st f st.nnames lim m.label }
      let otells ← f.tells.mapM fun ((a, b) : Term × Term) => do pure (← openTerm st f st.nnames f.locals a, ← openTerm st f st.nnames f.locals b)
      let oapart ← f.apart.mapM fun ((a, b) : Term × Term) => do pure (← openTerm st f st.nnames f.locals a, ← openTerm st f st.nnames f.locals b)
      let ochecks ← f.checks.mapM (openCheck st f st.nnames)
      pure (otakes, oreads, omakes, otells, oapart, ochecks) : Option _) with
    | none => rw [hopen] at hfire; cases hfire
    | some tup =>
        rcases tup with ⟨otakes, oreads, omakes, otells, oapart, ochecks⟩
        rw [hopen] at hfire; dsimp only at hfire
        have ⟨ot1, hot1, h2⟩ := option_bind_eq_some hopen
        have ⟨or1, hor1, h3⟩ := option_bind_eq_some h2
        have ⟨om1, hom1, h4⟩ := option_bind_eq_some h3
        have ⟨otl1, hotl1, h5⟩ := option_bind_eq_some h4
        have ⟨_, _, h6⟩ := option_bind_eq_some h5
        have ⟨_, _, h7⟩ := option_bind_eq_some h6
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at h7
        rcases h7 with ⟨rfl, rfl, rfl, rfl, _, _⟩
        have ⟨hotIdsEq, hotFO⟩ := open_occ_pairs_fo f.takes hTakesFO hot1
        have ⟨horIdsEq, horFO⟩ := open_occ_pairs_fo f.reads hReadsFO hor1
        have ⟨homMapEq, homIdsEq, _, homFO⟩ := open_makes_fo f.makes hMakesFO hom1
        have homExpNod : (om1.filterMap (·.id)).Nodup := by rwa [homIdsEq]
        have hotlFO := open_pairs_fo f.tells hTellsFO hotl1
        split at hfire
        · cases hfire
        · cases hfire
        · by_cases hfits : ((ot1.filterMap fun (p, id) => (st.occs.find? (·.id == id)).map (p, ·)).length != ot1.length ||
              (or1.filterMap fun (p, id) => (st.occs.find? (·.id == id)).map (p, ·)).length != or1.length ||
              or1.any (fun (_, id) => (ot1.map Prod.snd).contains id) ||
              (om1.filterMap (·.id)).any (fun id => st.born.contains id)) = true
          · simp only [hfits, ↓reduceIte] at hfire; cases hfire
          · simp only [hfits, Bool.false_eq_true, ↓reduceIte] at hfire
            have hTakesPres : ∀ id ∈ f.takes.map Prod.snd, id ∈ st.occs.map (·.id) := by
              rw [← hotIdsEq]
              have hlen : (ot1.filterMap fun (p, id) => (st.occs.find? (·.id == id)).map (p, ·)).length = ot1.length := by
                by_cases h : (ot1.filterMap fun (p, id) => (st.occs.find? (·.id == id)).map (p, ·)).length = ot1.length
                · exact h
                · exfalso
                  apply hfits
                  have hb : ((ot1.filterMap fun (p, id) => (st.occs.find? (·.id == id)).map (p, ·)).length != ot1.length) = true := by
                    simp [bne_iff_ne, h]
                  simp [hb]
              intro id hid
              rcases List.mem_map.mp hid with ⟨⟨pat, id'⟩, hmem, rfl⟩
              have hsome := filterMap_length_eq_implies_isSome
                (fun (x : Term × OccId) => (st.occs.find? (·.id == x.2)).map (x.1, ·)) ot1 hlen (pat, id') hmem
              cases hf : st.occs.find? (·.id == id') with
              | none => simp [hf] at hsome
              | some o =>
                  have hpred := List.find?_some hf
                  exact List.mem_map.mpr ⟨o, List.mem_of_find?_eq_some hf, eq_of_beq hpred⟩
            have hReadsPres : ∀ id ∈ f.reads.map Prod.snd, id ∈ st.occs.map (·.id) := by
              rw [← horIdsEq]
              have hlen : (or1.filterMap fun (p, id) => (st.occs.find? (·.id == id)).map (p, ·)).length = or1.length := by
                by_cases h : (or1.filterMap fun (p, id) => (st.occs.find? (·.id == id)).map (p, ·)).length = or1.length
                · exact h
                · exfalso
                  apply hfits
                  have hb : ((or1.filterMap fun (p, id) => (st.occs.find? (·.id == id)).map (p, ·)).length != or1.length) = true := by
                    simp [bne_iff_ne, h]
                  simp [hb]
              intro id hid
              rcases List.mem_map.mp hid with ⟨⟨pat, id'⟩, hmem, rfl⟩
              have hsome := filterMap_length_eq_implies_isSome
                (fun (x : Term × OccId) => (st.occs.find? (·.id == x.2)).map (x.1, ·)) or1 hlen (pat, id') hmem
              cases hf : st.occs.find? (·.id == id') with
              | none => simp [hf] at hsome
              | some o =>
                  have hpred := List.find?_some hf
                  exact List.mem_map.mpr ⟨o, List.mem_of_find?_eq_some hf, eq_of_beq hpred⟩
            have hTRDisj : ∀ id ∈ f.takes.map Prod.snd, id ∉ f.reads.map Prod.snd := by
              rw [← hotIdsEq, ← horIdsEq]
              intro id hidT hidR
              rcases List.mem_map.mp hidR with ⟨⟨pat, id'⟩, hmem, rfl⟩
              apply hfits
              have hany : or1.any (fun (_, i) => (ot1.map Prod.snd).contains i) = true :=
                List.any_eq_true.mpr ⟨(pat, id'), hmem, List.contains_iff_mem.mpr hidT⟩
              simp only [hany, Bool.or_true, Bool.true_or]
            have hExpNotBorn : ∀ eid ∈ om1.filterMap (·.id), eid ∉ st.born := by
              intro eid heid hmem
              apply hfits
              have hcon : (om1.filterMap (·.id)).any (fun id => st.born.contains id) = true :=
                List.any_eq_true.mpr ⟨eid, heid, List.contains_iff_mem.mpr hmem⟩
              simp only [hcon, Bool.or_true]
            let takeEntries := ot1.filterMap fun (p, id) => (st.occs.find? (·.id == id)).map (p, ·)
            let readEntries := or1.filterMap fun (p, id) => (st.occs.find? (·.id == id)).map (p, ·)
            let p1 := takeEntries.foldl (fun (acc, nl) (p, o) =>
              if o.schemaLocals > 0 then ((p, openSchema nl o.label) :: acc, nl + o.schemaLocals)
              else ((p, o.label) :: acc, nl)) ([], f.locals)
            let p2 := readEntries.foldl (fun (acc, nl) (p, o) =>
              if o.schemaLocals > 0 then ((p, openSchema nl o.label) :: acc, nl + o.schemaLocals)
              else ((p, o.label) :: acc, nl)) ([], p1.2)
            let usePairs := p1.1.reverse ++ p2.1.reverse
            let initEnv : Env := { vbinds := st.binds.map fun (v, t) => (.vFrame v, t), fuel := f.budget }
            -- Initial environment invariants
            have hEnvFO0 : EnvFO initEnv.vbinds := by
              suffices ∀ bs : List (Nat × Term), (∀ v rhs, (v, rhs) ∈ bs → termIsFirstOrder rhs = true) →
                  EnvFO (bs.map fun (v, t) => (.vFrame v, t)) from this st.binds (fun v rhs h => (hBindsFO v rhs h).1)
              intro bs hbs
              induction bs with
              | nil => intro _ _ h; simp [lookupVar] at h
              | cons p rest ih =>
                  rcases p with ⟨v, t⟩; intro k r hlk; simp only [List.map_cons, lookupVar] at hlk
                  split at hlk
                  · cases hlk; exact hbs v t (by simp)
                  · exact ih (fun w s hs => hbs w s (by simp [hs])) k r hlk
            have hEnvVR0 : EnvVarsInRange st.nvars initEnv.vbinds := by
              suffices ∀ bs : List (Nat × Term), (∀ v rhs, (v, rhs) ∈ bs → varsInRange st.nvars rhs = true) →
                  EnvVarsInRange st.nvars (bs.map fun (v, t) => (.vFrame v, t)) from
                this st.binds (fun v rhs h => (hBindsRange v rhs h).2)
              intro bs hbs
              induction bs with
              | nil => intro _ _ h; simp [lookupVar] at h
              | cons p rest ih =>
                  rcases p with ⟨v, t⟩; intro k r hlk; simp only [List.map_cons, lookupVar] at hlk
                  split at hlk
                  · cases hlk; exact hbs v t (by simp)
                  · exact ih (fun w s hs => hbs w s (by simp [hs])) k r hlk
            have hteSch0 : ∀ e ∈ takeEntries, e.2.schemaLocals = 0 := by
              intro e he; rcases List.mem_filterMap.mp he with ⟨⟨p, id⟩, _, hm⟩
              dsimp only at hm
              cases hf : st.occs.find? (·.id == id) with
              | none => rw [hf] at hm; cases hm
              | some o =>
                  rw [hf] at hm; simp only [Option.map_some, Option.some.injEq] at hm
                  subst hm; exact (hOccsFO o (List.mem_of_find?_eq_some hf)).1
            have hreSch0 : ∀ e ∈ readEntries, e.2.schemaLocals = 0 := by
              intro e he; rcases List.mem_filterMap.mp he with ⟨⟨p, id⟩, _, hm⟩
              dsimp only at hm
              cases hf : st.occs.find? (·.id == id) with
              | none => rw [hf] at hm; cases hm
              | some o =>
                  rw [hf] at hm; simp only [Option.map_some, Option.some.injEq] at hm
                  subst hm; exact (hOccsFO o (List.mem_of_find?_eq_some hf)).1
            have huseEq : usePairs = takeEntries.map (fun (p, o) => (p, o.label)) ++
                readEntries.map (fun (p, o) => (p, o.label)) := by
              dsimp only [usePairs, p1, p2]
              rw [foldl_pairs_noSchema takeEntries hteSch0 [] _, foldl_pairs_noSchema readEntries hreSch0 [] _]
              simp
            have huseFO : ∀ p ∈ usePairs, termIsFirstOrder p.1 = true ∧ termIsFirstOrder p.2 = true ∧
                varsInRange st.nvars p.1 = true ∧ varsInRange st.nvars p.2 = true := by
              rw [huseEq]
              intro p hp
              rcases List.mem_append.mp hp with ht | hr
              · rcases List.mem_map.mp ht with ⟨⟨pat, o⟩, hmem, rfl⟩
                rcases List.mem_filterMap.mp hmem with ⟨⟨pat', id⟩, hotm, hm⟩
                dsimp only at hm
                cases hf : st.occs.find? (·.id == id) with
                | none => rw [hf] at hm; cases hm
                | some o' =>
                    rw [hf] at hm; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
                    rcases hm with ⟨rfl, rfl⟩
                    have hoMem := List.mem_of_find?_eq_some hf
                    exact ⟨(hotFO (pat', id) hotm).1, (hOccsFO o' hoMem).2, (hotFO (pat', id) hotm).2, hOccsVR o' hoMem⟩
              · rcases List.mem_map.mp hr with ⟨⟨pat, o⟩, hmem, rfl⟩
                rcases List.mem_filterMap.mp hmem with ⟨⟨pat', id⟩, horm, hm⟩
                dsimp only at hm
                cases hf : st.occs.find? (·.id == id) with
                | none => rw [hf] at hm; cases hm
                | some o' =>
                    rw [hf] at hm; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
                    rcases hm with ⟨rfl, rfl⟩
                    have hoMem := List.mem_of_find?_eq_some hf
                    exact ⟨(horFO (pat', id) horm).1, (hOccsFO o' hoMem).2, (horFO (pat', id) horm).2, hOccsVR o' hoMem⟩
            -- Phase invariant carried through `phaseM`
            let EnvGood (vb : List (VarKey × Term)) : Prop :=
              EnvFO vb ∧ EnvVarsInRange st.nvars vb ∧ AcyclicVbinds vb ∧
              EnvExtends initEnv.vbinds vb ∧ ∃ σ, IsUnifierEnv vb σ
            have hGood0 : EnvGood initEnv.vbinds := ⟨hEnvFO0, hEnvVR0, hAc0, envExtends_refl _, σ0, hU0⟩
            let runGuards : EvalM (Option (Option Nat)) := do
              let mut undet := false
              let mut idx := 0
              for c in ochecks do
                match (← checkEntailed st (oapart ++ st.apart) p2.2 c) with
                | .triFalse => return some (some idx)
                | .triUnknown => undet := true
                | .triTrue => pure ()
                idx := idx + 1
              if undet then return some none else return none
            have hRunGuardsVbinds : ∀ (e e' : Env) (r : Option (Option Nat)),
                (runGuards.run).run e = (.ok r, e') →
                e'.vbinds = e.vbinds := by
              intro e e' r hg
              dsimp only [runGuards] at hg
              refine evalM_bind_vbinds (evalM_forIn_vbinds fun c _ _ _ _ _ hb => ?_) (fun a _ _ _ ha => ?_) hg
              · exact evalM_bind_vbinds (fun _ _ _ hc => checkEntailed_vbinds hc)
                  (fun tri _ _ _ htri => by cases tri <;> exact evalM_pure_vbinds htri) hb
              · split at ha
                · exact evalM_pure_vbinds ha
                · split at ha <;> exact evalM_pure_vbinds ha
            have hTellsLoop : ∀ (e e' : Env) (r : Option Verdict × Unit),
                ((forIn otl1 ((none : Option Verdict), ()) fun (p : Term × Term) _ => do
                    if !(← unify p.1 p.2) then pure (ForInStep.done (some (Verdict.refused .rUnsolvable), ()))
                    else pure (ForInStep.yield (none, ()))).run).run e = (.ok r, e') →
                EnvGood e.vbinds →
                (r.1 = none ∧ EnvGood e'.vbinds) ∨ r.1 = some (Verdict.refused .rUnsolvable) := by
              intro e e' r ht hGe
              exact list_forIn_evalM_yield
                (fun vb (b : Option Verdict × Unit) => b.1 = none ∧ EnvGood vb)
                (fun _ (b : Option Verdict × Unit) => b.1 = some (Verdict.refused .rUnsolvable))
                otl1 (none, ()) _
                (fun p hp _ ea ra eb hPa hb => by
                  rw [evalM_run_bind] at hb
                  cases hu : ((unify p.1 p.2).run).run ea with
                  | mk ru eu =>
                      rw [hu] at hb; cases ru with
                      | error _ => cases hb
                      | ok bu =>
                          dsimp only at hb
                          cases bu with
                          | false =>
                              simp only [Bool.not_false, ↓reduceIte] at hb
                              rw [evalM_run_pure] at hb; cases hb; rfl
                          | true =>
                              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb
                              rw [evalM_run_pure] at hb; cases hb
                              rcases hPa.2 with ⟨hF, hV, hA, hExt, σa, hUa⟩
                              have hpf := hotlFO p hp
                              have ⟨hF', hV', hA', hExt', σb, _, hUb, _, _⟩ :=
                                (unifyDepthFuel_fo_sound defaultEvalFuel).1 0 p.1 p.2 ea eb σa hF hpf.1 hpf.2.1 hUa hu
                              exact ⟨rfl, hF', hV' st.nvars hV hpf.2.2.1 hpf.2.2.2, hA' hA,
                                envExtends_trans hExt hExt', σb, hUb⟩)
                ⟨rfl, hGe⟩ ht
            let phaseM : EvalM Verdict := do
              if !(← unifyPairs usePairs) then return .refused .rUnsolvable
              match f.askCut with
              | .askAfterTells =>
                  for (a, b) in otl1 do
                    if !(← unify a b) then return .refused .rUnsolvable
                  if !(← separated (oapart ++ st.apart)) then return .refused .rUnsolvable
                  match (← runGuards) with
                  | some (some idx) => return .refused (.rGuard idx)
                  | some none => return .noVerdict
                  | none => return .admitted { nextState := st, madeIds := [], localValues := [], firstName := st.nnames }
              | .askBeforeTells =>
                  if !(← separated st.apart) then return .refused .rUnsolvable
                  match (← runGuards) with
                  | some (some idx) => return .refused (.rGuard idx)
                  | some none => return .noVerdict
                  | none =>
                      for (a, b) in otl1 do
                        if !(← unify a b) then return .refused .rUnsolvable
                      if !(← separated (oapart ++ st.apart)) then return .refused .rUnsolvable
                      return .admitted { nextState := st, madeIds := [], localValues := [], firstName := st.nnames }
            have hPhaseExtract : ∀ (r : StepResult) (finalEnv : Env),
                (phaseM.run).run initEnv = (.ok (.admitted r), finalEnv) →
                EnvGood finalEnv.vbinds := by
              intro r finalEnv hph
              dsimp only [phaseM] at hph
              rw [evalM_run_bind] at hph
              cases hup : ((unifyPairs usePairs).run).run initEnv with
              | mk ru env1 =>
                  rw [hup] at hph; cases ru with
                  | error _ => cases hph
                  | ok bu =>
                      dsimp only at hph
                      cases bu with
                      | false => simp only [Bool.not_false, ↓reduceIte] at hph; rw [evalM_run_pure] at hph; cases hph
                      | true =>
                          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hph
                          have ⟨hF1, hV1, hA1, hExt1, σ1, _, hU1, _, _⟩ :=
                            unifyPairs_fo_sound usePairs initEnv env1 σ0 hEnvFO0
                              (fun p hp => ⟨(huseFO p hp).1, (huseFO p hp).2.1⟩) hU0 hup
                          have hG1 : EnvGood env1.vbinds :=
                            ⟨hF1, hV1 st.nvars hEnvVR0 (fun p hp => ⟨(huseFO p hp).2.2.1, (huseFO p hp).2.2.2⟩),
                             hA1 hAc0, hExt1, σ1, hU1⟩
                          cases hac : f.askCut with
                          | askAfterTells =>
                              rw [hac] at hph; dsimp only at hph
                              rw [evalM_run_bind] at hph
                              cases ht : ((forIn otl1 ((none : Option Verdict), ()) fun (p : Term × Term) _ => do
                                  if !(← unify p.1 p.2) then pure (ForInStep.done (some (Verdict.refused .rUnsolvable), ()))
                                  else pure (ForInStep.yield (none, ()))).run).run env1 with
                              | mk rt env2 =>
                                  rw [ht] at hph; cases rt with
                                  | error _ => cases hph
                                  | ok optP =>
                                      dsimp only at hph
                                      have htl := hTellsLoop env1 env2 optP ht hG1
                                      rcases htl with ⟨hnone, hG2⟩ | hsome
                                      · rw [hnone] at hph
                                        rw [evalM_run_bind] at hph
                                        cases hsep : ((separated (oapart ++ st.apart)).run).run env2 with
                                        | mk rs env3 =>
                                            rw [hsep] at hph; cases rs with
                                            | error _ => cases hph
                                            | ok bs =>
                                                dsimp only at hph
                                                cases bs with
                                                | false => simp only [Bool.not_false, ↓reduceIte] at hph; rw [evalM_run_pure] at hph; cases hph
                                                | true =>
                                                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hph
                                                    have hG3 : EnvGood env3.vbinds := by rwa [separated_vbinds hsep]
                                                    rw [evalM_run_bind] at hph
                                                    cases hg : (runGuards.run).run env3 with
                                                    | mk rg env4 =>
                                                        rw [hg] at hph; cases rg with
                                                        | error _ => cases hph
                                                        | ok og =>
                                                            dsimp only at hph
                                                            cases og with
                                                            | some s0 => cases s0 <;> (rw [evalM_run_pure] at hph; cases hph)
                                                            | none =>
                                                                rw [evalM_run_pure] at hph; cases hph
                                                                rwa [hRunGuardsVbinds env3 finalEnv none hg]
                                      · rw [hsome] at hph; rw [evalM_run_pure] at hph; cases hph
                          | askBeforeTells =>
                              rw [hac] at hph; dsimp only at hph
                              rw [evalM_run_bind] at hph
                              cases hsep1 : ((separated st.apart).run).run env1 with
                              | mk rs1 env2 =>
                                  rw [hsep1] at hph; cases rs1 with
                                  | error _ => cases hph
                                  | ok bs1 =>
                                      dsimp only at hph
                                      cases bs1 with
                                      | false => simp only [Bool.not_false, ↓reduceIte] at hph; rw [evalM_run_pure] at hph; cases hph
                                      | true =>
                                          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hph
                                          have hG2 : EnvGood env2.vbinds := by rwa [separated_vbinds hsep1]
                                          rw [evalM_run_bind] at hph
                                          cases hg : (runGuards.run).run env2 with
                                          | mk rg env3 =>
                                              rw [hg] at hph; cases rg with
                                              | error _ => cases hph
                                              | ok og =>
                                                  dsimp only at hph
                                                  cases og with
                                                  | some s0 => cases s0 <;> (rw [evalM_run_pure] at hph; cases hph)
                                                  | none =>
                                                      have hG3 : EnvGood env3.vbinds := by rwa [hRunGuardsVbinds env2 env3 none hg]
                                                      rw [evalM_run_bind] at hph
                                                      cases ht : ((forIn otl1 ((none : Option Verdict), ()) fun (p : Term × Term) _ => do
                                                          if !(← unify p.1 p.2) then pure (ForInStep.done (some (Verdict.refused .rUnsolvable), ()))
                                                          else pure (ForInStep.yield (none, ()))).run).run env3 with
                                                      | mk rt env4 =>
                                                          rw [ht] at hph; cases rt with
                                                          | error _ => cases hph
                                                          | ok optP =>
                                                              dsimp only at hph
                                                              have htl := hTellsLoop env3 env4 optP ht hG3
                                                              rcases htl with ⟨hnone, hG4⟩ | hsome
                                                              · rw [hnone] at hph
                                                                rw [evalM_run_bind] at hph
                                                                cases hsep2 : ((separated (oapart ++ st.apart)).run).run env4 with
                                                                | mk rs2 env5 =>
                                                                    rw [hsep2] at hph; cases rs2 with
                                                                    | error _ => cases hph
                                                                    | ok bs2 =>
                                                                        dsimp only at hph
                                                                        cases bs2 with
                                                                        | false => simp only [Bool.not_false, ↓reduceIte] at hph; rw [evalM_run_pure] at hph; cases hph
                                                                        | true =>
                                                                            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hph
                                                                            rw [evalM_run_pure] at hph; cases hph
                                                                            rwa [separated_vbinds hsep2]
                                                              · rw [hsome] at hph; rw [evalM_run_pure] at hph; cases hph
            -- Now split on `phaseM` directly in `hfire` (definitional match with `hPhaseExtract`)
            split at hfire
            · cases hfire
            · cases hfire
            · cases hfire
            · cases hfire
            ·
                        rename_i r0 finalEnv hphRun
                        have ⟨hFinFO, hFinVR, hFinAc, hFinExt, σ1, hFinU⟩ := hPhaseExtract r0 finalEnv hphRun
                        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfire
                        -- Analyze `settleAll.run ([], st.nvars)` step-by-step
                        let noFuelEnv := { finalEnv with fuel := none }
                        let derefPure (t : Term) : Term :=
                          match ((deref t).run).run noFuelEnv with
                          | (.ok t', _) => t'
                          | _ => t
                        let settle := settleTerm finalEnv derefPure
                        let rem0 := Nat.max defaultEvalFuel finalEnv.vbinds.length
                        have hPWF0 : PromWF st.nvars finalEnv.vbinds [] st.nvars :=
                          ⟨Nat.le_refl _, fun _ _ h => by simp [List.find?] at h, fun _ h => by cases h⟩
                        -- Step 1: `newBinds` loop over `List.range st.nvars`
                        have hNewBindsStep : ∀ (vs : List Nat) (acc : List (Nat × Term))
                            (prom : List (Nat × Nat)) (nv : Nat),
                            vs.Nodup →
                            (∀ v ∈ vs, v < st.nvars) →
                            (∀ v ∈ vs, v ∉ acc.map Prod.fst) →
                            (acc.map Prod.fst).Nodup →
                            (∀ p ∈ acc, p.1 < st.nvars ∧ termIsFirstOrder p.2 = true ∧
                              varsInRange nv p.2 = true ∧ ResolvedVars st.nvars finalEnv.vbinds p.2 ∧
                              (∃ rhs, lookupVar (.vFrame p.1) finalEnv.vbinds = some rhs ∧
                                (∀ promFinal, PromExt prom promFinal →
                                  substKey (σNext st.nvars σ1 promFinal) p.2 =
                                  substKey (πFwd promFinal) (σ1 (.vFrame p.1))) ∧
                                (∀ promFinal, PromExt prom promFinal →
                                  p.2 = resolveFixed finalEnv.vbinds promFinal rem0 rhs))) →
                            (∀ v, v < st.nvars → v ∉ vs →
                              (lookupVar (.vFrame v) finalEnv.vbinds).isSome = true → v ∈ acc.map Prod.fst) →
                            PromWF st.nvars finalEnv.vbinds prom nv →
                            let (nb, (prom1, nv1)) :=
                              (ForIn.forIn (m := StateM (List (Nat × Nat) × Nat)) vs acc fun v newBinds => do
                                match lookupVar (.vFrame v) finalEnv.vbinds with
                                | some t => pure (ForInStep.yield (newBinds ++ [(v, ← settle false t)]))
                                | none => pure (ForInStep.yield newBinds)).run (prom, nv)
                            PromWF st.nvars finalEnv.vbinds prom1 nv1 ∧
                            nv ≤ nv1 ∧
                            PromExt prom prom1 ∧
                            (nb.map Prod.fst).Nodup ∧
                            (∀ p ∈ nb, p.1 < st.nvars ∧ termIsFirstOrder p.2 = true ∧
                              varsInRange nv1 p.2 = true ∧ ResolvedVars st.nvars finalEnv.vbinds p.2 ∧
                              (∃ rhs, lookupVar (.vFrame p.1) finalEnv.vbinds = some rhs ∧
                                (∀ promFinal, PromExt prom1 promFinal →
                                  substKey (σNext st.nvars σ1 promFinal) p.2 =
                                  substKey (πFwd promFinal) (σ1 (.vFrame p.1))) ∧
                                (∀ promFinal, PromExt prom1 promFinal →
                                  p.2 = resolveFixed finalEnv.vbinds promFinal rem0 rhs))) ∧
                            (∀ v, v < st.nvars →
                              (lookupVar (.vFrame v) finalEnv.vbinds).isSome = true → v ∈ nb.map Prod.fst) := by
                          intro vs
                          induction vs with
                          | nil =>
                              intro acc prom nv _ _ _ hNod hAcc hCov hPWF
                              rw [list_forIn_stateM_nil]
                              exact ⟨hPWF, Nat.le_refl _, promExt_refl _, hNod, hAcc, fun v hv hs => hCov v hv (by simp) hs⟩
                          | cons v rest ih =>
                              intro acc prom nv hvnod hvlt hvnot hNod hAcc hCov hPWF
                              have hvc := List.nodup_cons.mp hvnod
                              rw [list_forIn_stateM_cons]
                              cases hlk : lookupVar (.vFrame v) finalEnv.vbinds with
                              | none =>
                                  dsimp only [StateT.run, pure, StateT.pure]
                                  apply ih acc prom nv hvc.2 (fun w hw => hvlt w (by simp [hw]))
                                    (fun w hw => hvnot w (by simp [hw])) hNod hAcc _ hPWF
                                  intro w hw hwn hsome
                                  by_cases hvw : w = v
                                  · subst hvw; rw [hlk] at hsome; cases hsome
                                  · exact hCov w hw (fun hm => by
                                      simp only [List.mem_cons] at hm
                                      rcases hm with rfl | hr
                                      · exact hvw rfl
                                      · exact hwn hr) hsome
                              | some rhs =>
                                  have hset := settleTerm_fo_sound (derefPure := derefPure) hFinFO hFinVR hFinU hFinAc
                                    (hFinFO (.vFrame v) rhs hlk) (hFinVR (.vFrame v) rhs hlk) hPWF
                                  dsimp only [settle, StateT.run, bind, StateT.bind, pure, StateT.pure] at hset ⊢
                                  generalize hsr : settleTerm finalEnv derefPure false rhs (prom, nv) = resS at hset ⊢
                                  rcases resS with ⟨rhs', prom', nv'⟩
                                  dsimp only at hset ⊢
                                  have hNod' : ((acc ++ [(v, rhs')]).map Prod.fst).Nodup := by
                                    rw [List.map_append, List.map_cons, List.map_nil]
                                    apply list_nodup_append hNod (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)
                                    intro a ha hm
                                    simp only [List.mem_singleton] at hm; subst hm
                                    exact hvnot a (by simp) ha
                                  have hvnot' : ∀ w ∈ rest, w ∉ (acc ++ [(v, rhs')]).map Prod.fst := by
                                    intro w hw hm
                                    rw [List.map_append, List.map_cons, List.map_nil] at hm
                                    rcases List.mem_append.mp hm with h1 | h2
                                    · exact hvnot w (by simp [hw]) h1
                                    · simp only [List.mem_singleton] at h2; subst h2; exact hvc.1 hw
                                  have hAcc' : ∀ p ∈ acc ++ [(v, rhs')],
                                      p.1 < st.nvars ∧ termIsFirstOrder p.2 = true ∧
                                      varsInRange nv' p.2 = true ∧ ResolvedVars st.nvars finalEnv.vbinds p.2 ∧
                                      (∃ r, lookupVar (.vFrame p.1) finalEnv.vbinds = some r ∧
                                        (∀ promFinal, PromExt prom' promFinal →
                                          substKey (σNext st.nvars σ1 promFinal) p.2 =
                                          substKey (πFwd promFinal) (σ1 (.vFrame p.1))) ∧
                                        (∀ promFinal, PromExt prom' promFinal →
                                          p.2 = resolveFixed finalEnv.vbinds promFinal rem0 r)) := by
                                    intro p hp
                                    rcases List.mem_append.mp hp with hp1 | hp2
                                    · have ⟨h1, h2, h3, h4, r, hrlk, hreq, hrfx⟩ := hAcc p hp1
                                      exact ⟨h1, h2, (varsInRange_mono hset.2.1).1 p.2 h3, h4, r, hrlk,
                                        (fun pf hE => hreq pf (promExt_trans hset.2.2.1 hE)),
                                        fun pf hE => hrfx pf (promExt_trans hset.2.2.1 hE)⟩
                                    · simp only [List.mem_singleton] at hp2; subst hp2
                                      refine ⟨hvlt v (by simp), hset.2.2.2.1, hset.2.2.2.2.1, hset.2.2.2.2.2.1,
                                        rhs, hlk, (fun pf hE => ?_), fun pf hE => hset.2.2.2.2.2.2.2 pf hE⟩
                                      rw [hset.2.2.2.2.2.2.1 pf hE, ← hFinU.1 (.vFrame v) rhs hlk]
                                  have hCov' : ∀ w, w < st.nvars → w ∉ rest →
                                      (lookupVar (.vFrame w) finalEnv.vbinds).isSome = true →
                                      w ∈ (acc ++ [(v, rhs')]).map Prod.fst := by
                                    intro w hw hwn hsome
                                    rw [List.map_append, List.map_cons, List.map_nil]
                                    by_cases hvw : w = v
                                    · subst hvw; exact List.mem_append_right _ (by simp)
                                    · exact List.mem_append_left _ (hCov w hw (fun hm => by
                                        simp only [List.mem_cons] at hm
                                        rcases hm with rfl | hr
                                        · exact hvw rfl
                                        · exact hwn hr) hsome)
                                  have hrest := ih (acc ++ [(v, rhs')]) prom' nv' hvc.2
                                    (fun w hw => hvlt w (by simp [hw])) hvnot' hNod' hAcc' hCov' hset.1
                                  refine ⟨hrest.1, Nat.le_trans hset.2.1 hrest.2.1,
                                    promExt_trans hset.2.2.1 hrest.2.2.1, hrest.2.2.2.1, hrest.2.2.2.2.1, hrest.2.2.2.2.2⟩
                        -- Step 2: `settledMakes` via `om1.mapM`
                        have hMakesStep : ∀ (ms : List MakeSpec) (prom : List (Nat × Nat)) (nv : Nat),
                            (∀ m ∈ ms, m.schemaLocals = 0 ∧ termIsFirstOrder m.label = true ∧ varsInRange st.nvars m.label = true) →
                            PromWF st.nvars finalEnv.vbinds prom nv →
                            let (sms, (prom', nv')) := (ms.mapM fun (m : MakeSpec) => do
                              pure { m with label := ← settle (m.schemaLocals > 0) m.label }).run (prom, nv)
                            PromWF st.nvars finalEnv.vbinds prom' nv' ∧
                            nv ≤ nv' ∧
                            PromExt prom prom' ∧
                            sms.map (·.id) = ms.map (·.id) ∧
                            sms.filterMap (·.id) = ms.filterMap (·.id) ∧
                            (NoExplicitAfterAuto ms → NoExplicitAfterAuto sms) ∧
                            (∀ m ∈ sms, m.schemaLocals = 0 ∧ termIsFirstOrder m.label = true ∧ varsInRange nv' m.label = true) := by
                          intro ms
                          induction ms with
                          | nil =>
                              intro prom nv _ hPWF
                              rw [List.mapM_nil]
                              dsimp only [StateT.run, pure, StateT.pure]
                              exact ⟨hPWF, Nat.le_refl _, promExt_refl _, rfl, rfl, (fun _ => .nil), (fun _ h => by cases h)⟩
                          | cons m rest ih =>
                              intro prom nv hmFO hPWF
                              have hm := hmFO m (by simp)
                              rw [List.mapM_cons]
                              have hset := settleTerm_fo_sound (derefPure := derefPure) hFinFO hFinVR hFinU hFinAc hm.2.1 hm.2.2 hPWF
                              dsimp only [settle, StateT.run, bind, StateT.bind, pure, StateT.pure] at hset ⊢
                              simp only [hm.1, Nat.lt_irrefl, decide_false]
                              generalize hsr : settleTerm finalEnv derefPure false m.label (prom, nv) = resS at hset ⊢
                              rcases resS with ⟨lbl', prom1, nv1⟩
                              dsimp only at hset ⊢
                              have hrest := ih prom1 nv1 (fun x hx => hmFO x (by simp [hx])) hset.1
                              dsimp only [settle, StateT.run] at hrest
                              generalize hrr : (rest.mapM fun (m : MakeSpec) => do
                                pure { m with label := ← settleTerm finalEnv derefPure (m.schemaLocals > 0) m.label }) (prom1, nv1) = resR at hrest ⊢
                              rcases resR with ⟨sms', prom2, nv2⟩
                              dsimp only at hrest ⊢
                              refine ⟨hrest.1, Nat.le_trans hset.2.1 hrest.2.1,
                                promExt_trans hset.2.2.1 hrest.2.2.1,
                                by simp [hrest.2.2.2.1],
                                by simp [List.filterMap_cons, hrest.2.2.2.2.1], ?_, ?_⟩
                              · intro hno
                                cases hno with
                                | consSome his htl => exact .consSome his (hrest.2.2.2.2.2.1 htl)
                                | consNone hallNone =>
                                    apply NoExplicitAfterAuto.consNone
                                    intro x hx
                                    simp only [List.mem_cons] at hx
                                    rcases hx with rfl | hx'
                                    · exact hallNone m (by simp)
                                    · have hfmNil : rest.filterMap (·.id) = [] :=
                                        filterMap_id_eq_nil rest (fun z hz => hallNone z (by simp [hz]))
                                      have hfm2 : sms'.filterMap (·.id) = [] := by rw [hrest.2.2.2.2.1, hfmNil]
                                      cases hxi : x.id with
                                      | none => rfl
                                      | some eid =>
                                          have : eid ∈ sms'.filterMap (·.id) :=
                                            List.mem_filterMap.mpr ⟨x, hx', hxi⟩
                                          rw [hfm2] at this; cases this
                              · intro x hx
                                simp only [List.mem_cons] at hx
                                rcases hx with rfl | hx'
                                · exact ⟨rfl, hset.2.2.2.1, (varsInRange_mono hrest.2.1).1 lbl' hset.2.2.2.2.1⟩
                                · exact hrest.2.2.2.2.2.2 x hx'
                        -- Step 3: `settledApart` preserves `nv ≤ nv'` and `PromExt`
                        have hApartStep := forIn_apart_mono (settle false)
                          (fun t => settleTermAux_mono finalEnv derefPure _ t)
                        -- Compose `settleAll.run ([], st.nvars)` (`wantLocals = false` so `locVals` skipped)
                        have hNB := hNewBindsStep (List.range st.nvars) [] [] st.nvars
                          (list_nodup_range st.nvars)
                          (fun v hv => List.mem_range.mp hv)
                          (fun _ _ h => by cases h) List.nodup_nil (fun _ h => by cases h)
                          (fun v hv hnot _ => False.elim (hnot (List.mem_range.mpr hv))) hPWF0
                        rcases hnbEq : (ForIn.forIn (m := StateM (List (Nat × Nat) × Nat)) (List.range st.nvars) ([] : List (Nat × Term)) (fun v newBinds => do
                            match lookupVar (.vFrame v) finalEnv.vbinds with
                            | some t => pure (ForInStep.yield (newBinds ++ [(v, ← settle false t)]))
                            | none => pure (ForInStep.yield newBinds))).run ([], st.nvars) with ⟨newBinds, prom1, nv1⟩
                        rw [hnbEq] at hNB
                        dsimp only at hNB
                        have hMK := hMakesStep om1 prom1 nv1 homFO hNB.1
                        rcases hmkEq : (om1.mapM fun (m : MakeSpec) => do
                            pure { m with label := ← settle (m.schemaLocals > 0) m.label }).run (prom1, nv1) with ⟨settledMakes, prom2, nv2⟩
                        rw [hmkEq] at hMK
                        dsimp only at hMK
                        have hAP := hApartStep (st.apart ++ oapart) [] prom2 nv2
                        rcases hapEq : (ForIn.forIn (m := StateM (List (Nat × Nat) × Nat)) (st.apart ++ oapart) ([] : List (Term × Term)) (fun (p : Term × Term) settledApart => do
                            let l' ← settle false p.1
                            let r' ← settle false p.2
                            if (hasVar l' || hasVar r') && !structurallyApart l' r' then
                              pure (ForInStep.yield (settledApart ++ [(l', r')]))
                            else pure (ForInStep.yield settledApart))).run (prom2, nv2) with ⟨settledApart, promFinal, nextVar⟩
                        rw [hapEq] at hAP
                        dsimp only at hAP
                        have hSettleEq :
                            (StateT.run (do
                              let __s ← forIn (List.range st.nvars) ([] : List (Nat × Term)) fun v __s =>
                                match lookupVar (.vFrame v) finalEnv.vbinds with
                                | some t => do let __do_lift ← settle false t; pure (ForInStep.yield (__s ++ [(v, __do_lift)]))
                                | none => pure (ForInStep.yield __s)
                              let settledMakes ← List.mapM (fun (m : MakeSpec) => do
                                let __do_lift ← settle (decide (m.schemaLocals > 0)) m.label
                                pure { label := __do_lift, id := m.id, space := m.space, schemaLocals := m.schemaLocals }) om1
                              let __s_1 ← forIn (st.apart ++ oapart) ([] : List (Term × Term)) fun x __s => do
                                let l' ← settle false x.1
                                let r' ← settle false x.2
                                if ((hasVar l' || hasVar r') && !structurallyApart l' r') = true then
                                  pure (ForInStep.yield (__s ++ [(l', r')]))
                                else pure (ForInStep.yield __s)
                              pure (__s, settledMakes, __s_1, ([] : List Term))) ([], st.nvars)) =
                            ((newBinds, settledMakes, settledApart, []), (promFinal, nextVar)) := by
                          dsimp only [StateT.run, bind, StateT.bind, pure, StateT.pure] at hnbEq hmkEq hapEq ⊢
                          rw [hnbEq]; dsimp only
                          rw [hmkEq]; dsimp only
                          rw [hapEq]
                        let buildVerdict : ((List (Nat × Term) × List MakeSpec × List (Term × Term) × List Term) × (List (Nat × Nat) × Nat)) → Verdict :=
                          fun ((nb, sm, sa, lv), (_, nv)) =>
                            let fl := sm.foldl (fun (os, mids, nid, brn) m =>
                              let id := match m.id with | some eid => eid | none => freshAutoId (reserved ++ brn) nid
                              let nid' := if id ≥ nid then id + 1 else nid
                              let entry : OccEntry := { id, space := m.space, label := m.label, schemaLocals := m.schemaLocals }
                              (entry :: os, id :: mids, nid', id :: brn)) ([], [], st.nextId, st.born)
                            Verdict.admitted {
                              nextState := {
                                nvars := nv, nnames := st.nnames + f.fresh,
                                nextId := fl.2.2.1, born := fl.2.2.2,
                                binds := nb, apart := sa,
                                occs := (st.occs.filter fun o => !(ot1.map Prod.snd).contains o.id) ++ fl.1.reverse,
                                rev := st.rev + 1 },
                              madeIds := fl.2.1.reverse, localValues := lv, firstName := st.nnames }
                        have hfire1 : buildVerdict ((newBinds, settledMakes, settledApart, []), (promFinal, nextVar)) = Verdict.admitted res :=
                          (congrArg buildVerdict hSettleEq).symm.trans hfire
                        have hnv1Le : nv1 ≤ nextVar := Nat.le_trans hMK.2.1 hAP.1
                        have hstLeNext : st.nvars ≤ nextVar := Nat.le_trans hNB.2.1 hnv1Le
                        have hExt1F : PromExt prom1 promFinal := promExt_trans hMK.2.2.1 hAP.2
                        -- Explicit reserves remain unavailable to automatic draws.
                        -- Analyze `settledMakes.foldl` for `newOccsRev` and `born'`
                        have hFoldMakes : ∀ (ms : List MakeSpec) (os : List OccEntry)
                            (mids : List OccId) (nid : OccId) (brn : List OccId),
                            (∀ eid ∈ ms.filterMap (·.id), eid ∈ reserved) →
                            (ms.filterMap (·.id)).Nodup →
                            (∀ eid ∈ ms.filterMap (·.id), eid ∉ brn) →
                            (∀ m ∈ ms, m.schemaLocals = 0 ∧ termIsFirstOrder m.label = true ∧ varsInRange nextVar m.label = true) →
                            (os.map (·.id)).Nodup →
                            (∀ o ∈ os, o.id ∈ brn ∧ o.schemaLocals = 0 ∧ termIsFirstOrder o.label = true ∧ varsInRange nextVar o.label = true) →
                            let (os', _, _, brn') := ms.foldl (fun (os, mids, nid, brn) m =>
                              let id := match m.id with
                                | some eid => eid
                                | none => freshAutoId (reserved ++ brn) nid
                              let nid' := if id ≥ nid then id + 1 else nid
                              let entry : OccEntry := { id, space := m.space, label := m.label, schemaLocals := m.schemaLocals }
                              (entry :: os, id :: mids, nid', id :: brn)) (os, mids, nid, brn)
                            (os'.map (·.id)).Nodup ∧
                            (∀ x ∈ brn, x ∈ brn') ∧
                            (∀ o ∈ os', o.id ∈ brn' ∧ o.schemaLocals = 0 ∧ termIsFirstOrder o.label = true ∧ varsInRange nextVar o.label = true) ∧
                            (∀ o ∈ os', o ∉ os → o.id ∉ brn) := by
                          intro ms
                          induction ms with
                          | nil =>
                              intro os mids nid brn _ _ _ _ hOsNod hOsProp
                              exact ⟨hOsNod, fun _ h => h, hOsProp, fun _ h hnot => False.elim (hnot h)⟩
                          | cons m rest ih =>
                              intro os mids nid brn hReserved hExpNod hExpFresh hmProps hOsNod hOsProp
                              simp only [List.foldl_cons]
                              have hm := hmProps m (by simp)
                              have hFreshId : ∀ (id : OccId),
                                  id ∉ brn →
                                  (m.id = some id ∨ (m.id = none ∧ id = freshAutoId (reserved ++ brn) nid)) →
                                  let nid' := if id ≥ nid then id + 1 else nid
                                  let entry : OccEntry := { id, space := m.space, label := m.label, schemaLocals := m.schemaLocals }
                                  (rest.filterMap (·.id)).Nodup →
                                  (∀ eid ∈ rest.filterMap (·.id), eid ∉ id :: brn) →
                                  let (os', _, _, brn') := rest.foldl (fun (os, mids, nid, brn) m =>
                                    let id := match m.id with
                                      | some eid => eid
                                      | none => freshAutoId (reserved ++ brn) nid
                                    let nid' := if id ≥ nid then id + 1 else nid
                                    let entry : OccEntry := { id, space := m.space, label := m.label, schemaLocals := m.schemaLocals }
                                    (entry :: os, id :: mids, nid', id :: brn)) (entry :: os, id :: mids, nid', id :: brn)
                                  (os'.map (·.id)).Nodup ∧
                                  (∀ x ∈ brn, x ∈ brn') ∧
                                  (∀ o ∈ os', o.id ∈ brn' ∧ o.schemaLocals = 0 ∧ termIsFirstOrder o.label = true ∧ varsInRange nextVar o.label = true) ∧
                                  (∀ o ∈ os', o ∉ os → o.id ∉ brn) := by
                                intro id hidFresh _ nid' entry hRestExpNod hRestExpFresh
                                have hIdNotOs : id ∉ os.map (·.id) := by
                                  intro hm2; rcases List.mem_map.mp hm2 with ⟨o, ho, hoid⟩
                                  exact hidFresh (hoid ▸ (hOsProp o ho).1)
                                have hOsNod' : ((entry :: os).map (·.id)).Nodup :=
                                  List.nodup_cons.mpr ⟨hIdNotOs, hOsNod⟩
                                have hOsProp' : ∀ o ∈ entry :: os, o.id ∈ id :: brn ∧ o.schemaLocals = 0 ∧
                                    termIsFirstOrder o.label = true ∧ varsInRange nextVar o.label = true := by
                                  intro o ho
                                  simp only [List.mem_cons] at ho
                                  rcases ho with rfl | hor
                                  · exact ⟨by simp [entry], hm.1, hm.2.1, hm.2.2⟩
                                  · have hp := hOsProp o hor
                                    exact ⟨List.mem_cons_of_mem _ hp.1, hp.2⟩
                                have hih := ih (entry :: os) (id :: mids) nid' (id :: brn)
                                  (fun eid he => by
                                    obtain ⟨x, hx, hxe⟩ := List.mem_filterMap.mp he
                                    exact hReserved eid
                                      (List.mem_filterMap.mpr ⟨x, List.mem_cons_of_mem _ hx, hxe⟩))
                                  hRestExpNod hRestExpFresh
                                  (fun x hx => hmProps x (by simp [hx])) hOsNod' hOsProp'
                                refine ⟨hih.1, fun x hx => hih.2.1 x (List.mem_cons_of_mem _ hx), hih.2.2.1, ?_⟩
                                intro o ho hoNotOs
                                by_cases hoe : o = entry
                                · subst hoe; exact hidFresh
                                · have hoNotCons : o ∉ entry :: os := by
                                    intro hc; simp only [List.mem_cons] at hc
                                    rcases hc with rfl | h2
                                    · exact hoe rfl
                                    · exact hoNotOs h2
                                  have hnf := hih.2.2.2 o ho hoNotCons
                                  exact fun hm2 => hnf (List.mem_cons_of_mem _ hm2)
                              cases hmid : m.id with
                              | some eid =>
                                  have hfmCons : (m :: rest).filterMap (·.id) =
                                      eid :: rest.filterMap (·.id) := by simp [hmid]
                                  rw [hfmCons] at hExpNod hExpFresh
                                  have hnc := List.nodup_cons.mp hExpNod
                                  exact hFreshId eid (hExpFresh eid (by simp)) (Or.inl hmid) hnc.2 (fun e he hmem => by
                                    rcases List.mem_cons.mp hmem with same | earlier
                                    · exact hnc.1 (same ▸ he)
                                    · exact hExpFresh e (List.mem_cons_of_mem _ he) earlier)
                              | none =>
                                  have sameExplicit : (m :: rest).filterMap (·.id) =
                                      rest.filterMap (·.id) := by simp [hmid]
                                  rw [sameExplicit] at hReserved hExpNod hExpFresh
                                  let id := freshAutoId (reserved ++ brn) nid
                                  have fresh := freshAutoId_not_mem (reserved ++ brn) nid
                                  exact hFreshId id (fun old => fresh (List.mem_append_right _ old))
                                    (Or.inr ⟨hmid, rfl⟩) hExpNod (fun e he seen => by
                                      rcases List.mem_cons.mp seen with same | earlier
                                      · have reservedId : id ∈ reserved := same ▸ hReserved e he
                                        exact fresh (List.mem_append_left _ reservedId)
                                      · exact hExpFresh e he earlier)
                        have hFold := hFoldMakes settledMakes [] [] st.nextId st.born
                          (by
                            rw [hMK.2.2.2.2.1]
                            intro eid he
                            change eid ∈ f.makes.filterMap (·.id)
                            rwa [← homIdsEq])
                          (by rw [hMK.2.2.2.2.1]; exact homExpNod)
                          (by rw [hMK.2.2.2.2.1]; exact hExpNotBorn)
                          (fun m hm => let x := hMK.2.2.2.2.2.2 m hm; ⟨x.1, x.2.1, (varsInRange_mono hAP.1).1 m.label x.2.2⟩)
                          List.nodup_nil (fun _ h => by cases h)
                        rcases hflEq : settledMakes.foldl (fun (os, mids, nid, brn) m =>
                            let id := match m.id with | some eid => eid | none => freshAutoId (reserved ++ brn) nid
                            let nid' := if id ≥ nid then id + 1 else nid
                            let entry : OccEntry := { id, space := m.space, label := m.label, schemaLocals := m.schemaLocals }
                            (entry :: os, id :: mids, nid', id :: brn)) ([], [], st.nextId, st.born) with ⟨newOccsRev, madeIdsRev, nextId', born'⟩
                        rw [hflEq] at hFold
                        dsimp only at hFold
                        have hNewOccsIds : newOccsRev.map (·.id) = madeIdsRev := by
                          have h := foldl_make_occs_ids_eq reserved settledMakes [] [] st.nextId st.born rfl
                          rw [hflEq] at h; exact h
                        have hMadeIdsRevEq : madeIdsRev.reverse = computeMadeIds st.nextId st.born f.makes := by
                          have h := foldl_make_ids_only reserved settledMakes f.makes [] [] st.nextId st.born
                            (hMK.2.2.2.1.trans homMapEq)
                          rw [hflEq] at h
                          unfold computeMadeIds
                          exact congrArg (fun x => x.1.reverse) h
                        have hres : res = {
                            nextState := {
                              nvars := nextVar, nnames := st.nnames + f.fresh,
                              nextId := nextId', born := born',
                              binds := newBinds, apart := settledApart,
                              occs := (st.occs.filter fun o => !(ot1.map Prod.snd).contains o.id) ++ newOccsRev.reverse,
                              rev := st.rev + 1 },
                            madeIds := madeIdsRev.reverse, localValues := [], firstName := st.nnames } := by
                          have h2 := Verdict.admitted.inj hfire1
                          rw [← h2]
                          exact congrArg (fun (x : List OccEntry × List OccId × OccId × List OccId) =>
                            ({ nextState := {
                                 nvars := nextVar, nnames := st.nnames + f.fresh,
                                 nextId := x.2.2.1, born := x.2.2.2,
                                 binds := newBinds, apart := settledApart,
                                 occs := (st.occs.filter fun o => !(ot1.map Prod.snd).contains o.id) ++ x.1.reverse,
                                 rev := st.rev + 1 },
                               madeIds := x.2.1.reverse, localValues := [], firstName := st.nnames } : StepResult)) hflEq
                        subst hres
                        -- Assemble all conjuncts of `ReachableStateWF nextState`!
                        have hNewBindsVR : ∀ v rhs, (v, rhs) ∈ newBinds → v < nextVar ∧ varsInRange nextVar rhs = true := by
                          intro v rhs hm
                          have hp := hNB.2.2.2.2.1 (v, rhs) hm
                          exact ⟨by omega, (varsInRange_mono hnv1Le).1 rhs hp.2.2.1⟩
                        have hNewBindsUnif : IsUnifierEnv (newBinds.map fun (v, t) => (.vFrame v, t))
                            (σNext st.nvars σ1 promFinal) := by
                          constructor
                          · intro k rhs hlk
                            rcases lookupVar_map_frame_exists hlk with ⟨v, rfl, hvp⟩
                            have hp := hNB.2.2.2.2.1 (v, rhs) hvp
                            rcases hp.2.2.2.2 with ⟨_, _, hsub, _⟩
                            have hvlt : v < st.nvars := hp.1
                            rw [hsub promFinal hExt1F]
                            simp only [σNext, hvlt, ↓reduceIte]
                          · intro u hlk
                            cases u with
                            | vLocal i => rfl
                            | vFrame v =>
                                by_cases hvlt : v < st.nvars
                                · have hnotMem : v ∉ newBinds.map Prod.fst := by
                                    intro hm
                                    rcases List.mem_map.mp hm with ⟨⟨w, rhs⟩, hmem, hweq⟩
                                    dsimp only at hweq; subst hweq
                                    have hlk2 := lookupVar_map_frame hNB.2.2.2.1 hmem
                                    rw [hlk] at hlk2; cases hlk2
                                  have hnone : lookupVar (.vFrame v) finalEnv.vbinds = none := by
                                    cases hfv : lookupVar (.vFrame v) finalEnv.vbinds with
                                    | none => rfl
                                    | some rhs =>
                                        exfalso
                                        exact hnotMem (hNB.2.2.2.2.2 v hvlt (by simp [hfv]))
                                  simp only [σNext, hvlt, ↓reduceIte, hFinU.2 (.vFrame v) hnone, keyToTerm, substKey, πFwd]
                                · simp only [σNext, hvlt, ↓reduceIte, keyToTerm]
                        have hNewBindsAcyc : AcyclicVbinds (newBinds.map fun (v, t) => (.vFrame v, t)) := by
                          -- Every key occurring in any RHS of `newBinds` is UNBOUND in `newBinds` (depth ≤ 1)!
                          have hNoTwoStep : ∀ a b, VarStep (newBinds.map fun (v, t) => (.vFrame v, t)) a b →
                              lookupVar b (newBinds.map fun (v, t) => (.vFrame v, t)) = none := by
                            intro a b ⟨rhs, hlk, hocc⟩
                            rcases lookupVar_map_frame_exists hlk with ⟨v, _, hvp⟩
                            have hres := (hNB.2.2.2.2.1 (v, rhs) hvp).2.2.2.1 b hocc
                            rcases hres with ⟨w, rfl, hwUnb⟩
                            cases hlb : lookupVar (.vFrame w) (newBinds.map fun (v, t) => (.vFrame v, t)) with
                            | none => rfl
                            | some rhs2 =>
                                exfalso
                                rcases lookupVar_map_frame_exists hlb with ⟨w', heq, hwm⟩
                                cases heq
                                have hp2 := hNB.2.2.2.2.1 (w, rhs2) hwm
                                rcases hp2.2.2.2.2 with ⟨r0, hrlk, _, _⟩
                                rw [hwUnb hp2.1] at hrlk; cases hrlk
                          intro a hRa
                          cases hRa with
                          | single hs =>
                              have hnone := hNoTwoStep a a hs
                              rcases hs with ⟨_, hlk, _⟩
                              rw [hnone] at hlk; cases hlk
                          | trans hs hbc =>
                              have hnone := hNoTwoStep a _ hs
                              cases hbc with
                              | single hs2 => rcases hs2 with ⟨_, hlk, _⟩; rw [hnone] at hlk; cases hlk
                              | trans hs2 _ => rcases hs2 with ⟨_, hlk, _⟩; rw [hnone] at hlk; cases hlk
                        let keptOccs := st.occs.filter fun o => !(ot1.map Prod.snd).contains o.id
                        have hKeptNod : (keptOccs.map (·.id)).Nodup := by
                          have : ∀ (os : List OccEntry) (p : OccEntry → Bool),
                              (os.map (·.id)).Nodup → ((os.filter p).map (·.id)).Nodup := by
                            intro os p h
                            induction os with
                            | nil => simp
                            | cons x xs ih =>
                                have hc := List.nodup_cons.mp h
                                simp only [List.filter_cons]
                                cases hpx : p x with
                                | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih hc.2
                                | true =>
                                    simp only [↓reduceIte, List.map_cons, List.nodup_cons]
                                    refine ⟨fun hm => ?_, ih hc.2⟩
                                    rcases List.mem_map.mp hm with ⟨y, hy, hyid⟩
                                    exact hc.1 (List.mem_map.mpr ⟨y, (List.mem_filter.mp hy).1, hyid⟩)
                          exact this st.occs _ hOccsNod
                        have hOccsNod' : ((keptOccs ++ newOccsRev.reverse).map (·.id)).Nodup := by
                          rw [List.map_append, List.map_reverse]
                          apply list_nodup_append hKeptNod (list_nodup_reverse hFold.1)
                          intro id hid hm
                          rcases List.mem_map.mp hid with ⟨o, ho, rfl⟩
                          have hoMem : o ∈ st.occs := (List.mem_filter.mp ho).1
                          have hoBorn : o.id ∈ st.born := hBornCov o hoMem
                          rcases List.mem_map.mp (List.mem_reverse.mp hm) with ⟨o2, ho2, ho2id⟩
                          exact hFold.2.2.2 o2 ho2 (by simp) (ho2id ▸ hoBorn)
                        have hNextWF : ReachableStateWF {
                            nvars := nextVar, nnames := st.nnames + f.fresh,
                            nextId := nextId', born := born',
                            binds := newBinds, apart := settledApart,
                            occs := keptOccs ++ newOccsRev.reverse,
                            rev := st.rev + 1 } := by
                          refine ⟨⟨hNB.2.2.2.1, hNewBindsVR, ?_, hOccsNod', ⟨σNext st.nvars σ1 promFinal, hNewBindsUnif⟩⟩,
                            hNewBindsAcyc, ?_, ?_⟩
                          · intro o ho
                            rcases List.mem_append.mp ho with h1 | h2
                            · exact (varsInRange_mono hstLeNext).1 o.label (hOccsVR o (List.mem_filter.mp h1).1)
                            · exact (hFold.2.2.1 o (List.mem_reverse.mp h2)).2.2.2
                          · intro o ho
                            rcases List.mem_append.mp ho with h1 | h2
                            · exact hFold.2.1 o.id (hBornCov o (List.mem_filter.mp h1).1)
                            · exact (hFold.2.2.1 o (List.mem_reverse.mp h2)).1
                          · constructor
                            · intro v rhs hm
                              have hp := hNB.2.2.2.2.1 (v, rhs) hm
                              refine ⟨hp.2.1, fun i => ?_⟩
                              apply Bool.eq_false_iff.mpr
                              intro hloc
                              rcases hp.2.2.2.1 (.vLocal i) hloc with ⟨_, heq, _⟩
                              cases heq
                            · intro o ho
                              rcases List.mem_append.mp ho with h1 | h2
                              · exact hOccsFO o (List.mem_filter.mp h1).1
                              · have hp := hFold.2.2.1 o (List.mem_reverse.mp h2)
                                exact ⟨hp.2.1, hp.2.2.1⟩
                        have hMadeFresh : ∀ id ∈ computeMadeIds st.nextId st.born f.makes, id ∉ st.occs.map (·.id) := by
                          rw [← hMadeIdsRevEq, ← hNewOccsIds, ← List.map_reverse]
                          intro id hid hstMem
                          rcases List.mem_map.mp hid with ⟨oNew, hoNew, rfl⟩
                          rcases List.mem_map.mp hstMem with ⟨oOld, hoOld, hoEq⟩
                          have hOldBorn : oNew.id ∈ st.born := hoEq ▸ hBornCov oOld hoOld
                          exact hFold.2.2.2 oNew (List.mem_reverse.mp hoNew) (by simp) hOldBorn
                        have hOccsMemIff : ∀ id : OccId,
                            id ∈ ((keptOccs ++ newOccsRev.reverse).map (·.id)) ↔
                            (id ∈ st.occs.map (·.id) ∧ id ∉ f.takes.map Prod.snd) ∨
                            id ∈ computeMadeIds st.nextId st.born f.makes := by
                          intro id
                          rw [List.map_append, List.mem_append, List.map_reverse, hNewOccsIds, hMadeIdsRevEq, ← hotIdsEq]
                          constructor
                          · rintro (hkept | hmade)
                            · left
                              rcases List.mem_map.mp hkept with ⟨o, ho, rfl⟩
                              have hf := List.mem_filter.mp ho
                              refine ⟨List.mem_map.mpr ⟨o, hf.1, rfl⟩, ?_⟩
                              intro htak
                              have hc : (ot1.map Prod.snd).contains o.id = true := List.contains_iff_mem.mpr htak
                              have hf2 := hf.2
                              rw [hc] at hf2
                              cases hf2
                            · exact Or.inr hmade
                          · rintro (⟨hmem, hnot⟩ | hmade)
                            · left
                              rcases List.mem_map.mp hmem with ⟨o, ho, rfl⟩
                              refine List.mem_map.mpr ⟨o, List.mem_filter.mpr ⟨ho, ?_⟩, rfl⟩
                              have hcf : (ot1.map Prod.snd).contains o.id = false :=
                                Bool.eq_false_iff.mpr fun hc => hnot (List.contains_iff_mem.mp hc)
                              rw [hcf]; rfl
                            · exact Or.inr hmade
                        have hModelsPullback : ∀ σ : VarKey → Term,
                            (∀ v rhs, (v, rhs) ∈ newBinds → σ (.vFrame v) = substKey σ rhs) →
                            (∀ v rhs, (v, rhs) ∈ st.binds → σ (.vFrame v) = substKey σ rhs) := by
                          intro σ hModNew v rhs hvMem
                          let ρ : VarKey → Term := fun k =>
                            substKey σ (resolveFixed finalEnv.vbinds promFinal (rem0 + 1) (keyToTerm k))
                          have hAgree : ∀ w, w < st.nvars → ρ (.vFrame w) = σ (.vFrame w) := by
                            intro w hwlt
                            dsimp only [ρ, keyToTerm]
                            cases hlk : lookupVar (.vFrame w) finalEnv.vbinds with
                            | none => simp [resolveFixed, substKey, hlk]
                            | some rw0 =>
                                have hwin : w ∈ newBinds.map Prod.fst := hNB.2.2.2.2.2 w hwlt (by simp [hlk])
                                rcases List.mem_map.mp hwin with ⟨⟨w', rhs'⟩, hmem', hwEq⟩
                                dsimp only at hwEq; subst hwEq
                                have hp := hNB.2.2.2.2.1 (w', rhs') hmem'
                                rcases hp.2.2.2.2 with ⟨r1, hlk1, _, hrfx⟩
                                rw [hlk] at hlk1; cases hlk1
                                have heqR := hrfx promFinal hExt1F
                                have hmod := hModNew w' rhs' hmem'
                                simp only [resolveFixed, substKey, hlk]
                                rw [← heqR, ← hmod]
                          have hvRange := hBindsRange v rhs hvMem
                          have hvFO := hBindsFO v rhs hvMem
                          have hInitLk : lookupVar (.vFrame v) initEnv.vbinds = some rhs :=
                            lookupVar_map_frame hBindsNod hvMem
                          have hFinLk : lookupVar (.vFrame v) finalEnv.vbinds = some rhs :=
                            hFinExt (.vFrame v) rhs hInitLk
                          have hRemLe : finalEnv.vbinds.length ≤ rem0 := Nat.le_max_right _ _
                          have h1 : σ (.vFrame v) = ρ (.vFrame v) := (hAgree v hvRange.1).symm
                          have h2 : ρ (.vFrame v) = substKey σ (resolveFixed finalEnv.vbinds promFinal rem0 rhs) := by
                            simp only [ρ, keyToTerm, resolveFixed, substKey, hFinLk]
                          have h3 : substKey σ (resolveFixed finalEnv.vbinds promFinal rem0 rhs) = substKey ρ rhs :=
                            substKey_resolveFixed hFinAc hRemLe σ rhs
                          have h4 : substKey ρ rhs = substKey σ rhs :=
                            substKey_agree_frame_lt hAgree hvRange.2 hvFO.2
                          exact h1.trans (h2.trans (h3.trans h4))
                        exact {
                          wf := hNextWF
                          takesPresent := hTakesPres
                          readsPresent := hReadsPres
                          takeReadDisj := hTRDisj
                          madeIdsEq := hMadeIdsRevEq
                          madeFresh := hMadeFresh
                          occsMemIff := hOccsMemIff
                          modelsPullback := hModelsPullback
                        }

/-- Backwards-compatible specialization for generated rules and callers
that already carry an explicit-before-automatic certificate. -/
theorem reachableStateWF_fire_spec {st : State} {f : Firing} {res : StepResult}
    (hWF : ReachableStateWF st) (hFiringFO : FiringOpenFO f)
    (_hMakeOrd : NoExplicitAfterAuto f.makes) (hfire : fire st f = .admitted res) :
    FireStepSpec st f res :=
  reachableStateWF_fire_spec_unrestricted hWF hFiringFO hfire

/-- **Theorem 5c (Inductive Preservation of `ReachableStateWF` under `Core.fire`):**
    Corollary of `reachableStateWF_fire_spec`. -/
theorem reachableStateWF_fire_preserved {st : State} {f : Firing} {res : StepResult}
    (hWF : ReachableStateWF st)
    (hFiringFO : FiringOpenFO f)
    (hMakeOrd : NoExplicitAfterAuto f.makes)
    (hfire : fire st f = .admitted res) :
    ReachableStateWF res.nextState :=
  (reachableStateWF_fire_spec hWF hFiringFO hMakeOrd hfire).wf

/-- Direct `StateWF` corollary of `reachableStateWF_fire_preserved`. -/
theorem stateWF_fire_preserved {st : State} {f : Firing} {res : StepResult}
    (hWF : ReachableStateWF st) (hFiringFO : FiringOpenFO f)
    (hMakeOrd : NoExplicitAfterAuto f.makes)
    (hfire : fire st f = .admitted res) :
    StateWF res.nextState :=
  (reachableStateWF_fire_preserved hWF hFiringFO hMakeOrd hfire).1

#print axioms ufUnifyWorklist_sound_models
#print axioms ufUnifyWorklist_complete_models
#print axioms ufUnifyWorklist_clash_sound
#print axioms ufCycleCheckCert_yields_model
#print axioms ufUnifyAcyclic_sound
#print axioms findWatchVar_apart_sound
#print axioms findWatchVar_watch_unbound
#print axioms ufUnifyWorklist_trailCovers
#print axioms wakeDiseqFromMark_sound_witness
#print axioms ufRewind_after_bind
#print axioms ufRewind_restores_binds
#print axioms argIndexLookup_complete
#print axioms trialMatchRule_complete_of_unifiable
#print axioms trialMatchRule_complete
#print axioms occMatchesTrigger_complete
#print axioms isRuleAffected_complete_takes_reads
#print axioms isRuleAffected_complete_guards
#print axioms freshAutoId_not_mem
#print axioms stateWF_empty
#print axioms reachableStateWF_empty
/-- A real firing in which the explicit request would otherwise reuse the
first automatic identity. -/
theorem mixed_output_firing_made_ids :
    (match fire emptyState {
          makes := [{label := .code 1}, {label := .code 2, id := some 1}]
        } with
     | .admitted result => some result.madeIds
     | _ => none) = some [2, 1] := by
  decide +kernel

#print axioms mixed_output_firing_made_ids
#print axioms reachableStateWF_fire_spec_unrestricted
#print axioms reachableStateWF_fire_spec
#print axioms reachableStateWF_fire_preserved
#print axioms stateWF_fire_preserved
#print axioms instantiateRule_noExplicitAfterAuto

end TCalcSpec.EngineV2.Proofs
