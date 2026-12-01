namespace TCalcSpec.JointSearch

open scoped List

universe u
variable {α : Type u}

/-- Each added member fits the seed and the members already added. -/
def fitsExtension (fits : α → α → Bool) (seed : List α) : List α → Bool
  | [] => true
  | x :: xs => seed.all (fun y => fits y x) && fitsExtension fits (seed ++ [x]) xs

/-- Search in candidate order, trying inclusion before exclusion. -/
def first (fits : α → α → Bool) (admits : List α → Bool) (seed : List α) :
    List α → Option (List α)
  | [] => if admits seed then some [] else none
  | x :: xs =>
      if seed.all (fun y => fits y x) then
        match first fits admits (seed ++ [x]) xs with
        | some extension => some (x :: extension)
        | none => first fits admits seed xs
      else first fits admits seed xs

/-- Exhausting the search rules out every fitting ordered extension. -/
theorem none_refutes (fits : α → α → Bool) (admits : List α → Bool)
    {seed candidates extension : List α}
    (exhausted : first fits admits seed candidates = none)
    (listed : extension <+ candidates) (legal : fitsExtension fits seed extension = true) :
    admits (seed ++ extension) = false := by
  induction candidates generalizing seed extension with
  | nil =>
      have empty := List.sublist_nil.mp listed
      subst extension
      cases decide : admits seed with
      | false => simpa using decide
      | true => simp [first, decide] at exhausted
  | cons x xs ih =>
      by_cases compatible : seed.all (fun y => fits y x) = true
      · cases take : first fits admits (seed ++ [x]) xs with
        | some chosen => simp [first, compatible, take] at exhausted
        | none =>
            have skip : first fits admits seed xs = none := by
              simpa [first, compatible, take] using exhausted
            cases listed with
            | cons _ tail => exact ih skip tail legal
            | cons_cons _ tail =>
                have tailLegal : fitsExtension fits (seed ++ [x]) _ = true :=
                  (Bool.and_eq_true_iff.mp legal).2
                simpa only [List.append_assoc, List.singleton_append] using
                  ih take tail tailLegal
      · have skip : first fits admits seed xs = none := by
          simpa [first, compatible] using exhausted
        cases listed with
        | cons _ tail => exact ih skip tail legal
        | cons_cons _ tail => exact (compatible (Bool.and_eq_true_iff.mp legal).1).elim

/-- The returned extension is admitted and has no strictly larger admitted
extension containing it in the same candidate order. -/
theorem some_maximal (fits : α → α → Bool) (admits : List α → Bool)
    {seed candidates extension : List α}
    (distinct : candidates.Nodup) (found : first fits admits seed candidates = some extension) :
    extension <+ candidates ∧ fitsExtension fits seed extension = true ∧
      admits (seed ++ extension) = true ∧
      ∀ larger, larger <+ candidates → extension ⊆ larger →
        fitsExtension fits seed larger = true → admits (seed ++ larger) = true →
        larger = extension := by
  induction candidates generalizing seed extension with
  | nil =>
      by_cases accepted : admits seed = true
      · have empty : [] = extension := by simpa [first, accepted] using found
        subst extension
        exact ⟨List.Sublist.slnil, rfl, by simpa using accepted,
          fun _ listed _ _ _ => List.sublist_nil.mp listed⟩
      · simp [first, accepted] at found
  | cons x xs ih =>
      obtain ⟨notInTail, tailDistinct⟩ := List.nodup_cons.mp distinct
      have finishSkip (skip : first fits admits seed xs = some extension)
          (rejectTake : ∀ tail, tail <+ xs → fitsExtension fits seed (x :: tail) = true →
            admits (seed ++ (x :: tail)) = false) :
          extension <+ x :: xs ∧ fitsExtension fits seed extension = true ∧
            admits (seed ++ extension) = true ∧
            ∀ larger, larger <+ x :: xs → extension ⊆ larger →
              fitsExtension fits seed larger = true → admits (seed ++ larger) = true →
              larger = extension := by
        obtain ⟨listed, legal, accepted, maximal⟩ := ih tailDistinct skip
        refine ⟨listed.cons x, legal, accepted, ?_⟩
        intro larger listedL contains legalL acceptedL
        cases listedL with
        | cons _ tail => exact maximal _ tail contains legalL acceptedL
        | cons_cons _ tail =>
            have fails := rejectTake _ tail legalL
            rw [acceptedL] at fails
            cases fails
      by_cases compatible : seed.all (fun y => fits y x) = true
      · cases take : first fits admits (seed ++ [x]) xs with
        | none =>
            apply finishSkip (by simpa [first, compatible, take] using found)
            intro tail listed legal
            have tailLegal : fitsExtension fits (seed ++ [x]) tail = true :=
              (Bool.and_eq_true_iff.mp legal).2
            simpa only [List.append_assoc, List.singleton_append] using
              none_refutes fits admits take listed tailLegal
        | some suffix =>
            have chosen : x :: suffix = extension := by simpa [first, compatible, take] using found
            subst extension
            obtain ⟨listed, legal, accepted, maximal⟩ := ih tailDistinct take
            refine ⟨listed.cons_cons x, Bool.and_eq_true_iff.mpr ⟨compatible, legal⟩, ?_, ?_⟩
            · simpa only [List.append_assoc, List.singleton_append] using accepted
            · intro larger listedL contains legalL acceptedL
              cases listedL with
              | cons _ tail =>
                  exact (notInTail (tail.subset (contains List.mem_cons_self))).elim
              | cons_cons _ tail =>
                  have tailLegal : fitsExtension fits (seed ++ [x]) _ = true :=
                    (Bool.and_eq_true_iff.mp legalL).2
                  refine congrArg (List.cons x) (maximal _ tail ?_ tailLegal ?_)
                  · intro y inSuffix
                    rcases List.mem_cons.mp (contains (List.mem_cons_of_mem _ inSuffix)) with same | later
                    · subst y
                      exact (notInTail (listed.subset inSuffix)).elim
                    · exact later
                  · simpa only [List.append_assoc, List.singleton_append] using acceptedL
      · apply finishSkip (by simpa [first, compatible] using found)
        intro tail _ legal
        exact (compatible (Bool.and_eq_true_iff.mp legal).1).elim

#print axioms none_refutes
#print axioms some_maximal

/-! ## All-Incomparable-Maximal-Groups Enumeration (Include-First + Subsumption Pruning) -/

/-- Boolean subset check for reachable-set subsumption pruning. -/
def subsetBool [BEq α] (xs ys : List α) : Bool :=
  xs.all fun x => ys.contains x

theorem subsetBool_eq_true_iff [BEq α] [LawfulBEq α] {xs ys : List α} :
    subsetBool xs ys = true ↔ xs ⊆ ys := by
  simp [subsetBool, List.all_eq_true, List.subset_def]

theorem fitsExtension_all_seed (fits : α → α → Bool) :
    ∀ {seed ext : List α}, fitsExtension fits seed ext = true →
      ∀ y ∈ ext, seed.all (fun c => fits c y) = true
  | _, [], _, _, hy => nomatch hy
  | seed, x :: xs, h, y, hy => by
      simp only [fitsExtension, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact h.1
      · have hxs := fitsExtension_all_seed fits h.2 y hmem
        simp only [List.all_append, Bool.and_eq_true] at hxs
        exact hxs.1

theorem fitsExtension_subset_reachable (fits : α → α → Bool) {seed remaining ext : List α}
    (hsub : ext <+ remaining) (hfit : fitsExtension fits seed ext = true) :
    seed ++ ext ⊆ seed ++ remaining.filter (fun y => seed.all (fun c => fits c y)) := by
  intro u hu
  rcases List.mem_append.mp hu with hs | he
  · exact List.mem_append_left _ hs
  · exact List.mem_append_right _
      (List.mem_filter.mpr ⟨hsub.subset he, fitsExtension_all_seed fits hfit u he⟩)

theorem sublist_eq_of_subset_antisymm :
    ∀ {base a b : List α}, base.Nodup → a <+ base → b <+ base → a ⊆ b → b ⊆ a → a = b
  | [], a, b, _, ha, hb, _, _ => by
      rw [List.sublist_nil.mp ha, List.sublist_nil.mp hb]
  | x :: xs, a, b, hnod, ha, hb, hab, hba => by
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnod
      cases ha with
      | cons _ ha' =>
          cases hb with
          | cons _ hb' => exact sublist_eq_of_subset_antisymm hxs ha' hb' hab hba
          | cons_cons _ hb' => exact (hx (ha'.subset (hba List.mem_cons_self))).elim
      | cons_cons _ ha' =>
          cases hb with
          | cons _ hb' => exact (hx (hb'.subset (hab List.mem_cons_self))).elim
          | cons_cons _ hb' =>
              refine congrArg (x :: ·) (sublist_eq_of_subset_antisymm hxs ha' hb' ?_ ?_)
              · intro y hy
                rcases List.mem_cons.mp (hab (List.mem_cons_of_mem x hy)) with rfl | h'
                · exact (hx (ha'.subset hy)).elim
                · exact h'
              · intro y hy
                rcases List.mem_cons.mp (hba (List.mem_cons_of_mem x hy)) with rfl | h'
                · exact (hx (hb'.subset hy)).elim
                · exact h'

/-- Include-first maximal-group enumerator with reachable-set subsumption pruning. -/
def allMaximalAux [BEq α] (fits : α → α → Bool) (admits : List α → Bool)
    (seed : List α) (remaining : List α) (acc : List (List α)) : List (List α) :=
  let reachable := seed ++ remaining.filter (fun y => seed.all (fun c => fits c y))
  if acc.any (fun m => subsetBool reachable m) then
    acc
  else
    match remaining with
    | [] => if admits seed then seed :: acc else acc
    | x :: xs =>
        let acc1 :=
          if seed.all (fun c => fits c x) then
            allMaximalAux fits admits (seed ++ [x]) xs acc
          else acc
        allMaximalAux fits admits seed xs acc1

def allMaximal [BEq α] (fits : α → α → Bool) (admits : List α → Bool)
    (candidates : List α) : List (List α) :=
  (allMaximalAux fits admits [] candidates []).reverse

def Incomparable (acc : List (List α)) : Prop :=
  List.Pairwise (fun a b => ¬ (a ⊆ b) ∧ ¬ (b ⊆ a)) acc

def NoSubOfFuture (fits : α → α → Bool) (seed remaining : List α) (acc : List (List α)) : Prop :=
  ∀ m ∈ acc, ∀ ext, ext <+ remaining → fitsExtension fits seed ext = true → ¬ (m ⊆ seed ++ ext)

theorem allMaximalAux_spec [BEq α] [LawfulBEq α]
    (fits : α → α → Bool) (admits : List α → Bool) :
    ∀ (remaining seed : List α) (acc : List (List α)),
      (seed ++ remaining).Nodup →
      Incomparable acc →
      NoSubOfFuture fits seed remaining acc →
      let out := allMaximalAux fits admits seed remaining acc
      (∃ added, out = added ++ acc ∧
        ∀ m ∈ added, ∃ ext, ext <+ remaining ∧ fitsExtension fits seed ext = true ∧
          m = seed ++ ext ∧ admits m = true) ∧
      Incomparable out ∧
      (∀ ext, ext <+ remaining → fitsExtension fits seed ext = true →
        admits (seed ++ ext) = true → ∃ m ∈ out, seed ++ ext ⊆ m)
  | [], seed, acc, _, hinc, hfut => by
      dsimp only [allMaximalAux]
      by_cases hpr : acc.any (fun m => subsetBool (seed ++ [].filter (fun y => seed.all (fun c => fits c y))) m) = true
      · simp only [hpr, ↓reduceIte]
        refine ⟨⟨[], rfl, fun _ h => nomatch h⟩, hinc, ?_⟩
        intro ext hext _ _
        have hnil := List.sublist_nil.mp hext
        subst hnil
        simp only [List.filter_nil, List.append_nil, List.any_eq_true, subsetBool_eq_true_iff] at hpr
        rcases hpr with ⟨m, hm, hsub⟩
        exact ⟨m, hm, by simpa using hsub⟩
      · simp only [hpr, Bool.false_eq_true, ↓reduceIte]
        by_cases hadm : admits seed = true
        · simp only [hadm, ↓reduceIte]
          refine ⟨⟨[seed], rfl, ?_⟩, ?_, ?_⟩
          · intro m hm
            have hEq : m = seed := List.mem_singleton.mp hm
            exact ⟨[], List.Sublist.slnil, rfl, by simpa using hEq, by simpa [hEq] using hadm⟩
          · refine List.pairwise_cons.mpr ⟨?_, hinc⟩
            intro m hm
            refine ⟨?_, ?_⟩
            · intro hsub
              apply hpr
              simp only [List.filter_nil, List.append_nil, List.any_eq_true, subsetBool_eq_true_iff]
              exact ⟨m, hm, hsub⟩
            · have hn := hfut m hm [] List.Sublist.slnil rfl
              simpa using hn
          · intro ext hext _ _
            have hnil := List.sublist_nil.mp hext
            subst hnil
            exact ⟨seed, List.mem_cons_self, by simp⟩
        · simp only [hadm, Bool.false_eq_true, ↓reduceIte]
          refine ⟨⟨[], rfl, fun _ h => nomatch h⟩, hinc, ?_⟩
          intro ext hext _ hok
          have hnil := List.sublist_nil.mp hext
          subst hnil
          simp at hok
          exact (hadm hok).elim
  | x :: xs, seed, acc, hnod, hinc, hfut => by
      dsimp only [allMaximalAux]
      by_cases hpr : acc.any (fun m => subsetBool (seed ++ (x :: xs).filter (fun y => seed.all (fun c => fits c y))) m) = true
      · simp only [hpr, ↓reduceIte]
        refine ⟨⟨[], rfl, fun _ h => nomatch h⟩, hinc, ?_⟩
        intro ext hext hfit _
        simp only [List.any_eq_true, subsetBool_eq_true_iff] at hpr
        rcases hpr with ⟨m, hm, hsub⟩
        exact ⟨m, hm, fun u hu => hsub (fitsExtension_subset_reachable fits hext hfit hu)⟩
      · simp only [hpr, Bool.false_eq_true, ↓reduceIte]
        have hnod_inc : ((seed ++ [x]) ++ xs).Nodup := by simpa [List.append_assoc] using hnod
        have hnod_exc : (seed ++ xs).Nodup := by
          have hsub : seed ++ xs <+ seed ++ (x :: xs) :=
            List.Sublist.append (List.Sublist.refl seed) (List.Sublist.cons x (List.Sublist.refl xs))
          exact hnod.sublist hsub
        have hx_not_seed_xs : x ∉ seed ∧ x ∉ xs := by
          rw [List.nodup_append] at hnod
          have hnx : x ∉ xs := (List.nodup_cons.mp hnod.2.1).1
          have hns : x ∉ seed := fun hs => hnod.2.2 x hs x List.mem_cons_self rfl
          exact ⟨hns, hnx⟩
        -- Include branch
        have hbranch1 :
            let acc1 :=
              if seed.all (fun c => fits c x) then
                allMaximalAux fits admits (seed ++ [x]) xs acc
              else acc
            (∃ added1, acc1 = added1 ++ acc ∧
              ∀ m ∈ added1, ∃ ext, ext <+ x :: xs ∧ fitsExtension fits seed ext = true ∧
                m = seed ++ ext ∧ admits m = true ∧ x ∈ m) ∧
            Incomparable acc1 ∧
            (∀ ext, ext <+ xs → fitsExtension fits seed (x :: ext) = true →
              admits (seed ++ (x :: ext)) = true → ∃ m ∈ acc1, seed ++ (x :: ext) ⊆ m) := by
          by_cases hfx : seed.all (fun c => fits c x) = true
          · simp only [hfx, ↓reduceIte]
            have hfut1 : NoSubOfFuture fits (seed ++ [x]) xs acc := by
              intro m hm ext hext hfit1
              have hfitx : fitsExtension fits seed (x :: ext) = true :=
                Bool.and_eq_true_iff.mpr ⟨hfx, hfit1⟩
              simpa [List.append_assoc] using hfut m hm (x :: ext) (hext.cons_cons x) hfitx
            obtain ⟨⟨added1, hacc1, hadd1_ok⟩, hinc1, hcov1⟩ :=
              allMaximalAux_spec fits admits xs (seed ++ [x]) acc hnod_inc hinc hfut1
            refine ⟨⟨added1, hacc1, ?_⟩, hinc1, ?_⟩
            · intro m hm
              obtain ⟨ext1, hext1, hfit1, hmEq, hadm1⟩ := hadd1_ok m hm
              refine ⟨x :: ext1, hext1.cons_cons x, Bool.and_eq_true_iff.mpr ⟨hfx, hfit1⟩, ?_, hadm1, ?_⟩
              · simpa [List.append_assoc] using hmEq
              · rw [hmEq]; simp
            · intro ext hext hfitx hadmx
              have hfit1 : fitsExtension fits (seed ++ [x]) ext = true :=
                (Bool.and_eq_true_iff.mp hfitx).2
              have hadm1 : admits ((seed ++ [x]) ++ ext) = true := by
                simpa [List.append_assoc] using hadmx
              obtain ⟨m, hm, hsub⟩ := hcov1 ext hext hfit1 hadm1
              exact ⟨m, hm, by simpa [List.append_assoc] using hsub⟩
          · simp only [hfx, Bool.false_eq_true, ↓reduceIte]
            refine ⟨⟨[], rfl, fun _ h => nomatch h⟩, hinc, ?_⟩
            intro ext _ hfitx _
            exact (hfx (Bool.and_eq_true_iff.mp hfitx).1).elim
        dsimp only at hbranch1
        generalize (if seed.all (fun c => fits c x) then
            allMaximalAux fits admits (seed ++ [x]) xs acc
          else acc) = acc1 at hbranch1 ⊢
        obtain ⟨⟨added1, hacc1, hadd1_ok⟩, hinc1, hcov1⟩ := hbranch1
        have hfut2 : NoSubOfFuture fits seed xs acc1 := by
          intro m hm ext hext hfit hsub
          rw [hacc1] at hm
          rcases List.mem_append.mp hm with h1 | h0
          · obtain ⟨_, _, _, _, _, hxInM⟩ := hadd1_ok m h1
            have hxInSE := hsub hxInM
            rcases List.mem_append.mp hxInSE with hxs1 | hxs2
            · exact hx_not_seed_xs.1 hxs1
            · exact hx_not_seed_xs.2 (hext.subset hxs2)
          · exact hfut m h0 ext (hext.cons x) hfit hsub
        obtain ⟨⟨added2, hacc2, hadd2_ok⟩, hinc2, hcov2⟩ :=
          allMaximalAux_spec fits admits xs seed acc1 hnod_exc hinc1 hfut2
        refine ⟨⟨added2 ++ added1, by rw [hacc2, hacc1, List.append_assoc], ?_⟩, hinc2, ?_⟩
        · intro m hm
          rcases List.mem_append.mp hm with h2 | h1
          · obtain ⟨ext, hext, hfit, hmEq, hadm⟩ := hadd2_ok m h2
            exact ⟨ext, hext.cons x, hfit, hmEq, hadm⟩
          · obtain ⟨ext, hext, hfit, hmEq, hadm, _⟩ := hadd1_ok m h1
            exact ⟨ext, hext, hfit, hmEq, hadm⟩
        · intro ext hext hfit hadm
          cases hext with
          | cons _ tail => exact hcov2 ext tail hfit hadm
          | cons_cons _ tail =>
              obtain ⟨m, hm1, hsub⟩ := hcov1 _ tail hfit hadm
              exact ⟨m, by rw [hacc2]; exact List.mem_append_right _ hm1, hsub⟩

theorem allMaximal_sound [BEq α] [LawfulBEq α]
    (fits : α → α → Bool) (admits : List α → Bool) {candidates : List α}
    (distinct : candidates.Nodup) {m : List α}
    (hm : m ∈ allMaximal fits admits candidates) :
    m <+ candidates ∧ fitsExtension fits [] m = true ∧ admits m = true := by
  have hspec := allMaximalAux_spec fits admits candidates [] [] distinct
    List.Pairwise.nil (fun _ h => nomatch h)
  rcases hspec.1 with ⟨added, hEq, hOk⟩
  have hm' : m ∈ added := by
    have : m ∈ allMaximalAux fits admits [] candidates [] := List.mem_reverse.mp hm
    simpa [hEq] using this
  obtain ⟨ext, hext, hfit, rfl, hadm⟩ := hOk m hm'
  exact ⟨hext, hfit, hadm⟩

theorem allMaximal_covers [BEq α] [LawfulBEq α]
    (fits : α → α → Bool) (admits : List α → Bool) {candidates : List α}
    (distinct : candidates.Nodup) {g : List α}
    (hsub : g <+ candidates) (hfit : fitsExtension fits [] g = true) (hadm : admits g = true) :
    ∃ m ∈ allMaximal fits admits candidates, g ⊆ m := by
  have hspec := allMaximalAux_spec fits admits candidates [] [] distinct
    List.Pairwise.nil (fun _ h => nomatch h)
  obtain ⟨m, hm, hgm⟩ := hspec.2.2 g hsub hfit (by simpa using hadm)
  exact ⟨m, List.mem_reverse.mpr hm, by simpa using hgm⟩

theorem allMaximal_antichain [BEq α] [LawfulBEq α]
    (fits : α → α → Bool) (admits : List α → Bool) {candidates : List α}
    (distinct : candidates.Nodup) :
    Incomparable (allMaximal fits admits candidates) := by
  have hspec := allMaximalAux_spec fits admits candidates [] [] distinct
    List.Pairwise.nil (fun _ h => nomatch h)
  unfold allMaximal Incomparable
  exact List.pairwise_reverse.mpr (hspec.2.1.imp fun h => ⟨h.2, h.1⟩)

theorem incomparable_eq_of_subset :
    ∀ {l : List (List α)}, Incomparable l → ∀ {a b}, a ∈ l → b ∈ l → a ⊆ b → a = b
  | [], _, _, _, ha, _, _ => nomatch ha
  | _ :: _, hinc, _, _, ha, hb, hab => by
      obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hinc
      rcases List.mem_cons.mp ha with rfl | ha'
      · rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exact ((hx _ hb').1 hab).elim
      · rcases List.mem_cons.mp hb with rfl | hb'
        · exact ((hx _ ha').2 hab).elim
        · exact incomparable_eq_of_subset hxs ha' hb' hab

theorem allMaximal_maximal [BEq α] [LawfulBEq α]
    (fits : α → α → Bool) (admits : List α → Bool) {candidates : List α}
    (distinct : candidates.Nodup) {m : List α}
    (hm : m ∈ allMaximal fits admits candidates) :
    m <+ candidates ∧ fitsExtension fits [] m = true ∧ admits m = true ∧
      ∀ g, g <+ candidates → m ⊆ g → fitsExtension fits [] g = true → admits g = true → g = m := by
  obtain ⟨hsubM, hfitM, hadmM⟩ := allMaximal_sound fits admits distinct hm
  refine ⟨hsubM, hfitM, hadmM, ?_⟩
  intro g hsubG hmg hfitG hadmG
  obtain ⟨m', hm', hgm'⟩ := allMaximal_covers fits admits distinct hsubG hfitG hadmG
  have hmm' : m ⊆ m' := fun x hx => hgm' (hmg hx)
  have hinc := allMaximal_antichain fits admits distinct
  have hmEq : m = m' := incomparable_eq_of_subset hinc hm hm' hmm'
  subst hmEq
  exact sublist_eq_of_subset_antisymm distinct hsubG hsubM hgm' hmg

/-- Three-way oracle outcome distinguishing budget exhaustion from refusal. -/
inductive EvalVerdict where
  | admitted
  | refused
  | budgetExhausted
  deriving Repr, BEq

/-- Budgeted variant of `allMaximal` that aborts with `finished = false` whenever
    either the solver returns `.budgetExhausted` or `evalBudget` reaches `some 0`. -/
def allMaximalBudgetedAux [BEq α] (fits : α → α → Bool) (eval : List α → EvalVerdict)
    (seed : List α) (remaining : List α)
    (acc : List (List α)) (evalBudget : Option Nat) :
    List (List α) × Option Nat × Bool :=
  let reachable := seed ++ remaining.filter (fun y => seed.all (fun c => fits c y))
  if acc.any (fun m => subsetBool reachable m) then
    (acc, evalBudget, true)
  else
    match remaining with
    | [] =>
        if seed.isEmpty then (acc, evalBudget, true)
        else
          match evalBudget with
          | some 0 => (acc, some 0, false)
          | _ =>
              let nextBudget := evalBudget.map (· - 1)
              match eval seed with
              | .admitted => (seed :: acc, nextBudget, true)
              | .refused => (acc, nextBudget, true)
              | .budgetExhausted => (acc, nextBudget, false)
    | x :: xs =>
        let (acc1, b1, ok1) :=
          if seed.all (fun c => fits c x) then
            allMaximalBudgetedAux fits eval (seed ++ [x]) xs acc evalBudget
          else (acc, evalBudget, true)
        if !ok1 then (acc1, b1, false)
        else allMaximalBudgetedAux fits eval seed xs acc1 b1

def allMaximalBudgeted [BEq α] (fits : α → α → Bool) (eval : List α → EvalVerdict)
    (candidates : List α) (maxEvals : Option Nat := none) :
    List (List α) × Bool :=
  let (acc, _, fin) := allMaximalBudgetedAux fits eval [] candidates [] maxEvals
  (acc.reverse, fin)

theorem allMaximalBudgetedAux_finished_eq [BEq α]
    (fits : α → α → Bool) (eval : List α → EvalVerdict) (admits : List α → Bool)
    (hempty : admits [] = false)
    (heq : ∀ xs, xs ≠ [] →
      (eval xs = .admitted → admits xs = true) ∧
      (eval xs = .refused → admits xs = false)) :
    ∀ (remaining seed : List α) (acc : List (List α)) (b : Option Nat)
      (out : List (List α)) (b' : Option Nat),
      allMaximalBudgetedAux fits eval seed remaining acc b = (out, b', true) →
      out = allMaximalAux fits admits seed remaining acc
  | [], seed, acc, b, out, b', hrun => by
      dsimp only [allMaximalBudgetedAux, allMaximalAux] at hrun ⊢
      by_cases hpr : acc.any (fun m => subsetBool (seed ++ [].filter (fun y => seed.all (fun c => fits c y))) m) = true
      · simp only [hpr, ↓reduceIte, Prod.mk.injEq] at hrun ⊢
        exact hrun.1.symm
      · simp only [hpr, Bool.false_eq_true, ↓reduceIte] at hrun ⊢
        cases seed with
        | nil =>
            simp only [List.isEmpty_nil, ↓reduceIte, Prod.mk.injEq] at hrun
            simp [hempty, hrun.1]
        | cons s ss =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hrun
            have hne : s :: ss ≠ [] := List.cons_ne_nil s ss
            cases b with
            | none =>
                cases hev : eval (s :: ss) with
                | admitted =>
                    simp only [hev, Prod.mk.injEq] at hrun
                    simp [(heq _ hne).1 hev, hrun.1]
                | refused =>
                    simp only [hev, Prod.mk.injEq] at hrun
                    simp [(heq _ hne).2 hev, hrun.1]
                | budgetExhausted => simp [hev] at hrun
            | some k =>
                cases k with
                | zero => simp at hrun
                | succ k' =>
                    cases hev : eval (s :: ss) with
                    | admitted =>
                        simp only [hev, Prod.mk.injEq] at hrun
                        simp [(heq _ hne).1 hev, hrun.1]
                    | refused =>
                        simp only [hev, Prod.mk.injEq] at hrun
                        simp [(heq _ hne).2 hev, hrun.1]
                    | budgetExhausted => simp [hev] at hrun
  | x :: xs, seed, acc, b, out, b', hrun => by
      dsimp only [allMaximalBudgetedAux, allMaximalAux] at hrun ⊢
      by_cases hpr : acc.any (fun m => subsetBool (seed ++ (x :: xs).filter (fun y => seed.all (fun c => fits c y))) m) = true
      · simp only [hpr, ↓reduceIte, Prod.mk.injEq] at hrun ⊢
        exact hrun.1.symm
      · simp only [hpr, Bool.false_eq_true, ↓reduceIte] at hrun ⊢
        by_cases hfx : seed.all (fun c => fits c x) = true
        · simp only [hfx, ↓reduceIte] at hrun ⊢
          cases h1 : allMaximalBudgetedAux fits eval (seed ++ [x]) xs acc b with
          | mk acc1 rest1 =>
              cases rest1 with
              | mk b1 ok1 =>
                  rw [h1] at hrun
                  cases ok1 with
                  | false => simp at hrun
                  | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
                      have hacc1 := allMaximalBudgetedAux_finished_eq fits eval admits hempty heq
                        xs (seed ++ [x]) acc b acc1 b1 h1
                      have hacc2 := allMaximalBudgetedAux_finished_eq fits eval admits hempty heq
                        xs seed acc1 b1 out b' hrun
                      rw [hacc2, hacc1]
        · simp only [hfx, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hrun ⊢
          exact allMaximalBudgetedAux_finished_eq fits eval admits hempty heq
            xs seed acc b out b' hrun

theorem allMaximalBudgeted_finished_eq [BEq α]
    (fits : α → α → Bool) (eval : List α → EvalVerdict) (admits : List α → Bool)
    (hempty : admits [] = false)
    (heq : ∀ xs, xs ≠ [] →
      (eval xs = .admitted → admits xs = true) ∧
      (eval xs = .refused → admits xs = false))
    {candidates : List α} {maxEvals : Option Nat} {res : List (List α)}
    (hfin : allMaximalBudgeted fits eval candidates maxEvals = (res, true)) :
    res = allMaximal fits admits candidates := by
  unfold allMaximalBudgeted at hfin
  cases h : allMaximalBudgetedAux fits eval [] candidates [] maxEvals with
  | mk acc rest =>
      cases rest with
      | mk b' ok =>
          rw [h] at hfin
          simp only [Prod.mk.injEq] at hfin
          rcases hfin with ⟨rfl, rfl⟩
          have hacc := allMaximalBudgetedAux_finished_eq fits eval admits hempty heq
            candidates [] [] maxEvals acc b' h
          simp [allMaximal, hacc]

#print axioms allMaximal_sound
#print axioms allMaximal_covers
#print axioms allMaximal_antichain
#print axioms allMaximal_maximal
#print axioms allMaximalBudgeted_finished_eq

end TCalcSpec.JointSearch
