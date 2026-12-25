import OMAStatements.S_mo_463426

open OMA.S_mo_463426

namespace OMA.S_mo_463426_proof

private lemma tasepOpenStep_mono {n : ℕ} (ev : Option (Fin n)) {η₁ η₂ : Fin n → Bool}
    (h : configLe η₁ η₂) : configLe (tasepOpenStep ev η₁) (tasepOpenStep ev η₂) := by
  intro j hj
  cases ev with
  | none =>
    simp only [tasepOpenStep] at hj ⊢
    by_cases h0 : j.1 = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte] at hj ⊢
      exact h j hj
  | some i =>
    by_cases hlt : i.1 + 1 < n
    · simp only [tasepOpenStep, dif_pos hlt] at hj ⊢
      by_cases h1 : η₁ i = true ∧ η₁ ⟨i.1 + 1, hlt⟩ = false
      · rw [if_pos h1] at hj
        by_cases h2 : η₂ i = true ∧ η₂ ⟨i.1 + 1, hlt⟩ = false
        · rw [if_pos h2]
          by_cases hji : j = i
          · simp [hji] at hj
          · by_cases hji' : j = ⟨i.1 + 1, hlt⟩
            · rw [if_neg hji, if_pos hji']
            · simp only [hji, hji', ↓reduceIte] at hj ⊢
              exact h j hj
        · rw [if_neg h2]
          have h2i : η₂ i = true := h i h1.1
          have h2i' : η₂ ⟨i.1 + 1, hlt⟩ = true := by
            cases hval : η₂ ⟨i.1 + 1, hlt⟩
            · exfalso; exact h2 ⟨h2i, hval⟩
            · rfl
          by_cases hji : j = i
          · simp [hji] at hj
          · by_cases hji' : j = ⟨i.1 + 1, hlt⟩
            · subst hji'; exact h2i'
            · simp only [hji, hji', ↓reduceIte] at hj
              exact h j hj
      · rw [if_neg h1] at hj
        by_cases h2 : η₂ i = true ∧ η₂ ⟨i.1 + 1, hlt⟩ = false
        · rw [if_pos h2]
          have h1i' : η₁ ⟨i.1 + 1, hlt⟩ = false := by
            cases hval : η₁ ⟨i.1 + 1, hlt⟩
            · rfl
            · exfalso
              have := h ⟨i.1 + 1, hlt⟩ hval
              rw [h2.2] at this
              cases this
          have h1i : η₁ i = false := by
            cases hval : η₁ i
            · rfl
            · exfalso; exact h1 ⟨hval, h1i'⟩
          by_cases hji : j = i
          · subst hji; rw [h1i] at hj; cases hj
          · by_cases hji' : j = ⟨i.1 + 1, hlt⟩
            · rw [if_neg hji, if_pos hji']
            · simp only [hji, hji', ↓reduceIte]
              exact h j hj
        · rw [if_neg h2]
          exact h j hj
    · simp only [tasepOpenStep, dif_neg hlt] at hj ⊢
      by_cases hji : j = i
      · simp [hji] at hj
      · simp only [hji, ↓reduceIte] at hj ⊢
        exact h j hj

private lemma tasepOpenRun_mono {n : ℕ} (events : List (Option (Fin n))) :
    ∀ (η₁ η₂ : Fin n → Bool) (p₁ p₂ : ℕ),
      configLe η₁ η₂ →
      configLe (tasepOpenRun events (η₁, p₁)).1 (tasepOpenRun events (η₂, p₂)).1 := by
  induction events with
  | nil => intro η₁ η₂ p₁ p₂ h; exact h
  | cons ev rest ih =>
    intro η₁ η₂ p₁ p₂ h
    exact ih _ _ _ _ (tasepOpenStep_mono ev h)

private lemma le_tasepOpenPosStep {n : ℕ} (ev : Option (Fin n)) (η : Fin n → Bool) (p : ℕ) :
    p ≤ tasepOpenPosStep ev η p := by
  cases ev with
  | none => exact le_rfl
  | some i =>
    simp only [tasepOpenPosStep]
    by_cases hpi : p = i.1
    · subst hpi
      simp only [↓reduceIte]
      by_cases hlt : i.1 + 1 < n
      · simp only [dif_pos hlt]
        split_ifs <;> omega
      · simp only [dif_neg hlt]
        split_ifs
        · exact Nat.le_of_lt i.2
        · exact le_rfl
    · simp [hpi]

private lemma tasepOpenPosStep_le_succ {n : ℕ} (ev : Option (Fin n)) (η : Fin n → Bool) (p : ℕ) :
    tasepOpenPosStep ev η p ≤ p + 1 := by
  cases ev with
  | none => simp only [tasepOpenPosStep]; omega
  | some i =>
    simp only [tasepOpenPosStep]
    by_cases hpi : p = i.1
    · subst hpi
      simp only [↓reduceIte]
      by_cases hlt : i.1 + 1 < n
      · simp only [dif_pos hlt]
        split_ifs <;> omega
      · simp only [dif_neg hlt]
        have hi := i.2
        split_ifs <;> omega
    · simp only [hpi, ↓reduceIte]; omega

private lemma tasepOpen_valid_step {n : ℕ} (ev : Option (Fin n)) (η : Fin n → Bool) (p : ℕ)
    (hp : p ≤ n) (hocc : ∀ h : p < n, η ⟨p, h⟩ = true) :
    tasepOpenPosStep ev η p ≤ n ∧
    (∀ h : tasepOpenPosStep ev η p < n,
      tasepOpenStep ev η ⟨tasepOpenPosStep ev η p, h⟩ = true) := by
  cases ev with
  | none =>
    refine ⟨hp, fun h => ?_⟩
    simp only [tasepOpenPosStep] at h ⊢
    simp only [tasepOpenStep]
    by_cases h0 : p = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      exact hocc h
  | some i =>
    by_cases hpi : p = i.1
    · subst hpi
      by_cases hlt : i.1 + 1 < n
      · by_cases hj : η i = true ∧ η ⟨i.1 + 1, hlt⟩ = false
        · have hpos : tasepOpenPosStep (some i) η i.1 = i.1 + 1 := by
            simp [tasepOpenPosStep, dif_pos hlt, hj]
          rw [hpos]
          refine ⟨by omega, fun h => ?_⟩
          simp only [tasepOpenStep, dif_pos hlt, hj, and_self, ↓reduceIte]
          have hne : (⟨i.1 + 1, h⟩ : Fin n) ≠ i := by
            intro heq
            have : i.1 + 1 = i.1 := congrArg Fin.val heq
            omega
          simp [hne]
        · have hpos : tasepOpenPosStep (some i) η i.1 = i.1 := by
            simp [tasepOpenPosStep, dif_pos hlt, hj]
          rw [hpos]
          refine ⟨hp, fun h => ?_⟩
          simp only [tasepOpenStep, dif_pos hlt, hj, ↓reduceIte]
          exact hocc h
      · have hi : η i = true := hocc i.2
        have hpos : tasepOpenPosStep (some i) η i.1 = n := by
          simp [tasepOpenPosStep, dif_neg hlt, hi]
        rw [hpos]
        exact ⟨le_rfl, fun h => by omega⟩
    · have hpos : tasepOpenPosStep (some i) η p = p := by
        simp [tasepOpenPosStep, hpi]
      rw [hpos]
      refine ⟨hp, fun h => ?_⟩
      have hne : (⟨p, h⟩ : Fin n) ≠ i := by
        intro heq
        exact hpi (congrArg Fin.val heq)
      by_cases hlt : i.1 + 1 < n
      · simp only [tasepOpenStep, dif_pos hlt]
        split_ifs
        · simp only [hne, ↓reduceIte]
          split_ifs
          · rfl
          · exact hocc h
        · exact hocc h
      · simp only [tasepOpenStep, dif_neg hlt, hne, ↓reduceIte]
        exact hocc h

private lemma tasepOpenPosStep_mono {n : ℕ} (ev : Option (Fin n))
    {η₁ η₂ : Fin n → Bool} {p₁ p₂ : ℕ}
    (hle : configLe η₁ η₂) (hp : p₂ ≤ p₁)
    (hocc₁ : ∀ h : p₁ < n, η₁ ⟨p₁, h⟩ = true) :
    tasepOpenPosStep ev η₂ p₂ ≤ tasepOpenPosStep ev η₁ p₁ := by
  by_cases hltp : p₂ < p₁
  · have h1 := tasepOpenPosStep_le_succ ev η₂ p₂
    have h2 := le_tasepOpenPosStep ev η₁ p₁
    omega
  · have heq : p₂ = p₁ := by omega
    subst heq
    cases ev with
    | none => exact le_rfl
    | some i =>
      by_cases hpi : p₂ = i.1
      · subst hpi
        have h1i : η₁ i = true := hocc₁ i.2
        by_cases hlt : i.1 + 1 < n
        · simp only [tasepOpenPosStep, ↓reduceIte, dif_pos hlt]
          by_cases h2 : η₂ i = true ∧ η₂ ⟨i.1 + 1, hlt⟩ = false
          · have h1i' : η₁ ⟨i.1 + 1, hlt⟩ = false := by
              cases hval : η₁ ⟨i.1 + 1, hlt⟩
              · rfl
              · exfalso
                have := hle ⟨i.1 + 1, hlt⟩ hval
                rw [h2.2] at this
                cases this
            simp [h2, h1i, h1i']
          · simp only [h2, ↓reduceIte]
            split_ifs <;> omega
        · simp only [tasepOpenPosStep, ↓reduceIte, dif_neg hlt, h1i, ↓reduceIte]
          have hi := i.2
          split_ifs <;> omega
      · simp [tasepOpenPosStep, hpi]

private lemma tasepOpenRun_pos_mono {n : ℕ} (events : List (Option (Fin n))) :
    ∀ (η₁ η₂ : Fin n → Bool) (p₁ p₂ : ℕ),
      configLe η₁ η₂ → p₂ ≤ p₁ →
      p₁ ≤ n → (∀ h : p₁ < n, η₁ ⟨p₁, h⟩ = true) →
      (tasepOpenRun events (η₂, p₂)).2 ≤ (tasepOpenRun events (η₁, p₁)).2 ∧
      (tasepOpenRun events (η₁, p₁)).2 ≤ n := by
  induction events with
  | nil =>
    intro η₁ η₂ p₁ p₂ _ hp hle _
    exact ⟨hp, hle⟩
  | cons ev rest ih =>
    intro η₁ η₂ p₁ p₂ hconfig hp hle hocc
    have hval := tasepOpen_valid_step ev η₁ p₁ hle hocc
    exact ih _ _ _ _
      (tasepOpenStep_mono ev hconfig)
      (tasepOpenPosStep_mono ev hconfig hp hocc)
      hval.1 hval.2

private def openLeInf {n : ℕ} (ηo : Fin n → Bool) (ηi : ℕ → Bool) : Prop :=
  ∀ j : Fin n, ηo j = true → ηi j.1 = true

private lemma tasepInfPosStep_le_succ (i : ℕ) (η : ℕ → Bool) (p : ℕ) :
    tasepInfPosStep i η p ≤ p + 1 := by
  simp only [tasepInfPosStep]
  split_ifs with h
  · omega
  · omega

private lemma openLeInf_step_lt {n : ℕ} {i : ℕ} (hi : i < n)
    {ηo : Fin n → Bool} {ηi : ℕ → Bool} (h : openLeInf ηo ηi) :
    openLeInf (tasepOpenStep (some ⟨i, hi⟩) ηo) (tasepInfStep i ηi) := by
  intro j hj
  by_cases hlt : i + 1 < n
  · simp only [tasepOpenStep, dif_pos hlt] at hj
    simp only [tasepInfStep]
    by_cases h1 : ηo ⟨i, hi⟩ = true ∧ ηo ⟨i + 1, hlt⟩ = false
    · rw [if_pos h1] at hj
      by_cases h2 : ηi i = true ∧ ηi (i + 1) = false
      · rw [if_pos h2]
        by_cases hji : j = ⟨i, hi⟩
        · simp [hji] at hj
        · have hj1 : j.1 ≠ i := fun heq => hji (Fin.ext heq)
          by_cases hji' : j = ⟨i + 1, hlt⟩
          · have hj2 : j.1 = i + 1 := congrArg Fin.val hji'
            simp [hj2]
          · have hj2 : j.1 ≠ i + 1 := fun heq => hji' (Fin.ext heq)
            simp only [hji, hji', ↓reduceIte] at hj
            simp only [hj1, hj2, ↓reduceIte]
            exact h j hj
      · rw [if_neg h2]
        have h2i : ηi i = true := h ⟨i, hi⟩ h1.1
        have h2i' : ηi (i + 1) = true := by
          cases hval : ηi (i + 1)
          · exfalso; exact h2 ⟨h2i, hval⟩
          · rfl
        by_cases hji : j = ⟨i, hi⟩
        · simp [hji] at hj
        · by_cases hji' : j = ⟨i + 1, hlt⟩
          · subst hji'; exact h2i'
          · simp only [hji, hji', ↓reduceIte] at hj
            exact h j hj
    · rw [if_neg h1] at hj
      by_cases h2 : ηi i = true ∧ ηi (i + 1) = false
      · rw [if_pos h2]
        have h1i' : ηo ⟨i + 1, hlt⟩ = false := by
          cases hval : ηo ⟨i + 1, hlt⟩
          · rfl
          · exfalso
            have := h ⟨i + 1, hlt⟩ hval
            rw [h2.2] at this
            cases this
        have h1i : ηo ⟨i, hi⟩ = false := by
          cases hval : ηo ⟨i, hi⟩
          · rfl
          · exfalso; exact h1 ⟨hval, h1i'⟩
        by_cases hji : j = ⟨i, hi⟩
        · subst hji; rw [h1i] at hj; cases hj
        · have hj1 : j.1 ≠ i := fun heq => hji (Fin.ext heq)
          by_cases hji' : j = ⟨i + 1, hlt⟩
          · have hj2 : j.1 = i + 1 := congrArg Fin.val hji'
            simp [hj2]
          · have hj2 : j.1 ≠ i + 1 := fun heq => hji' (Fin.ext heq)
            simp only [hj1, hj2, ↓reduceIte]
            exact h j hj
      · rw [if_neg h2]
        exact h j hj
  · simp only [tasepOpenStep, dif_neg hlt] at hj
    by_cases hji : j = ⟨i, hi⟩
    · simp [hji] at hj
    · simp only [hji, ↓reduceIte] at hj
      have hj1 : j.1 ≠ i := fun heq => hji (Fin.ext heq)
      have hj2 : j.1 ≠ i + 1 := by have := j.2; omega
      simp only [tasepInfStep]
      split_ifs
      · simp only [hj1, hj2, ↓reduceIte]; exact h j hj
      · exact h j hj

private lemma openLeInf_pos_step_lt {n : ℕ} {i : ℕ} (hi : i < n)
    {ηo : Fin n → Bool} {ηi : ℕ → Bool} {po pi : ℕ}
    (h : openLeInf ηo ηi) (hmin : min pi n ≤ po) (hpo : po ≤ n)
    (hocc : ∀ h : po < n, ηo ⟨po, h⟩ = true) :
    min (tasepInfPosStep i ηi pi) n ≤ tasepOpenPosStep (some ⟨i, hi⟩) ηo po := by
  have hpo_le := le_tasepOpenPosStep (some ⟨i, hi⟩) ηo po
  by_cases hpon : po = n
  · subst hpon
    exact le_trans (min_le_right _ _) hpo_le
  · have hpolt : po < n := by omega
    have hpipo : pi ≤ po := by omega
    by_cases hltp : pi < po
    · have h1 := tasepInfPosStep_le_succ i ηi pi
      omega
    · have heq : pi = po := by omega
      subst heq
      by_cases hpii : pi = i
      · subst hpii
        have hoi : ηo ⟨pi, hi⟩ = true := hocc hi
        by_cases hlt : pi + 1 < n
        · simp only [tasepInfPosStep, tasepOpenPosStep, ↓reduceIte, dif_pos hlt]
          by_cases h2 : ηi pi = true ∧ ηi (pi + 1) = false
          · have hoi' : ηo ⟨pi + 1, hlt⟩ = false := by
              cases hval : ηo ⟨pi + 1, hlt⟩
              · rfl
              · exfalso
                have := h ⟨pi + 1, hlt⟩ hval
                rw [h2.2] at this
                cases this
            simp only [h2, and_self, hoi, hoi', ↓reduceIte]
            exact min_le_left _ _
          · simp only [true_and, h2, ↓reduceIte]
            split_ifs <;> omega
        · simp only [tasepOpenPosStep, ↓reduceIte, dif_neg hlt, hoi, ↓reduceIte]
          exact min_le_right _ _
      · have hpi' : tasepInfPosStep i ηi pi = pi := by
          simp [tasepInfPosStep, hpii]
        rw [hpi']
        omega

private lemma openLeInf_run {n : ℕ} (events : List ℕ) :
    ∀ (ηo : Fin n → Bool) (ηi : ℕ → Bool) (po pi : ℕ),
      openLeInf ηo ηi → min pi n ≤ po → po ≤ n →
      (∀ h : po < n, ηo ⟨po, h⟩ = true) →
      min (tasepInfRun events (ηi, pi)).2 n ≤
        (tasepOpenRun (restrictEvents n events) (ηo, po)).2 ∧
      (tasepOpenRun (restrictEvents n events) (ηo, po)).2 ≤ n := by
  induction events with
  | nil =>
    intro ηo ηi po pi _ hmin hpo _
    exact ⟨hmin, hpo⟩
  | cons i rest ih =>
    intro ηo ηi po pi hle hmin hpo hocc
    by_cases hi : i < n
    · simp only [restrictEvents, dif_pos hi, tasepOpenRun, tasepInfRun]
      have hval := tasepOpen_valid_step (some ⟨i, hi⟩) ηo po hpo hocc
      exact ih _ _ _ _
        (openLeInf_step_lt hi hle)
        (openLeInf_pos_step_lt hi hle hmin hpo hocc)
        hval.1 hval.2
    · simp only [restrictEvents, dif_neg hi, tasepInfRun]
      have hle' : openLeInf ηo (tasepInfStep i ηi) := by
        intro j hj
        have hj1 : j.1 ≠ i := by have := j.2; omega
        have hj2 : j.1 ≠ i + 1 := by have := j.2; omega
        simp only [tasepInfStep]
        split_ifs
        · simp only [hj1, hj2, ↓reduceIte]; exact hle j hj
        · exact hle j hj
      have hmin' : min (tasepInfPosStep i ηi pi) n ≤ po := by
        simp only [tasepInfPosStep]
        split_ifs with h
        · omega
        · exact hmin
      exact ih _ _ _ _ hle' hmin' hpo hocc

private lemma count_false_cons_false (rest : List Bool) :
    (false :: rest).count false = rest.count false + 1 := by simp

private lemma count_true_cons_false (rest : List Bool) :
    (false :: rest).count true = rest.count true := by simp

private lemma count_false_cons_true (rest : List Bool) :
    (true :: rest).count false = rest.count false := by simp

private lemma count_true_cons_true (rest : List Bool) :
    (true :: rest).count true = rest.count true + 1 := by simp

private lemma mem_upRightPaths_counts :
    ∀ (m n : ℕ) (π : List Bool), π ∈ upRightPaths m n →
      π.count false = m ∧ π.count true = n ∧ π.length = m + n := by
  intro m
  induction m with
  | zero =>
    intro n
    induction n with
    | zero =>
      intro π hπ
      simp only [upRightPaths, Finset.mem_singleton] at hπ
      subst hπ
      simp
    | succ n ih =>
      intro π hπ
      simp only [upRightPaths, Finset.mem_image] at hπ
      rcases hπ with ⟨rest, hmem, rfl⟩
      rcases ih rest hmem with ⟨hf, ht, hl⟩
      simp [hf, ht, hl]
  | succ m ihm =>
    intro n
    induction n with
    | zero =>
      intro π hπ
      simp only [upRightPaths, Finset.mem_image] at hπ
      rcases hπ with ⟨rest, hmem, rfl⟩
      rcases ihm 0 rest hmem with ⟨hf, ht, hl⟩
      simp [hf, ht, hl]
    | succ n ihn =>
      intro π hπ
      simp only [upRightPaths, Finset.mem_union, Finset.mem_image] at hπ
      rcases hπ with ⟨rest, hmem, rfl⟩ | ⟨rest, hmem, rfl⟩
      · rcases ihm (n + 1) rest hmem with ⟨hf, ht, hl⟩
        refine ⟨by simp [hf], by simp [ht], ?_⟩
        simp only [List.length_cons, hl]
        omega
      · rcases ihn rest hmem with ⟨hf, ht, hl⟩
        refine ⟨by simp [hf], by simp [ht], ?_⟩
        simp only [List.length_cons, hl]
        omega

private lemma card_upRightPaths :
    ∀ (m n : ℕ), (upRightPaths m n).card = Nat.choose (m + n) m := by
  intro m
  induction m with
  | zero =>
    intro n
    induction n with
    | zero => simp [upRightPaths]
    | succ n ih =>
      simp only [upRightPaths]
      rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), ih]
      simp
  | succ m ihm =>
    intro n
    induction n with
    | zero =>
      simp only [upRightPaths]
      rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), ihm 0]
      simp
    | succ n ihn =>
      have hdisj : Disjoint
          ((upRightPaths m (n + 1)).image (false :: ·))
          ((upRightPaths (m + 1) n).image (true :: ·)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_image] at hx1 hx2
        rcases hx1 with ⟨_, _, rfl⟩
        rcases hx2 with ⟨_, _, h⟩
        cases h
      rw [upRightPaths, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
          Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
          ihm (n + 1), ihn]
      have h1 : m + (n + 1) = m + n + 1 := by omega
      have h2 : m + 1 + n = m + n + 1 := by omega
      have h3 : m + 1 + (n + 1) = m + n + 1 + 1 := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ (m + n + 1) m]

private lemma pathWeight_le_lpp (w : ℕ × ℕ → ℝ) :
    ∀ (m n : ℕ) (π : List Bool), π ∈ upRightPaths m n → pathWeight w π ≤ lpp w m n := by
  intro m
  induction m with
  | zero =>
    intro n
    induction n with
    | zero =>
      intro π hπ
      simp only [upRightPaths, Finset.mem_singleton] at hπ
      subst hπ
      simp [pathWeight, lpp]
    | succ n ih =>
      intro π hπ
      simp only [upRightPaths, Finset.mem_image] at hπ
      rcases hπ with ⟨rest, hmem, rfl⟩
      rcases mem_upRightPaths_counts 0 n rest hmem with ⟨hf, ht, _⟩
      have hle := ih rest hmem
      simp only [pathWeight, lpp, count_false_cons_true, count_true_cons_true, hf, ht]
      linarith
  | succ m ihm =>
    intro n
    induction n with
    | zero =>
      intro π hπ
      simp only [upRightPaths, Finset.mem_image] at hπ
      rcases hπ with ⟨rest, hmem, rfl⟩
      rcases mem_upRightPaths_counts m 0 rest hmem with ⟨hf, ht, _⟩
      have hle := ihm 0 rest hmem
      simp only [pathWeight, lpp, count_false_cons_false, count_true_cons_false, hf, ht]
      linarith
    | succ n ihn =>
      intro π hπ
      simp only [upRightPaths, Finset.mem_union, Finset.mem_image] at hπ
      rcases hπ with ⟨rest, hmem, rfl⟩ | ⟨rest, hmem, rfl⟩
      · rcases mem_upRightPaths_counts m (n + 1) rest hmem with ⟨hf, ht, _⟩
        have hle := ihm (n + 1) rest hmem
        have hmax : lpp w m (n + 1) ≤ max (lpp w m (n + 1)) (lpp w (m + 1) n) := le_max_left _ _
        simp only [pathWeight, lpp, count_false_cons_false, count_true_cons_false, hf, ht]
        linarith
      · rcases mem_upRightPaths_counts (m + 1) n rest hmem with ⟨hf, ht, _⟩
        have hle := ihn rest hmem
        have hmax : lpp w (m + 1) n ≤ max (lpp w m (n + 1)) (lpp w (m + 1) n) := le_max_right _ _
        simp only [pathWeight, lpp, count_false_cons_true, count_true_cons_true, hf, ht]
        linarith

private lemma exists_pathWeight_eq_lpp (w : ℕ × ℕ → ℝ) :
    ∀ (m n : ℕ), ∃ π ∈ upRightPaths m n, pathWeight w π = lpp w m n := by
  intro m
  induction m with
  | zero =>
    intro n
    induction n with
    | zero =>
      exact ⟨[], by simp [upRightPaths], by simp [pathWeight, lpp]⟩
    | succ n ih =>
      rcases ih with ⟨rest, hmem, heq⟩
      rcases mem_upRightPaths_counts 0 n rest hmem with ⟨hf, ht, _⟩
      refine ⟨true :: rest, ?_, ?_⟩
      · simp only [upRightPaths, Finset.mem_image]
        exact ⟨rest, hmem, rfl⟩
      · simp only [pathWeight, lpp, count_false_cons_true, count_true_cons_true, hf, ht]
        linarith
  | succ m ihm =>
    intro n
    induction n with
    | zero =>
      rcases ihm 0 with ⟨rest, hmem, heq⟩
      rcases mem_upRightPaths_counts m 0 rest hmem with ⟨hf, ht, _⟩
      refine ⟨false :: rest, ?_, ?_⟩
      · simp only [upRightPaths, Finset.mem_image]
        exact ⟨rest, hmem, rfl⟩
      · simp only [pathWeight, lpp, count_false_cons_false, count_true_cons_false, hf, ht]
        linarith
    | succ n ihn =>
      rcases le_total (lpp w m (n + 1)) (lpp w (m + 1) n) with h | h
      · rcases ihn with ⟨rest, hmem, heq⟩
        rcases mem_upRightPaths_counts (m + 1) n rest hmem with ⟨hf, ht, _⟩
        refine ⟨true :: rest, ?_, ?_⟩
        · simp only [upRightPaths, Finset.mem_union, Finset.mem_image]
          exact Or.inr ⟨rest, hmem, rfl⟩
        · simp only [pathWeight, lpp, max_eq_right h, count_false_cons_true,
            count_true_cons_true, hf, ht]
          linarith
      · rcases ihm (n + 1) with ⟨rest, hmem, heq⟩
        rcases mem_upRightPaths_counts m (n + 1) rest hmem with ⟨hf, ht, _⟩
        refine ⟨false :: rest, ?_, ?_⟩
        · simp only [upRightPaths, Finset.mem_union, Finset.mem_image]
          exact Or.inl ⟨rest, hmem, rfl⟩
        · simp only [pathWeight, lpp, max_eq_left h, count_false_cons_false,
            count_true_cons_false, hf, ht]
          linarith

private lemma choose_two_mul_le (k : ℕ) : Nat.choose (2 * k) k ≤ 4 ^ k := by
  have h1 : Nat.choose (2 * k) k ≤ ∑ j ∈ Finset.range (2 * k + 1), Nat.choose (2 * k) j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  rw [Nat.sum_range_choose (2 * k)] at h1
  have h2 : 2 ^ (2 * k) = 4 ^ k := by
    rw [pow_mul]
    norm_num
  omega

private lemma tail_bound (n : ℕ) (hn : 1 ≤ n) :
    (Nat.choose (2 * (n - 1)) (n - 1) : ℝ) * (2 : ℝ) ^ (2 * n - 1) *
      Real.exp (-3 * (n : ℝ)) ≤ (1 / 8 : ℝ) * (4 / 5 : ℝ) ^ n := by
  cases n with
  | zero => omega
  | succ m =>
    have hsub1 : m + 1 - 1 = m := by omega
    have hsub2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hsub1, hsub2]
    have hchoose : (Nat.choose (2 * m) m : ℝ) ≤ (4 : ℝ) ^ m := by
      exact_mod_cast choose_two_mul_le m
    have hpow : (4 : ℝ) ^ m * (2 : ℝ) ^ (2 * m + 1) = (1 / 8 : ℝ) * (16 : ℝ) ^ (m + 1) := by
      rw [pow_succ (2 : ℝ), pow_mul (2 : ℝ), show (2 : ℝ) ^ 2 = 4 by norm_num,
          ← mul_assoc, ← mul_pow, show (4 : ℝ) * 4 = 16 by norm_num, pow_succ (16 : ℝ)]
      ring
    have hexp3 : (20 : ℝ) ≤ Real.exp 3 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 9
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hbase : (16 : ℝ) * Real.exp (-3) ≤ 4 / 5 := by
      rw [Real.exp_neg]
      have hpos : (0 : ℝ) < Real.exp 3 := Real.exp_pos 3
      rw [← div_eq_mul_inv, div_le_iff₀ hpos]
      linarith
    have hpowexp : (16 : ℝ) ^ (m + 1) * Real.exp (-3 * ((m + 1 : ℕ) : ℝ)) ≤
        (4 / 5 : ℝ) ^ (m + 1) := by
      rw [mul_comm (-3 : ℝ) _, Real.exp_nat_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hbase (m + 1)
    calc
      (Nat.choose (2 * m) m : ℝ) * (2 : ℝ) ^ (2 * m + 1) * Real.exp (-3 * ((m + 1 : ℕ) : ℝ))
        ≤ (4 : ℝ) ^ m * (2 : ℝ) ^ (2 * m + 1) * Real.exp (-3 * ((m + 1 : ℕ) : ℝ)) := by
          gcongr
      _ = (1 / 8 : ℝ) * ((16 : ℝ) ^ (m + 1) * Real.exp (-3 * ((m + 1 : ℕ) : ℝ))) := by
          rw [hpow]; ring
      _ ≤ (1 / 8 : ℝ) * (4 / 5 : ℝ) ^ (m + 1) := by
          gcongr

end OMA.S_mo_463426_proof

open OMA.S_mo_463426_proof in
theorem OMA.solution : type_of% @OMA.S_mo_463426.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n events η₁ η₂ p₁ p₂ h
    exact tasepOpenRun_mono events η₁ η₂ p₁ p₂ h
  · intro n hn events η h0
    have hres := tasepOpenRun_pos_mono events η (fullConfig n) 0 0
      (fun _ _ => rfl) le_rfl (Nat.zero_le n) (fun h => h0)
    exact ⟨hres.1, fun hfull => by omega⟩
  · intro n hn events
    have hres := openLeInf_run events (fullConfig n) (stepIC n) 0 0
      (fun j _ => by simp [stepIC, j.2]) (by omega) (Nat.zero_le n) (fun _ => rfl)
    exact ⟨hres.1, fun hinf => by omega⟩
  · intro w m n
    refine ⟨card_upRightPaths m n, ?_, exists_pathWeight_eq_lpp w m n⟩
    intro π hπ
    exact ⟨(mem_upRightPaths_counts m n π hπ).2.2, pathWeight_le_lpp w m n π hπ⟩
  · refine ⟨tail_bound, ?_⟩
    simp [rostShape]
    norm_num
