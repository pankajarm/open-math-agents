import OMAStatements.S_mo_109384
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_109384.main) := by
  intro h
  let μ : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure
  have hμt : μ {true} = 1/2 := by
    simp [μ, PMF.toMeasure_apply_fintype, Set.indicator]
  have hμf : μ {false} = 1/2 := by
    simp [μ, PMF.toMeasure_apply_fintype, Set.indicator]
  let Y : Bool → ℝ := fun ω => if ω then -3 else 0
  let X : ℕ → Bool → ℝ := fun i => if i = 0 then fun _ => -3 else Y
  let label : ℕ → Bool → Bool := fun i ω => decide (i = 0) || ω
  have hXt : ∀ i ω, label i ω = true → X i ω = -3 := by
    intro i ω hl
    by_cases hi : i = 0
    · simp [X, hi]
    · have e1 : label i ω = ω := by simp [label, hi]
      have e2 : X i ω = Y ω := by simp [X, hi]
      rw [e1] at hl; rw [e2, hl]; simp [Y]
  have hXf : ∀ i ω, label i ω = false → X i ω = 0 := by
    intro i ω hl
    by_cases hi : i = 0
    · simp [label, hi] at hl
    · have e1 : label i ω = ω := by simp [label, hi]
      have e2 : X i ω = Y ω := by simp [X, hi]
      rw [e1] at hl; rw [e2, hl]; simp [Y]
  have hX : ∀ i, Measurable (X i) := fun i => measurable_of_countable _
  have hLabel : ∀ i, Measurable (label i) := fun i => measurable_of_countable _
  have hlaw : ∀ (b : Bool) (c : ℝ), (∀ i ω, label i ω = b → X i ω = c) →
      OMA.S_mo_109384.classLaw μ X label b (Measure.dirac c) := by
    intro b c hc i s hs
    rw [Measure.dirac_apply' _ hs]
    by_cases hcs : c ∈ s
    · have : {ω | label i ω = b ∧ X i ω ∈ s} = {ω | label i ω = b} := by
        ext ω; constructor
        · exact fun h => h.1
        · intro h; exact ⟨h, by rw [hc i ω h]; exact hcs⟩
      simp [this, hcs]
    · have : {ω | label i ω = b ∧ X i ω ∈ s} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h; rw [hc i ω h]; exact hcs
      simp [this, hcs]
  have hpre0 : X 1 ⁻¹' {0} = {false} := by
    ext ω; cases ω <;> simp [X, Y]
  have hDep : ¬ iIndepFun X μ := by
    intro hi
    have h12 := (indepFun_iff_measure_inter_preimage_eq_mul.mp
      (hi.indepFun (show (1:ℕ) ≠ 2 by decide))) {0} {0}
      (measurableSet_singleton 0) (measurableSet_singleton 0)
    have e2 : X 2 = X 1 := rfl
    rw [e2, Set.inter_self, hpre0, hμf] at h12
    rw [ENNReal.div_eq_inv_mul, mul_one] at h12
    have : (2:ENNReal)⁻¹ * 2⁻¹ ≠ 2⁻¹ := by
      intro h'
      have h3 : (2:ENNReal)⁻¹ * 2⁻¹ * 2 = 2⁻¹ * 2 := by rw [h']
      rw [mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one] at h3
      norm_num at h3
    exact this h12.symm
  have hMarg : ∃ i j, μ.map (X i) ≠ μ.map (X j) := by
    refine ⟨0, 1, fun he => ?_⟩
    have := congrArg (fun m : Measure ℝ => m {0}) he
    rw [Measure.map_apply (hX 0) (measurableSet_singleton 0),
      Measure.map_apply (hX 1) (measurableSet_singleton 0), hpre0, hμf] at this
    have h0 : X 0 ⁻¹' {0} = ∅ := by ext ω; simp [X]
    rw [h0] at this
    simp at this
    exact absurd this.symm (by simp)
  have hT : IsStoppingTime (OMA.S_mo_109384.past X hX)
      (fun _ : Bool => (((0:ℕ) : ℕ) : WithTop ℕ)) :=
    isStoppingTime_const _ 0
  have hFut : OMA.S_mo_109384.survivalIndependentOfFuture μ X (fun _ => 0) := by
    intro j s hs
    show μ ({ω | j ≤ 0} ∩ _) = μ {ω | j ≤ 0} * _
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      rw [show {ω : Bool | 0 ≤ 0} = Set.univ from by ext; simp, Set.univ_inter, measure_univ,
        one_mul]
    · rw [show {ω : Bool | j ≤ 0} = ∅ from by ext; simp; omega, Set.empty_inter, measure_empty,
        zero_mul]
  have hne : (Measure.dirac (-3 : ℝ)) ≠ Measure.dirac 0 := by
    intro he
    have := congrArg (fun m : Measure ℝ => m {0}) he
    simp at this
  obtain ⟨h1, -⟩ := @h Bool _ μ _ X label (fun _ => 0) (Measure.dirac (-3)) (Measure.dirac 0) _ _
    3 hX hLabel (by intro i ω; by_cases hi : i = 0 <;> cases ω <;> simp [X, Y, hi])
    hDep hMarg hT (integrable_const _) hFut hne (hlaw true (-3) hXt) (hlaw false 0 hXf)
    (integrable_dirac (by simp)) (integrable_dirac (by simp)) (by simp; norm_num) (by simp)
    (Filter.Eventually.of_forall fun ω => by simp [OMA.S_mo_109384.labeledCount])
  simp [OMA.S_mo_109384.stoppedSum] at h1
