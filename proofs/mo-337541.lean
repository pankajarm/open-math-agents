import OMAStatements.S_mo_337541
import Mathlib

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_337541.main := by
  have hmt : Measurable OMA.S_mo_337541.target := by
    unfold OMA.S_mo_337541.target
    exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hmp : ∀ p : Polynomial ℝ, Measurable (fun x => p.eval x) :=
    fun p => (Polynomial.continuous p).measurable
  refine ⟨hmt, ⟨?_⟩, ?_⟩
  · simp [OMA.S_mo_337541.inputLaw]
  intro p
  by_cases hp : p = Polynomial.C 1
  · refine ⟨{0}, measurableSet_singleton 0, ?_⟩
    rw [Measure.map_apply hmt (measurableSet_singleton 0),
      Measure.map_apply (hmp p) (measurableSet_singleton 0)]
    have h1 : OMA.S_mo_337541.target ⁻¹' {0} = Iio (1/2) := by
      ext x; simp [OMA.S_mo_337541.target]
    have h2 : (fun x => p.eval x) ⁻¹' {0} = ∅ := by
      ext x; simp [hp]
    rw [h1, h2]
    simp only [OMA.S_mo_337541.inputLaw, measure_empty, ENNReal.toReal_zero, sub_zero]
    rw [Measure.restrict_apply' measurableSet_Icc]
    have : Iio (1/2 : ℝ) ∩ Icc 0 1 = Ico 0 (1/2) := by
      ext x; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]; constructor
      · rintro ⟨a, b, c⟩; exact ⟨b, a⟩
      · rintro ⟨a, b⟩; exact ⟨b, a, by linarith⟩
    rw [this, Real.volume_Ico]
    norm_num
  · refine ⟨{1}, measurableSet_singleton 1, ?_⟩
    rw [Measure.map_apply hmt (measurableSet_singleton 1),
      Measure.map_apply (hmp p) (measurableSet_singleton 1)]
    have h1 : OMA.S_mo_337541.target ⁻¹' {1} = Ici (1/2) := by
      ext x; simp [OMA.S_mo_337541.target]
    have hne : p - Polynomial.C 1 ≠ 0 := sub_ne_zero.mpr hp
    have hsub : (fun x => p.eval x) ⁻¹' {1} ⊆ ((p - Polynomial.C 1).roots.toFinset : Set ℝ) := by
      intro x hx
      simp only [mem_preimage, mem_singleton_iff] at hx
      simp [hx]
      simpa using hne
    have h0 : OMA.S_mo_337541.inputLaw ((fun x => p.eval x) ⁻¹' {1}) = 0 := by
      unfold OMA.S_mo_337541.inputLaw
      apply measure_mono_null hsub
      exact (Finset.finite_toSet _).measure_zero _
    rw [h1, h0]
    simp only [OMA.S_mo_337541.inputLaw, ENNReal.toReal_zero, sub_zero]
    rw [Measure.restrict_apply' measurableSet_Icc]
    have : Ici (1/2 : ℝ) ∩ Icc 0 1 = Icc (1/2) 1 := by
      ext x; simp only [mem_inter_iff, mem_Ici, mem_Icc]; constructor
      · rintro ⟨a, b, c⟩; exact ⟨a, c⟩
      · rintro ⟨a, b⟩; exact ⟨a, by linarith, b⟩
    rw [this, Real.volume_Icc]
    norm_num
