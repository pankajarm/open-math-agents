import OMAStatements.S_mo_269440
import Mathlib

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_269440.main := by
  refine ⟨fun t => if t = 2⁻¹ then 1 else 0, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_singleton _) measurable_const measurable_const
  · intro t; by_cases h : t = 2⁻¹ <;> simp [h]
  · intro v hv
    have h0 : (∫ t in (0:ℝ)..1, (fun t : ℝ => if t = 2⁻¹ then (1:ℝ) else 0) t) = 0 := by
      have : (fun t : ℝ => if t = 2⁻¹ then (1:ℝ) else 0) =ᵐ[volume] fun _ => 0 := by
        have hs : ({2⁻¹} : Set ℝ)ᶜ ∈ ae volume := by
          rw [compl_mem_ae_iff]; exact measure_singleton _
        filter_upwards [hs] with t ht
        simp only [mem_compl_iff, mem_singleton_iff] at ht
        simp [ht]
      rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict
        (ae_restrict_of_ae this))]
      simp
    rw [h0]
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro t _
    rcases hv.2 t with h | h <;> simp [h]
  · intro κ hκ
    have hs : ({2⁻¹} : Set ℝ)ᶜ ∈ ae (volume.restrict (Icc (0:ℝ) 1)) := by
      rw [compl_mem_ae_iff]
      rw [Measure.restrict_apply' measurableSet_Icc]
      exact measure_mono_null inter_subset_left (measure_singleton _)
    filter_upwards [hs] with t ht
    simp only [mem_compl_iff, mem_singleton_iff] at ht
    intro v hv
    rcases hv with h | h <;> simp [h, ht, hκ.le]
  · intro κ hκ
    refine ⟨2⁻¹, ⟨by norm_num, by norm_num⟩, ?_⟩
    intro h
    have := h 0 (Or.inl rfl)
    simp at this
    linarith
