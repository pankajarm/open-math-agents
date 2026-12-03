import OMAStatements.S_mo_467391
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_467391.main := by
  intro f
  refine ⟨fun ξ => ?_, ?_⟩
  · apply MeasureTheory.integral_eq_zero_of_ae
    have : ∀ᵐ x : ℝ ∂MeasureTheory.volume, x ≠ 0 := by
      have := (Set.countable_singleton (0:ℝ)).measure_zero MeasureTheory.volume
      rw [MeasureTheory.measure_eq_zero_iff_ae_notMem] at this
      simpa using this
    filter_upwards [this] with x hx
    simp [f, hx]
  · intro hc
    have ho : IsOpen (f ⁻¹' Set.Ioi (1/2)) := isOpen_Ioi.preimage hc
    have he : f ⁻¹' Set.Ioi (1/2) = {0} := by
      ext x
      by_cases hx : x = 0 <;> norm_num [f, hx]
    rw [he] at ho
    exact not_isOpen_singleton (0:ℝ) ho
