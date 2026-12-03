import OMAStatements.S_mo_344209
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_344209.main := by
  refine ⟨fun u y => ?_, fun u => ?_, fun u hu => ?_⟩
  · have h : y ^ 2 = (u ^ 2 - 1) ^ 3 + (u ^ 2 - 1) ^ 2 ↔
        (y - (u ^ 2 - 1) * u) * (y + (u ^ 2 - 1) * u) = 0 := by
      constructor
      · intro h; linear_combination h
      · intro h; linear_combination h
    rw [h, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  · have h : (u ^ 2 - 1) * u = -((u ^ 2 - 1) * u) ↔ u * ((u - 1) * (u + 1)) = 0 := by
      constructor
      · intro h
        have h2 : (2 : ℂ) * (u * ((u - 1) * (u + 1))) = 0 := by linear_combination h
        simpa using h2
      · intro h; linear_combination 2 * h
    rw [h, mul_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  · rcases hu with rfl | rfl | rfl <;> norm_num
