import OMAStatements.S_mo_118931
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_118931.main := by
  intro A _ a b
  exact ⟨norm_mul_le a b, norm_nonneg a, norm_eq_zero⟩
