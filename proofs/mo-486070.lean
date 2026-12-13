import OMAStatements.S_mo_486070
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_486070.main := by
  intro H hH
  rw [eq_top_iff]
  intro q _
  have h := AddSubgroup.nsmul_index_mem H (q / (H.index : ℚ))
  have hn : (H.index : ℚ) ≠ 0 := by exact_mod_cast hH
  rw [nsmul_eq_mul, mul_div_cancel₀ _ hn] at h
  exact h
