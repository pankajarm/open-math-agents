import OMAStatements.S_mo_108963
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_108963.main := by
  intro E _ _ f hf h0 x y
  exact is_const_of_fderiv_eq_zero hf h0 x y
