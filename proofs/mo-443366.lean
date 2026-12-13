import OMAStatements.S_mo_443366
import Mathlib
-- Credit: @pankajarm

open scoped Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_443366.main := by
  intro p hp k _ _ t ht
  exact X_pow_sub_C_irreducible_of_prime hp.out ht
