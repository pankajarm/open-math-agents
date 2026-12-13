import OMAStatements.S_mo_384527
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_384527.main := by
  intro m n P
  ext z
  simp only [Set.mem_setOf_eq, map_sum, map_pow]
  constructor
  · intro h
    simp [h]
  · intro h i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (MvPolynomial.eval z (P j)))).1 h i (Finset.mem_univ i)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
