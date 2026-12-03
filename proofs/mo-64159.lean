import OMAStatements.S_mo_64159
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_64159.main := by
  intro x y h1 h2
  have hx : x = 1 := by linear_combination h2
  subst hx
  have hy : y ^ 2 = 0 := by linear_combination h1
  have hy' : y = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hy
  refine ⟨rfl, hy', ?_⟩
  rw [hy']; ring
