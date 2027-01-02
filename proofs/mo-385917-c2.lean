import OMAStatements.S_mo_385917_c2
import Mathlib

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_385917_c2.main := by
  refine ⟨?_, ⟨(X 1)^4 * (X 0)^2 - 2 * (X 1)^3 * (X 0)^8 - (X 1)^3 * (X 0)^4 - 2 * (X 1)^3
      + 2 * (X 1)^2 * (X 0)^14 + 4 * (X 1)^2 * (X 0)^12 + 3 * (X 1)^2 * (X 0)^10 + 4 * (X 1)^2
      - 4 * X 1 * (X 0)^18 - 4 * X 1 * (X 0)^14 + 4 * (X 0)^22 - 3 * (X 0)^18, ?_⟩, ?_⟩
  · simp only [OMA.S_mo_385917_c2.F, map_sub, map_add, map_mul, map_pow, bind₁_X_right, map_ofNat]
    simp
    ring
  · simp only [OMA.S_mo_385917_c2.F, map_sub, map_add, map_mul, map_pow, bind₁_X_right, map_ofNat]
    simp
    ring
  · intro s
    have h14 : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
    constructor
    · intro h
      have : (s - (4 + Real.sqrt 14)) * (s - (4 - Real.sqrt 14)) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h1 | h1
      · left; linarith
      · right; linarith
    · rintro (rfl | rfl) <;> nlinarith
