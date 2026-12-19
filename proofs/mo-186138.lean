import OMAStatements.S_mo_186138
import Mathlib
-- Credit: @pankajarm

namespace OMA.X241w3A
open LaurentPolynomial

theorem trunc_neg (K : Type) [Field K] (b : Polynomial K) :
    trunc (invert (Polynomial.toLaurent b) * T (-1)) = 0 := by
  induction b using Polynomial.induction_on' with
  | add p q hp hq => simp [add_mul, hp, hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_X_pow,
      map_mul (invert (R := K)), invert_C, invert_T, mul_assoc, ← T_add,
      trunc_C_mul_T, if_neg]
    omega

theorem dual_zero (K : Type) [Field K] (a b : Polynomial K) :
    OMA.S_mo_186138.DualPair a b → a = 0 ∧ b = 0 := by
  intro h
  unfold OMA.S_mo_186138.DualPair at h
  have ha : a = 0 := by
    rw [← Polynomial.trunc_toLaurent a, h, trunc_neg]
  refine ⟨ha, ?_⟩
  rw [ha, map_zero] at h
  have h2 : invert (Polynomial.toLaurent b) = 0 := by
    have : (0 : LaurentPolynomial K) * T 1 = invert (Polynomial.toLaurent b) * T (-1) * T 1 := by
      rw [h]
    rw [zero_mul, mul_assoc, ← T_add, show (-1 : ℤ) + 1 = 0 by norm_num, T_zero, mul_one] at this
    exact this.symm
  have h3 : Polynomial.toLaurent b = 0 := by
    have := congrArg invert h2
    rwa [map_zero, involutive_invert] at this
  exact Polynomial.toLaurent_eq_zero.mp h3

end OMA.X241w3A

theorem OMA.solution : type_of% @OMA.S_mo_186138.main := by
  intro K _
  refine ⟨⟨1, Polynomial.X, Polynomial.X, 1, ?_, ?_, ⟨1, 0, by simp⟩, ⟨0, 1, by simp⟩⟩, ?_, ?_⟩
  · unfold OMA.S_mo_186138.SectionPair
    rw [map_one, one_mul, Polynomial.toLaurent_X, LaurentPolynomial.invert_T]
  · unfold OMA.S_mo_186138.SectionPair
    rw [map_one, map_one, Polynomial.toLaurent_X, ← LaurentPolynomial.T_add, show (1 : ℤ) + -1 = 0 by norm_num, LaurentPolynomial.T_zero]
  · exact OMA.X241w3A.dual_zero K
  · rintro ⟨a, b, c, d, h1, h2, ⟨u, v, huv⟩, -⟩
    obtain ⟨rfl, -⟩ := OMA.X241w3A.dual_zero K a c h1
    obtain ⟨rfl, -⟩ := OMA.X241w3A.dual_zero K b d h2
    rw [mul_zero, mul_zero, add_zero] at huv
    exact zero_ne_one huv
