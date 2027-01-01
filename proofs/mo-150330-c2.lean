import OMAStatements.S_mo_150330_c2
import Mathlib

namespace RatMapW3b

theorem mobius (a b c d : ℚ) (hdet : a * d - b * c ≠ 0) (z : ℤ) (hz : c * z ≠ a) :
    ∃ t : ℚ, c * t + d ≠ 0 ∧ (a * t + b) / (c * t + d) = z := by
  have hk : c * z - a ≠ 0 := sub_ne_zero.mpr hz
  refine ⟨(b - d * z) / (c * z - a), ?_, ?_⟩
  · have : c * ((b - d * z) / (c * z - a)) + d = (c * b - a * d) / (c * z - a) := by
      field_simp; ring
    rw [this]
    refine div_ne_zero ?_ hk
    intro h; apply hdet; linarith
  · have hden : c * ((b - d * z) / (c * z - a)) + d = (c * b - a * d) / (c * z - a) := by
      rw [mul_div_assoc', div_add' _ _ _ hk]; congr 1; ring
    have hnum : a * ((b - d * z) / (c * z - a)) + b = z * (c * b - a * d) / (c * z - a) := by
      rw [mul_div_assoc', div_add' _ _ _ hk]; congr 1; ring
    have hcb : c * b - a * d ≠ 0 := by intro h; apply hdet; linarith
    rw [hden, hnum, div_div_div_cancel_right₀ hk, mul_div_cancel_right₀ _ hcb]

theorem no_int (t : ℚ) (z : ℤ) : t ^ 2 / 2 + 1 / 4 ≠ z := by
  intro h
  have h2 : 2 * t ^ 2 = ((4 * z - 1 : ℤ) : ℚ) := by push_cast; linarith
  have hz0 : (4 * z - 1 : ℤ) ≠ 0 := by omega
  have ht : t ≠ 0 := by
    rintro rfl
    apply hz0
    exact_mod_cast (by simpa using h2.symm : ((4 * z - 1 : ℤ) : ℚ) = 0)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv := congrArg (padicValRat 2) h2
  rw [padicValRat.mul (by norm_num) (pow_ne_zero 2 ht), padicValRat.pow t,
    padicValRat.of_int] at hv
  have h22 : padicValRat 2 (2 : ℚ) = 1 := by
    have := padicValRat.self (p := 2) (by norm_num)
    simpa using this
  have hodd : padicValInt 2 (4 * z - 1) = 0 := by
    apply padicValInt.eq_zero_of_not_dvd
    omega
  rw [h22, hodd] at hv
  omega

end RatMapW3b

theorem OMA.solution : type_of% @OMA.S_mo_150330_c2.main :=
  ⟨RatMapW3b.mobius, RatMapW3b.no_int⟩
