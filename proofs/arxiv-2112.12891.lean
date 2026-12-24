import OMAStatements.S_arxiv_2112_12891
import Mathlib

open PowerSeries

theorem OMA.P2112.inv_pow (n : ℕ) :
    ((1 - X : ℚ⟦X⟧)⁻¹) ^ (n + 1) = PowerSeries.mk fun e => ((Nat.choose (n + e) n : ℕ) : ℚ) := by
  have h : (1 - X : ℚ⟦X⟧)⁻¹ = PowerSeries.mk 1 := by
    symm
    rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
    exact mk_one_mul_one_sub_eq_one ℚ
  rw [h, mk_one_pow_eq_mk_choose_add]

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_12891.main := by
  constructor
  · congr 1
    funext d
    rw [OMA.P2112.inv_pow]
    ext e
    rw [coeff_smul, coeff_mk, coeff_mk, smul_eq_mul, Nat.cast_choose ℚ (Nat.le_add_right _ _)]
    rw [Nat.add_sub_cancel_left]
    have h1 : ((3 * d).factorial : ℚ) ≠ 0 := by positivity
    have h2 : (d.factorial : ℚ) ≠ 0 := by positivity
    have h3 : (e.factorial : ℚ) ≠ 0 := by positivity
    field_simp
  · congr 1
    funext d
    rw [OMA.P2112.inv_pow]
    ext e
    rw [coeff_smul, coeff_mk, coeff_mk, smul_eq_mul, Nat.cast_choose ℚ (Nat.le_add_right _ _)]
    rw [Nat.add_sub_cancel_left]
    have h1 : ((3 * d).factorial : ℚ) ≠ 0 := by positivity
    have h2 : (d.factorial : ℚ) ≠ 0 := by positivity
    have h3 : (e.factorial : ℚ) ≠ 0 := by positivity
    field_simp
