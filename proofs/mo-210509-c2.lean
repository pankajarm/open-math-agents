import OMAStatements.S_mo_210509_c2
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_210509_c2

private theorem gap (a b p : ℤ) (q : ℕ) (hq : 0 < q)
    (h : a * p ≠ b * q) :
    1 ≤ |(a : ℝ)| * |Real.pi - p / (q : ℝ)| * q +
      |(a : ℝ) * Real.pi - b| * q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hz : 0 < |a * p - b * (q : ℤ)| := abs_pos.mpr (sub_ne_zero.mpr h)
  have hi : 1 ≤ |a * p - b * (q : ℤ)| := by omega
  calc
    (1 : ℝ) ≤ |(a : ℝ) * p - b * (q : ℝ)| := by exact_mod_cast hi
    _ = |-(a : ℝ) * (Real.pi - p / (q : ℝ)) * q + ((a : ℝ) * Real.pi - b) * q| := by
        congr 1
        field_simp
        ring
    _ ≤ _ := by
        apply (abs_add_le _ _).trans
        simp only [abs_mul, abs_neg, abs_of_pos hq', le_refl]

theorem OMA.solution : type_of% @OMA.S_mo_210509_c2.main := by
  intro A B N r E H θ hr he hh ht h p q hq
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hr' : 0 < r := zero_lt_one.trans hr
  have hc : 0 < cost r E H θ := by unfold cost; positivity
  have bound (hN : r ^ N ≤ 2 * E * q) :
      1 / (cost r E H θ * (q : ℝ) ^ (θ + 1)) < |Real.pi - p / (q : ℝ)| := by
    obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((one_le_pow₀ hr.le).trans hN) hr
    have hmin : N ≤ n+1 := by
      by_contra! hlt
      exact (not_lt_of_ge (pow_le_pow_right₀ hr.le hlt.le)) (hN.trans_lt hn')
    obtain ⟨i, hi, hi', hd⟩ : ∃ i : ℕ, n+1 ≤ i ∧ i ≤ n+2 ∧ A i * p ≠ B i * q := by
      by_cases h₁ : A (n+1) * p = B (n+1) * q
      · refine ⟨n+2, by omega, le_rfl, ?_⟩
        intro h₂
        apply (h (n+1) hmin).2.2
        apply mul_right_cancel₀ (show (q : ℤ) ≠ 0 by omega)
        linear_combination A (n+2) * h₁ - A (n+1) * h₂
      · exact ⟨n+1, le_rfl, by omega, h₁⟩
    obtain ⟨hA, hB, _⟩ := h i (hmin.trans hi)
    have he' : |(A i : ℝ) * Real.pi - B i| * q < 1 / 2 := by
      apply (mul_le_mul_of_nonneg_right hB hq'.le).trans_lt
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < r ^ i)]
      linarith only [hn'.trans_le (pow_le_pow_right₀ hr.le hi)]
    have hu : r ^ i ≤ 2 * E * r ^ 2 * q := by
      apply (pow_le_pow_right₀ hr.le hi').trans
      rw [pow_add]
      convert mul_le_mul_of_nonneg_right hn (sq_nonneg r) using 1
      ring
    have hupper := hA.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity : 0 ≤ r ^ i) hu ht) hh.le)
    rw [Real.mul_rpow (show 0 ≤ 2 * E * r ^ 2 by positivity) hq'.le] at hupper
    have hgap := gap (A i) (B i) p q hq hd
    have hmain := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hupper (abs_nonneg (Real.pi - p / (q : ℝ)))) hq'.le
    apply (div_lt_iff₀ (by positivity : 0 < cost r E H θ * (q : ℝ) ^ (θ + 1))).mpr
    rw [Real.rpow_add hq', Real.rpow_one]
    unfold cost
    linarith only [hmain, hgap, he']
  refine ⟨bound, ?_⟩
  intro ε hε hq0
  obtain ⟨hl, hu⟩ := max_le_iff.mp hq0
  have hN : r ^ N ≤ 2 * E * q := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < 2 * E)).mp hl
  have hu' := Real.rpow_le_rpow (by positivity : 0 ≤ cost r E H θ ^ ε⁻¹) hu hε.le
  rw [Real.rpow_inv_rpow hc.le hε.ne'] at hu'
  apply lt_of_le_of_lt _ (bound hN)
  apply one_div_le_one_div_of_le (by positivity)
  rw [Real.rpow_add hq' (θ+1) ε, mul_comm (cost r E H θ)]
  exact mul_le_mul_of_nonneg_left hu' (by positivity)
