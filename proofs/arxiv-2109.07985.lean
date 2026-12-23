import OMAStatements.S_arxiv_2109_07985
import Mathlib
-- Credit: @pankajarm

open OMA.S_arxiv_2109_07985 in
theorem c2_poly_ne (P : MvPolynomial (Fin 2) ℚ) (v : Fin 2 → ℚ)
    (h : MvPolynomial.eval v P ≠ 0) : algebraMap (MvPolynomial (Fin 2) ℚ) K P ≠ 0 := by
  intro h0
  apply h
  have : P = 0 := by
    have := IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) K
    exact this (by rw [h0, map_zero])
  rw [this, map_zero]

open OMA.S_arxiv_2109_07985 in
theorem c2_q_ne : q ≠ 0 := by
  have := c2_poly_ne (MvPolynomial.X 0) (fun _ => 1) (by simp)
  simpa [q] using this

open OMA.S_arxiv_2109_07985 in
theorem c2_t_ne : t ≠ 0 := by
  have := c2_poly_ne (MvPolynomial.X 1) (fun _ => 1) (by simp)
  simpa [t] using this

open OMA.S_arxiv_2109_07985 in
theorem c2_q2_ne : q ^ 2 - 1 ≠ 0 := by
  have := c2_poly_ne (MvPolynomial.X 0 ^ 2 - 1) (fun _ => 2) (by norm_num)
  simpa [q, map_sub, map_pow] using this

open OMA.S_arxiv_2109_07985 in
theorem c2_qt_ne : q ^ 6 + t ^ 4 ≠ 0 := by
  have := c2_poly_ne (MvPolynomial.X 0 ^ 6 + MvPolynomial.X 1 ^ 4) (fun _ => 1) (by norm_num)
  simpa [q, t, map_add, map_pow] using this

open OMA.S_arxiv_2109_07985 in
theorem c2_qq_ne : q - q⁻¹ ≠ 0 := by
  have hq := c2_q_ne
  have h2 := c2_q2_ne
  intro h
  apply h2
  have : q - q⁻¹ = (q ^ 2 - 1) / q := by field_simp
  rw [this, div_eq_zero_iff] at h
  exact h.resolve_right hq

open OMA.S_arxiv_2109_07985 in
theorem c2_entries :
    cartanC2 = !![q * t⁻¹ + q⁻¹ * t, -(q + q⁻¹); -1, q ^ 2 * t⁻¹ + q ^ (-2 : ℤ) * t] := by
  have hq := c2_q_ne
  have hqq := c2_qq_ne
  have h2 := c2_q2_ne
  have h2' : -1 + q ^ 2 ≠ 0 := by rwa [neg_add_eq_sub]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cartanC2, deformedCartan, qInt, zpow_neg]
  · field_simp
    ring
  · rw [div_eq_iff hqq]; ring

open OMA.S_arxiv_2109_07985 in
theorem c2_det : cartanC2.det = q ^ 3 * t ^ (-2 : ℤ) + q ^ (-3 : ℤ) * t ^ 2 := by
  have hq := c2_q_ne
  have ht := c2_t_ne
  rw [c2_entries, Matrix.det_fin_two_of]
  simp only [zpow_neg, zpow_ofNat]
  field_simp
  ring

open OMA.S_arxiv_2109_07985 in
theorem c2_inv : cartanC2⁻¹ = (q ^ 3 * t ^ (-2 : ℤ) / (1 + q ^ 6 * t ^ (-4 : ℤ))) •
      !![q ^ 2 * t⁻¹ + q ^ (-2 : ℤ) * t, q + q⁻¹; 1, q * t⁻¹ + q⁻¹ * t] := by
  have hq := c2_q_ne
  have ht := c2_t_ne
  have h6 := c2_qt_ne
  have h6' : 1 + q ^ 6 * (t ^ 4)⁻¹ ≠ 0 := by
    intro h; apply h6
    have : 1 + q ^ 6 * (t ^ 4)⁻¹ = (q ^ 6 + t ^ 4) / t ^ 4 := by field_simp; ring
    rw [this, div_eq_zero_iff] at h
    exact h.resolve_right (pow_ne_zero _ ht)
  apply Matrix.inv_eq_right_inv
  rw [c2_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, zpow_neg] <;> field_simp <;>
    ring_nf
  all_goals rw [← add_mul, mul_inv_cancel₀ h6]

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_07985.main := by
  refine ⟨c2_entries, c2_det, ?_, c2_inv⟩
  rw [c2_det]
  have hq := c2_q_ne
  have ht := c2_t_ne
  simp only [zpow_neg, zpow_ofNat]
  field_simp
  ring
