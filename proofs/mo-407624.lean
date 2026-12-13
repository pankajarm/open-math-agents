import OMAStatements.S_mo_407624
import Mathlib
-- Credit: @pankajarm


theorem OMA.solution : type_of% @OMA.S_mo_407624.main := by
  intro x T ψ_x c₀ C₁ C₂ θ φ Z hT1 hTx hc₀ hC₁ hC₂ hθpos hθmono hφpos hφmono hZ hexp hsum
  have hx1 : 1 ≤ x := le_trans hT1 hTx
  have hx0 : 0 < x := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1
  set a := c₀ * θ (2 * T + 1) / φ (2 * T + 1) with ha
  set E := Real.exp (-c₀ * θ (2 * T + 1) * Real.log x / φ (2 * T + 1)) with hE
  have hE' : E = Real.exp (-(a * Real.log x)) := by
    rw [hE, ha]; congr 1; ring
  have hT0 : (0 : ℝ) ≤ 2 * T + 1 := by linarith
  have key : ∀ ρ ∈ Z, ‖(x : ℂ) ^ ρ‖ ≤ x * E := by
    intro ρ hρ
    obtain ⟨him, hre⟩ := hZ ρ hρ
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have hu : (0 : ℝ) ≤ 2 * |ρ.im| + 1 := by positivity
    have huv : 2 * |ρ.im| + 1 ≤ 2 * T + 1 := by linarith
    have h1 := hθmono _ _ hu huv
    have h2 := hφmono _ _ hu huv
    have hθ1 := hθpos _ hT0
    have hφ1 := hφpos _ hu
    have hφ2 := hφpos _ hT0
    have hre' : ρ.re ≤ 1 - a := by
      refine le_trans hre ?_
      rw [ha]
      have : c₀ * θ (2 * T + 1) / φ (2 * T + 1) ≤ c₀ * θ (2 * |ρ.im| + 1) / φ (2 * |ρ.im| + 1) := by
        rw [div_le_div_iff₀ hφ2 hφ1]
        have := mul_le_mul h1 h2 hφ1.le (hθpos _ hu).le
        nlinarith
      linarith
    calc x ^ ρ.re ≤ x ^ (1 - a) := Real.rpow_le_rpow_of_exponent_le hx1 hre'
      _ = x * E := by
        rw [hE', Real.rpow_def_of_pos hx0, ← Real.exp_log hx0, ← Real.exp_add, Real.log_exp]
        congr 1; ring
  have hsumle : ‖∑ ρ ∈ Z, (x : ℂ) ^ ρ / ρ‖ ≤ x * E * (C₂ * (Real.log x) ^ 2) := by
    calc ‖∑ ρ ∈ Z, (x : ℂ) ^ ρ / ρ‖ ≤ ∑ ρ ∈ Z, ‖(x : ℂ) ^ ρ / ρ‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z, x * E * ‖ρ‖⁻¹ := by
          apply Finset.sum_le_sum
          intro ρ hρ
          rw [norm_div, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (key ρ hρ) (by positivity)
      _ = x * E * ∑ ρ ∈ Z, ‖ρ‖⁻¹ := by rw [Finset.mul_sum]
      _ ≤ x * E * (C₂ * (Real.log T) ^ 2) := by
          apply mul_le_mul_of_nonneg_left hsum; positivity
      _ ≤ x * E * (C₂ * (Real.log x) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ hC₂
          have h0 : 0 ≤ Real.log T := Real.log_nonneg hT1
          have h1 : Real.log T ≤ Real.log x := Real.log_le_log (by linarith) hTx
          nlinarith
  have habs : |ψ_x - x| = ‖((ψ_x : ℂ) - (x : ℂ) + ∑ ρ ∈ Z, (x : ℂ) ^ ρ / ρ) - ∑ ρ ∈ Z, (x : ℂ) ^ ρ / ρ‖ := by
    rw [add_sub_cancel_right, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [habs]
  calc _ ≤ ‖(ψ_x : ℂ) - (x : ℂ) + ∑ ρ ∈ Z, (x : ℂ) ^ ρ / ρ‖ + ‖∑ ρ ∈ Z, (x : ℂ) ^ ρ / ρ‖ := norm_sub_le _ _
    _ ≤ C₁ * x * Real.log x / T + x * E * (C₂ * (Real.log x) ^ 2) := add_le_add hexp hsumle
    _ = _ := by ring
