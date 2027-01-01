import OMAStatements.S_mo_194634_c2
import Mathlib

namespace X6_194634

open MeasureTheory

theorem part1 (Φ f : ℝ → ℝ) (hΦ : ContDiff ℝ 1 Φ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∫ x, (deriv (deriv f) x - deriv Φ x * deriv f x) * Real.exp (-Φ x) = 0 := by
  have h2 : ContDiff ℝ 1 (deriv f) := ContDiff.deriv' (n := 1) hf
  have hΦd : Differentiable ℝ Φ := hΦ.differentiable one_ne_zero
  have hfd : Differentiable ℝ (deriv f) := h2.differentiable one_ne_zero
  have hΦc : Continuous (deriv Φ) := hΦ.continuous_deriv le_rfl
  have hf2c : Continuous (deriv (deriv f)) := h2.continuous_deriv le_rfl
  have hf1c : Continuous (deriv f) := h2.continuous
  have hd1 : HasCompactSupport (deriv f) := hc.deriv
  have hd2 : HasCompactSupport (deriv (deriv f)) := hd1.deriv
  apply integral_eq_zero_of_hasDerivAt_of_integrable (f := fun x => deriv f x * Real.exp (-Φ x))
  · intro x
    have e := ((hΦd x).hasDerivAt.neg).exp
    exact ((hfd x).hasDerivAt.mul e).congr_deriv (by simp only [Pi.neg_apply]; ring)
  · apply Continuous.integrable_of_hasCompactSupport
    · exact (hf2c.sub (hΦc.mul hf1c)).mul (Real.continuous_exp.comp hΦd.continuous.neg)
    · exact (hd2.sub (hd1.mul_left)).mul_right
  · apply Continuous.integrable_of_hasCompactSupport
    · exact hf1c.mul (Real.continuous_exp.comp hΦd.continuous.neg)
    · exact hd1.mul_right

theorem part2 (Φ ρ : ℝ → ℝ) (hΦ : Differentiable ℝ Φ) (hρ : Differentiable ℝ ρ)
    (h : ∀ x, deriv ρ x + deriv Φ x * ρ x = 0) (x : ℝ) :
    ρ x = ρ 0 * Real.exp (Φ 0) * Real.exp (-Φ x) := by
  set g := fun y => ρ y * Real.exp (Φ y)
  have hg : ∀ y, HasDerivAt g 0 y := by
    intro y
    exact ((hρ y).hasDerivAt.mul ((hΦ y).hasDerivAt.exp)).congr_deriv
      (by linear_combination (Real.exp (Φ y)) * h y)
  have hc : g x = g 0 := is_const_of_deriv_eq_zero
    (fun y => (hg y).differentiableAt) (fun y => (hg y).deriv) x 0
  simp only [g] at hc
  rw [← hc, mul_assoc, ← Real.exp_add]
  simp

end X6_194634

open X6_194634 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_194634_c2.main := by
  refine ⟨part1, part2, ?_⟩
  intro Φ ρ hΦ hρ h hi h1
  set c := ρ 0 * Real.exp (Φ 0)
  have hr : ρ = fun x => c * Real.exp (-Φ x) := funext (part2 Φ ρ hΦ hρ h)
  have hc0 : c ≠ 0 := by
    intro h0
    rw [hr, h0] at h1
    simp at h1
  have : (fun x => Real.exp (-Φ x)) = fun x => c⁻¹ * ρ x := by
    funext x; rw [hr]; field_simp
  rw [this]
  exact hi.const_mul _
