import OMAStatements.S_mo_266553
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

theorem x214w7_pt (z : ℂ) (hz : z.im ≠ 0) (r : ℝ) : ‖((r : ℂ) - z)⁻¹‖ ≤ |z.im|⁻¹ := by
  rw [norm_inv]
  apply inv_anti₀ (abs_pos.mpr hz)
  have := Complex.abs_im_le_norm ((r : ℂ) - z)
  simpa using this

theorem OMA.solution : type_of% @OMA.S_mo_266553.main := by
  intro n z hz
  refine ⟨fun ξ => x214w7_pt z hz _, ?_⟩
  intro _ _ μ f _ hint
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin n),
      ‖ξ‖ ^ 2 * ‖f ξ / (((‖ξ‖ ^ 2 : ℝ) : ℂ) - z)‖ ^ 2 ≤ (|z.im|⁻¹) ^ 2 * (‖ξ‖ ^ 2 * ‖f ξ‖ ^ 2) := by
    intro ξ
    rw [div_eq_mul_inv, norm_mul, mul_pow]
    have h1 := x214w7_pt z hz (‖ξ‖ ^ 2)
    have h2 : ‖(((‖ξ‖ ^ 2 : ℝ) : ℂ) - z)⁻¹‖ ^ 2 ≤ (|z.im|⁻¹) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : 0 ≤ ‖ξ‖ ^ 2 * ‖f ξ‖ ^ 2 := by positivity
    nlinarith
  by_cases hI : Integrable (fun ξ => ‖ξ‖ ^ 2 * ‖f ξ / (((‖ξ‖ ^ 2 : ℝ) : ℂ) - z)‖ ^ 2) μ
  · rw [← integral_const_mul]
    exact integral_mono hI (hint.const_mul _) hpt
  · rw [integral_undef hI]
    apply mul_nonneg (by positivity)
    exact integral_nonneg (fun ξ => by positivity)
