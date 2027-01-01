import OMAStatements.S_mo_382452_c2
import Mathlib

/-!
Tonelli, then the Gaussian integral `∫_ℂ exp(-b|λ|²) dλ = π / b` twice (with `b = |c₀|²`, then `b = 1`).
-/

namespace MajerProof

open MeasureTheory Real

lemma gauss (b : ℝ) (hb : 0 < b) : ∫ v : ℂ, rexp (-b * ‖v‖ ^ 2) = π / b := by
  have := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℂ) hb
  rw [this, Complex.finrank_real_complex]
  norm_num

lemma gauss_int (b : ℝ) (hb : 0 < b) : Integrable (fun v : ℂ => rexp (-b * ‖v‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ)
    (show 0 < (b : ℂ).re by simpa using hb) 0 0).norm
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [zero_mul, add_zero, Complex.norm_exp]
  congr 1
  simp only [neg_mul, Complex.neg_re]
  norm_cast

noncomputable def F (z : ℂ × ℂ) : ℝ := ‖z.2‖ ^ 2 * rexp (-(‖z.1 * z.2‖ ^ 2 + ‖z.2‖ ^ 2))

lemma F_meas : Measurable F := by
  unfold F
  fun_prop

lemma inner (c : ℂ) (hc : c ≠ 0) :
    ∫⁻ l : ℂ, ENNReal.ofReal (F (l, c)) = ENNReal.ofReal (π * rexp (-‖c‖ ^ 2)) := by
  have hc2 : 0 < ‖c‖ ^ 2 := by positivity
  have e : (fun l : ℂ => F (l, c)) =
      fun l => (‖c‖ ^ 2 * rexp (-‖c‖ ^ 2)) * rexp (-(‖c‖ ^ 2) * ‖l‖ ^ 2) := by
    funext l
    simp only [F, norm_mul]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hi : Integrable (fun l : ℂ => F (l, c)) := by
    rw [e]; exact (gauss_int _ hc2).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun l => by
    simp only [F, Pi.zero_apply]; positivity)]
  congr 1
  rw [e, integral_const_mul, gauss _ hc2]
  field_simp

end MajerProof

open MeasureTheory Real MajerProof in
theorem OMA.solution : type_of% @OMA.S_mo_382452_c2.main := by
  change (π ^ 2)⁻¹ * ∫ z : ℂ × ℂ, F z = 1
  have hF0 : ∀ z, 0 ≤ F z := fun z => by unfold F; positivity
  have hne : ∀ᵐ c : ℂ, c ≠ 0 := by
    rw [ae_iff]; simp
  have hl : ∫⁻ z : ℂ × ℂ, ENNReal.ofReal (F z) = ENNReal.ofReal (π * π) := by
    rw [Measure.volume_eq_prod, lintegral_prod_symm (fun z => ENNReal.ofReal (F z)) (ENNReal.measurable_ofReal.comp F_meas).aemeasurable]
    rw [lintegral_congr_ae (hne.mono fun c hc => inner c hc)]
    have hi : Integrable (fun c : ℂ => π * rexp (-‖c‖ ^ 2)) := by
      have := (gauss_int 1 one_pos).const_mul π
      simpa using this
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun c => by positivity),
      integral_const_mul]
    have := gauss 1 one_pos
    simp only [neg_mul, one_mul, div_one] at this
    rw [this]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hF0) F_meas.aestronglyMeasurable, hl,
    ENNReal.toReal_ofReal (by positivity)]
  have : 0 < π := pi_pos
  field_simp
