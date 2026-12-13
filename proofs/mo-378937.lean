import OMAStatements.S_mo_378937
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

theorem x216_pt_bound (a : ENNReal) {Q₀ Q₁ : ℝ} (h0 : Q₀ < 2) (h1 : 2 < Q₁) :
    a ^ (2:ℝ) ≤ a ^ Q₀ + a ^ Q₁ := by
  rcases le_total a 1 with ha | ha
  · exact le_add_right (ENNReal.rpow_le_rpow_of_exponent_ge ha h0.le)
  · exact le_add_left (ENNReal.rpow_le_rpow_of_exponent_le ha h1.le)

theorem OMA.solution : type_of% @OMA.S_mo_378937.main := by
  intro α _ μ Q₀ Q₁ hQ0 hQ02 hQ1 f hf0 hf1
  refine ⟨hf0.aestronglyMeasurable, ?_⟩
  have hq0 : (0:ℝ) < Q₀ := by linarith
  have hq1 : (0:ℝ) < Q₁ := by linarith
  have e0 := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (μ := μ) (f := f)
    (p := ENNReal.ofReal Q₀) (by simpa using hq0) ENNReal.ofReal_ne_top).mp hf0.2
  have e1 := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (μ := μ) (f := f)
    (p := ENNReal.ofReal Q₁) (by simpa using hq1) ENNReal.ofReal_ne_top).mp hf1.2
  rw [ENNReal.toReal_ofReal hq0.le] at e0
  rw [ENNReal.toReal_ofReal hq1.le] at e1
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  have hm : AEMeasurable (fun x => ‖f x‖ₑ ^ Q₀) μ :=
    hf0.aestronglyMeasurable.enorm.pow_const Q₀
  calc ∫⁻ x, ‖f x‖ₑ ^ (2:ENNReal).toReal ∂μ
      ≤ ∫⁻ x, (‖f x‖ₑ ^ Q₀ + ‖f x‖ₑ ^ Q₁) ∂μ := by
        apply lintegral_mono
        intro x
        simpa using x216_pt_bound ‖f x‖ₑ hQ02 hQ1
    _ = ∫⁻ x, ‖f x‖ₑ ^ Q₀ ∂μ + ∫⁻ x, ‖f x‖ₑ ^ Q₁ ∂μ := lintegral_add_left' hm _
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨e0, e1⟩
