import OMAStatements.S_arxiv_2111_10741_c2
import Mathlib

open MeasureTheory Metric
open scoped ENNReal NNReal Pointwise

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_10741_c2.main := by
  intro K _ _ _ _ μ _ _ a ha r hr f hf
  have : ProperSpace K := ProperSpace.of_locallyCompactSpace K
  set u : Kˣ := Units.mk0 a ha
  have hmeas : Measurable (fun x : K => u • x) := (continuous_const_smul (u : K)).measurable
  have hmap : μ.map (fun x : K => u • x) = ((distribHaarChar K u : ℝ≥0∞))⁻¹ • μ := by
    ext s hs
    rw [Measure.map_apply hmeas hs, Measure.smul_apply, smul_eq_mul]
    have hpre : (fun x : K => u • x) ⁻¹' s = u⁻¹ • s := by
      ext x; simp [Set.mem_smul_set_iff_inv_smul_mem]
    rw [hpre, ← distribHaarChar_mul μ u⁻¹ s, map_inv]
    rw [ENNReal.coe_inv (distribHaarChar_pos (A := K) (g := u)).ne']
  have hg : Measurable (fun y : K => ‖f y‖ₑ ^ r) := by fun_prop
  have hint : (∫⁻ x, ‖f (a * x)‖ₑ ^ r ∂μ) =
      ((distribHaarChar K u : ℝ≥0∞))⁻¹ * ∫⁻ x, ‖f x‖ₑ ^ r ∂μ := by
    rw [← smul_eq_mul, ← lintegral_smul_measure, ← hmap, lintegral_map hg hmeas]
    rfl
  have hball : μ (closedBall 0 ‖a‖) = (distribHaarChar K u : ℝ≥0∞) * μ (closedBall 0 1) := by
    rw [distribHaarChar_mul μ u]
    congr 1
    have : u • closedBall (0 : K) 1 = closedBall 0 ‖a‖ := by
      change (a • closedBall (0 : K) 1) = _
      rw [_root_.smul_closedBall _ _ zero_le_one, smul_zero, mul_one]
    rw [this]
  have hpos : (distribHaarChar K u : ℝ≥0∞) ≠ 0 := by
    simpa using (distribHaarChar_pos (A := K) (g := u)).ne'
  have hfin : (distribHaarChar K u : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  rw [hint, hball]
  calc (distribHaarChar K u : ℝ≥0∞)⁻¹ * (∫⁻ x, ‖f x‖ₑ ^ r ∂μ) *
        ((distribHaarChar K u : ℝ≥0∞) * μ (closedBall 0 1))
      = ((distribHaarChar K u : ℝ≥0∞)⁻¹ * (distribHaarChar K u : ℝ≥0∞)) *
        (μ (closedBall 0 1) * ∫⁻ x, ‖f x‖ₑ ^ r ∂μ) := by ring
    _ = μ (closedBall 0 1) * ∫⁻ x, ‖f x‖ₑ ^ r ∂μ := by
        rw [ENNReal.inv_mul_cancel hpos hfin, one_mul]
