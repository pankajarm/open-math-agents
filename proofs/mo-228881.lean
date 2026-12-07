import OMAStatements.S_mo_228881
import Mathlib

namespace OMA.W206_228881

open MeasureTheory ProbabilityTheory Filter Topology Set

/-- scaling: the law of c Z at Iic y equals the standard cdf at y / c. -/
theorem scale_real {c : ℝ} (hc : 0 < c) (y : ℝ) :
    ((gaussianReal 0 1).map (fun z => c * z)).real (Iic y) =
      cdf (gaussianReal 0 1) (y / c) := by
  rw [cdf_eq_real, measureReal_def, measureReal_def,
    Measure.map_apply (measurable_const_mul c) measurableSet_Iic]
  congr 2
  ext z
  simp only [mem_preimage, mem_Iic]
  rw [le_div_iff₀ hc, mul_comm]

theorem map_scale {c : ℝ} :
    (gaussianReal 0 1).map (fun z => c * z) =
      gaussianReal 0 (NNReal.mk (c ^ 2) (sq_nonneg c)) := by
  rw [gaussianReal_map_const_mul c, mul_zero, mul_one]

theorem sub_law (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] :
    (μ.prod ν).map (fun p => p.1 - p.2) = Measure.conv μ (ν.map (fun x => -x)) := by
  unfold Measure.conv
  rw [← Measure.map_id (μ := μ), Measure.map_prod_map μ ν measurable_id measurable_neg,
    Measure.map_id, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

end OMA.W206_228881

open MeasureTheory ProbabilityTheory Filter Topology Set OMA.W206_228881 in
theorem OMA.solution : type_of% @OMA.S_mo_228881.main := by
  refine ⟨?_, ?_⟩
  · intro t ht
    have hcdf1 := tendsto_cdf_atTop (gaussianReal 0 1)
    have hcdf0 := tendsto_cdf_atBot (gaussianReal 0 1)
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · rw [if_neg (not_lt.mpr hneg.le)]
      have h1 : Tendsto (fun α : ℝ => t / α) (𝓝[>] 0) atBot := by
        simp_rw [div_eq_mul_inv]
        exact tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg hneg
      exact hcdf0.comp h1
    · rw [if_pos hpos]
      have h1 : Tendsto (fun α : ℝ => t / α) (𝓝[>] 0) atTop := by
        simp_rw [div_eq_mul_inv]
        exact tendsto_inv_nhdsGT_zero.const_mul_atTop hpos
      exact hcdf1.comp h1
  · intro x α hα
    set N := gaussianReal 0 1 with hN
    set Na := N.map (fun z => α * z) with hNa
    have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    -- step A: rewrite the Lebesgue integral as a Gaussian expectation
    have hA : (∫ t : ℝ, OMA.S_mo_228881.s α (t - x) * Real.exp (-(t ^ 2) / 2)) =
        Real.sqrt (2 * Real.pi) * ∫ t, cdf N ((t - x) / α) ∂N := by
      rw [hN, integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [OMA.S_mo_228881.s, OMA.S_mo_228881.Φ, gaussianPDFReal_def, smul_eq_mul,
        NNReal.coe_one, mul_one, sub_zero]
      field_simp
    -- step B: cdf N ((t - x)/α) = Na.real (Iic (t - x))
    have hB : ∀ t, cdf N ((t - x) / α) = Na.real (Iic (t - x)) := fun t =>
      (scale_real hα (t - x)).symm
    have hmono : Monotone (fun t => Na (Iic (t - x))) := by
      intro a b hab
      exact measure_mono (Iic_subset_Iic.mpr (by linarith))
    have hS : MeasurableSet {p : ℝ × ℝ | p.1 - p.2 ≤ -x} :=
      measurableSet_le (by fun_prop) measurable_const
    have hprod : (Na.prod N) {p : ℝ × ℝ | p.1 - p.2 ≤ -x} = ∫⁻ t, Na (Iic (t - x)) ∂N := by
      rw [Measure.prod_apply_symm hS]
      congr 1
      funext t
      congr 1
      ext z
      simp only [mem_preimage, mem_ofPred_eq, mem_Iic]
      constructor <;> intro h <;> linarith
    have hC : ∫ t, Na.real (Iic (t - x)) ∂N = ((Na.prod N) {p : ℝ × ℝ | p.1 - p.2 ≤ -x}).toReal := by
      rw [hprod, ← integral_toReal hmono.measurable.aemeasurable
        (ae_of_all _ fun t => measure_lt_top _ _)]
      rfl
    -- step D: the law of the difference
    have hD : (Na.prod N).map (fun p => p.1 - p.2) =
        N.map (fun z => Real.sqrt (α ^ 2 + 1) * z) := by
      rw [sub_law, hN, gaussianReal_map_neg, hNa, map_scale, map_scale,
        gaussianReal_conv_gaussianReal]
      simp only [neg_zero, add_zero]
      congr 1
      ext
      simp only [NNReal.coe_add, NNReal.coe_mk, NNReal.coe_one]
      rw [Real.sq_sqrt (by positivity)]
    have hE : ((Na.prod N) {p : ℝ × ℝ | p.1 - p.2 ≤ -x}).toReal =
        cdf N (-x / Real.sqrt (α ^ 2 + 1)) := by
      rw [← scale_real (Real.sqrt_pos.mpr (by positivity)) (-x), ← hN, ← hD, measureReal_def,
        Measure.map_apply (by fun_prop) measurableSet_Iic]
      rfl
    rw [hA, integral_congr_ae (ae_of_all _ hB), hC, hE]
    rfl

