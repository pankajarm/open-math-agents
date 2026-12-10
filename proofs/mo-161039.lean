import OMAStatements.S_mo_161039
import Mathlib

namespace W205
open MeasureTheory Set Metric OMA.S_mo_161039

lemma gD_meas {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (v : ℝ) :
    Measurable (gaussianDensity μ v) := by
  unfold gaussianDensity
  apply Measurable.ennreal_ofReal
  apply Continuous.measurable
  fun_prop

end W205

open MeasureTheory Set Metric OMA.S_mo_161039 in
theorem OMA.solution : type_of% @OMA.S_mo_161039.main := by
  intro d μ v hv h hh
  have hG := W205.gD_meas μ v
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) - 1 = d := by simp
  have hmp := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).measurePreserving_homeomorphUnitSphereProd
  rw [hdim] at hmp
  have hHm : Measurable (fun x : EuclideanSpace ℝ (Fin (d + 1)) => h (‖x‖⁻¹ • x)) :=
    hh.comp (measurable_norm.inv.smul measurable_id :
      Measurable (fun x : EuclideanSpace ℝ (Fin (d + 1)) => ‖x‖⁻¹ • x))
  rw [lintegral_withDensity_eq_lintegral_mul _ hG hHm]
  conv_lhs => rw [← restrict_compl_singleton (μ := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))) 0]
  rw [← lintegral_subtype_comap (measurableSet_singleton _).compl]
  set f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 × Ioi (0 : ℝ) → ENNReal :=
    fun p => h p.1.val * gaussianDensity μ v ((p.2 : ℝ) • p.1.val) with hf
  have hfm : Measurable f := by
    refine (hh.comp (measurable_subtype_coe.comp measurable_fst)).mul (hG.comp ?_)
    exact (measurable_subtype_coe.comp measurable_snd).smul
      (measurable_subtype_coe.comp measurable_fst)
  have step : ∫⁻ x : ({(0 : EuclideanSpace ℝ (Fin (d + 1)))}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))), (gaussianDensity μ v * fun x : EuclideanSpace ℝ (Fin (d + 1)) => h (‖x‖⁻¹ • x)) x.val
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).comap Subtype.val =
      ∫⁻ x : ({(0 : EuclideanSpace ℝ (Fin (d + 1)))}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))), f (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin (d + 1))) x)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).comap Subtype.val := by
    refine lintegral_congr (fun x => ?_)
    have hx : x.val ≠ 0 := x.2
    have hn : ‖x.val‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    simp only [hf, Pi.mul_apply, homeomorphUnitSphereProd_apply_fst_coe,
      homeomorphUnitSphereProd_apply_snd_coe]
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul, mul_comm]
  rw [step, hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _) f,
    lintegral_prod _ hfm.aemeasurable]
  refine lintegral_congr (fun u => ?_)
  simp only [hf]
  have hm2 : Measurable (fun y : Ioi (0:ℝ) => gaussianDensity μ v ((y:ℝ) • u.val)) :=
    hG.comp (measurable_subtype_coe.smul_const _)
  rw [lintegral_const_mul _ hm2]
  congr 1
  rw [Measure.volumeIoiPow,
    lintegral_withDensity_eq_lintegral_mul _
      ((measurable_subtype_coe.pow_const d).ennreal_ofReal)
      hm2]
  simp only [Pi.mul_apply]
  rw [lintegral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => ENNReal.ofReal (r ^ d) * gaussianDensity μ v (r • u.val))]
  refine lintegral_congr (fun r => ?_)
  ring
