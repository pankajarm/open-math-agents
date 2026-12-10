import OMAStatements.S_mo_451877
import Mathlib

open MeasureTheory Filter Set Topology in
theorem OMA.solution : type_of% @OMA.S_mo_451877.main := by
  intro A E _ _ _ μ p p' x s bound hs hmeas hint hmeas' hbint hbound hdiff hpos hM
  have hD := hasFDerivAt_integral_of_dominated_of_fderiv_le hs hmeas hint hmeas' hbound hbint hdiff
  set M := OMA.S_mo_451877.marginal μ p x with hMdef
  have hD' : HasFDerivAt (fun y => OMA.S_mo_451877.marginal μ p y) (∫ a, p' x a ∂μ) x := hD
  have hL := hD'.log hM.ne'
  rw [hL.fderiv]
  have hxs : x ∈ s := mem_of_mem_nhds hs
  have hae : ∀ᵐ a ∂μ, fderiv ℝ (fun y => Real.log (p y a)) x = (p x a)⁻¹ • p' x a := by
    filter_upwards [hdiff, hpos] with a ha hp
    exact ((ha x hxs).log hp.ne').fderiv
  unfold OMA.S_mo_451877.posterior
  have hρ : AEMeasurable (fun a => ENNReal.ofReal (p x a)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hint.aemeasurable
  rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul₀ hρ
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h2 : (fun a => (ENNReal.ofReal (p x a)).toReal • fderiv ℝ (fun y => Real.log (p y a)) x)
      =ᵐ[μ] fun a => p' x a := by
    filter_upwards [hae, hpos] with a ha hp
    rw [ha, ENNReal.toReal_ofReal hp.le, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  rw [integral_congr_ae h2, ENNReal.toReal_inv, ENNReal.toReal_ofReal hM.le]
