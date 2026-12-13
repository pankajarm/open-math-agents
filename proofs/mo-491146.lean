import OMAStatements.S_mo_491146
import Mathlib
-- Credit: @pankajarm

namespace OMA.X212w8H

open MeasureTheory Set Real OMA.S_mo_491146

lemma bm_eq (p : ℝ × ℝ) :
    boxMuller p = -(polarCoord.symm (√(-2 * Real.log p.1), 2 * π * p.2 - π)) := by
  simp [boxMuller, polarCoord_symm_apply, Real.cos_sub_pi, Real.sin_sub_pi]

lemma bm_meas : Measurable boxMuller := by
  unfold boxMuller; fun_prop

lemma R_pos {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : 0 < √(-2 * Real.log u) := by
  apply Real.sqrt_pos.mpr
  have := Real.log_neg hu.1 hu.2
  linarith

lemma tgt {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    (√(-2 * Real.log p.1), 2 * π * p.2 - π) ∈ polarCoord.target := by
  have hv := hp.2
  refine ⟨R_pos hp.1, ?_, ?_⟩ <;> simp only <;> nlinarith [Real.pi_pos, hv.1, hv.2]

lemma bm_inj : InjOn boxMuller (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  intro p hp q hq h
  rw [bm_eq, bm_eq, neg_inj] at h
  have h2 := polarCoord.symm.injOn (by rw [OpenPartialHomeomorph.symm_source]; exact tgt hp)
    (by rw [OpenPartialHomeomorph.symm_source]; exact tgt hq) h
  simp only [Prod.mk.injEq] at h2
  obtain ⟨h3, h4⟩ := h2
  have hv : p.2 = q.2 := by
    have : 2 * π * p.2 = 2 * π * q.2 := by linarith
    exact mul_left_cancel₀ (by positivity) this
  have hl : Real.log p.1 = Real.log q.1 := by
    have hp1 := Real.log_neg hp.1.1 hp.1.2
    have hq1 := Real.log_neg hq.1.1 hq.1.2
    rw [Real.sqrt_inj (by linarith) (by linarith)] at h3
    linarith
  have hu : p.1 = q.1 := Real.log_injOn_pos hp.1.1 hq.1.1 hl
  exact Prod.ext hu hv

lemma bm_surj (q : ℝ × ℝ) (hq : q.2 ≠ 0) :
    q ∈ boxMuller '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  have hs : -q ∈ polarCoord.source := Or.inr (by simpa using hq)
  have ht := polarCoord.map_source hs
  have hinv : polarCoord.symm (polarCoord (-q)) = -q := polarCoord.left_inv hs
  set r := (polarCoord (-q)).1 with hr
  set α := (polarCoord (-q)).2 with hα
  obtain ⟨hr0, hα1, hα2⟩ := ht
  simp only [mem_Ioi] at hr0
  refine ⟨(Real.exp (-r ^ 2 / 2), (α + π) / (2 * π)), ⟨⟨Real.exp_pos _, ?_⟩, ?_, ?_⟩, ?_⟩
  · rw [Real.exp_lt_one_iff]; nlinarith
  · apply div_pos (by linarith) (by positivity)
  · rw [div_lt_one (by positivity)]; linarith
  · rw [bm_eq]
    simp only [Real.log_exp]
    have e1 : √(-2 * (-r ^ 2 / 2)) = r := by
      rw [show -2 * (-r ^ 2 / 2) = r ^ 2 by ring, Real.sqrt_sq hr0.le]
    have e2 : 2 * π * ((α + π) / (2 * π)) - π = α := by
      field_simp; ring
    rw [e1, e2]
    have : ((r, α) : ℝ × ℝ) = polarCoord (-q) := rfl
    rw [this, hinv, neg_neg]

lemma compl_null : volume (boxMuller '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))ᶜ = 0 := by
  have hsub : (boxMuller '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))ᶜ ⊆ (univ : Set ℝ) ×ˢ {0} := by
    intro q hq
    refine ⟨mem_univ _, ?_⟩
    by_contra h
    exact hq (bm_surj q h)
  refine measure_mono_null hsub ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

noncomputable def rd (u : ℝ) : ℝ := (-2 * u⁻¹) / (2 * √(-2 * Real.log u))

noncomputable def FD (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.toLin (Module.Basis.finTwoProd ℝ)
    (Module.Basis.finTwoProd ℝ)
    !![rd p.1 * Real.cos (2 * π * p.2), √(-2 * Real.log p.1) * (-(Real.sin (2 * π * p.2)) * (2 * π));
      rd p.1 * Real.sin (2 * π * p.2), √(-2 * Real.log p.1) * (Real.cos (2 * π * p.2) * (2 * π))])

lemma hasDeriv_R {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => √(-2 * Real.log x)) (rd u) u := by
  have h1 : HasDerivAt (fun x => -2 * Real.log x) (-2 * u⁻¹) u :=
    (Real.hasDerivAt_log hu.1.ne').const_mul (-2)
  have hpos : 0 < -2 * Real.log u := by
    have := Real.log_neg hu.1 hu.2
    linarith
  show HasDerivAt _ ((-2 * u⁻¹) / (2 * √(-2 * Real.log u))) u
  exact h1.sqrt hpos.ne'

lemma bm_deriv {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    HasFDerivAt boxMuller (FD p) p := by
  have hR : HasFDerivAt (fun q : ℝ × ℝ => √(-2 * Real.log q.1))
      (rd p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (hasDeriv_R hp.1).comp_hasFDerivAt p hasFDerivAt_fst
  have hθ : HasDerivAt (fun v : ℝ => 2 * π * v) (2 * π) p.2 := by
    simpa using (hasDerivAt_id p.2).const_mul (2 * π)
  have hc : HasFDerivAt (fun q : ℝ × ℝ => Real.cos (2 * π * q.2))
      ((-(Real.sin (2 * π * p.2)) * (2 * π)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hθ.cos).comp_hasFDerivAt p hasFDerivAt_snd
  have hs : HasFDerivAt (fun q : ℝ × ℝ => Real.sin (2 * π * q.2))
      ((Real.cos (2 * π * p.2) * (2 * π)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hθ.sin).comp_hasFDerivAt p hasFDerivAt_snd
  have h := (hR.mul hc).prodMk (hR.mul hs)
  unfold FD
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  refine h.congr_fderiv ?_
  ext <;> simp <;> ring

lemma det_FD {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    (FD p).det = -(2 * π) / p.1 := by
  unfold FD
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  have hR := (R_pos hp.1).ne'
  have hu := hp.1.1.ne'
  have hcs := Real.sin_sq_add_cos_sq (2 * π * p.2)
  unfold rd
  generalize √(-2 * Real.log p.1) = R at *
  field_simp
  linear_combination (-1 : ℝ) * hcs

lemma part_one : (uniform01.prod uniform01).map boxMuller = stdGaussian2D := by
  set D : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 with hD
  have hDm : MeasurableSet D := measurableSet_Ioo.prod measurableSet_Ioo
  have hμ : uniform01.prod uniform01 = volume.restrict D := by
    unfold uniform01; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  ext A hA
  rw [Measure.map_apply bm_meas hA, hμ, Measure.restrict_apply (bm_meas hA), stdGaussian2D,
    withDensity_apply _ hA]
  set s := boxMuller ⁻¹' A ∩ D with hsdef
  have hs : MeasurableSet s := (bm_meas hA).inter hDm
  have himg : boxMuller '' s = A ∩ boxMuller '' D := Set.image_preimage_inter boxMuller D A
  have hae : (A ∩ boxMuller '' D : Set (ℝ × ℝ)) =ᵐ[volume] A := by
    have h1 : (boxMuller '' D) =ᵐ[volume] (univ : Set (ℝ × ℝ)) := ae_eq_univ.mpr compl_null
    have := (Filter.EventuallyEq.refl (ae volume) A).inter h1
    rwa [inter_univ] at this
  rw [← setLIntegral_congr hae, ← himg,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
      (fun x hx => (bm_deriv hx.2).hasFDerivWithinAt) (bm_inj.mono inter_subset_right),
    ← setLIntegral_one]
  refine setLIntegral_congr_fun hs (fun x hx => ?_)
  have hxD := hx.2
  rw [det_FD hxD, ← ENNReal.ofReal_mul (abs_nonneg _)]
  have hx1 := hxD.1.1
  have hsq : (boxMuller x).1 ^ 2 + (boxMuller x).2 ^ 2 = -2 * Real.log x.1 := by
    have hlog := Real.log_neg hxD.1.1 hxD.1.2
    simp only [boxMuller]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
    have := Real.sin_sq_add_cos_sq (2 * π * x.2)
    linear_combination (-2 * Real.log x.1) * this
  rw [hsq, show -(-2 * Real.log x.1) / 2 = Real.log x.1 by ring, Real.exp_log hx1,
    abs_div, abs_neg, abs_of_pos hx1, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
  rw [show 2 * π / x.1 * ((2 * π)⁻¹ * x.1) = 1 by field_simp, ENNReal.ofReal_one]

lemma marginal : stdGaussian2D.map Prod.snd = stdGaussian1D := by
  ext B hB
  rw [Measure.map_apply measurable_snd hB, stdGaussian2D, withDensity_apply _ (measurable_snd hB),
    stdGaussian1D, withDensity_apply _ hB]
  have hpre : (Prod.snd ⁻¹' B : Set (ℝ × ℝ)) = univ ×ˢ B := by ext; simp
  rw [hpre, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  set c : ℝ := (√(2 * π))⁻¹
  have hc2 : (2 * π)⁻¹ = c * c := by
    simp only [c]
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have hsplit : ∀ z : ℝ × ℝ, ENNReal.ofReal ((2 * π)⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / 2)) =
      ENNReal.ofReal (c * Real.exp (-(z.1 ^ 2) / 2)) * ENNReal.ofReal (c * Real.exp (-(z.2 ^ 2) / 2)) := by
    intro z
    rw [← ENNReal.ofReal_mul (by positivity), hc2]
    congr 1
    rw [show -(z.1 ^ 2 + z.2 ^ 2) / 2 = -(z.1 ^ 2) / 2 + -(z.2 ^ 2) / 2 by ring, Real.exp_add]
    ring
  simp_rw [hsplit]
  rw [lintegral_prod _ (by fun_prop)]
  simp_rw [lintegral_const_mul _ (by fun_prop : Measurable fun y : ℝ =>
    ENNReal.ofReal (c * Real.exp (-(y ^ 2) / 2)))]
  rw [lintegral_mul_const _ (by fun_prop)]
  have hone : ∫⁻ x : ℝ, ENNReal.ofReal (c * Real.exp (-(x ^ 2) / 2)) = 1 := by
    have := ProbabilityTheory.lintegral_gaussianPDFReal_eq_one (0 : ℝ) (v := 1) one_ne_zero
    rw [← this]
    congr 1; funext x
    simp [ProbabilityTheory.gaussianPDFReal, c]
  rw [hone, one_mul]

end OMA.X212w8H

open MeasureTheory OMA.S_mo_491146 OMA.X212w8H in
theorem OMA.solution : type_of% @OMA.S_mo_491146.main := by
  refine ⟨part_one, ?_⟩
  have : (fun p => (boxMuller p).2) = Prod.snd ∘ boxMuller := rfl
  rw [this, ← Measure.map_map measurable_snd bm_meas, part_one, marginal]
