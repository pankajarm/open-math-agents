import OMAStatements.S_mo_67532
import Mathlib

-- Credit: @pankajarm
-- Proof: index 1 - 0 = 1. Kernel = constants (Liouville); cokernel 0 by solving dbar u = a
-- chartwise with the Cauchy transform (Cauchy-Pompeiu via polar coordinates) and removable
-- singularities; Chern integral computed radially.

open Complex MeasureTheory Set Filter Topology

namespace X276W3

open OMA.S_mo_67532


lemma lin_decomp (L : ℂ →L[ℝ] ℂ) (v : ℂ) : L v = v.re • L 1 + v.im • L I := by
  conv_lhs => rw [← Complex.re_add_im v]
  rw [map_add, show (v.im : ℂ) * I = v.im • I by simp, show (v.re : ℂ) = v.re • (1 : ℂ) by simp,
    L.map_smul, L.map_smul]

noncomputable def Eθ (θ : ℝ) : ℂ := (Real.cos θ : ℂ) + Real.sin θ * I

lemma polar_eq (p : ℝ × ℝ) : Complex.polarCoord.symm p = (p.1 : ℂ) * Eθ p.2 := by
  simp [Eθ]

lemma Eθ_inv (θ : ℝ) : (Eθ θ)⁻¹ = Real.cos θ - Real.sin θ * I := by
  apply inv_eq_of_mul_eq_one_right
  unfold Eθ
  have h' : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  linear_combination h' - (Real.sin θ : ℂ) ^ 2 * I_sq

lemma norm_pt (p : ℝ × ℝ) : ‖(p.1 : ℂ) * Eθ p.2‖ = |p.1| := by
  rw [← polar_eq, Complex.norm_polarCoord_symm]

lemma key_identity (L : ℂ →L[ℝ] ℂ) (r θ : ℝ) (hr : r ≠ 0) :
    r • (((r : ℂ) * Eθ θ)⁻¹ * ((1 / 2 : ℂ) * (L 1 + I * L I))) =
      (1 / 2 : ℂ) * L (Eθ θ) + (I / 2) * L (I * Eθ θ) := by
  rw [lin_decomp L (Eθ θ), lin_decomp L (I * Eθ θ), mul_inv, Eθ_inv]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  simp only [Eθ, Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  field_simp
  push_cast
  ring_nf
  rw [I_sq]
  ring

noncomputable def Af (g : ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (1 / 2 : ℂ) * fderiv ℝ g ((p.1 : ℂ) * Eθ p.2) (Eθ p.2)

noncomputable def Bf (g : ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (I / 2) * fderiv ℝ g ((p.1 : ℂ) * Eθ p.2) (I * Eθ p.2)

lemma Eθ_cont : Continuous Eθ := by unfold Eθ; fun_prop

lemma Af_cont {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) : Continuous (Af g) := by
  unfold Af
  have h1 := hg.continuous_fderiv (by norm_num)
  have h2 : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * Eθ p.2 := by
    have := Eθ_cont; fun_prop
  exact continuous_const.mul ((h1.comp h2).clm_apply (Eθ_cont.comp continuous_snd))

lemma Bf_cont {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) : Continuous (Bf g) := by
  unfold Bf
  have h1 := hg.continuous_fderiv (by norm_num)
  have h2 : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * Eθ p.2 := by
    have := Eθ_cont; fun_prop
  exact continuous_const.mul ((h1.comp h2).clm_apply
    (continuous_const.mul (Eθ_cont.comp continuous_snd)))

lemma fd_zero {g : ℂ → ℂ} {R : ℝ} (hR : tsupport g ⊆ Metric.closedBall 0 R) (x : ℂ)
    (hx : R < ‖x‖) : fderiv ℝ g x = 0 := by
  by_contra h
  have : x ∈ tsupport g := support_fderiv_subset ℝ (Function.mem_support.mpr h)
  have := hR this
  simp at this; linarith

lemma int_target {g : ℂ → ℂ} {R : ℝ} (hR : tsupport g ⊆ Metric.closedBall 0 R)
    (F : (ℂ →L[ℝ] ℂ) → ℝ × ℝ → ℂ) (hF : ∀ p, F 0 p = 0) (hc : Continuous fun p => F (fderiv ℝ g ((p.1 : ℂ) * Eθ p.2)) p) :
    IntegrableOn (fun p => F (fderiv ℝ g ((p.1 : ℂ) * Eθ p.2)) p) (Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
  have hK : IsCompact (Icc (0:ℝ) (|R| + 1) ×ˢ Icc (-Real.pi) Real.pi) := isCompact_Icc.prod isCompact_Icc
  refine (hc.continuousOn.integrableOn_compact hK).of_forall_sdiff_eq_zero
    (measurableSet_Ioi.prod measurableSet_Ioo) ?_
  rintro ⟨r, θ⟩ ⟨⟨hr, hθ⟩, hn⟩
  simp only [mem_Ioi, mem_Ioo] at hr hθ
  have hr2 : |R| + 1 < r := by
    by_contra h; push Not at h
    exact hn ⟨⟨hr.le, h⟩, hθ.1.le, hθ.2.le⟩
  have : fderiv ℝ g ((r : ℂ) * Eθ θ) = 0 := by
    apply fd_zero hR
    rw [norm_pt (r, θ), abs_of_pos hr]
    linarith [le_abs_self R]
  simp only
  rw [this, hF]

lemma line_deriv {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (θ r : ℝ) :
    HasDerivAt (fun r : ℝ => g ((r : ℂ) * Eθ θ)) (fderiv ℝ g ((r : ℂ) * Eθ θ) (Eθ θ)) r := by
  have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * Eθ θ) (Eθ θ) r := by
    simpa using ((hasDerivAt_id r).ofReal_comp).mul_const (Eθ θ)
  exact ((hg.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt r h1

lemma Eθ_deriv (θ : ℝ) : HasDerivAt Eθ (I * Eθ θ) θ := by
  unfold Eθ
  have h1 := (Real.hasDerivAt_cos θ).ofReal_comp
  have h2 := ((Real.hasDerivAt_sin θ).ofReal_comp).mul_const I
  refine (h1.add h2).congr_deriv ?_
  push_cast
  ring_nf; rw [I_sq]; ring

lemma circ_deriv {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (r θ : ℝ) :
    HasDerivAt (fun θ : ℝ => g ((r : ℂ) * Eθ θ))
      ((r : ℂ) * fderiv ℝ g ((r : ℂ) * Eθ θ) (I * Eθ θ)) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => (r : ℂ) * Eθ θ) ((r : ℂ) * (I * Eθ θ)) θ :=
    (Eθ_deriv θ).const_mul (r : ℂ)
  have := ((hg.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt θ h1
  refine this.congr_deriv ?_
  rw [show (r : ℂ) * (I * Eθ θ) = r • (I * Eθ θ) by simp, ContinuousLinearMap.map_smul]
  simp

lemma r_int {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) {R : ℝ} (hR : tsupport g ⊆ Metric.closedBall 0 R)
    (θ : ℝ) : ∫ r in Ioi (0:ℝ), Af g (r, θ) = (1 / 2 : ℂ) * (-g 0) := by
  unfold Af
  simp only
  rw [integral_const_mul]
  congr 1
  have hcont : Continuous (fun r : ℝ => g ((r : ℂ) * Eθ θ)) :=
    hg.continuous.comp (by have := Eθ_cont; fun_prop)
  have hd : ∀ r ∈ Ioi (0:ℝ), HasDerivAt (fun r : ℝ => g ((r : ℂ) * Eθ θ))
      (fderiv ℝ g ((r : ℂ) * Eθ θ) (Eθ θ)) r := fun r _ => line_deriv hg θ r
  have hzero : ∀ r : ℝ, |R| < r → g ((r : ℂ) * Eθ θ) = 0 := by
    intro r hr
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    have := hR hm
    simp only [Metric.mem_closedBall, dist_zero_right] at this
    rw [norm_pt (r, θ)] at this
    have : r ≤ |R| := le_trans (le_abs_self r) (le_trans this (le_abs_self R))
    linarith
  have ht : Tendsto (fun r : ℝ => g ((r : ℂ) * Eθ θ)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop |R|] with r hr
    exact (hzero r hr).symm
  have hint : IntegrableOn (fun r : ℝ => fderiv ℝ g ((r : ℂ) * Eθ θ) (Eθ θ)) (Ioi 0) := by
    have hc : Continuous (fun r : ℝ => fderiv ℝ g ((r : ℂ) * Eθ θ) (Eθ θ)) :=
      ((hg.continuous_fderiv (by norm_num)).comp (by have := Eθ_cont; fun_prop)).clm_apply
        continuous_const
    refine (hc.continuousOn.integrableOn_compact (isCompact_Icc (a := 0) (b := |R| + 1))).of_forall_sdiff_eq_zero
      measurableSet_Ioi ?_
    rintro r ⟨hr, hn⟩
    simp only [mem_Ioi, mem_Icc, not_and, not_le] at hr hn
    have h1 : |R| + 1 < r := hn hr.le
    rw [fd_zero hR]
    · simp
    · rw [norm_pt (r, θ), abs_of_pos hr]; linarith [le_abs_self R]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt hd hint ht]
  simp

lemma Eθ_pi : Eθ Real.pi = Eθ (-Real.pi) := by simp [Eθ]

lemma θ_int {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (r : ℝ) (hr : 0 < r) :
    ∫ θ in Ioo (-Real.pi) Real.pi, Bf g (r, θ) = 0 := by
  unfold Bf
  simp only
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hd : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun θ : ℝ => (I / 2) * (r : ℂ)⁻¹ * g ((r : ℂ) * Eθ θ))
        ((I / 2) * fderiv ℝ g ((r : ℂ) * Eθ θ) (I * Eθ θ)) θ := by
    intro θ _
    refine ((circ_deriv hg r θ).const_mul ((I / 2) * (r : ℂ)⁻¹)).congr_deriv ?_
    field_simp
  have hc : Continuous (fun θ : ℝ => (I / 2) * fderiv ℝ g ((r : ℂ) * Eθ θ) (I * Eθ θ)) :=
    continuous_const.mul (((hg.continuous_fderiv (by norm_num)).comp
      (by have := Eθ_cont; fun_prop)).clm_apply (continuous_const.mul Eθ_cont))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp only [Eθ_pi, sub_self]

theorem cauchy_pompeiu {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (hcs : HasCompactSupport g) :
    ∫ t : ℂ, t⁻¹ * dbar g t = -(Real.pi : ℂ) * g 0 := by
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall 0
  rw [← Complex.integral_comp_polarCoord_symm]
  have hT : polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  have hmeas : MeasurableSet (Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi) :=
    measurableSet_Ioi.prod measurableSet_Ioo
  rw [hT, setIntegral_congr_fun hmeas (g := fun p => Af g p + Bf g p)]
  swap
  · rintro ⟨r, θ⟩ ⟨hr, -⟩
    simp only [mem_Ioi] at hr
    simp only [polar_eq, Af, Bf]
    unfold dbar
    exact key_identity _ r θ hr.ne'
  have hA : IntegrableOn (Af g) (Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi) :=
    int_target hR (fun L p => (1 / 2 : ℂ) * L (Eθ p.2)) (fun p => by simp) (Af_cont hg)
  have hB : IntegrableOn (Bf g) (Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi) :=
    int_target hR (fun L p => (I / 2) * L (I * Eθ p.2)) (fun p => by simp) (Bf_cont hg)
  rw [integral_add hA hB]
  have h1 : ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi, Af g p =
      ∫ θ in Ioo (-Real.pi) Real.pi, ∫ r in Ioi (0:ℝ), Af g (r, θ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact integral_prod_symm _ (by rw [Measure.prod_restrict]; exact hA)
  have h2 : ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi, Bf g p =
      ∫ r in Ioi (0:ℝ), ∫ θ in Ioo (-Real.pi) Real.pi, Bf g (r, θ) := by
    rw [Measure.volume_eq_prod]
    exact setIntegral_prod _ hB
  rw [h1, h2]
  simp_rw [r_int hg hR]
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0:ℂ))
    (fun r hr => θ_int hg r hr)]
  simp only [integral_zero, add_zero, setIntegral_const]
  rw [Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
  simp only [Complex.real_smul]
  push_cast
  ring

lemma locInt_inv : LocallyIntegrable (fun t : ℂ => t⁻¹) volume := by
  intro x
  refine ⟨Metric.ball 0 (‖x‖ + 1), Metric.isOpen_ball.mem_nhds (by simp), ?_⟩
  have h0 : IntegrableOn (fun y : ℝ => y ^ (Module.finrank ℝ ℂ - 1) • y⁻¹) (Ioo 0 (‖x‖ + 1)) := by
    have hc : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioo 0 (‖x‖ + 1)) := integrableOn_const (by simp)
    refine hc.congr_fun ?_ measurableSet_Ioo
    intro y hy
    simp only [mem_Ioo] at hy
    simp [Complex.finrank_real_complex, hy.1.ne']
  have h1 := (integrableOn_fun_norm_addHaar volume (f := fun y : ℝ => y⁻¹) (r := ‖x‖ + 1)).2 h0
  refine Integrable.mono' h1 ?_ ?_
  · exact measurable_inv.aestronglyMeasurable
  · exact Eventually.of_forall (fun t => by simp)

noncomputable def Kc (a : ℂ → ℂ) : ℂ → ℂ :=
  convolution (fun t : ℂ => t⁻¹) a (ContinuousLinearMap.mul ℝ ℂ) volume

lemma Kc_apply (a : ℂ → ℂ) (z : ℂ) : Kc a z = ∫ t, t⁻¹ * a (z - t) := by
  simp [Kc, convolution_def]

lemma Kc_smooth {a : ℂ → ℂ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hcs : HasCompactSupport a) :
    ContDiff ℝ (⊤ : ℕ∞) (Kc a) :=
  hcs.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) locInt_inv ha

lemma dbar_translate {a : ℂ → ℂ} (z t : ℂ) : dbar (fun ζ => a (z + ζ)) t = dbar a (z + t) := by
  unfold dbar
  rw [fderiv_comp_add_left]

lemma cp_shift {a : ℂ → ℂ} (ha : ContDiff ℝ 1 a) (hcs : HasCompactSupport a) (z : ℂ) :
    ∫ t, t⁻¹ * dbar a (z - t) = (Real.pi : ℂ) * a z := by
  have hg : ContDiff ℝ 1 (fun ζ => a (z + ζ)) := ha.comp (contDiff_const.add contDiff_id)
  have hgc : HasCompactSupport (fun ζ => a (z + ζ)) := hcs.comp_homeomorph (Homeomorph.addLeft z)
  have h := cauchy_pompeiu hg hgc
  simp_rw [dbar_translate] at h
  rw [← integral_neg_eq_self]
  simp only [sub_neg_eq_add, inv_neg, neg_mul]
  rw [integral_neg, h]
  simp

lemma Kc_fderiv_apply {a : ℂ → ℂ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hcs : HasCompactSupport a) (z v : ℂ) :
    fderiv ℝ (Kc a) z v = ∫ t, t⁻¹ * fderiv ℝ a (z - t) v := by
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by exact_mod_cast le_top)
  have hd := hcs.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ) locInt_inv ha1 z
  unfold Kc
  rw [hd.fderiv]
  rw [convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℂ) locInt_inv (hcs.fderiv (𝕜 := ℝ)) (ha1.continuous_fderiv (by norm_num))]
  simp [convolution_def]

lemma Kc_int {a : ℂ → ℂ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hcs : HasCompactSupport a) (z v : ℂ) :
    Integrable (fun t => t⁻¹ * fderiv ℝ a (z - t) v) := by
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by exact_mod_cast le_top)
  have hc : Continuous (fun t => fderiv ℝ a t v) :=
    (ha1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hcs' : HasCompactSupport (fun t => fderiv ℝ a t v) := by
    apply hcs.fderiv (𝕜 := ℝ) |>.mono
    intro t ht h
    apply ht
    simp [h]
  have := hcs'.convolutionExists_right (ContinuousLinearMap.mul ℝ ℂ) locInt_inv hc z
  simpa [ConvolutionExistsAt] using this

lemma Kc_dbar {a : ℂ → ℂ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hcs : HasCompactSupport a) (z : ℂ) :
    dbar (Kc a) z = (Real.pi : ℂ) * a z := by
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by exact_mod_cast le_top)
  rw [← cp_shift ha1 hcs z]
  unfold dbar
  rw [Kc_fderiv_apply ha hcs, Kc_fderiv_apply ha hcs, ← integral_const_mul, ← integral_add
    (Kc_int ha hcs z 1) ((Kc_int ha hcs z I).const_mul I), ← integral_const_mul]
  congr 1
  funext t
  ring

lemma Kc_bdd {a : ℂ → ℂ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hcs : HasCompactSupport a) :
    Bornology.IsBounded (range (Kc a)) := by
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall 0
  have hcont : Continuous (Kc a) := (Kc_smooth ha hcs).continuous
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) (2 * |R| + 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  have hai : Integrable a := ha.continuous.integrable_of_hasCompactSupport hcs
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max C (∫ t, ‖a t‖), ?_⟩
  rintro _ ⟨z, rfl⟩
  by_cases hz : ‖z‖ ≤ 2 * |R| + 1
  · exact le_max_of_le_left (hC z (by simpa using hz))
  · apply le_max_of_le_right
    push Not at hz
    rw [Kc_apply]
    have hb : Integrable (fun t => ‖a (z - t)‖) := hai.norm.comp_sub_left z
    calc ‖∫ t, t⁻¹ * a (z - t)‖ ≤ ∫ t, ‖a (z - t)‖ := by
          apply norm_integral_le_of_norm_le hb
          refine Eventually.of_forall (fun t => ?_)
          by_cases h0 : a (z - t) = 0
          · simp [h0]
          · have hm : z - t ∈ tsupport a := subset_tsupport _ h0
            have := hR hm
            simp only [Metric.mem_closedBall, dist_zero_right] at this
            have ht : 1 ≤ ‖t‖ := by
              have := norm_sub_norm_le z t
              linarith [le_abs_self R, abs_nonneg R]
            rw [norm_mul, norm_inv]
            calc ‖t‖⁻¹ * ‖a (z - t)‖ ≤ 1 * ‖a (z - t)‖ := by
                  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
                  exact inv_le_one_of_one_le₀ ht
              _ = _ := one_mul _
      _ = ∫ t, ‖a t‖ := integral_sub_left_eq_self (fun t => ‖a t‖) volume z

lemma dbar_eq_zero_of_diffC {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) : dbar f z = 0 := by
  unfold dbar
  rw [hf.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.coe_restrictScalars']
  have h1 : (fderiv ℂ f z) I = I * (fderiv ℂ f z) 1 := by
    rw [← smul_eq_mul, ← (fderiv ℂ f z).map_smul, smul_eq_mul, mul_one]
  rw [h1]; ring_nf; rw [I_sq]; ring

lemma diffC_of_dbar_zero {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (h : dbar f z = 0) :
    DifferentiableAt ℂ f z := by
  set L := fderiv ℝ f z with hL
  have hI : L I = I * L 1 := by
    unfold dbar at h
    rw [← hL] at h
    have : L 1 + I * L I = 0 := by
      have := h; simp at this; exact this
    have h2 : I * (L 1 + I * L I) = 0 := by rw [this, mul_zero]
    ring_nf at h2; rw [I_sq] at h2; linear_combination -h2
  refine ⟨ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (L 1), ?_⟩
  refine hasFDerivAt_of_restrictScalars ℝ hf.hasFDerivAt ?_
  ext v
  · simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.one_apply, smul_eq_mul]
    rw [lin_decomp L v, hI]
    simp only [Complex.real_smul]
    nth_rewrite 1 [← Complex.re_add_im v]
    ring

lemma dbar_inv_comp {f G : ℂ → ℂ} {w : ℂ} (hw : w ≠ 0) (hfd : DifferentiableAt ℝ f w⁻¹)
    (hev : G =ᶠ[𝓝 w] fun v => f v⁻¹) :
    dbar G w = -(dbar f w⁻¹) / (starRingEnd ℂ w) ^ 2 := by
  have hinv : HasFDerivAt (fun v : ℂ => v⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℂ (-(w ^ 2)⁻¹)).restrictScalars ℝ) w := by
    simpa using (hasDerivAt_inv hw).hasFDerivAt.restrictScalars ℝ
  have hcomp := hfd.hasFDerivAt.comp w hinv
  have hD : fderiv ℝ G w = (fderiv ℝ f w⁻¹).comp
      ((ContinuousLinearMap.toSpanSingleton ℂ (-(w ^ 2)⁻¹)).restrictScalars ℝ) := by
    rw [hev.fderiv_eq]; exact hcomp.fderiv
  simp only [dbar, hD, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, one_mul]
  set L := fderiv ℝ f w⁻¹
  set c : ℂ := -(w ^ 2)⁻¹
  rw [lin_decomp L c, lin_decomp L (I * c)]
  have hc : starRingEnd ℂ c = -(starRingEnd ℂ w ^ 2)⁻¹ := by simp [c]
  have hw' : starRingEnd ℂ w ≠ 0 := by simpa using hw
  rw [show -(1 / 2 * (L 1 + I * L I)) / starRingEnd ℂ w ^ 2 =
    starRingEnd ℂ c * (1 / 2 * (L 1 + I * L I)) by rw [hc]; field_simp]
  simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  apply Complex.ext <;> simp <;> ring

lemma ext_inf {v : ℂ → ℂ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hb : Bornology.IsBounded (range v))
    {R : ℝ} (hR : 0 < R) (hhol : ∀ z, R < ‖z‖ → dbar v z = 0) :
    ∃ G : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) G ∧ (∀ w, w ≠ 0 → G w = v w⁻¹) ∧
      DifferentiableAt ℂ G 0 := by
  set f : ℂ → ℂ := fun w => v w⁻¹ with hf
  have hs : Metric.ball (0:ℂ) R⁻¹ ∈ 𝓝 (0:ℂ) := Metric.ball_mem_nhds 0 (inv_pos.2 hR)
  have hd : DifferentiableOn ℂ f (Metric.ball (0:ℂ) R⁻¹ \ {0}) := by
    rintro w ⟨hw1, hw2⟩
    have hw0 : w ≠ 0 := hw2
    simp only [Metric.mem_ball, dist_zero_right] at hw1
    have hgt : R < ‖w⁻¹‖ := by
      rw [norm_inv]
      have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
      rw [lt_inv_comm₀ hR hwpos]; exact hw1
    have h1 : DifferentiableAt ℂ v w⁻¹ :=
      diffC_of_dbar_zero ((hv.differentiable (by simp)) _) (hhol _ hgt)
    exact (h1.comp w (differentiableAt_inv hw0)).differentiableWithinAt
  have hbd : BddAbove (norm ∘ f '' (Metric.ball (0:ℂ) R⁻¹ \ {0})) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
    refine ⟨C, ?_⟩
    rintro _ ⟨w, -, rfl⟩
    exact hC _ ⟨_, rfl⟩
  have hG := Complex.differentiableOn_update_limUnder_of_bddAbove hs hd hbd
  set G := Function.update f 0 (limUnder (𝓝[≠] (0:ℂ)) f) with hGdef
  refine ⟨G, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w = 0
    · subst hw
      have := (hG.contDiffOn (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) Metric.isOpen_ball).contDiffAt hs
      exact this.restrict_scalars ℝ
    · have h1 : ContDiffAt ℝ (⊤ : ℕ∞) f w :=
        hv.contDiffAt.comp w ((contDiffAt_inv ℂ hw).restrict_scalars ℝ)
      apply h1.congr_of_eventuallyEq
      filter_upwards [isOpen_ne.mem_nhds hw] with x hx
      simp [G, Function.update_of_ne hx]
  · intro w hw
    simp [G, Function.update_of_ne hw, f]
  · exact hG.differentiableAt hs


lemma bdd_of_smoothFn (f : ℂ → ℂ) (hf : f ∈ smoothFn) : Bornology.IsBounded (range f) := by
  obtain ⟨hf, F, hF, hFf⟩ := hf
  have k : IsCompact (Metric.closedBall (0:ℂ) 1) := isCompact_closedBall 0 1
  have b1 := (k.image hf.continuous).isBounded
  have b2 := (k.image hF.continuous).isBounded
  refine (b1.union b2).subset ?_
  rintro _ ⟨z, rfl⟩
  by_cases hz : ‖z‖ ≤ 1
  · left; exact ⟨z, by simpa using hz, rfl⟩
  · right
    push Not at hz
    have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz; linarith
    refine ⟨z⁻¹, ?_, ?_⟩
    · simp only [Metric.mem_closedBall, dist_zero_right, norm_inv]
      exact inv_le_one_of_one_le₀ hz.le
    · rw [hFf _ (inv_ne_zero hz0), inv_inv]

lemma dol_apply (f : smoothFn) : (dolbeault f : ℂ → ℂ) = dbar f.1 := rfl

noncomputable def oneS : smoothFn := ⟨fun _ => 1, contDiff_const, fun _ => 1, contDiff_const, fun _ _ => rfl⟩

lemma ker_eq : LinearMap.ker dolbeault = Submodule.span ℂ {oneS} := by
  ext f
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro h
    have h0 : ∀ z, dbar f.1 z = 0 := by
      intro z
      have := congrArg (fun g : form01 => (g : ℂ → ℂ) z) h
      simpa [dol_apply] using this
    have hd : Differentiable ℂ f.1 := fun z =>
      diffC_of_dbar_zero ((f.2.1.differentiable (by simp)) z) (h0 z)
    have hb := bdd_of_smoothFn f.1 f.2
    refine ⟨f.1 0, ?_⟩
    apply Subtype.ext
    funext z
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, oneS, mul_one]
    exact hd.apply_eq_apply_of_bounded hb 0 z
  · rintro ⟨a, rfl⟩
    rw [map_smul]
    have : dolbeault oneS = 0 := by
      apply Subtype.ext
      funext z
      simp only [dol_apply]
      exact dbar_eq_zero_of_diffC (differentiableAt_const _)
    rw [this, smul_zero]

lemma oneS_ne : oneS ≠ 0 := by
  intro h
  have := congrArg (fun g : smoothFn => (g : ℂ → ℂ) 0) h
  simp [oneS] at this




lemma fderiv_line {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (v : ℂ) :
    HasDerivAt (fun t : ℝ => f (z + t * v)) (fderiv ℝ f z v) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => z + (t : ℂ) * v) v 0 := by
    have := ((hasDerivAt_id (0:ℝ)).ofReal_comp).mul_const v
    simpa using this.const_add z
  have h2 : HasFDerivAt f (fderiv ℝ f z) (z + ((0:ℝ) : ℂ) * v) := by
    simpa using hf.hasFDerivAt
  exact h2.comp_hasDerivAt (x := (0:ℝ)) h1

lemma fderiv_line_eq {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (v : ℂ) {c : ℂ}
    (h : HasDerivAt (fun t : ℝ => f (z + t * v)) c 0) : fderiv ℝ f z v = c :=
  (fderiv_line hf v).unique h

lemma nsq_line (z v : ℂ) :
    HasDerivAt (fun t : ℝ => ‖z + t * v‖ ^ 2) (2 * (z.re * v.re + z.im * v.im)) 0 := by
  have e : (fun t : ℝ => ‖z + t * v‖ ^ 2) =
      fun t : ℝ => (z.re + t * v.re) * (z.re + t * v.re) + (z.im + t * v.im) * (z.im + t * v.im) := by
    funext t; simp [Complex.sq_norm, Complex.normSq_apply]
  rw [e]
  have h1 := ((hasDerivAt_id (0:ℝ)).mul_const v.re).const_add z.re
  have h2 := ((hasDerivAt_id (0:ℝ)).mul_const v.im).const_add z.im
  exact ((h1.fun_mul h1).fun_add (h2.fun_mul h2)).congr_deriv (by simp; ring)

/-- log of the metric -/
noncomputable def lg (z : ℂ) : ℂ := ((-2 * Real.log (1 + ‖z‖ ^ 2) : ℝ) : ℂ)

lemma lg_eq : (fun ζ => ((Real.log (fubiniStudy ζ) : ℝ) : ℂ)) = lg := by
  funext ζ
  unfold lg fubiniStudy
  rw [Real.log_inv, Real.log_pow]; push_cast; ring

lemma cz (z : ℂ) : starRingEnd ℂ z = (z.re : ℂ) - z.im * I := by
  apply Complex.ext <;> simp

lemma nz (z : ℂ) : ((‖z‖ : ℝ) : ℂ) ^ 2 = (z.re : ℂ) ^ 2 + (z.im : ℂ) ^ 2 := by
  have : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  exact_mod_cast this

lemma pos1 (z : ℂ) : 0 < 1 + ‖z‖ ^ 2 := by positivity

lemma lg_diff (z : ℂ) : DifferentiableAt ℝ lg z := by
  unfold lg
  have h : DifferentiableAt ℝ (fun z : ℂ => ‖z‖ ^ 2) z := differentiableAt_id.norm_sq ℝ
  have h2 : DifferentiableAt ℝ (fun z : ℂ => -2 * Real.log (1 + ‖z‖ ^ 2)) z :=
    ((h.const_add 1).log (pos1 z).ne').const_mul _
  exact (Complex.ofRealCLM.differentiableAt).comp z h2

lemma lg_line (z v : ℂ) : HasDerivAt (fun t : ℝ => lg (z + t * v))
    (((-2 * (2 * (z.re * v.re + z.im * v.im)) / (1 + ‖z‖ ^ 2)) : ℝ) : ℂ) 0 := by
  unfold lg
  have h := ((nsq_line z v).const_add 1).log (by simpa using (pos1 z).ne')
  have h3 := (h.const_mul (-2)).ofReal_comp
  convert h3 using 1
  simp; ring

/-- closed form of dz lg -/
noncomputable def g1 (z : ℂ) : ℂ := (((1 + ‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) * (-2 * (starRingEnd ℂ z))

lemma dz_lg : dz lg = g1 := by
  funext z
  unfold dz g1
  rw [fderiv_line_eq (lg_diff z) 1 (lg_line z 1), fderiv_line_eq (lg_diff z) I (lg_line z I)]
  have hp : (1 + (‖z‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (pos1 z).ne'
  push_cast
  rw [cz]
  simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  field_simp
  push_cast
  ring_nf

lemma g1_diff (z : ℂ) : DifferentiableAt ℝ g1 z := by
  unfold g1
  have h : DifferentiableAt ℝ (fun z : ℂ => ‖z‖ ^ 2) z := differentiableAt_id.norm_sq ℝ
  have h2 : DifferentiableAt ℝ (fun z : ℂ => (((1 + ‖z‖ ^ 2)⁻¹ : ℝ) : ℂ)) z :=
    (Complex.ofRealCLM.differentiableAt).comp z ((h.const_add 1).inv (pos1 z).ne')
  have h3 : DifferentiableAt ℝ (fun z : ℂ => starRingEnd ℂ z) z := Complex.conjCLE.differentiableAt
  exact h2.mul (h3.const_mul (-2))

lemma g1_line (z v : ℂ) : HasDerivAt (fun t : ℝ => g1 (z + t * v))
    ((((-(2 * (z.re * v.re + z.im * v.im)) / (1 + ‖z‖ ^ 2) ^ 2) : ℝ) : ℂ) * (-2 * (starRingEnd ℂ z))
      + (((1 + ‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) * (-2 * (starRingEnd ℂ v))) 0 := by
  unfold g1
  have hA : HasDerivAt (fun t : ℝ => -2 * starRingEnd ℂ (z + t * v)) (-2 * starRingEnd ℂ v) 0 := by
    have e : (fun t : ℝ => -2 * starRingEnd ℂ (z + t * v)) =
        fun t : ℝ => -2 * starRingEnd ℂ z + (t : ℂ) * (-2 * starRingEnd ℂ v) := by
      funext t; simp only [map_add, map_mul, Complex.conj_ofReal]; ring
    rw [e]
    have := (((hasDerivAt_id (0:ℝ)).ofReal_comp).mul_const (-2 * starRingEnd ℂ v)).const_add
      (-2 * starRingEnd ℂ z)
    simpa using this
  have hB := (((nsq_line z v).const_add 1).inv (by simpa using (pos1 z).ne')).ofReal_comp
  have := hB.fun_mul hA
  refine this.congr_deriv ?_
  simp

lemma dbar_g1 (z : ℂ) : dbar g1 z = -2 / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
  unfold dbar
  rw [fderiv_line_eq (g1_diff z) 1 (g1_line z 1), fderiv_line_eq (g1_diff z) I (g1_line z I)]
  have hp : (1 + (z.re : ℂ) ^ 2 + (z.im : ℂ) ^ 2) ≠ 0 := by
    rw [add_assoc, ← nz]; exact_mod_cast (pos1 z).ne'
  push_cast
  rw [cz, nz]
  simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.conj_I, map_one]
  rw [← add_assoc]
  field_simp
  ring_nf
  rw [I_sq]
  push_cast; ring

lemma chern_eq (z : ℂ) : chernForm fubiniStudy z =
    ((2 / (Real.pi * (1 + ‖z‖ ^ 2) ^ 2) : ℝ) : ℂ) := by
  unfold chernForm
  rw [lg_eq, dz_lg, dbar_g1]
  have hp : ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pos1 z).ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  push_cast
  field_simp

lemma rad_int : ∫ y in Ioi (0:ℝ), y * (2 / (Real.pi * (1 + y ^ 2) ^ 2)) = 1 / Real.pi := by
  have hpi := Real.pi_pos
  have hd : ∀ y ∈ Ioi (0:ℝ), HasDerivAt (fun y : ℝ => -(1 / (Real.pi * (1 + y ^ 2))))
      (y * (2 / (Real.pi * (1 + y ^ 2) ^ 2))) y := by
    intro y _
    have hp : Real.pi * (1 + y ^ 2) ≠ 0 := by positivity
    have h2 := ((((hasDerivAt_pow 2 y).const_add 1).const_mul Real.pi).fun_inv hp).neg
    rw [show (fun y : ℝ => -(1 / (Real.pi * (1 + y ^ 2)))) =
      fun y => -(Real.pi * (1 + y ^ 2))⁻¹ by funext t; simp [one_div]]
    refine h2.congr_deriv ?_
    field_simp; ring
  have hc : ContinuousWithinAt (fun y : ℝ => -(1 / (Real.pi * (1 + y ^ 2)))) (Ici 0) 0 := by
    apply Continuous.continuousWithinAt
    apply Continuous.neg
    apply Continuous.div continuous_const (by fun_prop)
    intro x; positivity
  have ht : Tendsto (fun y : ℝ => -(1 / (Real.pi * (1 + y ^ 2)))) atTop (𝓝 0) := by
    have : Tendsto (fun y : ℝ => Real.pi * (1 + y ^ 2)) atTop atTop := by
      apply Tendsto.const_mul_atTop hpi
      apply tendsto_atTop_add_const_left
      exact tendsto_pow_atTop (by norm_num)
    have := (this.inv_tendsto_atTop).neg
    simpa [one_div] using this
  have hnn : ∀ y ∈ Ioi (0:ℝ), 0 ≤ y * (2 / (Real.pi * (1 + y ^ 2) ^ 2)) := by
    intro y hy; have : (0:ℝ) < y := hy; positivity
  have hint := integrableOn_Ioi_deriv_of_nonneg hc hd hnn ht
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc hd hint ht]
  simp

lemma chern_int : ∫ z : ℂ, chernForm fubiniStudy z = 2 := by
  simp_rw [chern_eq]
  rw [integral_complex_ofReal]
  have := integral_fun_norm_addHaar (volume : Measure ℂ)
    (fun y : ℝ => 2 / (Real.pi * (1 + y ^ 2) ^ 2))
  rw [this]
  simp only [Complex.finrank_real_complex, smul_eq_mul]
  have hb : (volume : Measure ℂ).real (Metric.ball 0 1) = Real.pi := by
    simp [Measure.real]
  rw [hb]
  norm_num
  rw [rad_int]
  have hpi := Real.pi_pos
  push_cast
  field_simp


noncomputable def Sol (a : ℂ → ℂ) : ℂ → ℂ := fun z => (Real.pi : ℂ)⁻¹ * Kc a z

lemma solve {a : ℂ → ℂ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hcs : HasCompactSupport a) :
    ContDiff ℝ (⊤ : ℕ∞) (Sol a) ∧ (∀ z, dbar (Sol a) z = a z) ∧
      Bornology.IsBounded (range (Sol a)) := by
  have hK := Kc_smooth ha hcs
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  refine ⟨contDiff_const.mul hK, fun z => ?_, ?_⟩
  · have hd : HasFDerivAt (Kc a) (fderiv ℝ (Kc a) z) z :=
      ((hK.differentiable (by simp)) z).hasFDerivAt
    have h2 := hd.const_mul ((Real.pi : ℂ)⁻¹)
    have h3 := Kc_dbar ha hcs z
    unfold dbar at h3 ⊢
    rw [show Sol a = fun z => (Real.pi : ℂ)⁻¹ * Kc a z from rfl, h2.fderiv]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [show (1 / 2 : ℂ) * ((Real.pi : ℂ)⁻¹ * fderiv ℝ (Kc a) z 1 +
        I * ((Real.pi : ℂ)⁻¹ * fderiv ℝ (Kc a) z I)) =
        (Real.pi : ℂ)⁻¹ * ((1 / 2 : ℂ) * (fderiv ℝ (Kc a) z 1 + I * fderiv ℝ (Kc a) z I)) by ring,
      h3]
    field_simp
  · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (Kc_bdd ha hcs)
    rw [isBounded_iff_forall_norm_le]
    refine ⟨‖(Real.pi : ℂ)⁻¹‖ * C, ?_⟩
    rintro _ ⟨z, rfl⟩
    simp only [Sol, norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _ ⟨z, rfl⟩) (norm_nonneg _)

lemma dbar_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun z => f z + g z) z = dbar f z + dbar g z := by
  unfold dbar
  rw [(hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply]
  ring

lemma surj : Function.Surjective dolbeault := by
  rintro ⟨a, ha, b, hb, hab⟩
  let β : ContDiffBump (0:ℂ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hβs : ContDiff ℝ (⊤ : ℕ∞) (fun z => ((β z : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp β.contDiff
  have hβ1 : ∀ z : ℂ, ‖z‖ ≤ 1 → β z = 1 := fun z hz =>
    β.one_of_mem_closedBall (by simpa using hz)
  have hβ0 : ∀ z : ℂ, 2 ≤ ‖z‖ → β z = 0 := fun z hz =>
    β.zero_of_le_dist (by simpa using hz)
  set b2 : ℂ → ℂ := fun w => ((β w : ℝ) : ℂ) * b w with hb2def
  have hb2 : ContDiff ℝ (⊤ : ℕ∞) b2 := hβs.mul hb
  have hb2c : HasCompactSupport b2 := by
    apply HasCompactSupport.intro (isCompact_closedBall 0 2)
    intro w hw
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hw
    simp [b2, hβ0 w hw.le]
  set a2 : ℂ → ℂ := fun z => if z = 0 then 0 else ((β z⁻¹ : ℝ) : ℂ) * a z with ha2def
  set a1 : ℂ → ℂ := fun z => a z - a2 z with ha1def
  have ha1c : HasCompactSupport a1 := by
    apply HasCompactSupport.intro (isCompact_closedBall 0 1)
    intro z hz
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz; linarith
    have : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz.le
    simp [a1, a2, hz0, hβ1 _ this]
  have ha1 : ContDiff ℝ (⊤ : ℕ∞) a1 := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      apply ha.contDiffAt.congr_of_eventuallyEq
      filter_upwards [Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1 / 2)] with x hx
      simp only [Metric.mem_ball, dist_zero_right] at hx
      by_cases hx0 : x = 0
      · simp [a1, a2, hx0]
      · have : 2 ≤ ‖x⁻¹‖ := by
          rw [norm_inv, le_inv_comm₀ (by norm_num) (norm_pos_iff.2 hx0)]; linarith
        simp [a1, a2, hx0, hβ0 _ this]
    · have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => a x - ((β x⁻¹ : ℝ) : ℂ) * a x) z :=
        ha.contDiffAt.sub ((hβs.contDiffAt.comp z
          ((contDiffAt_inv ℂ hz).restrict_scalars ℝ)).mul ha.contDiffAt)
      apply h1.congr_of_eventuallyEq
      filter_upwards [isOpen_ne.mem_nhds hz] with x hx
      simp [a1, a2, hx]
  obtain ⟨hu1s, hu1d, hu1b⟩ := solve ha1 ha1c
  obtain ⟨F1, hF1s, hF1e, -⟩ := ext_inf hu1s hu1b one_pos (fun z hz => by
    rw [hu1d]
    exact image_eq_zero_of_notMem_tsupport (fun hm => by
      have := ha1c.isCompact
      have h2 : tsupport a1 ⊆ Metric.closedBall 0 1 := by
        apply closure_minimal _ Metric.isClosed_closedBall
        intro x hx
        by_contra hn
        simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hn
        have hx0 : x ≠ 0 := by intro h; rw [h] at hn; simp at hn; linarith
        have : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hn.le
        apply hx
        simp [a1, a2, hx0, hβ1 _ this]
      have := h2 hm
      simp at this; linarith))
  obtain ⟨hv2s, hv2d, hv2b⟩ := solve hb2 hb2c
  obtain ⟨G2, hG2s, hG2e, hG2d⟩ := ext_inf hv2s hv2b two_pos (fun z hz => by
    rw [hv2d]; simp [b2, hβ0 z hz.le])
  refine ⟨⟨fun z => Sol a1 z + G2 z, hu1s.add hG2s, fun w => F1 w + Sol b2 w, hF1s.add hv2s,
    fun w hw => ?_⟩, ?_⟩
  · simp only
    rw [hF1e w hw, hG2e _ (inv_ne_zero hw), inv_inv]
  · apply Subtype.ext
    funext z
    show dbar (fun z => Sol a1 z + G2 z) z = a z
    rw [dbar_add ((hu1s.differentiable (by simp)) z) ((hG2s.differentiable (by simp)) z), hu1d]
    have hG : dbar G2 z = a2 z := by
      by_cases hz : z = 0
      · subst hz
        rw [dbar_eq_zero_of_diffC hG2d]
        simp [a2]
      · have hev : G2 =ᶠ[𝓝 z] fun v => Sol b2 v⁻¹ := by
          filter_upwards [isOpen_ne.mem_nhds hz] with x hx using hG2e x hx
        rw [dbar_inv_comp hz ((hv2s.differentiable (by simp)) _) hev, hv2d]
        simp only [b2, a2, if_neg hz]
        rw [hab z⁻¹ (inv_ne_zero hz), inv_inv, map_inv₀]
        have hz' : starRingEnd ℂ z ≠ 0 := by simpa using hz
        field_simp
    rw [hG]
    simp [a1]

end X276W3

open X276W3 in
theorem OMA.solution : type_of% @OMA.S_mo_67532.main := by
  have hrange : LinearMap.range OMA.S_mo_67532.dolbeault = ⊤ := LinearMap.range_eq_top.2 surj
  have hsub : Subsingleton (OMA.S_mo_67532.form01 ⧸ LinearMap.range OMA.S_mo_67532.dolbeault) := by
    rw [hrange]; infer_instance
  refine ⟨?_, ?_, ?_⟩
  · rw [ker_eq]; infer_instance
  · infer_instance
  · rw [ker_eq, chern_int, finrank_span_singleton oneS_ne, Module.finrank_zero_of_subsingleton]
    norm_num
