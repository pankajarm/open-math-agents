import OMAStatements.S_mo_319960_c2
import Mathlib

namespace P319960
open OMA.S_mo_319960_c2 MeasureTheory FourierTransform Set Complex

/-- The Fourier transform of the Gaussian with parameter `s`. -/
noncomputable def G (s : ℝ) (p : E) : ℝ := (Real.pi / s) ^ (3 / 2 : ℝ) * Real.exp (-(Real.pi ^ 2 / s) * ‖p‖ ^ 2)

noncomputable def k (s : ℝ) : ℝ := s ^ (-(1 / 2) : ℝ) / (4 * Real.pi ^ (3 / 2 : ℝ))

theorem G_int {s : ℝ} (hs : 0 < s) : Integrable (G s) := by
  have hb : 0 < ((Real.pi ^ 2 / s : ℝ) : ℂ).re := by rw [ofReal_re]; positivity
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) hb 0 0).norm
  refine Integrable.const_mul (h.congr (Filter.Eventually.of_forall fun p => ?_)) _
  simp only [zero_mul, add_zero, Complex.norm_exp]
  congr 1
  norm_cast

theorem gauss {s : ℝ} (hs : 0 < s) (w : E) :
    ∫ p : E, (G s p : ℂ) * cexp (2 * Real.pi * I * inner ℝ w p) = (Real.exp (-(s * ‖w‖ ^ 2)) : ℂ) := by
  have hb : 0 < ((Real.pi ^ 2 / s : ℝ) : ℂ).re := by rw [ofReal_re]; positivity
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E) hb (2 * Real.pi * I) w
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  calc _ = ∫ p : E, (((Real.pi / s) ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
        cexp (-((Real.pi ^ 2 / s : ℝ) : ℂ) * ‖p‖ ^ 2 + 2 * Real.pi * I * inner ℝ w p) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        simp only [G]
        rw [Complex.exp_add]; push_cast; ring
    _ = _ := by
      rw [integral_const_mul, h, ← mul_assoc]
      have h1 : ((Real.pi : ℂ) / ((Real.pi ^ 2 / s : ℝ) : ℂ)) ^ ((Module.finrank ℝ E : ℂ) / 2) =
          (((s / Real.pi) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow (by positivity)]
        congr 1
        · push_cast; field_simp
        · simp
      rw [h1, ← ofReal_mul, ← Real.mul_rpow (by positivity) (by positivity)]
      have h2 : Real.pi / s * (s / Real.pi) = 1 := by field_simp
      rw [h2, Real.one_rpow, ofReal_one, one_mul, Complex.ofReal_exp]
      congr 1
      push_cast
      field_simp
      rw [I_sq]; ring

theorem stepA {g : E → ℂ} (hg : Integrable g) {s : ℝ} (hs : 0 < s) :
    ∫ z : E × E, (starRingEnd ℂ) (g z.1) * g z.2 * (Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) : ℂ) =
      ((∫ p : E, ‖𝓕 g p‖ ^ 2 * G s p : ℝ) : ℂ) := by
  have hgc : Integrable (fun x => (starRingEnd ℂ) (g x)) :=
    (LinearIsometryEquiv.integrable_comp_iff Complex.conjLIE).2 hg
  have hW : Integrable (fun z : E × E => (starRingEnd ℂ) (g z.1) * g z.2) := hgc.mul_prod hg
  have hG : Integrable (fun p => (G s p : ℂ)) := (G_int hs).ofReal
  have hT : Integrable (fun q : (E × E) × E => ((starRingEnd ℂ) (g q.1.1) * g q.1.2 * (G s q.2 : ℂ)) *
      cexp (2 * Real.pi * I * inner ℝ (q.1.1 - q.1.2) q.2)) := by
    refine (hW.mul_prod hG).mul_bdd (c := 1) ?_ (Filter.Eventually.of_forall fun q => ?_)
    · exact (by fun_prop : Continuous _).aestronglyMeasurable
    · rw [Complex.norm_exp]; simp
  calc _ = ∫ z : E × E, ∫ p : E, ((starRingEnd ℂ) (g z.1) * g z.2 * (G s p : ℂ)) *
        cexp (2 * Real.pi * I * inner ℝ (z.1 - z.2) p) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        simp only [mul_assoc]
        rw [integral_const_mul, integral_const_mul]
        have := gauss hs (z.1 - z.2)
        simp only [mul_assoc] at this
        rw [this]
    _ = ∫ p : E, ∫ z : E × E, ((starRingEnd ℂ) (g z.1) * g z.2 * (G s p : ℂ)) *
        cexp (2 * Real.pi * I * inner ℝ (z.1 - z.2) p) := integral_integral_swap hT
    _ = ∫ p : E, ((‖𝓕 g p‖ ^ 2 * G s p : ℝ) : ℂ) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        have h1 : ∀ z : E × E, ((starRingEnd ℂ) (g z.1) * g z.2 * (G s p : ℂ)) *
            cexp (2 * Real.pi * I * inner ℝ (z.1 - z.2) p) =
            (G s p : ℂ) * (((starRingEnd ℂ) (cexp (((-2 * Real.pi * inner ℝ z.1 p : ℝ) : ℂ) * I) • g z.1)) *
              (cexp (((-2 * Real.pi * inner ℝ z.2 p : ℝ) : ℂ) * I) • g z.2)) := by
          intro z
          have h2 : cexp (2 * Real.pi * I * inner ℝ (z.1 - z.2) p) =
              (starRingEnd ℂ) (cexp (((-2 * Real.pi * inner ℝ z.1 p : ℝ) : ℂ) * I)) *
              cexp (((-2 * Real.pi * inner ℝ z.2 p : ℝ) : ℂ) * I) := by
            rw [← Complex.exp_conj, ← Complex.exp_add]
            congr 1
            have h22 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
            simp [inner_sub_left, h22]; ring
          rw [h2]; simp only [smul_eq_mul, map_mul]; ring
        simp only [h1]
        rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul
          (fun x => (starRingEnd ℂ) (cexp (((-2 * Real.pi * inner ℝ x p : ℝ) : ℂ) * I) • g x))
          (fun x => cexp (((-2 * Real.pi * inner ℝ x p : ℝ) : ℂ) * I) • g x), integral_conj, ← Real.fourier_eq' g p]
        rw [mul_comm ((starRingEnd ℂ) _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; ring
    _ = _ := integral_ofReal

theorem stepB {r : ℝ} (hr : 0 < r) :
    ∫ s in Ioi (0:ℝ), k s * Real.exp (-(s * r ^ 2)) = 1 / (4 * Real.pi * r) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := r ^ 2) (by norm_num) (by positivity)
  have h1 : ∀ s : ℝ, k s * Real.exp (-(s * r ^ 2)) =
      (1 / (4 * Real.pi ^ (3 / 2 : ℝ))) * (s ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(r ^ 2 * s))) := by
    intro s; simp only [k]; rw [mul_comm s]; norm_num; ring
  simp only [h1]
  rw [integral_const_mul, h, Real.Gamma_one_half_eq, one_div (r ^ 2), Real.inv_rpow (by positivity),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq hr.le]
  have h2 : Real.pi ^ (3 / 2 : ℝ) = Real.pi * √Real.pi := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one]
  rw [h2]
  have : √Real.pi ≠ 0 := by positivity
  field_simp

theorem stepB' (r : ℝ) (hr : 0 ≤ r) :
    ∫ s in Ioi (0:ℝ), k s * Real.exp (-(s * r ^ 2)) = 1 / (4 * Real.pi * r) := by
  rcases hr.eq_or_lt with rfl | hr
  · have h1 : ∀ s : ℝ, k s * Real.exp (-(s * 0 ^ 2)) = (1 / (4 * Real.pi ^ (3 / 2 : ℝ))) * s ^ (-(1 / 2) : ℝ) := by
      intro s; simp only [k]; simp; ring
    simp only [h1]
    rw [integral_const_mul, integral_undef (not_integrableOn_Ioi_rpow _)]; simp
  · exact stepB hr

theorem kG {s : ℝ} (hs : 0 < s) (p : E) :
    k s * G s p = 1 / 4 * (s ^ (-2 : ℝ) * Real.exp (-((Real.pi ^ 2 * ‖p‖ ^ 2) * s ^ (-1 : ℝ)))) := by
  have h1 : (Real.pi / s) ^ (3 / 2 : ℝ) = Real.pi ^ (3 / 2 : ℝ) * s ^ (-(3 / 2) : ℝ) := by
    rw [Real.div_rpow Real.pi_pos.le hs.le, Real.rpow_neg hs.le]; rfl
  have h2 : s ^ (-2 : ℝ) = s ^ (-(1 / 2) : ℝ) * s ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_add hs]; norm_num
  have h3 : -(Real.pi ^ 2 / s) * ‖p‖ ^ 2 = -((Real.pi ^ 2 * ‖p‖ ^ 2) * s ^ (-1 : ℝ)) := by
    rw [Real.rpow_neg_one]; ring
  have h4 : Real.pi ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  simp only [k, G]
  rw [h1, h2, h3]
  field_simp

theorem stepC {p : E} (hp : p ≠ 0) :
    ∫ s in Ioi (0:ℝ), k s * G s p = ((2 * Real.pi * ‖p‖)⁻¹) ^ 2 := by
  have hA : 0 < Real.pi ^ 2 * ‖p‖ ^ 2 := by
    have := norm_pos_iff.2 hp
    positivity
  rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs => kG (mem_Ioi.1 hs) p), integral_const_mul]
  have h := integral_comp_rpow_Ioi (fun y : ℝ => Real.exp (-((Real.pi ^ 2 * ‖p‖ ^ 2) * y)))
    (show (-1 : ℝ) ≠ 0 by norm_num)
  have h2 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) one_pos hA
  simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one] at h2
  rw [h2] at h
  norm_num at h
  norm_num
  rw [h]
  ring

theorem k_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ k s := by unfold k; positivity
theorem G_nonneg {s : ℝ} (hs : 0 < s) (p : E) : 0 ≤ G s p := by unfold G; positivity

theorem off_diag : ∀ᵐ z : E × E, z.1 ≠ z.2 := by
  have hm : MeasurableSet {z : E × E | z.1 = z.2} := isClosed_diagonal.measurableSet
  rw [ae_iff]
  simp only [not_not]
  rw [Measure.volume_eq_prod, Measure.measure_prod_null hm]
  refine Filter.Eventually.of_forall fun x => ?_
  exact measure_mono_null (t := {x}) (fun y hy => (show x = y from hy).symm) (measure_singleton x)

theorem fourier_cont {g : E → ℂ} (hg : Integrable g) : Continuous (𝓕 g) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by exact continuous_inner) hg

theorem key {g : E → ℂ} (hg : Integrable g)
    (hE : Integrable (fun z : E × E => ‖g z.1‖ * ‖g z.2‖ / ‖z.1 - z.2‖)) :
    Integrable (fun p : E => ‖((2 * Real.pi * ‖p‖)⁻¹ : ℝ) • 𝓕 g p‖ ^ 2) ∧
    ∫ z : E × E, (starRingEnd ℂ) (g z.1) * (G0 z.1 z.2 : ℂ) * g z.2 = (normSqInvSqrtLaplace g : ℂ) := by
  have hgc : Integrable (fun x => (starRingEnd ℂ) (g x)) :=
    (LinearIsometryEquiv.integrable_comp_iff Complex.conjLIE).2 hg
  have hW : Integrable (fun z : E × E => (starRingEnd ℂ) (g z.1) * g z.2) := hgc.mul_prod hg
  have hkm : Measurable k := by unfold k; fun_prop
  set μ : Measure ℝ := volume.restrict (Ioi 0) with hμ
  have hpos : ∀ᵐ s ∂μ, 0 < s := ae_restrict_mem measurableSet_Ioi
  have hint : ∀ r : ℝ, 0 < r → Integrable (fun s => k s * Real.exp (-(s * r ^ 2))) μ := by
    intro r hr
    by_contra hc
    have := stepB hr
    rw [integral_undef hc] at this
    exact absurd this.symm (by positivity)
  -- the first product function
  let P : (E × E) × ℝ → ℂ := fun q => ((starRingEnd ℂ) (g q.1.1) * g q.1.2) *
    ((k q.2 * Real.exp (-(q.2 * ‖q.1.1 - q.1.2‖ ^ 2)) : ℝ) : ℂ)
  have hPm : AEStronglyMeasurable P ((volume : Measure (E × E)).prod μ) := by
    refine (hW.aestronglyMeasurable.comp_fst).mul ?_
    refine Measurable.aestronglyMeasurable ?_
    have : Measurable fun q : (E × E) × ℝ => k q.2 := hkm.comp measurable_snd
    fun_prop
  have hnorm : ∀ (z : E × E) (s : ℝ), 0 < s → ‖P (z, s)‖ =
      (‖g z.1‖ * ‖g z.2‖) * (k s * Real.exp (-(s * ‖z.1 - z.2‖ ^ 2))) := by
    intro z s hs
    have : 0 ≤ k s * Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) := mul_nonneg (k_nonneg hs) (Real.exp_nonneg _)
    simp only [P, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg this]
  have hP : Integrable P ((volume : Measure (E × E)).prod μ) := by
    rw [integrable_prod_iff hPm]
    constructor
    · filter_upwards [off_diag] with z hz
      exact ((hint _ (norm_pos_iff.2 (sub_ne_zero.2 hz))).ofReal (𝕜 := ℂ)).const_mul
        ((starRingEnd ℂ) (g z.1) * g z.2)
    · refine (hE.const_mul (1 / (4 * Real.pi))).congr (Filter.Eventually.of_forall fun z => ?_)
      simp only []
      rw [integral_congr_ae (hpos.mono fun s hs => hnorm z s hs), integral_const_mul,
        stepB' _ (norm_nonneg _)]
      ring
  -- the second product function
  let H : ℝ × E → ℝ := fun q => k q.1 * (‖𝓕 g q.2‖ ^ 2 * G q.1 q.2)
  have hFc := fourier_cont hg
  have hHm : AEStronglyMeasurable H (μ.prod volume) := by
    refine Measurable.aestronglyMeasurable ?_
    have h1 : Measurable fun q : ℝ × E => k q.1 := hkm.comp measurable_fst
    have h2 : Measurable fun q : ℝ × E => 𝓕 g q.2 := hFc.measurable.comp measurable_snd
    simp only [H, G]
    fun_prop
  have hsw : ∀ᵐ s ∂μ, ∫ z, P (z, s) = ((∫ p, H (s, p) : ℝ) : ℂ) := by
    filter_upwards [hpos] with s hs
    have h1 : ∀ z : E × E, P (z, s) = (k s : ℂ) * ((starRingEnd ℂ) (g z.1) * g z.2 *
        (Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) : ℂ)) := by
      intro z; simp only [P]; push_cast; ring
    simp only [h1]
    rw [integral_const_mul, stepA hg hs, ← ofReal_mul, ← integral_const_mul]
  have hH : Integrable H (μ.prod volume) := by
    rw [integrable_prod_iff hHm]
    constructor
    · filter_upwards [hpos] with s hs
      change Integrable (fun p => k s * (‖𝓕 g p‖ ^ 2 * G s p)) volume
      refine Integrable.const_mul ?_ _
      refine (G_int hs).bdd_mul (c := (∫ x, ‖g x‖) ^ 2) (by fun_prop) (Filter.Eventually.of_forall fun p => ?_)
      rw [norm_pow, norm_norm]
      gcongr
      exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
    · refine (hP.integral_prod_right.norm).congr ?_
      filter_upwards [hsw, hpos] with s h1 hs
      have hn : ∀ p, 0 ≤ H (s, p) := fun p =>
        mul_nonneg (k_nonneg hs) (mul_nonneg (by positivity) (G_nonneg hs p))
      rw [h1, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg hn)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun p => (Real.norm_of_nonneg (hn p)).symm)
  have hlast : (fun p => ∫ s, H (s, p) ∂μ) =ᵐ[volume] fun p => ‖((2 * Real.pi * ‖p‖)⁻¹ : ℝ) • 𝓕 g p‖ ^ 2 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : E))] with p hp
    have h1 : ∀ s, H (s, p) = ‖𝓕 g p‖ ^ 2 * (k s * G s p) := by intro s; simp only [H]; ring
    simp only [h1]
    rw [integral_const_mul, stepC hp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  refine ⟨(hH.integral_prod_right).congr hlast, ?_⟩
  calc _ = ∫ z : E × E, ∫ s, P (z, s) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        simp only [P]
        have e : ∫ s, ((k s * Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) : ℝ) : ℂ) ∂μ =
            ((∫ s, k s * Real.exp (-(s * ‖z.1 - z.2‖ ^ 2)) ∂μ : ℝ) : ℂ) := integral_ofReal
        rw [integral_const_mul, e, stepB' _ (norm_nonneg _), G0]
        ring
    _ = ∫ s, (∫ z : E × E, P (z, s)) ∂μ := integral_integral_swap (f := fun z s => P (z, s)) hP
    _ = ∫ s, ((∫ p, H (s, p) : ℝ) : ℂ) ∂μ := integral_congr_ae hsw
    _ = ((∫ s, (∫ p, H (s, p)) ∂μ : ℝ) : ℂ) := integral_ofReal
    _ = ((∫ p, (∫ s, H (s, p) ∂μ) : ℝ) : ℂ) := by rw [integral_integral_swap (f := fun s p => H (s, p)) hH]
    _ = _ := by rw [normSqInvSqrtLaplace, integral_congr_ae hlast]

theorem inj {g : E → ℂ} (hg : Integrable g) (h0 : ∀ p, 𝓕 g p = 0) : g =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hg.locallyIntegrable fun φ hφ hφc => ?_
  have h1 : HasCompactSupport fun x => (φ x : ℂ) := hφc.comp_left ofReal_zero
  let ψ : SchwartzMap E ℂ := h1.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ)
  let χ : SchwartzMap E ℂ := 𝓕⁻ ψ
  have h2 := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := (volume : Measure E)) (ν := (volume : Measure E))
    (f := (χ : E → ℂ)) (g := g) (L := innerₗ E) Real.continuous_fourierChar (by exact continuous_inner)
    χ.integrable hg
  have h3 : ∀ x, VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E) (χ : E → ℂ) x = φ x := by
    intro x
    have : (𝓕 χ : SchwartzMap E ℂ) = ψ := by simp [χ]
    have h4 := congrArg (fun u : SchwartzMap E ℂ => u x) this
    simp only [SchwartzMap.fourier_coe] at h4
    exact h4
  have h5 : ∀ x, VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E).flip g x = 0 := by
    intro x
    rw [← h0 x]
    simp only [VectorFourier.fourierIntegral, Real.fourier_eq]
    simp [real_inner_comm]
  simp only [h3, h5, smul_zero, integral_zero] at h2
  simpa using h2

theorem zero {g : E → ℂ} (hg : Integrable g)
    (hi : Integrable (fun p : E => ‖((2 * Real.pi * ‖p‖)⁻¹ : ℝ) • 𝓕 g p‖ ^ 2))
    (h : normSqInvSqrtLaplace g = 0) : g =ᵐ[volume] 0 := by
  refine inj hg fun p => ?_
  have h1 := (integral_eq_zero_iff_of_nonneg (fun p => by positivity) hi).1 h
  have h2 : 𝓕 g =ᵐ[volume] fun _ => 0 := by
    filter_upwards [h1, compl_mem_ae_iff.2 (measure_singleton (0 : E))] with q hq hq0
    have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 hq0
    have := (pow_eq_zero_iff two_ne_zero).1 hq
    rw [norm_eq_zero, smul_eq_zero] at this
    exact this.resolve_left (by have := Real.pi_ne_zero; positivity)
  exact congrFun ((fourier_cont hg).ae_eq_iff_eq volume continuous_const |>.1 h2) p

end P319960

open P319960 MeasureTheory FourierTransform OMA.S_mo_319960_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_319960_c2.main := by
  refine ⟨fun g hg hE => ⟨(key hg hE).1, (key hg hE).2, zero hg (key hg hE).1⟩, fun V f hV hR hf => ?_⟩
  have hvm : AEStronglyMeasurable (fun x => Real.sqrt |V x|) volume :=
    (Real.continuous_sqrt.comp continuous_abs).comp_aestronglyMeasurable hV.aestronglyMeasurable
  have hv : MemLp (fun x => Real.sqrt |V x|) 2 := by
    rw [memLp_two_iff_integrable_sq hvm]
    simpa [Real.sq_sqrt] using hV.abs
  have hg : Integrable (vf V f) := MemLp.integrable_mul (hv.ofReal) hf
  have hE : Integrable (fun z : E × E => ‖vf V f z.1‖ * ‖vf V f z.2‖ / ‖z.1 - z.2‖) := by
    have hf2 : Integrable (fun x => ‖f x‖ ^ 2) := hf.integrable_norm_pow two_ne_zero
    have a1 : MemLp (fun z : E × E => ‖f z.1‖ * ‖f z.2‖) 2 := by
      have hm : AEStronglyMeasurable (fun z : E × E => ‖f z.1‖ * ‖f z.2‖) volume :=
        hf.1.norm.comp_fst.mul hf.1.norm.comp_snd
      rw [memLp_two_iff_integrable_sq hm]
      have hq : Integrable (fun z : E × E => ‖f z.1‖ ^ 2 * ‖f z.2‖ ^ 2) volume := hf2.mul_prod hf2
      exact hq.congr (Filter.Eventually.of_forall fun z => (mul_pow _ _ 2).symm)
    have a2 : MemLp (fun z : E × E => Real.sqrt |V z.1| * Real.sqrt |V z.2| / ‖z.1 - z.2‖) 2 := by
      rw [memLp_two_iff_integrable_sq]
      · refine hR.congr (Filter.Eventually.of_forall fun z => ?_)
        simp [mul_pow, div_pow, Real.sq_sqrt]
      · refine (hvm.comp_fst.mul hvm.comp_snd).div₀ ?_
        exact (by fun_prop : Continuous _).aestronglyMeasurable
    refine (MemLp.integrable_mul a2 a1).congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [vf, Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    ring
  obtain ⟨k1, k2⟩ := key hg hE
  have hI : Integrable (fun z : E × E => (starRingEnd ℂ) (vf V f z.1) * (G0 z.1 z.2 : ℂ) * vf V f z.2) := by
    refine (hE.const_mul (1 / (4 * Real.pi))).mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
    · refine ((Complex.continuous_conj.comp_aestronglyMeasurable hg.1).comp_fst.mul ?_).mul hg.1.comp_snd
      refine Measurable.aestronglyMeasurable ?_
      unfold G0; fun_prop
    · have : 0 ≤ G0 z.1 z.2 := by unfold G0; positivity
      rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg this, G0]
      apply le_of_eq; ring
  have hL : ∫ x : E, (starRingEnd ℂ) (f x) *
      ∫ y : E, ((Real.sqrt |V x| * G0 x y * Real.sqrt |V y| : ℝ) : ℂ) * f y =
        (normSqInvSqrtLaplace (vf V f) : ℂ) := by
    rw [← k2, Measure.volume_eq_prod, integral_prod _ hI]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only []
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [vf, map_mul, Complex.conj_ofReal]
    push_cast; ring
  refine ⟨hg, hE, hL, ?_⟩
  rw [hL, Complex.ofReal_eq_zero]
  refine ⟨zero hg k1, fun h => ?_⟩
  have : 𝓕 (vf V f) = 0 := by
    ext p
    rw [Real.fourier_congr_ae h p]
    simp [Real.fourier_eq]
  simp [normSqInvSqrtLaplace, this]
