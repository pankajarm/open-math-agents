import OMAStatements.S_mo_381742
import Mathlib

namespace OMA_H_C
open scoped ENNReal
open MeasureTheory FourierTransform OMA.S_mo_381742.Pekar

private theorem innerMass (f : Wave 1) : inner ℂ f f = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
  simpa only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow] using (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f)

private theorem mass (f : Wave 1) : (∫ x, ‖f x‖ ^ 2) = ‖f‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← innerMass f, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => (by
    simpa only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow] using
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f x)).symm))

private theorem massInt (f : Wave 1) : Integrable (fun x => ‖f x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)

private theorem density (f : Wave 1) : densityFT f 0 = (‖f‖ ^ 2 : ℝ) := by
  rw [← innerMass f, L2.inner_def]
  simp [densityFT]

private theorem smallTrial (r : ℝ) (hr : 0 < r) :
    ∃ f : Wave 1, ‖f‖ ^ 2 = 1 ∧ Integrable (moment f) ∧ (∫ x, moment f x) ≤ r ^ 2 := by
  let s := Metric.ball (0 : X 1) r
  let g : Wave 1 := indicatorConstLp (s := s) 2 Metric.isOpen_ball.measurableSet
    (measure_ball_lt_top.ne) (1 : ℂ)
  have hg : 0 < ‖g‖ := by
    dsimp [g]
    rw [norm_indicatorConstLp (by norm_num) (by simp)]
    have hp : 0 < (volume : Measure (X 1)).real s :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hr).ne' measure_ball_lt_top.ne
    change 0 < ‖(1 : ℂ)‖ * ((volume : Measure (X 1)).real s) ^ _
    simpa using Real.rpow_pos_of_pos hp (1 / (2 : ℝ≥0∞).toReal)
  let f : Wave 1 := (‖g‖⁻¹ : ℝ) • g
  have hf : ‖f‖ = 1 := by simp [f, norm_smul, Real.norm_eq_abs, abs_of_pos hg, hg.ne']
  have hout : ∀ᵐ x ∂(volume : Measure (X 1)), x ∉ s → f x = 0 := by
    filter_upwards [Lp.coeFn_smul (‖g‖⁻¹ : ℝ) g,
      (show ∀ᵐ x ∂(volume : Measure (X 1)), x ∉ s → g x = 0 from
        indicatorConstLp_coeFn_notMem)] with x hx hy hs
    simpa [f, hx, Pi.smul_apply, hy hs]
  have hb : ∀ᵐ x ∂(volume : Measure (X 1)), moment f x ≤ r ^ 2 * ‖f x‖ ^ 2 := by
    filter_upwards [hout] with x hx
    by_cases hs : x ∈ s
    · have hxr : ‖x‖ < r := by simpa [s, Metric.mem_ball, dist_zero_right] using hs
      exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg x]) (sq_nonneg _)
    · simp [moment, hx hs]
  have hR := (massInt f).const_mul (r ^ 2)
  have hi : Integrable (moment f) := by
    apply hR.mono' ((continuous_norm.pow 2).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable f).norm.pow 2))
    filter_upwards [hb] with x hx
    change ‖moment f x‖ ≤ _
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by unfold moment; positivity :
      0 ≤ moment f x)] using hx
  refine ⟨f, by simp [hf], hi, (integral_mono_ae hi hR hb).trans ?_⟩
  rw [integral_const_mul, mass, hf]
  simp

theorem noTheory : ¬ theory (⟨Measure.dirac (0 : X 1), inferInstance⟩ : Spectrum 1) := by
  let V : Spectrum 1 := ⟨Measure.dirac 0, inferInstance⟩
  change ¬ theory V
  rintro ⟨u, ⟨⟨hu, hi, _⟩, hmin⟩, _⟩
  let A := ∫ x, moment (𝓕 u) x
  have hn : 0 ≤ A := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have ha : 0 < A := by
    by_contra! hh
    have h0 : A = 0 := le_antisymm hh hn
    have hz := (integral_eq_zero_iff_of_nonneg
      (fun x => mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖(𝓕 u : Wave 1) x‖)) hi).mp h0
    have hx : ∀ᵐ x ∂(volume : Measure (X 1)), x ≠ 0 := by
      rw [ae_iff]
      simp
    have hnorm : (∫ x, ‖(𝓕 u : Wave 1) x‖ ^ 2) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hz, hx] with x h hx
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
    rw [mass, Lp.norm_fourier_eq, hu] at hnorm
    norm_num at hnorm
  obtain ⟨f, hf, hfi, hfb⟩ := smallTrial (Real.sqrt A / 2) (by positivity)
  let v : Wave 1 := 𝓕⁻ f
  have hvf : 𝓕 v = f := fourier_fourierInv_eq f
  have hv : ‖v‖ ^ 2 = 1 := by rw [← Lp.norm_fourier_eq v, hvf, hf]
  have he (w : Wave 1) (hw : ‖w‖ ^ 2 = 1) :
      energy V w = (2 * Real.pi) ^ 2 * (∫ x, moment (𝓕 w) x) - 1 := by
    simp [energy, V, integral_dirac, density, hw]
  have hm := hmin v ⟨hv, by rwa [hvf], by exact integrable_dirac (by simp)⟩
  rw [he u hu, he v hv, hvf] at hm
  change (2 * Real.pi) ^ 2 * A - 1 ≤ (2 * Real.pi) ^ 2 * (∫ x, moment f x) - 1 at hm
  have hp : 0 < (2 * Real.pi) ^ 2 := sq_pos_of_pos (by linarith [Real.pi_pos])
  have hle : A ≤ ∫ x, moment f x :=
    le_of_mul_le_mul_left (by linarith only [hm]) hp
  have hs := Real.sq_sqrt hn
  linarith [hle.trans hfb, show (Real.sqrt A / 2) ^ 2 = A / 4 by nlinarith]
end OMA_H_C

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381742.main) := by
  intro h
  exact OMA_H_C.noTheory (h 1 (by decide) _)
