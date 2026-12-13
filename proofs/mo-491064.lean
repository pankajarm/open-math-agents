import OMAStatements.S_mo_491064
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

/-- Transport of `f` from the parameter interval `(0, 2π]` to the unit circle. -/
noncomputable def OMA.x213w5_F (f : ℝ → ℂ) (w : ℂ) : ℂ :=
  f (toIocMod Real.two_pi_pos 0 (Complex.arg w))

theorem OMA.x213w5_F_circ (f : ℝ → ℂ) (θ : ℝ) (hθ : θ ∈ Set.Ioc 0 (2 * Real.pi)) :
    OMA.x213w5_F f (circleMap 0 1 θ) = f θ := by
  unfold OMA.x213w5_F
  have h1 : circleMap 0 1 θ = Complex.exp ((θ : ℂ) * Complex.I) := by
    simp [circleMap]
  rw [h1, Complex.arg_exp]
  simp only [Complex.mul_I_im, Complex.ofReal_re]
  rw [toIocMod_toIocMod, (toIocMod_eq_self _).2 (by simpa using hθ)]

theorem OMA.x213w5_eq (f : ℝ → ℂ) (w : ℂ) :
    OMA.S_mo_491064.cauchyTransform f w =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ∮ z in C(0, ((1 : NNReal) : ℝ)), (z - w)⁻¹ • OMA.x213w5_F f z := by
  unfold OMA.S_mo_491064.cauchyTransform circleIntegral
  rw [smul_eq_mul]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards with θ hθ
  rw [Set.uIoc_of_le (by positivity)] at hθ
  rw [NNReal.coe_one, deriv_circleMap, OMA.x213w5_F_circ f θ (by simpa using hθ)]
  have h1 : circleMap 0 1 θ = Complex.exp (Complex.I * (θ : ℂ)) := by
    simp [circleMap, mul_comm]
  rw [h1, smul_eq_mul, smul_eq_mul]
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_491064.main := by
  intro f hf
  have hci : CircleIntegrable (OMA.x213w5_F f) 0 ((1 : NNReal) : ℝ) := by
    unfold CircleIntegrable
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    refine hf.congr_fun (fun θ hθ => ?_) measurableSet_Ioc
    exact (OMA.x213w5_F_circ f θ (by simpa using hθ)).symm
  have hps := hasFPowerSeriesOn_cauchy_integral hci one_pos
  have hd := hps.differentiableOn
  have hsub : {z : ℂ | ‖z‖ < 1} ⊆ Metric.eball (0 : ℂ) ((1 : NNReal) : ENNReal) := by
    intro z hz
    have hz' : ‖z‖₊ < 1 := by
      rw [← NNReal.coe_lt_coe]
      exact hz
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
    exact_mod_cast hz'
  refine (hd.mono hsub).congr ?_
  intro z _
  exact OMA.x213w5_eq f z
