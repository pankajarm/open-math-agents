import OMAStatements.S_mo_348463
import Mathlib
-- Credit: @pankajarm

open MeasureTheory OMA.S_mo_348463

theorem gaussD_eq_pdf (m dt y : ℝ) (hdt : 0 < dt) :
    gaussDensity m dt y = ProbabilityTheory.gaussianPDFReal m ⟨dt, hdt.le⟩ y := by
  rfl

theorem gaussD_pos (m dt y : ℝ) (hdt : 0 < dt) : 0 < gaussDensity m dt y := by
  unfold gaussDensity
  have : 0 < Real.sqrt (2 * Real.pi * dt) := Real.sqrt_pos.mpr (by positivity)
  positivity

theorem gaussD_integral_one (m dt : ℝ) (hdt : 0 < dt) :
    ∫ y : ℝ, gaussDensity m dt y = 1 := by
  simp_rw [gaussD_eq_pdf m dt _ hdt]
  apply ProbabilityTheory.integral_gaussianPDFReal_eq_one
  intro h
  have : dt = 0 := congrArg (fun z : NNReal => (z : ℝ)) h
  linarith

theorem gaussD_integrable (m dt : ℝ) (hdt : 0 < dt) :
    Integrable (fun y : ℝ => gaussDensity m dt y) := by
  simp_rw [gaussD_eq_pdf m dt _ hdt]
  exact ProbabilityTheory.integrable_gaussianPDFReal _ _

theorem gaussD_shift (m dt y : ℝ) : gaussDensity m dt y = gaussDensity 0 dt (y - m) := by
  simp [gaussDensity]

theorem gaussD_first_integrable (m dt : ℝ) (hdt : 0 < dt) :
    Integrable (fun y : ℝ => (y - m) * gaussDensity m dt y) := by
  have h0 : Integrable (fun z : ℝ => z * gaussDensity 0 dt z) := by
    have := (integrable_mul_exp_neg_mul_sq (b := 1 / (2 * dt)) (by positivity)).const_mul
      (Real.sqrt (2 * Real.pi * dt))⁻¹
    refine this.congr (Filter.Eventually.of_forall (fun z => ?_))
    simp only [gaussDensity, sub_zero]
    have : -(1 / (2 * dt)) * z ^ 2 = -z ^ 2 / (2 * dt) := by field_simp
    rw [this]; ring
  have := h0.comp_sub_right m
  refine this.congr (Filter.Eventually.of_forall (fun z => ?_))
  simp only [gaussD_shift m dt z]

theorem gaussD_first_moment (m dt : ℝ) :
    ∫ y : ℝ, (y - m) * gaussDensity m dt y = 0 := by
  have h1 : (∫ y : ℝ, (y - m) * gaussDensity m dt y) = ∫ z : ℝ, z * gaussDensity 0 dt z := by
    simp_rw [gaussD_shift m dt]
    exact integral_sub_right_eq_self (fun z => z * gaussDensity 0 dt z) m
  rw [h1]
  have h2 : (∫ z : ℝ, z * gaussDensity 0 dt z) = ∫ z : ℝ, (-z) * gaussDensity 0 dt (-z) :=
    (integral_neg_eq_self (fun z : ℝ => z * gaussDensity 0 dt z) volume).symm
  have h3 : (∫ z : ℝ, (-z) * gaussDensity 0 dt (-z)) = -∫ z : ℝ, z * gaussDensity 0 dt z := by
    rw [← integral_neg]
    congr 1
    funext z
    simp [gaussDensity]
  linarith

theorem log_ratio_eq (x v dt y : ℝ) (hdt : 0 < dt) :
    Real.log (gaussDensity (x + v * dt) dt y / gaussDensity x dt y) =
      v * (y - (x + v * dt)) + v ^ 2 * dt / 2 := by
  unfold gaussDensity
  have hC : (Real.sqrt (2 * Real.pi * dt))⁻¹ ≠ 0 := by
    have : 0 < Real.sqrt (2 * Real.pi * dt) := Real.sqrt_pos.mpr (by positivity)
    positivity
  rw [mul_div_mul_left _ _ hC, ← Real.exp_sub, Real.log_exp]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_348463.main := by
  intro x v dt hdt
  constructor
  · have hfun : (fun y : ℝ => gaussDensity (x + v * dt) dt y *
        Real.log (gaussDensity (x + v * dt) dt y / gaussDensity x dt y)) =
        fun y => v * ((y - (x + v * dt)) * gaussDensity (x + v * dt) dt y) +
          (v ^ 2 * dt / 2) * gaussDensity (x + v * dt) dt y := by
      funext y
      rw [log_ratio_eq x v dt y hdt]
      ring
    rw [hfun, integral_add, integral_const_mul, integral_const_mul,
      gaussD_first_moment, gaussD_integral_one _ _ hdt]
    · ring
    · exact (gaussD_first_integrable _ _ hdt).const_mul v
    · exact (gaussD_integrable _ _ hdt).const_mul _
  · have hfun : (fun y : ℝ => gaussDensity (x + v * dt) dt y *
        Real.log (gaussDensity (x + v * dt) dt y / gaussDensity (x + v * dt) dt y)) =
        fun _ => (0 : ℝ) := by
      funext y
      rw [div_self (gaussD_pos _ _ y hdt).ne', Real.log_one, mul_zero]
    rw [hfun, integral_zero]
