import OMAStatements.S_mo_371226
import Mathlib

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_371226.main := by
  refine ⟨?_, ?_⟩
  · intro f _ C α b hC hα hf z hz
    have hr : 0 < z.re - b := by linarith
    have hgi : IntegrableOn (fun t : ℝ => C * (t ^ α * Real.exp (-((z.re - b) * t)))) (Ioi 0) := by
      refine Integrable.const_mul ?_ C
      refine (integrableOn_rpow_mul_exp_neg_mul_rpow hα one_pos hr).congr_fun
        (fun t ht => ?_) measurableSet_Ioi
      simp [Real.rpow_one]; left; ring
    have key : ∫ t in Ioi (0:ℝ), C * (t ^ α * Real.exp (-((z.re - b) * t)))
        = C * ((1 / (z.re - b)) ^ (α + 1) * Real.Gamma (α + 1)) := by
      rw [integral_const_mul, ← Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hr]
      congr 2; ext t; congr 2; ring
    rw [← key]
    refine norm_integral_le_of_norm_le hgi ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    have ht' : (0:ℝ) < t := ht
    rw [norm_mul, Complex.norm_exp]
    have hre : (-z * (t:ℂ)).re = -(z.re * t) := by simp
    rw [hre]
    calc Real.exp (-(z.re * t)) * ‖f t‖ ≤ Real.exp (-(z.re * t)) * (C * (t ^ α * Real.exp (b * t))) :=
          mul_le_mul_of_nonneg_left (hf t ht') (Real.exp_pos _).le
      _ = C * (t ^ α * Real.exp (-((z.re - b) * t))) := by
          rw [show -((z.re - b) * t) = -(z.re * t) + b * t by ring, Real.exp_add]; ring
  · intro α b σ hα hσ
    have hr : 0 < σ - b := by linarith
    unfold OMA.S_mo_371226.laplace
    rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hr, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp only
    rw [show α + 1 - 1 = α by ring]
    push_cast
    rw [show -(((σ:ℂ) - (b:ℂ)) * (t:ℂ)) = -(σ:ℂ) * t + b * t by ring, Complex.exp_add]
    ring
