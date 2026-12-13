import OMAStatements.S_mo_450149
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_450149.main := by
  intro a ha f
  have h1 := Measure.integral_comp_mul_left (fun y : ℝ => f y * |y / a|⁻¹) a
  have e1 : (fun x : ℝ => f (a * x) * |a * x / a|⁻¹) = fun x => f (a * x) * |x|⁻¹ := by
    funext x
    rw [mul_div_cancel_left₀ x ha]
  have e2 : (fun y : ℝ => f y * |y / a|⁻¹) = fun y => (f y * |y|⁻¹) * |a| := by
    funext y
    rw [abs_div, inv_div, div_eq_mul_inv, mul_comm |a| _, mul_assoc]
  rw [e1] at h1
  rw [h1, e2, integral_mul_const, smul_eq_mul, abs_inv]
  field_simp
