import OMAStatements.S_mo_395759
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_395759.main := by
  intro a b hab f hf
  have hg : ContDiff ℝ 1 (deriv f) := hf.iterate_deriv' 1 1
  have hh : ContDiff ℝ 1 (fun y => Real.arctan (deriv f y)) := Real.contDiff_arctan.comp hg
  have hcd : Continuous (deriv (fun y => Real.arctan (deriv f y))) := hh.continuous_deriv le_rfl
  have hs : Continuous (fun x => Real.sqrt (1 + (deriv f x)^2)) := by
    have := hg.continuous; fun_prop
  have hFTC : ∫ x in a..b, deriv (fun y => Real.arctan (deriv f y)) x
      = Real.arctan (deriv f b) - Real.arctan (deriv f a) :=
    intervalIntegral.integral_deriv_eq_sub
      (fun x _ => (hh.differentiable one_ne_zero) x) (hcd.intervalIntegrable _ _)
  have hL : 0 < ∫ x in a..b, Real.sqrt (1 + (deriv f x)^2) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hs.intervalIntegrable _ _) _ hab
    intro x _
    apply Real.sqrt_pos.mpr
    positivity
  rw [intervalIntegral.integral_sub (hcd.intervalIntegrable _ _)
    ((hs.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul, hFTC]
  field_simp
  ring
