import OMAStatements.S_mo_285531
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_285531.main := by
  intro u
  have hd : ∀ s : ℝ, deriv (deriv (u s)) 0 = 2 * s := by
    intro s
    have h1 : deriv (u s) = fun x => s * (2 * x) := by
      funext x
      show deriv (fun x => s * x ^ 2) x = _
      rw [deriv_const_mul _ (by fun_prop)]
      simp
    rw [h1]
    rw [deriv_const_mul _ (by fun_prop)]
    simp
    ring
  simp only [hd]
  rw [intervalIntegral.integral_const_mul, integral_id]
  norm_num
