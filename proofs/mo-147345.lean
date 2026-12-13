import OMAStatements.S_mo_147345
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_147345.main := by
  intro n H p hH hd hder t
  have hdiff : Differentiable ℝ (fun s => ∑ i : Fin n, p s i) := by
    intro s
    exact DifferentiableAt.fun_sum (fun i _ => hd i s)
  have hderiv : ∀ s, deriv (fun s => ∑ i : Fin n, p s i) s = 0 := by
    intro s
    rw [deriv_fun_sum (fun i _ => hd i s)]
    simp only [hder, Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, hH]
  exact is_const_of_deriv_eq_zero hdiff hderiv t 0
