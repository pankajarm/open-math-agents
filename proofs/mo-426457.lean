import OMAStatements.S_mo_426457
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_426457.main := by
  refine ⟨fun x y => x ^ 2 - y ^ 2, ?_, ?_, ?_⟩
  · fun_prop
  · intro x y
    have h1 : ∀ y : ℝ, deriv (fun t : ℝ => t ^ 2 - y ^ 2) = fun t => 2 * t := by
      intro y; funext t
      have := ((hasDerivAt_pow 2 t).sub_const (y ^ 2)).deriv
      simpa using this
    have h2 : ∀ x : ℝ, deriv (fun t : ℝ => x ^ 2 - t ^ 2) = fun t => -(2 * t) := by
      intro x; funext t
      have := ((hasDerivAt_pow 2 t).const_sub (x ^ 2)).deriv
      simpa using this
    simp only [h1, h2]
    have h3 : deriv (fun t : ℝ => 2 * t) x = 2 := by
      simpa using ((hasDerivAt_id x).const_mul (2:ℝ)).deriv
    have h4 : deriv (fun t : ℝ => -(2 * t)) y = -2 := by
      simpa using (((hasDerivAt_id y).const_mul (2:ℝ)).neg).deriv
    rw [h3, h4]; ring
  · refine ⟨(1/2, 0), (-1/2, 0), ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
