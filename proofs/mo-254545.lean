import OMAStatements.S_mo_254545
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_254545.main := by
  intro a τ ξ ha
  refine ⟨fun h => ?_, by ring⟩
  have h1 : 0 ≤ τ ^ 2 := sq_nonneg τ
  have h2 : 0 ≤ -a * ξ ^ 2 := mul_nonneg (by linarith) (sq_nonneg ξ)
  have ht : τ ^ 2 = 0 := by nlinarith
  have hx : ξ ^ 2 = 0 := by
    have : -a * ξ ^ 2 = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  exact ⟨pow_eq_zero_iff (by norm_num) |>.mp ht, pow_eq_zero_iff (by norm_num) |>.mp hx⟩
