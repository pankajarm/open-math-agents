import OMAStatements.S_mo_306032_c2
import Mathlib

namespace P3_mo_306032

open MvPolynomial OMA.S_mo_306032_c2

lemma grad_Det (p : Fin 4 → ℝ) : grad Det p = ![p 3, -p 2, -p 1, p 0] := by
  funext i
  fin_cases i <;> simp [grad, Det, pderiv_X]

lemma grad_H (p : Fin 4 → ℝ) : grad H p = ![p 2, p 3, p 0, p 1] := by
  funext i
  fin_cases i <;> simp [grad, H, pderiv_X]

end P3_mo_306032

open MvPolynomial OMA.S_mo_306032_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_306032_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [J]
  · simp [J, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    rw [show Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 from rfl]
    simp
  · simp only [bracket, Fin.sum_univ_four, Det, H]
    simp [pderiv_X, J]
    ring
  · intro A
    simp [Det, coords, Matrix.det_fin_two]
  · intro A hA a b h
    rw [P3_mo_306032.grad_Det, P3_mo_306032.grad_H] at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp [coords] at h0 h1 h2 h3
    by_contra hab
    have hs : a ^ 2 + b ^ 2 ≠ 0 := by
      intro hs
      apply hab
      constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
    apply hA
    have e00 : (a ^ 2 + b ^ 2) * A 0 0 = 0 := by linear_combination a * h3 + b * h2
    have e01 : (a ^ 2 + b ^ 2) * A 0 1 = 0 := by linear_combination b * h3 - a * h2
    have e10 : (a ^ 2 + b ^ 2) * A 1 0 = 0 := by linear_combination b * h0 - a * h1
    have e11 : (a ^ 2 + b ^ 2) * A 1 1 = 0 := by linear_combination a * h0 + b * h1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · exact (mul_eq_zero.mp e00).resolve_left hs
    · exact (mul_eq_zero.mp e01).resolve_left hs
    · exact (mul_eq_zero.mp e10).resolve_left hs
    · exact (mul_eq_zero.mp e11).resolve_left hs
  · rw [P3_mo_306032.grad_Det]; ext i; fin_cases i <;> simp [coords]
  · rw [P3_mo_306032.grad_H]; ext i; fin_cases i <;> simp [coords]
