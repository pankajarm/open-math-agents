import OMAStatements.S_mo_365106
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_365106.main := by
  intro X Y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]
  · intro h
    have := congrFun (congrFun h 3) 0
    simp [X, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ] at this
  · ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [X, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Y, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]

