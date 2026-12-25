import OMAStatements.S_arxiv_2511_12584
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_12584.main := by
  intro k _ p _ _ f g
  rw [Polynomial.derivative_add, Polynomial.derivative_comp, Polynomial.derivative_X_pow]
  simp [CharP.cast_eq_zero]
