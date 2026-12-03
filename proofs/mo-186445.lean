import OMAStatements.S_mo_186445
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_186445.main := by
  intro J h
  have e0 := h (Pi.single 0 1) (by simp)
  have e1 := h (Pi.single 1 1) (by simp)
  have e2 := h (Pi.single 2 1) (by simp)
  simp [Fin.sum_univ_three, Pi.single_apply] at e0 e1 e2
  rw [Fin.sum_univ_three]
  linarith

