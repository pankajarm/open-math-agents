import OMAStatements.S_mo_481181
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_481181.main := by
  intro R _ B h x y z
  have h1 := h x y z
  have h2 := h y z x
  have h3 := h y x z
  rw [mul_comm y x] at h3
  rw [mul_comm z x] at h2
  linear_combination (-1 : R) * h1 - h2 + h3
