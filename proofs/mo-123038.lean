import OMAStatements.S_mo_123038
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_123038.main := by
  intro x y h
  have hD : (0:ℝ) < 1 - x^2 - y^2 := by linarith
  have e1 : (1-y^2)*(1-x^2)-(x*y)^2 = 1 - x^2 - y^2 := by ring
  have e2 : 1+(x^2+y^2)/(1-x^2-y^2) = 1/(1-x^2-y^2) := by
    field_simp; ring
  rw [e1, e2]
  field_simp
