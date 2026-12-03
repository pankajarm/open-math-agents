import OMAStatements.S_mo_266152
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_266152.main := by
  intro a b ha hb
  have h1 : a < Real.sqrt (a^2+b^2) := by
    calc a = Real.sqrt (a^2) := (Real.sqrt_sq ha.le).symm
      _ < _ := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have h2 : b < Real.sqrt (a^2+b^2) := by
    calc b = Real.sqrt (b^2) := (Real.sqrt_sq hb.le).symm
      _ < _ := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  constructor <;> linarith
