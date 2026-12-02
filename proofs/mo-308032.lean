import OMAStatements.S_mo_308032
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_308032.main := by
  intro p q _ _ hp hq hpq
  exact legendreSym.quadratic_reciprocity hp hq hpq
