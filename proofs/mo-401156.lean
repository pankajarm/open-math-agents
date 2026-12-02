import OMAStatements.S_mo_401156
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_401156.main := by
  intro p hp h2
  have := Fact.mk hp
  exact ZMod.exists_sq_eq_two_iff h2
