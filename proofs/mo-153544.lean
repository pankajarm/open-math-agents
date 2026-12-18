import OMAStatements.S_mo_153544
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_153544.main := by
  intro R _
  rw [isNoetherianRing_iff, isNoetherian_def]
  exact Iff.rfl
