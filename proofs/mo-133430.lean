import OMAStatements.S_mo_133430
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_133430.main := by
  intro V G h
  exact ⟨h.connected, h.isAcyclic⟩
