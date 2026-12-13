import OMAStatements.S_mo_353561
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_353561.main := by
  intro G _ _ p _ hG
  exact ⟨hG.isNilpotent, fun _ => hG.center_nontrivial⟩
