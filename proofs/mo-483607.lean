import OMAStatements.S_mo_483607
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_483607.main := by
  intro z g
  exact ⟨z.im_pos, (g • z).im_pos⟩
