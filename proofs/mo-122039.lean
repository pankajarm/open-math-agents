import OMAStatements.S_mo_122039
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_122039.main := by
  intro G _ a g
  exact Subgroup.mem_zpowers_iff
