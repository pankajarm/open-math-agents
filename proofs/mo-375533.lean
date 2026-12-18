import OMAStatements.S_mo_375533
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_375533.main := by
  intro G _ α _ x g
  exact ⟨MulAction.mem_stabilizer_iff, (MulAction.stabilizer G x).one_mem⟩
