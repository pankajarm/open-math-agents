import OMAStatements.S_mo_145481
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_145481.main := by
  intro f U hb hne hd
  exact Complex.exists_mem_frontier_isMaxOn_norm hb hne hd
