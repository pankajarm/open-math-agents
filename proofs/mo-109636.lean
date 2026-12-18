import OMAStatements.S_mo_109636
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_109636.main := by
  intro f hf a
  exact hf.le_apply
