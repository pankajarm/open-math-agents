import OMAStatements.S_mo_102353
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_102353.main := by
  intro G _ _ H
  exact Subgroup.card_subgroup_dvd_card H
