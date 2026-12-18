import OMAStatements.S_mo_140595
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_140595.main := by
  intro X _ _ f a b ha hb
  exact tendsto_nhds_unique ha hb
