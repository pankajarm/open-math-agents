import OMAStatements.S_mo_272930
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_272930.main := by
  intro G _ _ _ μ _ f hf hc p
  exact hf.memLp_of_hasCompactSupport hc
