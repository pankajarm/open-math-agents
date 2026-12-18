import OMAStatements.S_mo_449300
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_449300.main := by
  refine ⟨Cardinal.aleph0_lt_continuum, ?_⟩
  exact Cardinal.not_countable_real
