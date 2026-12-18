import OMAStatements.S_mo_347925
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_347925.main := by
  intro G _ n φ
  exact ⟨map_one φ, fun g h => map_mul φ g h⟩
