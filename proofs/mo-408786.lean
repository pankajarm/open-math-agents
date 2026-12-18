import OMAStatements.S_mo_408786
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_408786.main := by
  intro X _ f g
  exact ⟨fun x => f.norm_coe_le_norm x, norm_add_le f g⟩
