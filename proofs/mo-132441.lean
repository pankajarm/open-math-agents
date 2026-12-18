import OMAStatements.S_mo_132441
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_132441.main := by
  intro E _ _
  exact ⟨inferInstance, fun f x => f.le_opNorm x⟩
