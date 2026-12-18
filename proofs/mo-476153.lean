import OMAStatements.S_mo_476153
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_476153.main := by
  intro E _ _
  refine ⟨isCompactOperator_zero, fun f g hf hg => hf.add hg, fun f u hf => ⟨?_, ?_⟩⟩
  · exact hf.comp_clm u
  · exact hf.clm_comp u
