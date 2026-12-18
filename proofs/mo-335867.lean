import OMAStatements.S_mo_335867
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_335867.main := by
  intro α E _ mu _ _ f g hf hg
  exact ⟨MeasureTheory.integral_add hf hg, fun c => MeasureTheory.integral_smul c f⟩
