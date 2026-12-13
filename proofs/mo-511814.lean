import OMAStatements.S_mo_511814
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_511814.main := by
  refine ⟨fun M N _ _ f g => ?_, fun M _ => ?_, fun L M N _ _ _ f₁ f₂ => ?_⟩
  · exact BoundedContinuousFunction.norm_compContinuous_le g f
  · ext g x
    rfl
  · ext g x
    rfl
