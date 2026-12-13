import OMAStatements.S_mo_247606
import Mathlib
-- Credit: @pankajarm
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_247606.main := by
  refine ⟨⟨nerveAdjunction⟩, ⟨nerveFunctor.fullyfaithful⟩, ?_, ?_⟩
  · exact nerveAdjunction.rightAdjoint_preservesLimits
  · intro C D _ _ L R ⟨adj⟩
    exact adj.rightAdjoint_preservesLimits
