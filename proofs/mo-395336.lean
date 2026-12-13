import OMAStatements.S_mo_395336
import Mathlib
-- Credit: @pankajarm

open CategoryTheory MonoidalCategory BraidedCategory

theorem OMA.solution : type_of% @OMA.S_mo_395336.main := by
  refine ⟨?_, ?_⟩
  · intro C _ _ _
    refine ⟨⟨inferInstance⟩, fun M N => ⟨⟨inferInstance, rfl⟩, ?_⟩⟩
    letI : BraidedCategory C := reverseBraiding C
    exact ⟨inferInstance, rfl⟩
  · intro C _ _ _
    refine ⟨⟨inferInstance, ⟨inferInstance⟩⟩, fun M N => ?_⟩
    rw [SymmetricCategory.reverseBraiding_eq]
