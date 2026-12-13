import OMAStatements.S_mo_486074
import Mathlib
-- Credit: @pankajarm

open CategoryTheory MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_486074.main := by
  intro C _ _
  refine ⟨?_, fun b => ⟨?_, fun h => ⟨{ b with symmetry := h }, rfl⟩⟩⟩
  · intro s t hst
    cases s
    cases t
    simp only at hst
    subst hst
    rfl
  · rintro ⟨s, rfl⟩ X Y
    exact @SymmetricCategory.symmetry C _ _ s X Y
