import OMAStatements.S_mo_460885
import Mathlib
-- Credit: @pankajarm

open CategoryTheory MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_460885.main := by
  intro C D _ _ _ _ L R adj _
  letI hR : R.LaxMonoidal := adj.rightAdjointLaxMonoidal
  have h2 : ∀ (X : D) [MonObj X], Nonempty (MonObj (R.obj X)) :=
    fun X _ => ⟨R.monObjObj X⟩
  refine ⟨⟨hR⟩, h2, ?_⟩
  letI : MonObj (L.obj (𝟙_ C)) := L.monObjObj (𝟙_ C)
  exact h2 _
