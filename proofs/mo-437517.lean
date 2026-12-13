import OMAStatements.S_mo_437517
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_437517.main := by
  intro K L A _ _ _ _ _ f hf
  letI : LieRing A := LieRing.ofAssociativeRing
  letI : LieAlgebra K A := LieAlgebra.ofAssociativeAlgebra
  let f' : L →ₗ⁅K⁆ A :=
    { f with
      map_lie' := by
        intro x y
        change f ⁅x, y⁆ = ⁅f x, f y⁆
        rw [hf, Ring.lie_def] }
  refine ⟨UniversalEnvelopingAlgebra.lift K f', fun x => ?_, fun F hF => ?_⟩
  · rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  · rw [← UniversalEnvelopingAlgebra.lift_unique]
    funext x
    exact hF x
