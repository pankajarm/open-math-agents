import OMAStatements.S_mo_83403
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_83403.main := by
  have h1 : ∀ (R M : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      [AddCommGroup M] [Module R M], Module.Flat R M ↔ Module.IsTorsionFree R M := by
    intro R M _ _ _ _ _
    rw [IsDedekindDomain.flat_iff_torsion_eq_bot, Submodule.isTorsionFree_iff_torsion_eq_bot]
  refine ⟨h1, fun R S _ _ _ _ _ _ hinj => ?_⟩
  rw [h1]
  exact Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
