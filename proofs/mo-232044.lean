import OMAStatements.S_mo_232044
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_232044.main := by
  intro R _ C D f
  have hT := HomotopyCategory.mappingCone_triangleh_distinguished f
  rw [← HomotopyCategory.isZero_quotient_obj_iff]
  have h3 := Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hT
  have key := HomotopyCategory.inverseImage_quotient_isomorphisms (ModuleCat R) (ComplexShape.up ℤ)
  have k2 : HomologicalComplex.homotopyEquivalences (ModuleCat R) (ComplexShape.up ℤ) f ↔
      IsIso ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map f) := by
    rw [← key]; rfl
  refine Iff.trans ?_ h3.symm
  exact k2
