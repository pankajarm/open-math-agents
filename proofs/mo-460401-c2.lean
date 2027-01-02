import OMAStatements.S_mo_460401_c2
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Homology.QuasiIso

open CategoryTheory CategoryTheory.Limits ModuleCat HomologicalComplex

theorem OMA.solution : type_of% @OMA.S_mo_460401_c2.main := by
  intro k L C _ _ _ f g F T
  have hf : f.FaithfullyFlat := by
    letI := f.toAlgebra
    exact inferInstanceAs (Module.FaithfullyFlat k L)
  haveI : PreservesFiniteLimits F :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf.flat
  haveI : F.ReflectsIsomorphisms :=
    ModuleCat.reflectsIsomorphisms_extendScalars_of_faithfullyFlat hf
  haveI : F.Additive := F.additive_of_preserves_binary_products
  constructor
  · intro A B u
    exact HomologicalComplex.quasiIso_map_iff_of_preservesHomology u F
  intro i
  let e : T ⋙ homologyFunctor (ModuleCat L) (ComplexShape.up ℤ) i ≅
      homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) i ⋙ F :=
    Functor.isoWhiskerLeft (shortComplexFunctor _ (ComplexShape.up ℤ) i)
      (ShortComplex.homologyFunctorIso F)
  refine ⟨⟨e⟩, ?_⟩
  intro A B u hu
  haveI : IsIso (homologyMap u i) := by infer_instance
  let h : B.homology i ≅ F.obj (A.homology i) :=
    (asIso (homologyMap u i)).symm ≪≫ e.app A
  refine ⟨⟨h⟩, ⟨?_⟩⟩
  exact (extendScalars g).mapIso h ≪≫
    ((extendScalarsComp f g).app (A.homology i)).symm
