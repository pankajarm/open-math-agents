import OMAStatements.S_mo_315070_c2
import Mathlib

namespace P315070
open CategoryTheory OMA.S_mo_315070_c2 CochainComplex

theorem hmap {A B : TopCat.{0}} (f g : A ⟶ B) (h : f.hom.Homotopic g.hom) :
    (HomotopyCategory.quotient _ _).map (chains.map f) =
      (HomotopyCategory.quotient _ _).map (chains.map g) := by
  obtain ⟨H⟩ := h
  have H' : TopCat.Homotopy f g := H
  exact HomotopyCategory.eq_of_homotopy _ _
    ((H'.singularChainComplexFunctorObjMap (AddCommGrpCat.of ℤ)).extend ComplexShape.embeddingDownNat)

theorem isoR {M Y : TopCat.{0}} (r : ContinuousMap.HomotopyEquiv M Y) :
    IsIso ((HomotopyCategory.quotient _ _).map (chains.map (TopCat.ofHom r.toFun))) := by
  refine ⟨(HomotopyCategory.quotient _ _).map (chains.map (TopCat.ofHom r.invFun)), ?_, ?_⟩
  · rw [← Functor.map_comp, ← Functor.map_comp, hmap (TopCat.ofHom r.toFun ≫ TopCat.ofHom r.invFun) (𝟙 M) r.left_inv, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
  · rw [← Functor.map_comp, ← Functor.map_comp, hmap (TopCat.ofHom r.invFun ≫ TopCat.ofHom r.toFun) (𝟙 Y) r.right_inv, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]

theorem monoI {X M : TopCat.{0}} (i : X ⟶ M) (hi : Function.Injective i) :
    Mono (chains.map i) := by
  have : Mono i := (TopCat.mono_iff_injective i).mpr hi
  have h1 : Mono (((AlgebraicTopology.singularChainComplexFunctor AddCommGrpCat.{0}).obj
    (AddCommGrpCat.of ℤ)).map i) := inferInstance
  have h2 : ∀ n, Mono ((chains.map i).f n) := by
    intro n
    by_cases hn : ∃ k, ComplexShape.embeddingDownNat.f k = n
    · obtain ⟨k, hk⟩ := hn
      change Mono ((HomologicalComplex.extendMap _ _).f n)
      rw [HomologicalComplex.extendMap_f _ _ hk]
      infer_instance
    · exact ⟨fun _ _ _ => (HomologicalComplex.isZero_extend_X _ _ _ (by tauto)).eq_of_tgt _ _⟩
  exact HomologicalComplex.mono_of_mono_f _ h2

end P315070

open CategoryTheory OMA.S_mo_315070_c2 P315070 CochainComplex in
theorem OMA.solution : type_of% @OMA.S_mo_315070_c2.main := by
  intro X Y M f i r hi hf
  have hm := monoI i hi
  have comm : chains.map i ≫ chains.map (TopCat.ofHom r.toFun) = 𝟙 _ ≫ chains.map f := by
    rw [← Functor.map_comp, hf, Category.id_comp]
  let φ : algCone i ⟶ algCone f := mappingCone.map _ _ _ _ comm
  let S : ShortComplex (CochainComplex AddCommGrpCat.{0} ℤ) :=
    ShortComplex.mk (chains.map i) (Limits.cokernel.π (chains.map i)) (by simp)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_cokernel _
      mono_f := hm
      epi_g := by dsimp [S]; infer_instance }
  let ψ : algCone i ⟶ relChains i := mappingCone.descShortComplex S
  have hψ : QuasiIso ψ := mappingCone.quasiIso_descShortComplex hS
  have hφ : QuasiIso φ := by
    have h3 : IsIso ((HomotopyCategory.quotient _ _).map φ) := by
      have e : φ = mappingCone.mapOfHomotopy (Homotopy.ofEq comm) :=
        mappingCone.map_eq_mapOfHomotopy _ _ _ _ comm
      rw [e]
      have a : IsIso (mappingCone.trianglehMapOfHomotopy (Homotopy.ofEq comm)).hom₁ := by
        change IsIso ((HomotopyCategory.quotient _ _).map (𝟙 _)); infer_instance
      have b : IsIso (mappingCone.trianglehMapOfHomotopy (Homotopy.ofEq comm)).hom₂ := isoR r
      exact Pretriangulated.isIso₃_of_isIso₁₂
        (mappingCone.trianglehMapOfHomotopy (Homotopy.ofEq comm))
        (HomotopyCategory.mappingCone_triangleh_distinguished _)
        (HomotopyCategory.mappingCone_triangleh_distinguished _) a b
    obtain ⟨e, he⟩ := (HomologicalComplex.isIso_quotient_map_iff_homotopyEquivalences φ).mp h3
    rw [← he]
    infer_instance
  refine ⟨φ, ψ, hφ, hψ, ?_, mappingCone.inr_descShortComplex S, fun n => ?_⟩
  · simp [φ, mappingCone.map]
  · exact ⟨(asIso (HomologicalComplex.homologyMap φ n)).symm ≪≫
      asIso (HomologicalComplex.homologyMap ψ n)⟩
