import OMAStatements.S_mo_268135
import Mathlib
-- Credit: @pankajarm

open CategoryTheory TopologicalSpace TopCat
open AlgebraicGeometry

namespace OMA.S_mo_268135

theorem stalkMap_eq' (X : Scheme) (S : Set X) (x : TopCat.of S) :
    (inclusionData X S).stalkMap x =
      TopCat.Presheaf.stalkPullbackHom CommRingCat (subsetToHull X S) (hull X S).presheaf x ≫
        (TopCat.Presheaf.stalkFunctor CommRingCat x).map
          (CategoryTheory.toSheafify (Opens.grothendieckTopology (TopCat.of S))
            (subspacePresheaf X S)) := by
  apply TopCat.Presheaf.stalk_hom_ext
  intro U hU
  refine (PresheafedSpace.stalkMap_germ (inclusionData X S) U x hU).trans ?_
  erw [TopCat.Presheaf.germ_stalkPullbackHom_assoc]
  erw [TopCat.Presheaf.stalkFunctor_map_germ]
  rfl


theorem stalkMap_isIso' (X : Scheme) (S : Set X) (x : TopCat.of S) :
    IsIso ((inclusionData X S).stalkMap x) := by
  rw [stalkMap_eq']
  have h1 : IsIso (TopCat.Presheaf.stalkPullbackHom CommRingCat (subsetToHull X S)
      (hull X S).presheaf x) :=
    (TopCat.Presheaf.stalkPullbackIso CommRingCat (subsetToHull X S) (hull X S).presheaf x).isIso_hom
  have h2 := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x CommRingCat
    (subspacePresheaf X S)
  exact IsIso.comp_isIso' h1 h2

theorem locality' (X : Scheme) (S : Set X) : Locality X S where
  localRing x := by
    have := stalkMap_isIso' X S x
    exact (asIso ((inclusionData X S).stalkMap x)).commRingCatIsoToRingEquiv.isLocalRing
  localInclusion x := by
    have := stalkMap_isIso' X S x
    exact isLocalHom_of_isIso _

theorem homeo' (X : Scheme) (S : Set X) (hS : IsClosed S) :
    Topology.IsOpenEmbedding (subsetToHull X S) ∧ Function.Surjective (subsetToHull X S) := by
  let ι := (hullIdeal X S).subschemeι
  have hcomp : ∀ x : TopCat.of S, ι (subsetToHull X S x) = x.1 := fun x => rfl
  have hfun : (fun y => ι y) ∘ (fun x => subsetToHull X S x) = (Subtype.val : S → X) :=
    funext hcomp
  have hind : Topology.IsInducing (subsetToHull X S) := by
    apply Topology.IsInducing.of_comp (subsetToHull X S).hom.continuous ι.continuous
    rw [hfun]
    exact Topology.IsInducing.subtypeVal
  have hinj : Function.Injective (subsetToHull X S) := by
    intro a b hab
    apply Subtype.ext
    rw [← hcomp a, ← hcomp b, hab]
  have hsurj : Function.Surjective (subsetToHull X S) := by
    intro y
    have hy : ι y ∈ ((hullIdeal X S).support : Set X) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨y, rfl⟩
    have hsupp : ((hullIdeal X S).support : Set X) = closure S :=
      Scheme.IdealSheafData.coe_support_vanishingIdeal _
    rw [hsupp, hS.closure_eq] at hy
    refine ⟨⟨ι y, hy⟩, ?_⟩
    exact ι.isEmbedding.injective (hcomp _)
  refine ⟨⟨⟨hind, hinj⟩, ?_⟩, hsurj⟩
  rw [hsurj.range_eq]
  exact isOpen_univ

theorem closed_iso' (X : Scheme) (S : Set X) (hS : IsClosed S) :
    IsIso (locality' X S).inclusion := by
  obtain ⟨hemb, hsurj⟩ := homeo' X S hS
  have : ∀ x, IsIso ((locality' X S).inclusion.stalkMap x) := fun x => stalkMap_isIso' X S x
  have : LocallyRingedSpace.IsOpenImmersion (locality' X S).inclusion :=
    LocallyRingedSpace.IsOpenImmersion.of_stalk_iso _ hemb
  have : Epi (locality' X S).inclusion.base := (TopCat.epi_iff_surjective _).2 hsurj
  exact LocallyRingedSpace.IsOpenImmersion.to_iso _

noncomputable def overIso' {X B : Scheme} (p : X ⟶ B) (S : Set X) (hS : IsClosed S) :
    (locality' X S).over p ≅
      (Over.post (X := B) Scheme.forgetToLocallyRingedSpace).obj (hullOver p S) := by
  have := closed_iso' X S hS
  exact Over.isoMk (@asIso _ _ _ _ (locality' X S).inclusion this) rfl

end OMA.S_mo_268135

open OMA.S_mo_268135 in
theorem OMA.solution : type_of% @OMA.S_mo_268135.main := by
  refine ⟨locality', closed_iso', ?_⟩
  intro B X Y p q S T hS hT
  exact ⟨((overIso' p S hS).homCongr (overIso' q T hT)).trans
    (Functor.FullyFaithful.over B _
      Scheme.fullyFaithfulForgetToLocallyRingedSpace).homEquiv.symm⟩
