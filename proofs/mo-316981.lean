import OMAStatements.S_mo_316981
import Mathlib
-- Credit: @pankajarm

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

namespace OMA.X242w1A

theorem res :
    ∀ (S S' X X' : Scheme.{0}) (f : X ⟶ S) (g : S' ⟶ S)
      [UniversallyOpen f] (U : Set S') (i : X' ⟶ pullback f g)
      [IsClosedImmersion i],
      Dense U →
      (pullback.snd f g) ⁻¹' U ⊆ Set.range i →
      ∀ (Y : Scheme.{0}) (j : Y ⟶ pullback f g),
        IsHomeomorph (pullback.fst j i) ∧
          (PreconnectedSpace ↥(pullback j i : Scheme.{0}) ↔ PreconnectedSpace Y) := by
  intro S S' X X' f g _ U i _ hU hsub Y j
  have hd : Dense ((pullback.snd f g) ⁻¹' U) := hU.preimage (pullback.snd f g).isOpenMap
  have hrange : Set.range i = Set.univ := by
    have hcl : IsClosed (Set.range i) := i.isClosedEmbedding.isClosed_range
    rw [← hcl.closure_eq]
    exact Set.eq_univ_of_univ_subset ((hd.closure_eq).symm ▸ closure_mono hsub)
  have : Surjective i := ⟨Set.range_eq_univ.mp hrange⟩
  have hsurj : Function.Surjective (pullback.fst j i) := (pullback.fst j i).surjective
  have hemb : IsEmbedding (pullback.fst j i) := (pullback.fst j i).isClosedEmbedding.isEmbedding
  have hH : IsHomeomorph (pullback.fst j i) := isHomeomorph_iff_isEmbedding_surjective.mpr ⟨hemb, hsurj⟩
  refine ⟨hH, ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact hsurj.denseRange.preconnectedSpace hH.continuous
  · let e := hH.homeomorph
    exact e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous

end OMA.X242w1A

theorem OMA.solution : type_of% @OMA.S_mo_316981.main := OMA.X242w1A.res
