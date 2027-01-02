import OMAStatements.S_mo_136823_c2
import Mathlib

namespace SerreFibre

open OMA.S_mo_136823_c2 AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

variable (R R' k : Type) [CommRing R] [CommRing R'] [Field k] [Algebra R R'] [Algebra R k]

private lemma sq : IsPullback (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : R' →+* k ⊗[R] R')))
    (Spec.map (CommRingCat.ofHom (algebraMap k (k ⊗[R] R')))) (Spec.map (CommRingCat.ofHom (algebraMap R R')))
    (Spec.map (CommRingCat.ofHom (algebraMap R k))) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R k R')).flip

private lemma top (Y : Scheme.{0}) (n : ℕ) (U : Fin n → Y.Opens) (hc : ∀ i, _root_.IsConnected (U i : Set Y))
    (hd : ∀ i j, i ≠ j → Disjoint (U i : Set Y) (U j)) (hu : ∀ x : Y, ∃ i, x ∈ U i) :
    Nat.card (_root_.ConnectedComponents Y) = n ∧ ∀ i, ∀ x ∈ U i, connectedComponent x = (U i : Set Y) := by
  have hcl : ∀ i, IsClopen (U i : Set Y) := by
    intro i
    refine ⟨?_, (U i).isOpen⟩
    have : (U i : Set Y)ᶜ = ⋃ j ∈ {j | j ≠ i}, (U j : Set Y) := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      constructor
      · intro hx
        obtain ⟨j, hj⟩ := hu x
        exact ⟨j, fun h => hx (h ▸ hj), hj⟩
      · rintro ⟨j, hj, hx⟩ hx'
        exact Set.disjoint_left.1 (hd j i hj) hx hx'
    rw [← isOpen_compl_iff, this]
    exact isOpen_biUnion fun j _ => (U j).isOpen
  have hcc : ∀ i, ∀ x ∈ U i, connectedComponent x = (U i : Set Y) := fun i x hx =>
    Set.Subset.antisymm ((hcl i).connectedComponent_subset hx) ((hc i).isPreconnected.subset_connectedComponent hx)
  refine ⟨?_, hcc⟩
  choose y hy using fun i => (hc i).nonempty
  have hb : Function.Bijective fun i : Fin n => (_root_.ConnectedComponents.mk (y i) : _root_.ConnectedComponents Y) := by
    constructor
    · intro i j h
      have h' := _root_.ConnectedComponents.coe_eq_coe.1 h
      rw [hcc i _ (hy i), hcc j _ (hy j)] at h'
      by_contra hne
      exact Set.disjoint_left.1 (hd i j hne) (hy i) (h' ▸ hy i)
    · intro c
      obtain ⟨x, rfl⟩ := _root_.ConnectedComponents.surjective_coe c
      obtain ⟨i, hi⟩ := hu x
      exact ⟨i, _root_.ConnectedComponents.coe_eq_coe.2 (by rw [hcc i _ (hy i), hcc i x hi])⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_fin]

end SerreFibre

open OMA.S_mo_136823_c2 SerreFibre AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_136823_c2.main := by
  intro R R' k _ _ _ _ _ n X f _ _ ⟨e⟩
  let s := sq R R' k
  have t : IsPullback (pullback.fst (f ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
      (Spec.map (CommRingCat.ofHom (algebraMap R k)))) (fibStr R R' k f)
      (f ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))) (Spec.map (CommRingCat.ofHom (algebraMap R k))) :=
    IsPullback.of_hasPullback _ _
  let q : fib R R' k f ⟶ Spec (CommRingCat.of (k ⊗[R] R')) :=
    s.lift (pullback.fst _ _ ≫ f) (fibStr R R' k f) (by rw [Category.assoc, t.w])
  have hq2 : q ≫ Spec.map (CommRingCat.ofHom (algebraMap k (k ⊗[R] R'))) = fibStr R R' k f := s.lift_snd _ _ _
  have hq : IsPullback (pullback.fst _ _) q f _ := IsPullback.of_bot' t s
  have : GeometricallyIrreducible q := MorphismProperty.of_isPullback hq ‹_›
  have : UniversallyOpen q := MorphismProperty.of_isPullback hq ‹_›
  let K : Fin n → CommRingCat := fun _ => CommRingCat.of k
  let E : Spec (CommRingCat.of (Fin n → k)) ⟶ Spec (CommRingCat.of (k ⊗[R] R')) :=
    Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom)
  have hE : IsIso E := by
    have : IsIso (CommRingCat.ofHom e.toRingEquiv.toRingHom) := (e.toRingEquiv.toCommRingCatIso).isIso_hom
    infer_instance
  let g : (∐ fun i => Spec (K i)) ⟶ Spec (CommRingCat.of (k ⊗[R] R')) := sigmaSpec K ≫ E
  have hg : IsIso g := inferInstance
  let j : ∀ i : Fin n, Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of (k ⊗[R] R')) := fun i => Sigma.ι (fun i => Spec (K i)) i ≫ g
  have hj : ∀ i, j i ≫ Spec.map (CommRingCat.ofHom (algebraMap k (k ⊗[R] R'))) = 𝟙 _ := by
    intro i
    have h1 : j i = Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ => k) i)) ≫ E := by
      change Sigma.ι (fun i => Spec (K i)) i ≫ sigmaSpec K ≫ E = _
      rw [← Category.assoc, ι_sigmaSpec]
    rw [h1, Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    change e (algebraMap k (k ⊗[R] R') x) i = x
    rw [e.commutes]; rfl
  let V : Fin n → (Spec (CommRingCat.of (k ⊗[R] R'))).Opens := fun i => (j i).opensRange
  let U : Fin n → (fib R R' k f).Opens := fun i => q ⁻¹ᵁ (V i)
  have hU : ∀ i, GeometricallyIrreducible ((U i).ι ≫ fibStr R R' k f) := by
    intro i
    have h1 : (V i).ι ≫ Spec.map (CommRingCat.ofHom (algebraMap k (k ⊗[R] R'))) = (j i).isoOpensRange.inv := by
      rw [← Scheme.Hom.isoOpensRange_inv_comp, Category.assoc, hj, Category.comp_id]
    have h2 : (U i).ι ≫ fibStr R R' k f = (q ∣_ V i) ≫ (j i).isoOpensRange.inv := by
      rw [← hq2, ← h1, ← Category.assoc, ← Category.assoc, morphismRestrict_ι]
    rw [h2]
    have h3 : MorphismProperty.RespectsIso @GeometricallyIrreducible := MorphismProperty.IsStableUnderBaseChange.respectsIso
    exact (MorphismProperty.cancel_right_of_respectsIso @GeometricallyIrreducible _ _).2 inferInstance
  have hc : ∀ i, _root_.IsConnected (U i : Set (fib R R' k f)) := by
    intro i
    have := hU i
    have h1 : IrreducibleSpace (U i) := GeometricallyIrreducible.irreducibleSpace_of_subsingleton ((U i).ι ≫ fibStr R R' k f)
    have h2 : ConnectedSpace (U i) := inferInstance
    exact isConnected_iff_connectedSpace.2 h2
  have hd : ∀ i i', i ≠ i' → Disjoint (U i : Set (fib R R' k f)) (U i') := by
    intro i i' h
    have h1 := disjoint_opensRange_sigmaι (fun i => Spec (K i)) i i' h
    rw [Set.disjoint_left]
    intro x hx hx'
    obtain ⟨a, ha⟩ : q x ∈ Set.range (j i) := hx
    obtain ⟨b, hb⟩ : q x ∈ Set.range (j i') := hx'
    have h2 : g (Sigma.ι (fun i => Spec (K i)) i a) = g (Sigma.ι (fun i => Spec (K i)) i' b) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]; exact ha.trans hb.symm
    have h3 := g.homeomorph.injective h2
    have h4 := disjoint_iff.1 h1
    have h5 : Sigma.ι (fun i => Spec (K i)) i a ∈ ((Sigma.ι (fun i => Spec (K i)) i).opensRange ⊓
      (Sigma.ι (fun i => Spec (K i)) i').opensRange : (∐ fun i => Spec (K i)).Opens) := ⟨⟨a, rfl⟩, ⟨b, h3.symm⟩⟩
    rw [h4] at h5
    exact h5
  have hu : ∀ x : fib R R' k f, ∃ i, x ∈ U i := by
    intro x
    obtain ⟨z, hz⟩ := g.homeomorph.surjective (q x)
    obtain ⟨i, a, rfl⟩ := (sigmaOpenCover fun i => Spec (K i)).exists_eq z
    refine ⟨i, a, ?_⟩
    exact (Scheme.Hom.comp_apply (Sigma.ι (fun i => Spec (K i)) i) g a).trans hz
  obtain ⟨h1, h2⟩ := top _ n U hc hd hu
  refine ⟨h1, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := hu x
    rw [h2 i x hi]; exact (U i).isOpen
  · rintro W ⟨x, hx⟩
    obtain ⟨i, hi⟩ := hu x
    have : W = U i := by
      apply TopologicalSpace.Opens.ext; rw [hx, h2 i x hi]
    rw [this]; exact hU i
