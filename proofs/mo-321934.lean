import OMAStatements.S_mo_321934
import Mathlib

-- Credit: @pankajarm

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_321934.Pf

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f]
  (S : Set X) (hcl : ∀ x ∈ S, IsClosed ({x} : Set X))

/-- The map from the disjoint union of points. -/
noncomputable def ptMap : (∐ fun _ : S => Spec (CommRingCat.of k)) ⟶ X :=
  Sigma.desc (fun s : S => pointOfClosedPoint f s.1 (hcl s.1 s.2))

include hcl in
lemma ptMap_ι (s : S) (y : Spec (CommRingCat.of k)) :
    ptMap f S hcl (Sigma.ι (fun _ : S => Spec (CommRingCat.of k)) s y) = s.1 := by
  rw [← Scheme.Hom.comp_apply, ptMap, Sigma.ι_desc, pointOfClosedPoint_apply]

lemma pts (z : (∐ fun _ : S => Spec (CommRingCat.of k) : Scheme.{u})) :
    ∃ s y, Sigma.ι (fun _ : S => Spec (CommRingCat.of k)) s y = z := by
  refine ⟨((sigmaMk (fun _ : S => Spec (CommRingCat.of k))).symm z).1,
    ((sigmaMk (fun _ : S => Spec (CommRingCat.of k))).symm z).2, ?_⟩
  rw [← sigmaMk_mk]
  simp

lemma range_ptMap : Set.range (ptMap f S hcl) = S := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨s, y, rfl⟩ := pts S z
    rw [ptMap_ι]
    exact s.2
  · intro hx
    exact ⟨_, ptMap_ι f S hcl ⟨x, hx⟩ (IsLocalRing.closedPoint k)⟩

lemma ptMap_inj : Function.Injective (ptMap f S hcl) := by
  intro z1 z2 h
  obtain ⟨s1, y1, rfl⟩ := pts S z1
  obtain ⟨s2, y2, rfl⟩ := pts S z2
  rw [ptMap_ι, ptMap_ι] at h
  have hs : s1 = s2 := Subtype.ext h
  subst hs
  rw [Subsingleton.elim y1 y2]

lemma ptMap_closed (hS : S.Finite) : IsClosedImmersion (ptMap f S hcl) := by
  have hsurj : SurjectiveOnStalks (ptMap f S hcl) := by
    apply IsZariskiLocalAtSource.sigmaDesc
    intro s
    have := isClosedImmersion_of_comp_eq_id f _ (pointOfClosedPoint_comp f s.1 (hcl s.1 s.2))
    infer_instance
  have hemb : Topology.IsClosedEmbedding (ptMap f S hcl) := by
    apply Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    · exact (ptMap f S hcl).continuous
    · exact ptMap_inj f S hcl
    · intro T _
      have hsub : (ptMap f S hcl) '' T ⊆ S := by
        rintro _ ⟨z, _, rfl⟩
        have h := Set.mem_range_self (f := ptMap f S hcl) z
        rwa [range_ptMap] at h
      rw [← Set.biUnion_of_singleton ((ptMap f S hcl) '' T)]
      exact Set.Finite.isClosed_biUnion (hS.subset hsub) (fun x hx => hcl x (hsub hx))
  exact { isClosedEmbedding := hemb }

lemma range_inv_comp {Y W : Scheme.{u}} (e : Y ⟶ W) [IsIso e] (g : Y ⟶ X) :
    Set.range (inv e ≫ g) = Set.range g := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(inv e) z, (Scheme.Hom.comp_apply _ _ _).symm⟩
  · rintro ⟨w, rfl⟩
    refine ⟨e w, ?_⟩
    show g ((inv e) (e w)) = g w
    rw [← Scheme.Hom.comp_apply e (inv e) w, IsIso.hom_inv_id]
    rfl

end OMA.S_mo_321934.Pf

open OMA.S_mo_321934.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_321934.main := by
  intro k _ _ X C D f _ c d _ _ hS hcl
  set S := Set.range c ∩ Set.range d with hSdef
  have : Finite S := hS.to_subtype
  let R : S → CommRingCat.{_} := fun _ => CommRingCat.of k
  let i : Spec (CommRingCat.of (Π s, R s)) ⟶ X := inv (sigmaSpec R) ≫ ptMap f S hcl
  have hP : IsClosedImmersion (ptMap f S hcl) := ptMap_closed f S hcl hS
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let diag : k →+* (Π s, R s) := RingHom.pi (fun _ => RingHom.id k)
  have hφ : i ≫ f = Spec.map (CommRingCat.ofHom diag) := by
    have h1 : sigmaSpec R ≫ Spec.map (CommRingCat.ofHom diag) = ptMap f S hcl ≫ f := by
      apply Sigma.hom_ext
      intro s
      rw [ι_sigmaSpec_assoc, ← Spec.map_comp, ptMap, Sigma.ι_desc_assoc, pointOfClosedPoint_comp]
      convert Spec.map_id (CommRingCat.of k)
      ext a
      rfl
    simp only [i, Category.assoc, ← h1, IsIso.inv_hom_id_assoc]
  refine ⟨Spec (CommRingCat.of (Π s, R s)), i, inferInstance, ?_, ?_, ?_, ?_⟩
  · show IsReduced (Spec (CommRingCat.of (Π s : S, k)))
    infer_instance
  · exact range_inv_comp (sigmaSpec R) (ptMap f S hcl) |>.trans (range_ptMap f S hcl)
  · intro U
    have := IsLocallyNoetherian.component_noetherian U
    exact IsNoetherian.noetherian _
  · letI alg : Algebra k Γ(Spec (CommRingCat.of (Π s, R s)), ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (i ≫ f).appTop).hom.toAlgebra
    let e : (Π s, R s) ≃+* Γ(Spec (CommRingCat.of (Π s, R s)), ⊤) :=
      (Scheme.ΓSpecIso (CommRingCat.of (Π s, R s))).symm.commRingCatIsoToRingEquiv
    have he : ∀ a : k, e (algebraMap k (Π s : S, k) a) =
        algebraMap k Γ(Spec (CommRingCat.of (Π s, R s)), ⊤) a := by
      intro a
      change (Scheme.ΓSpecIso _).inv (diag a) =
        ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (i ≫ f).appTop) a
      rw [hφ, ← Scheme.ΓSpecIso_inv_naturality]
      rfl
    let E : (Π s : S, k) ≃ₐ[k] Γ(Spec (CommRingCat.of (Π s, R s)), ⊤) :=
      AlgEquiv.ofRingEquiv (f := e) he
    have : Fintype S := Fintype.ofFinite S
    rw [← E.toLinearEquiv.finrank_eq, Module.finrank_pi, Nat.card_eq_fintype_card]
