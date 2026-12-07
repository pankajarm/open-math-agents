import OMAStatements.S_mo_286954
import Mathlib

namespace OMA.W280

theorem localHom_of_residue_surj {k A B : Type*} [Field k] [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] (α : k →+* A) (β : k →+* B) (φ : A →+* B)
    (hc : ∀ c, φ (α c) = β c)
    (hs : ∀ b : B, ∃ c : k, b - β c ∈ IsLocalRing.maximalIdeal B) : IsLocalHom φ := by
  refine ⟨fun a ha => ?_⟩
  by_contra hna
  have hma : a ∈ IsLocalRing.maximalIdeal A := (IsLocalRing.mem_maximalIdeal _).mpr hna
  obtain ⟨c, hc'⟩ := hs (φ a)
  by_cases h0 : c = 0
  · subst h0
    rw [map_zero, sub_zero, IsLocalRing.mem_maximalIdeal] at hc'
    exact hc' ha
  · have hu : IsUnit (a - α c) := by
      by_contra h
      have h1 : a - α c ∈ IsLocalRing.maximalIdeal A := (IsLocalRing.mem_maximalIdeal _).mpr h
      have h2 : α c ∈ IsLocalRing.maximalIdeal A := by
        have := Ideal.sub_mem _ hma h1
        simpa using this
      rw [IsLocalRing.mem_maximalIdeal] at h2
      exact h2 ((Ne.isUnit h0).map α)
    have hu' := hu.map φ
    rw [map_sub, hc] at hu'
    rw [IsLocalRing.mem_maximalIdeal] at hc'
    exact hc' hu'

end OMA.W280

open AlgebraicGeometry CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_286954.main := by
  intro k _ _ X Y MX MY f overK x
  -- residue field surjectivity on X at x
  set z := MX.inclusion.base x with hz
  have hzc : IsClosed ({z} : Set MX.ambient) := by
    have : z ∈ Set.range MX.inclusion.base := ⟨x, rfl⟩
    rw [MX.image] at this
    exact this
  have := isClosed_singleton_iff_isClosedImmersion.mp hzc
  have := MX.locallyFiniteType
  have hfin : IsFinite (MX.ambient.fromSpecResidueField z ≫ MX.base) :=
    (isFinite_iff_locallyOfFiniteType_of_jacobsonSpace).mpr inferInstance
  set γ := Spec.preimage (MX.ambient.fromSpecStalk z ≫ MX.base) with hγ
  have hfin' : (γ ≫ MX.ambient.residue z).hom.Finite := by
    rw [← Spec.map_preimage (MX.ambient.fromSpecResidueField z ≫ MX.base), IsFinite.SpecMap_iff] at hfin
    have heq : γ ≫ MX.ambient.residue z =
        Spec.preimage (MX.ambient.fromSpecResidueField z ≫ MX.base) := by
      rw [Scheme.fromSpecResidueField, Category.assoc, Spec.preimage_comp, Spec.preimage_map]
    rw [heq]
    exact hfin
  have hbij := IsAlgClosed.ringHom_bijective_of_isIntegral _ hfin'.to_isIntegral
  have hsZ : ∀ c' : MX.ambient.presheaf.stalk z, ∃ c : k,
      c' - γ c ∈ IsLocalRing.maximalIdeal (MX.ambient.presheaf.stalk z) := by
    intro c'
    obtain ⟨c, hc⟩ := hbij.2 (MX.ambient.residue z c')
    refine ⟨c, ?_⟩
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact hc.symm
  have hiso := MX.stalkIso x
  have hsurj : Function.Surjective (MX.inclusion.stalkMap x) :=
    (ConcreteCategory.bijective_of_isIso (MX.inclusion.stalkMap x)).2
  have hsX : ∀ b : X.presheaf.stalk x, ∃ c : k,
      b - MX.scalars x c ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
    intro b
    obtain ⟨c', rfl⟩ := hsurj b
    obtain ⟨c, hc⟩ := hsZ c'
    refine ⟨c, ?_⟩
    have := (IsLocalRing.local_hom_TFAE (MX.inclusion.stalkMap x).hom).out 0 2
    have hloc := (this.mp inferInstance)
    have hm := hloc (Ideal.mem_map_of_mem _ hc)
    simpa [OMA.S_mo_286954.ClosedModel.scalars, γ, map_sub] using hm
  exact OMA.W280.localHom_of_residue_surj (MY.scalars (f.hom.base x)).hom (MX.scalars x).hom
    (f.hom.stalkMap x).hom (fun c => by rw [← overK x]; rfl) hsX
