import OMAStatements.S_mo_212092
import Mathlib
-- Credit: @pankajarm

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace OMA.X212092

lemma quot_sub_iff {R F : Type} [CommRing R] [AddCommGroup F] [Module R F]
    (S : Submodule R F) : Subsingleton (F ⧸ S) ↔ S = ⊤ := by
  constructor
  · intro h
    rw [eq_top_iff]
    intro x _
    have : S.mkQ x = S.mkQ 0 := Subsingleton.elim _ _
    simpa using (Submodule.Quotient.eq S).mp this
  · rintro rfl
    exact inferInstance

lemma closed_support {A N : Type} [CommRing A] [AddCommGroup N] [Module A N]
    [Module.Finite A N] : IsClosed (Module.support A N) := by
  rw [Module.support_eq_zeroLocus]
  exact PrimeSpectrum.isClosed_zeroLocus _

lemma bij_of_surj {R F : Type} [CommRing R] [IsNoetherianRing R] [AddCommGroup F] [Module R F]
    [Module.Finite R F] (b g : (Fin 2 → R) →ₗ[R] F) (hb : Function.Injective b)
    (hg : Function.Surjective g) : Nonempty ((Fin 2 → R) ≃ₗ[R] F) :=
  ⟨LinearEquiv.ofBijective g (OrzechProperty.bijective_of_surjective_of_injective b g hb hg)⟩

end OMA.X212092

open OMA.X212092 in
theorem OMA.solution : type_of% @OMA.S_mo_212092.main := by
  intro Y T M p q _ _ _ _ R F _ _ _ _ _ _ I U A N _ _ _ _ ρ g hinj hcont hchart hres free good
  -- key equivalence on a chart
  have key : ∀ i (y : U i), ρ i y ∉ Module.support (A i) (N i) ↔
      LinearMap.range (g i y) = ⊤ := by
    intro i y
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton,
      ← quot_sub_iff]
    obtain ⟨e⟩ := hres i y
    rw [e.subsingleton_congr]
    exact IsLocalRing.subsingleton_tensorProduct
  have hfree : free = ⋃ i, Subtype.val '' (ρ i ⁻¹' (Module.support (A i) (N i))ᶜ) := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_preimage, Set.mem_compl_iff]
    constructor
    · rintro ⟨e⟩
      obtain ⟨i, h, hi⟩ := hchart y e.toLinearMap
      refine ⟨i, ⟨y, h⟩, ?_, rfl⟩
      rw [key, hi]
      exact LinearMap.range_eq_top.mpr e.surjective
    · rintro ⟨i, y', hy', rfl⟩
      obtain ⟨b, hb⟩ := hinj y'.val
      exact bij_of_surj b (g i y') hb (LinearMap.range_eq_top.mp ((key i y').mp hy'))
  have hfo : IsOpen free := by
    rw [hfree]
    refine isOpen_iUnion fun i => ?_
    exact (U i).isOpen.isOpenMap_subtype_val _
      ((closed_support.isOpen_compl).preimage (hcont i))
  have hgood : good = (p '' freeᶜ)ᶜ := by
    ext t
    simp only [good, Set.mem_compl_iff, Set.mem_image, not_exists, not_and]
    constructor
    · intro h y hy hpy; exact hy (h y hpy)
    · intro h y hpy; by_contra hy; exact h y hy hpy
  have hgo : IsOpen good := by
    rw [hgood]
    exact (p.isClosedMap _ hfo.isClosed_compl).isOpen_compl
  refine ⟨hfo, hgo, ⟨q '' good, q.isOpenMap _ hgo⟩, fun m => ?_⟩
  simp only [TopologicalSpace.Opens.mem_mk, Set.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, rfl, ht⟩
  · rintro ⟨t, rfl, ht⟩; exact ⟨t, ht, rfl⟩
