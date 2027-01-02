import OMAStatements.S_mo_330105_c2
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map

open OMA.S_mo_330105_c2
open scoped TensorProduct

namespace AffineCyclic

variable {k A B : Type} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

private lemma hhClass_injective (k A : Type) [CommRing k] [CommRing A] [Algebra k A] :
    Function.Injective (Submodule.Quotient.mk (p := commutators k A)) := by
  have hz : commutators k A ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, b, rfl⟩
    rw [mul_comm a b, sub_self]
    exact Submodule.zero_mem _
  intro x y h
  exact sub_eq_zero.mp ((Submodule.mem_bot k).mp (hz ((Submodule.Quotient.eq _).mp h)))

private lemma hhSurj (f : A →ₐ[k] B) (h : Function.Surjective (hhZero f)) :
    Function.Surjective f := by
  intro b
  obtain ⟨x, hx⟩ := h (Submodule.Quotient.mk b)
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨a, hhClass_injective k B hx⟩

private lemma hhBij (f : A →ₐ[k] B) : Function.Bijective (hhZero f) ↔ Function.Bijective f := by
  constructor
  · intro h
    refine ⟨?_, hhSurj f h.2⟩
    intro a b hab
    apply hhClass_injective k A
    apply h.1
    exact congrArg (Submodule.Quotient.mk (p := commutators k B)) hab
  · intro h
    constructor
    · intro x y hxy
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      have he : f a = f b := hhClass_injective k B hxy
      rw [h.1 he]
    · intro y
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      obtain ⟨a, rfl⟩ := h.2 b
      exact ⟨Submodule.Quotient.mk a, rfl⟩

private lemma pointsBij (f : A →ₐ[k] B) : Function.Bijective f ↔
    ∀ (R : Type) [CommRing R] [Algebra k R], Function.Bijective (onPoints f R) := by
  constructor
  · intro h R _ _
    let e := AlgEquiv.ofBijective f h
    refine Function.bijective_iff_has_inverse.mpr ⟨onPoints e.symm.toAlgHom R, ?_, ?_⟩
    · intro p
      apply AlgHom.ext
      intro b
      change p (e (e.symm b)) = p b
      rw [e.apply_symm_apply]
    · intro p
      apply AlgHom.ext
      intro a
      change p (e.symm (e a)) = p a
      rw [e.symm_apply_apply]
  · intro h
    obtain ⟨g, hg⟩ := (h A).2 (AlgHom.id k A)
    have hl : Function.LeftInverse g f := fun a => DFunLike.congr_fun hg a
    have hr : f.comp g = AlgHom.id k B := by
      apply (h B).1
      apply AlgHom.ext
      intro a
      change f (g (f a)) = f a
      rw [hl a]
    exact Function.bijective_iff_has_inverse.mpr ⟨g, hl, fun b => DFunLike.congr_fun hr b⟩

private lemma hcSurj (f : A →ₐ[k] B) (h : Function.Surjective f) :
    Function.Surjective (hcOne f) := by
  intro y
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have ht : ∃ s : A ⊗[k] A, TensorProduct.map f.toLinearMap f.toLinearMap s = t := by
    refine t.induction_on ⟨0, map_zero _⟩ ?_ ?_
    · intro x y
      obtain ⟨a, rfl⟩ := h x
      obtain ⟨b, rfl⟩ := h y
      exact ⟨a ⊗ₜ[k] b, rfl⟩
    · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a + b, map_add _ a b⟩
  obtain ⟨s, rfl⟩ := ht
  exact ⟨Submodule.Quotient.mk s, rfl⟩

private lemma hcLeft (f : A →ₐ[k] B) (g : B →ₐ[k] A) (h : Function.LeftInverse g f) :
    Function.LeftInverse (hcOne g) (hcOne f) := by
  intro x
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have ht : TensorProduct.map g.toLinearMap g.toLinearMap
      (TensorProduct.map f.toLinearMap f.toLinearMap t) = t := by
    refine t.induction_on ?_ ?_ ?_
    · rw [map_zero, map_zero]
    · intro a b
      simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, h a, h b]
    · intro a b ha hb
      rw [map_add, map_add, ha, hb]
  exact congrArg (Submodule.Quotient.mk (p := cyclicBoundaries k A)) ht

end AffineCyclic

open AffineCyclic

theorem OMA.solution : type_of% @OMA.S_mo_330105_c2.main := by
  intro k A B _ _ _ _ _ f
  refine ⟨(hhBij f).trans (pointsBij f), ?_, fun h => hcSurj f (hhSurj f h)⟩
  intro h
  have hf := (hhBij f).mp h
  let e := AlgEquiv.ofBijective f hf
  exact ⟨(hcLeft f e.symm.toAlgHom e.symm_apply_apply).injective, hcSurj f hf.2⟩
