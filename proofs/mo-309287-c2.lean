import OMAStatements.S_mo_309287_c2
import Mathlib.Tactic

namespace WF309287

open TensorProduct CategoryTheory OMA.S_mo_309287_c2

universe u

lemma p_of_q (R S M N : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (h : QIsLinear R S M) : PIsLinear R S M N := by
  intro s u
  ext v
  have h1 := h s v
  simp only [q, actHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    LinearMap.mulLeft_apply] at h1
  simp only [p, actSource, actTarget, actHom, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.comp_apply, LinearMap.mulLeft_apply]
  rw [h1]

lemma q_of_p (R S M : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M]
    (h : PIsLinear R S M (S ⊗[R] M)) : QIsLinear R S M := by
  intro s v
  have h1 := congrArg (fun w => w v) (h s LinearMap.id)
  simp only [p, actSource, actTarget, actHom, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.id_apply] at h1
  simp only [q, actHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    LinearMap.mulLeft_apply]
  exact h1.symm

lemma clause1 (R S M N : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    PIsLinear R S M N ↔ ∀ f : S ⊗[R] M →ₗ[R] N, ∀ x ∈ D R S M, f x = 0 := by
  constructor
  · intro h f x hx
    induction hx using Submodule.span_induction generalizing f with
    | mem x hx =>
      obtain ⟨s, v, rfl⟩ := hx
      have h1 := congrArg (fun w => w v) (h s f)
      simp only [p, actSource, actTarget, actHom, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.comp_apply, LinearMap.mulLeft_apply, smul_tmul', smul_eq_mul, mul_one] at h1
      rw [map_sub, h1, sub_self]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx f, hy f, add_zero]
    | smul t x _ hx => exact hx (actSource t f)
  · intro h s u
    ext v
    have h1 := h u (s ⊗ₜ[R] v 1 - 1 ⊗ₜ[R] v s) (Submodule.subset_span ⟨s, v, rfl⟩)
    rw [map_sub, sub_eq_zero] at h1
    simp only [p, actSource, actTarget, actHom, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply, LinearMap.mulLeft_apply, smul_tmul', smul_eq_mul, mul_one]
    exact h1

lemma clause3 (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    (∀ (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N],
        PIsLinear R S M N) ↔ Epi (CommRingCat.ofHom (algebraMap R S)) := by
  rw [CommRingCat.epi_iff_epi, Algebra.isEpi_iff_forall_one_tmul_eq]
  constructor
  · intro h s
    have h1 := q_of_p R S S (h S (S ⊗[R] S)) s LinearMap.id
    simp only [q, actHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.id_apply, smul_tmul', smul_eq_mul, mul_one] at h1
    exact h1
  · intro h M N _ _ _ _
    apply p_of_q
    intro s v
    have h1 := congrArg (TensorProduct.map (LinearMap.id : S →ₗ[R] S) v) (h s)
    simp only [TensorProduct.map_tmul, LinearMap.id_apply] at h1
    simp only [q, actHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, smul_tmul', smul_eq_mul, mul_one]
    exact h1

lemma clause4 : ¬ PIsLinear ℤ (ℤ × ℤ) ℤ ℤ := by
  intro h
  have h1 := congrArg (fun w => w (LinearMap.fst ℤ ℤ ℤ))
    (h (0, 1) (TensorProduct.lift ((LinearMap.mul ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ))))
  simp [p, actSource, actTarget, actHom, smul_tmul'] at h1

end WF309287

theorem OMA.solution : type_of% @OMA.S_mo_309287_c2.main := by
  refine ⟨fun R S _ _ _ => ⟨fun M N _ _ _ _ => WF309287.clause1 R S M N, fun M _ _ => ?_,
    WF309287.clause3 R S⟩, WF309287.clause4⟩
  exact ⟨fun h => WF309287.q_of_p R S M (h _), fun h N _ _ => WF309287.p_of_q R S M N h⟩
