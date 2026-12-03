import OMAStatements.S_mo_123348
import Mathlib

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_123348.main) := by
  intro H
  let I : Ideal ℂ[X] := Ideal.span {X}
  have hI : I.IsPrime := (Ideal.span_singleton_prime X_ne_zero).2 prime_X
  let f : ℂ[X] →ₗ[ℂ[X]] ℂ[X] := LinearMap.mulRight ℂ[X] X
  let g : ℂ[X] →ₗ[ℂ[X]] ℂ[X] ⧸ I := Submodule.mkQ I
  have hinj : Function.Injective f := by
    intro a b hab
    simpa [f] using hab
  have hex : Function.Exact f g := by
    intro y
    simp only [g, f, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change y ∈ Ideal.span {X} ↔ _
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨c, rfl⟩; exact ⟨c, mul_comm _ _⟩
    · rintro ⟨c, rfl⟩; exact ⟨c, mul_comm _ _⟩
  have hsurj : Function.Surjective g := Submodule.mkQ_surjective I
  have key := H ℂ ℂ[X] I ℂ[X] ℂ[X] (ℂ[X] ⧸ I) f g hinj hex hsurj
  have hne : (1 : ℂ[X] ⧸ I) ≠ 0 := by
    intro h
    have : (1 : ℂ[X]) ∈ I := (Submodule.Quotient.mk_eq_zero I).1 h
    rw [Ideal.mem_span_singleton] at this
    exact not_isUnit_X (isUnit_of_dvd_one this)
  have h1 : f.rTensor (ℂ[X] ⧸ I) ((1 : ℂ[X]) ⊗ₜ[ℂ[X]] (1 : ℂ[X] ⧸ I)) = 0 := by
    rw [LinearMap.rTensor_tmul]
    have : f 1 = (X : ℂ[X]) • (1 : ℂ[X]) := by simp [f]
    rw [this, TensorProduct.smul_tmul]
    have : (X : ℂ[X]) • (1 : ℂ[X] ⧸ I) = 0 := by
      change (X : ℂ[X]) • (Submodule.Quotient.mk (1 : ℂ[X]) : ℂ[X] ⧸ I) = 0
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_one]
      exact Ideal.subset_span rfl
    rw [this, TensorProduct.tmul_zero]
  have h2 := key (h1.trans (map_zero _).symm)
  have h3 := congrArg (TensorProduct.lid ℂ[X] (ℂ[X] ⧸ I)) h2
  simp at h3
