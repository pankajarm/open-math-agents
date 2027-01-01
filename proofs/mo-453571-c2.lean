import OMAStatements.S_mo_453571_c2
import Mathlib

namespace W0_453571

open OMA.S_mo_453571_c2 Polynomial

lemma cob {R A M : Type} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module A M]
    [Module R M] [IsScalarTower R A M] (f : Derivation R A M) (g : Derivation R A A) (a b : A) :
    cobound (fun x => f (g x)) a b = -(g a • f b + g b • f a) := by
  unfold cobound
  simp only
  rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, Derivation.leibniz, Derivation.leibniz]
  abel

lemma iff_part {R A M : Type} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module A M]
    [Module R M] [IsScalarTower R A M] (f : Derivation R A M) (g : Derivation R A A) :
    (∃ D : Derivation R A M, ∀ x, D x = f (g x)) ↔ ∀ a b : A, g a • f b + g b • f a = 0 := by
  constructor
  · rintro ⟨D, hD⟩ a b
    have h1 := cob f g a b
    have h2 : cobound (fun x => f (g x)) a b = 0 := by
      unfold cobound
      simp only [← hD]
      rw [Derivation.leibniz]; abel
    rw [h2] at h1
    exact neg_eq_zero.mp h1.symm
  · intro h
    refine ⟨Derivation.mk' ((f : A →ₗ[R] M) ∘ₗ (g : A →ₗ[R] A)) ?_, fun x => rfl⟩
    intro a b
    have h1 := cob f g a b
    rw [h a b, neg_zero] at h1
    unfold cobound at h1
    simp only [LinearMap.coe_comp, Function.comp_apply, Derivation.coeFn_coe]
    have : f (g (a * b)) = a • f (g b) + b • f (g a) := by
      simp only at h1
      rw [sub_add_eq_add_sub, sub_eq_zero] at h1
      exact h1.symm
    rw [this]

lemma second_deriv : ¬ ∃ D : Derivation ℚ ℚ[X] ℚ[X], ∀ p, D p = derivative (derivative p) := by
  rintro ⟨D, hD⟩
  have h1 := D.leibniz X X
  rw [hD, hD X] at h1
  simp only [derivative_mul, derivative_X, one_mul, mul_one, derivative_add, derivative_one,
    add_zero, smul_zero] at h1
  have h2 := congrArg (fun p : ℚ[X] => p.eval 0) h1
  norm_num at h2

end W0_453571

open W0_453571 in
theorem OMA.solution : type_of% @OMA.S_mo_453571_c2.main :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ f g a b => cob f g a b, fun _ _ _ _ _ _ _ _ _ _ f g => iff_part f g,
    second_deriv⟩
