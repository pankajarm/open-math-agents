import OMAStatements.S_mo_17122
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct

namespace OMA.X199w4D

open OMA.S_mo_17122 TensorProduct

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

noncomputable def hh (s : B →ₗ[A] A) : B ⊗[A] B →ₗ[A] B :=
  (TensorProduct.lid A B).toLinearMap ∘ₗ LinearMap.rTensor B s

noncomputable def kk (s : B →ₗ[A] A) : (B ⊗[A] B) ⊗[A] B →ₗ[A] B ⊗[A] B :=
  (TensorProduct.lid A (B ⊗[A] B)).toLinearMap ∘ₗ LinearMap.rTensor (B ⊗[A] B) s ∘ₗ
    (TensorProduct.assoc A B B B).toLinearMap

theorem hh_tmul (s : B →ₗ[A] A) (b1 b2 : B) : hh s (b1 ⊗ₜ b2) = s b1 • b2 := by
  simp [hh]

theorem kk_tmul (s : B →ₗ[A] A) (c1 c2 c3 : B) :
    kk s ((c1 ⊗ₜ c2) ⊗ₜ c3) = s c1 • (c2 ⊗ₜ c3) := by
  simp [kk]

theorem d0_apply (b : B) : d0 A B b = (1 : B) ⊗ₜ[A] b - b ⊗ₜ[A] (1 : B) := rfl

theorem d1_tmul (b1 b2 : B) : d1 A B (b1 ⊗ₜ b2) =
    ((1 : B) ⊗ₜ[A] b1) ⊗ₜ[A] b2 - (b1 ⊗ₜ[A] (1 : B)) ⊗ₜ[A] b2 +
              (b1 ⊗ₜ[A] b2) ⊗ₜ[A] (1 : B) := by
  simp [d1]

theorem homotopy (s : B →ₗ[A] A) (hs : s 1 = 1) (x : B ⊗[A] B) :
    kk s (d1 A B x) + d0 A B (hh s x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b1 b2 =>
    rw [d1_tmul, map_add, map_sub, kk_tmul, kk_tmul, kk_tmul, hh_tmul, map_smul, d0_apply, hs,
      one_smul]
    rw [smul_sub, smul_tmul', smul_tmul']
    abel
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add]
    conv_rhs => rw [← hx, ← hy]
    abel

theorem d1_d0 (b : B) : d1 A B (d0 A B b) = 0 := by
  rw [d0_apply, map_sub, d1_tmul, d1_tmul]
  abel

theorem retract (s : B →ₗ[A] A) (hs : s 1 = 1) (a : A) : s (Algebra.linearMap A B a) = a := by
  rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, map_smul, hs, smul_eq_mul, mul_one]

theorem result (s : B →ₗ[A] A) (hs : s 1 = 1) :
      Function.Injective (Algebra.linearMap A B) ∧
      LinearMap.ker (d0 A B) = LinearMap.range (Algebra.linearMap A B) ∧
      LinearMap.ker (d1 A B) = LinearMap.range (d0 A B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    rw [← retract s hs a, ← retract s hs b, hab]
  · ext b
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hb
      refine ⟨s b, ?_⟩
      have h1 : hh s ((1 : B) ⊗ₜ[A] b) = hh s (b ⊗ₜ[A] (1 : B)) := by
        rw [d0_apply, sub_eq_zero] at hb
        rw [hb]
      rw [hh_tmul, hh_tmul, hs, one_smul] at h1
      rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
      exact h1.symm
    · rintro ⟨a, rfl⟩
      rw [d0_apply, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, tmul_smul,
        smul_tmul', sub_self]
  · ext x
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hx
      refine ⟨hh s x, ?_⟩
      have := homotopy s hs x
      rw [hx, map_zero, zero_add] at this
      exact this
    · rintro ⟨b, rfl⟩
      exact d1_d0 b

end OMA.X199w4D

theorem OMA.solution : type_of% @OMA.S_mo_17122.main := by
  intro A B _ _ _ s hs
  exact OMA.X199w4D.result s hs
