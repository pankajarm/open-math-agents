import OMAStatements.S_mo_515604_c2
import Mathlib

namespace P1Aug
open OMA.S_mo_515604_c2 Polynomial TensorProduct

/-- `K` is divisible by every power of `x`. -/
theorem divisible (n : ℕ) (z : K) : ∃ w : K, z = (X ^ n : ℚ[X]) • w := by
  refine ⟨IsLocalization.Away.invSelf (X : ℚ[X]) ^ n * z, ?_⟩
  rw [Algebra.smul_def, ← mul_assoc, map_pow, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, one_mul]

/-- Every element of `K` is multiplied into `k` by a power of `x`. -/
theorem torsion (z : K) : ∃ (n : ℕ) (a : ℚ[X]), (X ^ n : ℚ[X]) • z = algebraMap ℚ[X] K a := by
  obtain ⟨n, a, h⟩ := IsLocalization.Away.surj (X : ℚ[X]) z
  exact ⟨n, a, by rw [Algebra.smul_def, map_pow, mul_comm, h]⟩

theorem hom_zero (φ : K →ₗ[ℚ[X]] ℚ[X]) : φ = 0 := by
  ext1 z
  rw [LinearMap.zero_apply]
  ext d
  obtain ⟨w, hw⟩ := divisible (d + 1) z
  have h : (X : ℚ[X]) ^ (d + 1) ∣ φ z := ⟨φ w, by rw [hw, map_smul, smul_eq_mul]⟩
  rw [X_pow_dvd_iff.mp h d (Nat.lt_succ_self d), coeff_zero]

theorem tensor_zero (u v : N) : u ⊗ₜ[ℚ[X]] v = 0 := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  obtain ⟨n, a, h⟩ := torsion z
  obtain ⟨w', rfl⟩ := divisible n w
  rw [Submodule.Quotient.mk_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
    ← Submodule.Quotient.mk_smul, h]
  have : (Submodule.Quotient.mk (algebraMap ℚ[X] K a) : N) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, rfl⟩
  rw [this, TensorProduct.zero_tmul]

end P1Aug

open P1Aug OMA.S_mo_515604_c2 Polynomial TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_515604_c2.main := by
  refine ⟨IsLocalization.flat K (Submonoid.powers (X : ℚ[X])), ?_, hom_zero, ?_, ?_⟩
  · exact IsLocalization.injective K (powers_le_nonZeroDivisors_of_noZeroDivisors X_ne_zero)
  · rintro ⟨r, hr⟩
    have h := LinearMap.congr_fun hr 1
    rw [hom_zero r, LinearMap.zero_comp, LinearMap.zero_apply, LinearMap.id_apply] at h
    exact zero_ne_one h
  · refine subsingleton_of_forall_eq 0 fun t => ?_
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul u v => exact tensor_zero u v
    | add a b ha hb => rw [ha, hb, add_zero]
