import OMAStatements.S_mo_296699_c2
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.LinearAlgebra.Pi

open OMA.S_mo_296699_c2

theorem OMA.solution : type_of% @OMA.S_mo_296699_c2.main := by
  intro k K _ _ _ _ _ ℓ _ M _ _ r ρ equiv
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k K
  constructor
  · intro a
    exact σ.apply_symm_apply a
  · let act (g : K ≃ₐ[k] K) : towerLimit r →ₗ[ℤ_[ℓ]] towerLimit r :=
      { toFun := fun x => ⟨fun n => ρ n g (x.val n), by
          intro n
          exact (equiv n g (x.val (n+1))).trans (congrArg (ρ n g) (x.property n))⟩
        map_add' := fun x y => Subtype.ext (funext fun n => map_add (ρ n g) (x.val n) (y.val n))
        map_smul' := fun a x => Subtype.ext (funext fun n => map_smul (ρ n g) a (x.val n)) }
    have pair (g h : K ≃ₐ[k] K) (e : g * h = 1) (x : towerLimit r) :
        act g (act h x) = x := by
      apply Subtype.ext
      funext n
      change (ρ n g * ρ n h) (x.val n) = x.val n
      rw [← map_mul, e, map_one]
      rfl
    let F : towerLimit r ≃ₗ[ℤ_[ℓ]] towerLimit r :=
      { toLinearMap := act σ⁻¹
        invFun := act σ
        left_inv := pair σ σ⁻¹ (mul_inv_cancel σ)
        right_inv := pair σ⁻¹ σ (inv_mul_cancel σ) }
    refine ⟨F, ⟨fun _ _ => rfl, fun _ _ => rfl, ?_⟩, ?_⟩
    · intro a x
      rw [← map_smul, ← F.map_zero, F.injective.eq_iff, F.map_zero]
    · intro F' h
      apply LinearEquiv.ext
      intro x
      exact Subtype.ext (funext fun n => h.1 x n)
