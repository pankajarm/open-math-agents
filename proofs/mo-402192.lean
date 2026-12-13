import OMAStatements.S_mo_402192
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct

noncomputable def OMA.S_mo_402192.toBil {A B C : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (ψ : A →+ (B →+ C)) : A →ₗ[ℤ] B →ₗ[ℤ] C :=
  LinearMap.mk₂ ℤ (fun a b => ψ a b) (by intros; simp) (by intros; simp)
    (by intros; simp) (by intros; simp)

noncomputable def OMA.S_mo_402192.adjEquiv (A B C : Type) [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] : (TensorProduct ℤ A B →+ C) ≃ (A →+ (B →+ C)) where
  toFun φ := AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => φ (a ⊗ₜ[ℤ] b))
      (by intros; simp [TensorProduct.tmul_add]))
      (by intros; ext; simp [TensorProduct.add_tmul])
  invFun ψ := (TensorProduct.lift (OMA.S_mo_402192.toBil ψ)).toAddMonoidHom
  left_inv φ := by
    ext z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [OMA.S_mo_402192.toBil]
    | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
  right_inv ψ := by
    ext a b
    simp [OMA.S_mo_402192.toBil]

theorem OMA.solution : type_of% @OMA.S_mo_402192.main := by
  intro A B C _ _ _
  exact ⟨OMA.S_mo_402192.adjEquiv A B C, fun φ a b => rfl⟩
