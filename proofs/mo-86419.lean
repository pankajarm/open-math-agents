import OMAStatements.S_mo_86419
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct

theorem OMA.S_mo_86419.evalSol (V W : Type*) [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] :
    ∃ E : (SymmetricAlgebra ℝ (V →ₗ[ℝ] ℝ) ⊗[ℝ] W) →ₗ[ℝ] (V → W),
      ∀ (i : ℕ) (x : Fin i → V →ₗ[ℝ] ℝ) (ω : W) (a : V),
        E ((∏ k, SymmetricAlgebra.ι ℝ _ (x k)) ⊗ₜ[ℝ] ω) a = (∏ k, x k a) • ω := by
  let ev : (V →ₗ[ℝ] ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun f a => f a
      map_add' := fun f g => by ext; simp
      map_smul' := fun c f => by ext; simp }
  let A := SymmetricAlgebra.lift ev
  let B : (V → ℝ) →ₗ[ℝ] W →ₗ[ℝ] (V → W) :=
    LinearMap.mk₂ ℝ (fun φ ω a => φ a • ω)
      (fun φ ψ ω => by ext; simp [add_smul])
      (fun c φ ω => by ext; simp [mul_smul])
      (fun φ ω η => by ext; simp [smul_add])
      (fun c φ ω => by ext; simp [smul_comm c])
  refine ⟨TensorProduct.lift (B ∘ₗ A.toLinearMap), fun i x ω a => ?_⟩
  simp only [TensorProduct.lift.tmul, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply, map_prod, A, SymmetricAlgebra.lift_ι_apply, B,
    LinearMap.mk₂_apply, Finset.prod_apply]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_86419.main := fun V W _ _ _ _ =>
  OMA.S_mo_86419.evalSol V W
