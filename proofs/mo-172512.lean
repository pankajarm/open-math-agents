import OMAStatements.S_mo_172512
import Mathlib

open LinearMap in
open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_172512.main := by
  intro R _ _ m n _ A
  intro U V f g B M N Q
  have hB : range B = range (TensorProduct.map (range f).subtype (LinearMap.id : V →ₗ[R] V)) ⊔
      range (TensorProduct.map (LinearMap.id : U →ₗ[R] U) (range g).subtype) := by
    simp only [B, range_coprod]
    rw [LinearMap.rTensor_range, LinearMap.lTensor_range]
    rfl
  let e : M ⊗[R] N ≃ₗ[R] Q :=
    (TensorProduct.quotientTensorQuotientEquiv (range f) (range g)).trans
      (Submodule.quotEquivOfEq _ _ hB.symm)
  have h1 : Module.annihilator R Q = Module.annihilator R (M ⊗[R] N) := e.annihilator_eq.symm
  refine ⟨h1, ?_, ?_⟩
  · rw [h1]
    apply sup_le
    · intro r hr
      rw [Module.mem_annihilator] at hr ⊢
      intro x
      induction x with
      | zero => simp
      | tmul a b => rw [TensorProduct.smul_tmul', hr, TensorProduct.zero_tmul]
      | add x y hx hy => rw [smul_add, hx, hy, add_zero]
    · intro r hr
      rw [Module.mem_annihilator] at hr ⊢
      intro x
      induction x with
      | zero => simp
      | tmul a b => rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul, hr, TensorProduct.tmul_zero]
      | add x y hx hy => rw [smul_add, hx, hy, add_zero]
  · rintro ⟨q, hq⟩
    rw [h1]
    apply le_antisymm
    · let p : M ⊗[R] N →ₗ[R] M := (TensorProduct.rid R M).toLinearMap ∘ₗ q.lTensor M
      have hp : Function.Surjective p :=
        (TensorProduct.rid R M).surjective.comp (LinearMap.lTensor_surjective M hq)
      exact p.annihilator_le_of_surjective hp
    · intro r hr
      rw [Module.mem_annihilator] at hr ⊢
      intro x
      induction x with
      | zero => simp
      | tmul a b => rw [TensorProduct.smul_tmul', hr, TensorProduct.zero_tmul]
      | add x y hx hy => rw [smul_add, hx, hy, add_zero]
