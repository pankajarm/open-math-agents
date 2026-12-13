import OMAStatements.S_mo_383817
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_383817.main := by
  intro R A E _ _ _ _ _ _ _ _
  obtain ⟨s, hs⟩ := Module.projective_def'.1 (inferInstance : Module.Projective A E)
  let L : E → A →ₗ[R] E ⊗[A] KaehlerDifferential R A := fun e =>
    ((TensorProduct.mk A E (KaehlerDifferential R A) e).restrictScalars R) ∘ₗ
      (KaehlerDifferential.D R A).toLinearMap
  have hL : ∀ e b, L e b = e ⊗ₜ[A] KaehlerDifferential.D R A b := fun e b => rfl
  refine ⟨Finsupp.lsum R L ∘ₗ s.restrictScalars R, fun a e => ?_⟩
  have hx : ∀ x, (Finsupp.lsum R L ∘ₗ s.restrictScalars R) x =
      (s x).sum (fun e b => e ⊗ₜ[A] KaehlerDifferential.D R A b) := by
    intro x
    rfl
  rw [hx, hx, map_smul]
  have hkey : ∀ (i : E) (c : A), i ⊗ₜ[A] KaehlerDifferential.D R A (a • c) =
      a • (i ⊗ₜ[A] KaehlerDifferential.D R A c) + (c • i) ⊗ₜ[A] KaehlerDifferential.D R A a := by
    intro i c
    rw [smul_eq_mul, Derivation.leibniz, TensorProduct.tmul_add, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul]
  have he : (s e).sum (fun i c => c • i) = e := by
    have := LinearMap.congr_fun hs e
    rw [LinearMap.comp_apply, Finsupp.linearCombination_apply] at this
    exact this
  rw [Finsupp.sum_smul_index' (fun i => by rw [map_zero, TensorProduct.tmul_zero])]
  simp_rw [hkey]
  rw [Finsupp.sum_add, Finsupp.smul_sum]
  congr 1
  conv_rhs => rw [← he]
  rw [Finsupp.sum, Finsupp.sum, TensorProduct.sum_tmul]
