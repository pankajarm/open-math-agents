import OMAStatements.S_mo_443284
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct

theorem x5_all : ∀ (k A₁ A₂ : Type) [Field k] [Ring A₁] [Algebra k A₁] [Nontrivial A₁]
      [Ring A₂] [Algebra k A₂] [Nontrivial A₂],
      ∃ Φ : ((A₁ ≃ₐ[k] A₁) × (A₂ ≃ₐ[k] A₂)) →* ((A₁ ⊗[k] A₂) ≃ₐ[k] (A₁ ⊗[k] A₂)),
        Function.Injective Φ ∧
        ∀ (φ₁ : A₁ ≃ₐ[k] A₁) (φ₂ : A₂ ≃ₐ[k] A₂),
          Φ (φ₁, φ₂) = Algebra.TensorProduct.congr φ₁ φ₂ := by
  intro k A₁ A₂ _ _ _ _ _ _ _
  let Φ : ((A₁ ≃ₐ[k] A₁) × (A₂ ≃ₐ[k] A₂)) →* ((A₁ ⊗[k] A₂) ≃ₐ[k] (A₁ ⊗[k] A₂)) :=
    { toFun := fun φ => Algebra.TensorProduct.congr φ.1 φ.2
      map_one' := Algebra.TensorProduct.congr_refl
      map_mul' := fun a b => by
        show Algebra.TensorProduct.congr (b.1.trans a.1) (b.2.trans a.2) =
          (Algebra.TensorProduct.congr b.1 b.2).trans (Algebra.TensorProduct.congr a.1 a.2)
        exact Algebra.TensorProduct.congr_trans _ _ _ _ }
  refine ⟨Φ, ?_, fun _ _ => rfl⟩
  rw [injective_iff_map_eq_one]
  rintro ⟨φ₁, φ₂⟩ h
  have h' : Algebra.TensorProduct.congr φ₁ φ₂ = AlgEquiv.refl := h
  have hl : Function.Injective
      (Algebra.TensorProduct.includeLeft : A₁ →ₐ[k] A₁ ⊗[k] A₂) :=
    Algebra.TensorProduct.includeLeft_injective (algebraMap k A₂).injective
  have hr : Function.Injective
      (Algebra.TensorProduct.includeRight : A₂ →ₐ[k] A₁ ⊗[k] A₂) :=
    Algebra.TensorProduct.includeRight_injective (algebraMap k A₁).injective
  have e1 : φ₁ = 1 := by
    ext a
    apply hl
    have := congrArg (fun F : (A₁ ⊗[k] A₂) ≃ₐ[k] (A₁ ⊗[k] A₂) => F (a ⊗ₜ[k] (1 : A₂))) h'
    simpa using this
  have e2 : φ₂ = 1 := by
    ext a
    apply hr
    have := congrArg (fun F : (A₁ ⊗[k] A₂) ≃ₐ[k] (A₁ ⊗[k] A₂) => F ((1 : A₁) ⊗ₜ[k] a)) h'
    simpa using this
  rw [e1, e2]; rfl

theorem OMA.solution : type_of% @OMA.S_mo_443284.main := x5_all
