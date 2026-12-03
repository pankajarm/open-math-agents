import OMAStatements.S_mo_364813
import Mathlib

namespace OMA.W251b

open Representation TensorProduct

lemma comm_aux {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (A : V →ₗ[ℂ] V) (ψ : W →ₗ[ℂ] ℂ) (y : V ⊗[ℂ] W) :
    TensorProduct.rid ℂ V (TensorProduct.map LinearMap.id ψ (TensorProduct.map A LinearMap.id y)) =
      A (TensorProduct.rid ℂ V (TensorProduct.map LinearMap.id ψ y)) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add a b ha hb => simp only [map_add, ha, hb]

lemma key {G H V₁ W₁ V₂ W₂ : Type*} [Group G] [Group H]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁] [Module ℂ W₁]
    [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup W₂] [Module ℂ W₂]
    (ρ₁ : Representation ℂ G V₁) (π₁ : Representation ℂ G W₁)
    (ρ₂ : Representation ℂ H V₂) (π₂ : Representation ℂ H W₂)
    (h : ∀ f : IntertwiningMap ρ₁ π₁, f = 0)
    (f : IntertwiningMap (OMA.S_mo_364813.external ρ₁ ρ₂) (OMA.S_mo_364813.external π₁ π₂)) :
    f = 0 := by
  apply IntertwiningMap.ext
  apply TensorProduct.ext'
  intro v₁ v₂
  classical
  let gψ : (W₂ →ₗ[ℂ] ℂ) → IntertwiningMap ρ₁ π₁ := fun ψ =>
    { toLinearMap := (TensorProduct.rid ℂ W₁).toLinearMap ∘ₗ (TensorProduct.map LinearMap.id ψ) ∘ₗ
        f.toLinearMap ∘ₗ (TensorProduct.mk ℂ V₁ V₂).flip v₂
      isIntertwining' := by
        intro g
        ext v
        have e1 : ρ₁ g v ⊗ₜ[ℂ] v₂ = OMA.S_mo_364813.external ρ₁ ρ₂ (g, 1) (v ⊗ₜ v₂) := by
          simp [OMA.S_mo_364813.external]
        have e2 := LinearMap.congr_fun (f.isIntertwining' (g, 1)) (v ⊗ₜ v₂)
        have e3 : OMA.S_mo_364813.external π₁ π₂ (g, 1) = TensorProduct.map (π₁ g) LinearMap.id := by
          apply TensorProduct.ext'
          intro a c
          simp [OMA.S_mo_364813.external]
        show TensorProduct.rid ℂ W₁ (TensorProduct.map LinearMap.id ψ (f.toLinearMap (ρ₁ g v ⊗ₜ v₂))) =
          π₁ g (TensorProduct.rid ℂ W₁ (TensorProduct.map LinearMap.id ψ (f.toLinearMap (v ⊗ₜ v₂))))
        rw [e1]
        have e2' : f.toLinearMap (OMA.S_mo_364813.external ρ₁ ρ₂ (g, 1) (v ⊗ₜ v₂)) =
            OMA.S_mo_364813.external π₁ π₂ (g, 1) (f.toLinearMap (v ⊗ₜ v₂)) := e2
        rw [e2', e3]
        exact comm_aux _ _ _ }
  have hz : ∀ ψ : W₂ →ₗ[ℂ] ℂ,
      TensorProduct.rid ℂ W₁ (TensorProduct.map LinearMap.id ψ (f (v₁ ⊗ₜ v₂))) = 0 := by
    intro ψ
    have := congrArg (fun F : IntertwiningMap ρ₁ π₁ => F v₁) (h (gψ ψ))
    simpa [gψ] using this
  let b := Module.Basis.ofVectorSpace ℂ W₂
  have hx : TensorProduct.equivFinsuppOfBasisRight b (f (v₁ ⊗ₜ v₂)) = 0 := by
    ext i
    have hlin : ∀ y : W₁ ⊗[ℂ] W₂, TensorProduct.equivFinsuppOfBasisRight b y i =
        TensorProduct.rid ℂ W₁ (TensorProduct.map LinearMap.id (b.coord i) y) := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul a c => simp [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
      | add a c ha hc => simp only [map_add, Finsupp.add_apply, ha, hc]
    rw [hlin, hz]; rfl
  have := (TensorProduct.equivFinsuppOfBasisRight b).injective (hx.trans (map_zero _).symm)
  simpa using this

end OMA.W251b

theorem OMA.solution : type_of% @OMA.S_mo_364813.main := by
  intros
  rename_i h f
  exact OMA.W251b.key _ _ _ _ h f
