import OMAStatements.S_mo_315407
import Mathlib
-- Credit: @pankajarm

/-- The adjunction bijection: restrict along the canonical inclusion. -/
noncomputable def OMA.adj315407 (k : Type) [CommRing k] {M A : Type} [AddCommGroup M]
    [Module k M] [CommRing A] [Algebra k A] :
    (SymmetricAlgebra k M →ₐ[k] A) ≃ (M →ₗ[k] A) where
  toFun f := f.toLinearMap.comp (SymmetricAlgebra.ι k M)
  invFun g := SymmetricAlgebra.lift g
  left_inv f := by
    apply SymmetricAlgebra.algHom_ext
    exact SymmetricAlgebra.lift_comp_ι _
  right_inv g := SymmetricAlgebra.lift_comp_ι g

theorem OMA.solution : type_of% @OMA.S_mo_315407.main := by
  intro k _
  refine ⟨fun {M A} _ _ _ _ => OMA.adj315407 k, ?_, ?_⟩
  · intro M A B _ _ _ _ _ _ f ψ
    rfl
  · intro M M' A _ _ _ _ _ _ f g
    apply LinearMap.ext
    intro x
    show f (OMA.S_mo_315407.symMap g (SymmetricAlgebra.ι k M' x)) = f (SymmetricAlgebra.ι k M (g x))
    rw [OMA.S_mo_315407.symMap, SymmetricAlgebra.lift_ι_apply]
    rfl
