import OMAStatements.S_mo_392924
import Mathlib

namespace OMA.W265C
open Polynomial

noncomputable def permOf {K : Type*} [Field K] (f : K[X])
    (g : f.SplittingField ≃ₐ[K] f.SplittingField) :
    Equiv.Perm (f.rootSet f.SplittingField) where
  toFun x := ⟨g x.1, by
    have h := (mem_rootSet.mp x.2)
    exact mem_rootSet.mpr ⟨h.1, by rw [aeval_algHom_apply, h.2, map_zero]⟩⟩
  invFun x := ⟨g.symm x.1, by
    have h := (mem_rootSet.mp x.2)
    exact mem_rootSet.mpr ⟨h.1, by rw [aeval_algHom_apply, h.2, map_zero]⟩⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp

theorem key {K : Type*} [Field K] (f : K[X])
    (g : f.SplittingField ≃ₐ[K] f.SplittingField) (t : MvPolynomial (f.rootSet f.SplittingField) K) :
    g (MvPolynomial.aeval (fun r : f.rootSet f.SplittingField => r.val) t) =
      MvPolynomial.aeval (fun r : f.rootSet f.SplittingField => r.val)
        (MvPolynomial.rename (permOf f g) t) := by
  rw [MvPolynomial.aeval_rename]
  have := MvPolynomial.comp_aeval_apply (fun r : f.rootSet f.SplittingField => r.val)
    (g : f.SplittingField →ₐ[K] f.SplittingField) t
  exact this

theorem res : ∀ (K : Type*) [Field K] [CharZero K] (f : K[X])
    (t y : MvPolynomial (f.rootSet f.SplittingField) K),
    (∀ σ : Equiv.Perm (f.rootSet f.SplittingField),
      MvPolynomial.rename σ t = t → MvPolynomial.rename σ y = y) →
    (∀ σ : Equiv.Perm (f.rootSet f.SplittingField),
      MvPolynomial.aeval (fun r : f.rootSet f.SplittingField => r.val) (MvPolynomial.rename σ t) =
        MvPolynomial.aeval (fun r : f.rootSet f.SplittingField => r.val) t → MvPolynomial.rename σ t = t) →
    MvPolynomial.aeval (fun r : f.rootSet f.SplittingField => r.val) y ∈
      IntermediateField.adjoin K
        {MvPolynomial.aeval (fun r : f.rootSet f.SplittingField => r.val) t} := by
  intro K _ _ f t y h1 h2
  have : IsGalois K f.SplittingField := IsGalois.mk
  set F := IntermediateField.adjoin K
    {MvPolynomial.aeval (fun r : f.rootSet f.SplittingField => r.val) t}
  rw [← IsGalois.fixedField_fixingSubgroup F]
  intro ⟨g, hg⟩
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg
  have ht := hg _ (IntermediateField.subset_adjoin K _ (Set.mem_singleton _))
  show g _ = _
  rw [key] at ht ⊢
  rw [h1 _ (h2 _ ht)]

end OMA.W265C

theorem OMA.solution : type_of% @OMA.S_mo_392924.main := OMA.W265C.res
