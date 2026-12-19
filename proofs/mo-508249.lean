import OMAStatements.S_mo_508249
import Mathlib
-- Credit: @pankajarm

open CategoryTheory MonoidalCategory DerivedCategory

theorem OMA.solution : type_of% @OMA.S_mo_508249.main := by
  intro C _ J _ _ _ _ _ _ ι shiftTensor F G H φ p q
  let r : OMA.S_mo_508249.hyper J F p → OMA.S_mo_508249.hyper J G q →
      OMA.S_mo_508249.hyper J H (p + q) :=
    fun α β => ι.hom ≫ (λ_ _).inv ≫ (ι.inv ⊗ₘ ι.inv) ≫ (α ⊗ₘ β) ≫
            (shiftTensor (Q.obj F) (Q.obj G) p q).hom ≫
              (shiftFunctor _ (p + q)).map
                (Functor.LaxMonoidal.μ Q F G ≫ Q.map φ)
  have h1 : ∀ a b c, r (a + b) c = r a c + r b c := by
    intro a b c
    simp only [r]
    rw [MonoidalPreadditive.add_tensor]
    simp only [Preadditive.add_comp, Preadditive.comp_add]
  have h2 : ∀ a b c, r a (b + c) = r a b + r a c := by
    intro a b c
    simp only [r]
    rw [MonoidalPreadditive.tensor_add]
    simp only [Preadditive.add_comp, Preadditive.comp_add]
  let g : OMA.S_mo_508249.hyper J F p → (OMA.S_mo_508249.hyper J G q →ₗ[ℤ]
      OMA.S_mo_508249.hyper J H (p + q)) :=
    fun a => (AddMonoidHom.mk' (r a) (h2 a)).toIntLinearMap
  have hg : ∀ a b, g (a + b) = g a + g b := by
    intro a b
    ext c
    simp [g, h1]
  let f := (AddMonoidHom.mk' g hg).toIntLinearMap
  have hf : ∀ a b, f a b = r a b := fun a b => rfl
  refine ⟨TensorProduct.lift f, fun α β => (TensorProduct.lift.tmul (f' := f) α β).trans (hf α β), ?_⟩
  intro k hk
  apply TensorProduct.ext'
  intro α β
  exact (hk α β).trans ((TensorProduct.lift.tmul (f' := f) α β).trans (hf α β)).symm
