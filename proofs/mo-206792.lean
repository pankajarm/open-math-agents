import OMAStatements.S_mo_206792
import Mathlib

namespace OMA.W225_206792

open CategoryTheory

universe u v

def spanOf (O : Type u) [Category.{v} O] :
    OMA.S_mo_206792.SpanMonad O (Σ x y : O, x ⟶ y) where
  src f := f.1
  tgt f := f.2.1
  unit x := ⟨x, x, 𝟙 x⟩
  mul f g h := ⟨f.1, g.2.1, f.2.2 ≫ eqToHom h ≫ g.2.2⟩
  src_unit _ := rfl
  tgt_unit _ := rfl
  src_mul _ _ _ := rfl
  tgt_mul _ _ _ := rfl
  unit_mul f := by
    rcases f with ⟨x, y, f⟩
    simp
  mul_unit f := by
    rcases f with ⟨x, y, f⟩
    simp
  assoc f g k h j := by
    rcases f with ⟨x, y, f⟩
    rcases g with ⟨y', z, g⟩
    rcases k with ⟨z', w, k⟩
    simp only at h j
    subst h j
    simp

end OMA.W225_206792

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_206792.main := by
  intro O _
  refine ⟨_, OMA.W225_206792.spanOf O, fun x y =>
    { toFun := fun f => ⟨⟨x, y, f⟩, rfl, rfl⟩
      invFun := fun p => eqToHom p.2.1.symm ≫ p.1.2.2 ≫ eqToHom p.2.2
      left_inv := fun f => by
        change eqToHom (rfl : x = x) ≫ f ≫ eqToHom (rfl : y = y) = f
        rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      right_inv := fun p => by
        rcases p with ⟨⟨a, b, f⟩, h1, h2⟩
        change a = x at h1
        change b = y at h2
        subst h1 h2
        apply Subtype.ext
        change (⟨a, b, eqToHom (rfl : a = a) ≫ f ≫ eqToHom (rfl : b = b)⟩ : Σ c d : O, c ⟶ d) = ⟨a, b, f⟩
        rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] }, fun x => rfl, fun x y z f g => ?_⟩
  change (⟨x, z, f ≫ g⟩ : Σ c d : O, c ⟶ d) = ⟨x, z, f ≫ eqToHom (rfl : y = y) ≫ g⟩
  rw [eqToHom_refl, Category.id_comp]
