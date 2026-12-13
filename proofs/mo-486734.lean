import OMAStatements.S_mo_486734
import Mathlib
-- Credit: @pankajarm

open CategoryTheory MonoidalCategory

namespace OMA.S_mo_486734

theorem lax_aux (C : Type) [Category.{0} C] [MonoidalCategory C] :
      (∀ {X Y X' Y' : C} (f : 𝟙_ C ⟶ X) (g : 𝟙_ C ⟶ Y) (h : X ⟶ X') (k : Y ⟶ Y'),
        tensorator f g ≫ (h ⊗ₘ k) = tensorator (f ≫ h) (g ≫ k)) ∧
      (∀ {X Y Z : C} (f : 𝟙_ C ⟶ X) (g : 𝟙_ C ⟶ Y) (h : 𝟙_ C ⟶ Z),
        tensorator (tensorator f g) h ≫ (α_ X Y Z).hom =
          tensorator f (tensorator g h)) ∧
      (∀ {X : C} (f : 𝟙_ C ⟶ X), tensorator (𝟙 (𝟙_ C)) f ≫ (λ_ X).hom = f) ∧
      (∀ {X : C} (f : 𝟙_ C ⟶ X), tensorator f (𝟙 (𝟙_ C)) ≫ (ρ_ X).hom = f) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y X' Y' f g h k
    simp [tensorator]
  · intro X Y Z f g h
    simp only [tensorator]
    monoidal
  · intro X f
    simp [tensorator]
  · intro X f
    simp [tensorator, unitors_inv_equal]

end OMA.S_mo_486734

theorem OMA.solution : type_of% @OMA.S_mo_486734.main := OMA.S_mo_486734.lax_aux
