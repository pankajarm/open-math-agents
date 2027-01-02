import OMAStatements.S_mo_358875_c2
import Mathlib.CategoryTheory.Functor.Const
import Mathlib.CategoryTheory.NatIso

open OMA.S_mo_358875_c2

open CategoryTheory

private theorem oneSnake (C : Type) [Category.{0} C] :
    (∃ X : C, Nonempty (𝟭 C ≅ (Functor.const C).obj X)) ↔ thinConnected C := by
  constructor
  · rintro ⟨X, ⟨u⟩⟩
    refine ⟨⟨X⟩, ?_⟩
    intro A B
    let e : A ⟶ B := u.hom.app A ≫ u.inv.app B
    have unique (f : A ⟶ B) : f = e := by
      have n : f ≫ u.hom.app B = u.hom.app A := by
        simpa using u.hom.naturality f
      have m := congrArg (fun v => v ≫ u.inv.app B) n
      simpa [e, Category.assoc] using m
    exact ⟨⟨e⟩,⟨fun f g => (unique f).trans (unique g).symm⟩⟩
  · rintro ⟨⟨X⟩, h⟩
    let a (Y Z : C) := Classical.choice (h Y Z).1
    have u (Y Z : C) (f g : Y ⟶ Z) := (h Y Z).2.elim f g
    refine ⟨X, ⟨NatIso.ofComponents (fun Y =>
      { hom := a Y X
        inv := a X Y
        hom_inv_id := u _ _ _ _
        inv_hom_id := u _ _ _ _ }) ?_⟩⟩
    exact fun _ => u _ _ _ _

theorem OMA.solution : type_of% @OMA.S_mo_358875_c2.main := by
  intro C D _ _
  have iff : cupOK C D ↔ thinConnected C ∧ thinConnected D := by
    rw [← oneSnake, ← oneSnake]
    constructor
    · rintro ⟨X,Y,h,k⟩
      exact ⟨⟨X,h⟩,⟨Y,k⟩⟩
    · rintro ⟨⟨X,h⟩,⟨Y,k⟩⟩
      exact ⟨X,Y,h,k⟩
  exact ⟨iff, fun A f g ne h => ne (((iff.mp h).1.2 A A).2.elim f g)⟩
