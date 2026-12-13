import OMAStatements.S_mo_254464
import Mathlib
-- Credit: @pankajarm

open CategoryTheory CategoryTheory.Limits

theorem OMA.x196w3_part1 (C : Type) [Category.{0, 0} C] [HasInitial C] [HasBinaryProducts C]
    (h : ∀ X : C, IsIso (prod.fst : X ⨯ ⊥_ C ⟶ X)) (X : C) : Nonempty (Unique (X ⟶ ⊥_ C)) := by
  have hfs : (prod.fst : (⊥_ C) ⨯ (⊥_ C) ⟶ ⊥_ C) = prod.snd := by
    have e1 : inv (prod.fst : (⊥_ C) ⨯ (⊥_ C) ⟶ ⊥_ C) ≫ prod.snd = 𝟙 _ := initial.hom_ext _ _
    calc (prod.fst : (⊥_ C) ⨯ (⊥_ C) ⟶ ⊥_ C) = prod.fst ≫ 𝟙 _ := by simp
      _ = prod.fst ≫ inv (prod.fst : (⊥_ C) ⨯ (⊥_ C) ⟶ ⊥_ C) ≫ prod.snd := by rw [e1]
      _ = prod.snd := by rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  refine ⟨⟨⟨inv (prod.fst : X ⨯ ⊥_ C ⟶ X) ≫ prod.snd⟩, fun f => ?_⟩⟩
  have key : ∀ f g : X ⟶ ⊥_ C, f = g := by
    intro f g
    calc f = prod.lift f g ≫ prod.fst := (prod.lift_fst _ _).symm
      _ = prod.lift f g ≫ prod.snd := by rw [hfs]
      _ = g := prod.lift_snd _ _
  exact key _ _

theorem OMA.x196w3_part2 (C : Type) [Category.{0, 0} C] [HasInitial C] [HasBinaryProducts C]
    (h : ∀ X : C, IsIso (prod.snd : X ⨯ ⊥_ C ⟶ ⊥_ C)) (X : C) (f : X ⟶ ⊥_ C) : IsIso f := by
  have e1 : (prod.fst : X ⨯ ⊥_ C ⟶ X) = prod.snd ≫ initial.to X := by
    have e2 : inv (prod.snd : X ⨯ ⊥_ C ⟶ ⊥_ C) ≫ prod.fst = initial.to X := initial.hom_ext _ _
    rw [← e2, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  refine ⟨⟨initial.to X, ?_, initial.hom_ext _ _⟩⟩
  calc f ≫ initial.to X = prod.lift (𝟙 X) f ≫ prod.snd ≫ initial.to X := by rw [prod.lift_snd_assoc]
    _ = prod.lift (𝟙 X) f ≫ prod.fst := by rw [e1]
    _ = 𝟙 X := prod.lift_fst _ _

theorem OMA.solution : type_of% @OMA.S_mo_254464.main :=
  fun C _ _ _ => ⟨fun h X => OMA.x196w3_part1 C h X, fun h X f => OMA.x196w3_part2 C h X f⟩
