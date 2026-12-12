import OMAStatements.S_mo_282765
import Mathlib
-- Credit: @pankajarm

open CategoryTheory

namespace OMA.X282765

universe u

/-- The indiscrete category structure on an arbitrary type. -/
def indiscreteCat (X : Type u) : Category.{u} X where
  Hom _ _ := PUnit.{u+1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

theorem cat_surj : Function.Surjective (fun C : Cat.{u,u} => (C : Type u)) := by
  intro X
  let _ := indiscreteCat X
  exact ⟨Cat.of X, rfl⟩

theorem not_small_cat : ¬ Small.{u} Cat.{u,u} := by
  intro h
  exact not_small_type.{u, u} (small_of_surjective cat_surj)

theorem not_small_arrows : ¬ Small.{u} OMA.S_mo_282765.Arrows.{u} := by
  intro h
  have hs : Function.Surjective (fun a : OMA.S_mo_282765.Arrows.{u} => a.1) := by
    intro C
    exact ⟨⟨C, C, 𝟙 C⟩, rfl⟩
  exact not_small_cat (small_of_surjective hs)

theorem ops : OMA.S_mo_282765.Operations.{u} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X
    exact ⟨ULift.{u+1} X, ⟨Equiv.ulift.symm⟩⟩
  · intro P
    refine ⟨{X : Type u // P X}, Subtype.val, Subtype.val_injective, ?_⟩
    intro X
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2
    · intro h
      exact ⟨⟨X, h⟩, rfl⟩
  · intro X P F r
    exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  · intro X Y f hf
    exact ⟨Function.surjInv hf, Function.injective_surjInv hf,
      funext (Function.rightInverse_surjInv hf)⟩

theorem allcats : OMA.S_mo_282765.AllCategories.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X _
    exact ⟨Cat.of X, rfl⟩
  · intro C D
    exact (Cat.Hom.equivFunctor C D).bijective
  · intro C
    rfl
  · intro C D E f g
    rfl
  · exact ⟨Cat.of (ULiftHom.{u+1} Cat.{u,u}), ⟨ULiftHom.equiv⟩⟩
  · exact ⟨inferInstance, not_small_cat⟩
  · exact ⟨inferInstance, not_small_arrows⟩

theorem sol : OMA.S_mo_282765.Operations.{u} ∧ OMA.S_mo_282765.AllCategories.{u} :=
  ⟨ops, allcats⟩

end OMA.X282765

theorem OMA.solution : type_of% @OMA.S_mo_282765.main := OMA.X282765.sol
