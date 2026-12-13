import OMAStatements.S_mo_354473
import Mathlib
-- Credit: @pankajarm

open CategoryTheory

def x218PreorderFunctorEquiv (P Q : Type) [Preorder P] [Preorder Q] : (P ⥤ Q) ≃ (P →o Q) where
  toFun F := ⟨F.obj, F.monotone⟩
  invFun f := f.monotone.functor
  left_inv F := by
    apply CategoryTheory.Functor.ext
    · intro X Y g
      exact Subsingleton.elim _ _
    · intro X
      rfl
  right_inv f := by
    ext x
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_354473.main :=
  ⟨fun G H _ _ => ⟨(SingleObj.mapHom G H).symm⟩,
   fun P Q _ _ => ⟨x218PreorderFunctorEquiv P Q⟩⟩
