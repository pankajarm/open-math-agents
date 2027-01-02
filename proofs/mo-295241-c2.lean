import OMAStatements.S_mo_295241_c2
import Mathlib.CategoryTheory.Products.Basic

open OMA.S_mo_295241_c2

open CategoryTheory Opposite
open scoped CategoryTheory.Prod

theorem OMA.solution : type_of% @OMA.S_mo_295241_c2.main := by
  intro C _
  refine ⟨rfl,?_,?_,?_,?_⟩
  · intro X Y
    constructor
    · intro h
      exact (congrArg (fun p : C × Cᵒᵖ => p.1) h).symm
    · rintro rfl
      rfl
  · intro X Y h
    constructor
    · intro e
      have p : h.1.op = h.2 :=
        congrArg (fun g : (X,op Y) ⟶ (Y,op X) => g.2) e
      refine ⟨h.1,CategoryTheory.Prod.hom_ext rfl p.symm,?_⟩
      intro g hg
      exact (congrArg (fun k : (X,op Y) ⟶ (Y,op X) => k.1) hg).symm
    · rintro ⟨f,rfl,_⟩
      rfl
  · intro X Y P Q f g a b
    constructor
    · intro h
      exact congrArg (fun k : (X,op Y) ⟶ (Y,op X) => k.1) h
    · rintro rfl
      refine CategoryTheory.Prod.hom_ext ?_ ?_
      · rfl
      change (a ≫ g ≫ b).op = b.op ≫ g.op ≫ a.op
      simp
  · intro A _ D h F
    refine ⟨(D ⋙ F).rightOp,⟨rfl,?_⟩,?_⟩
    · change ((D.rightOp ⋙ D) ⋙ F).op = F.op
      rw [h]
      rfl
    · rintro G ⟨hG,_⟩
      exact congrArg (fun T : Aᵒᵖ ⥤ C => T.rightOp) hG.symm
