import OMAStatements.S_mo_405775
import Mathlib

namespace OMA.P405
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite

theorem key {V : Type*} [Category V] [MonoidalCategory V]
    {C : Type*} [Category C] [EnrichedOrdinaryCategory V C]
    {X X' L : C} (f : X ⟶ X') (g : X' ⟶ L) :
    eHomEquiv V g ≫ eHomWhiskerRight V f L = eHomEquiv V (f ≫ g) := by
  rw [eHomEquiv_comp, eHomWhiskerRight]
  rw [← Category.assoc, ← Category.assoc, leftUnitor_inv_naturality, Category.assoc,
    Category.assoc, ← Category.assoc (_ ◁ _), tensorHom_def']

end OMA.P405

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_405775.main := by
  intro V _ _ C _ _ P L i
  let F := P ⋙ coyoneda.obj (op (𝟙_ V))
  let G := (eHomFunctor V C).flip.obj L
  let h : F.RepresentableBy L :=
    { homEquiv := fun {X} =>
        { toFun := fun f => eHomEquiv V f ≫ i.hom.app (op X)
          invFun := fun g => (eHomEquiv V).symm (g ≫ i.inv.app (op X))
          left_inv := fun f =>
            (congrArg (eHomEquiv V).symm ((Category.assoc _ _ _).trans
              ((congrArg (eHomEquiv V f ≫ ·) (i.hom_inv_id_app (op X))).trans
                (Category.comp_id _)))).trans ((eHomEquiv V).symm_apply_apply f)
          right_inv := fun g =>
            (congrArg (· ≫ i.hom.app (op X)) ((eHomEquiv V).apply_symm_apply _)).trans
              ((Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (i.inv_hom_id_app (op X))).trans
                (Category.comp_id g))) }
      homEquiv_comp := fun {X X'} f g => by
        have k : eHomEquiv V g ≫ G.map f.op = eHomEquiv V (f ≫ g) := OMA.P405.key f g
        exact ((congrArg (· ≫ i.hom.app (op X)) k).symm.trans
          (Category.assoc _ _ _)).trans ((congrArg (eHomEquiv V g ≫ ·)
            (i.hom.naturality f.op)).trans (Category.assoc _ _ _).symm) }
  exact ⟨(Functor.Elements.isInitialOfRepresentableBy h).op⟩
