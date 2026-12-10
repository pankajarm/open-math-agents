import OMAStatements.S_mo_44893
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_44893.main := by
  intro h
  let G : Type ⥤ Type := yoneda ⋙ (evaluation Typeᵒᵖ Type).obj (Opposite.op PEmpty)
  have : PreservesColimit (pair (PUnit : Type) (PUnit : Type)) G := inferInstance
  let e := PreservesColimitPair.iso G (PUnit : Type) (PUnit : Type)
  have hsub : ∀ a b : G.obj ((PUnit : Type) ⨿ (PUnit : Type)), a = b := by
    intro a b
    change (PEmpty ⟶ _) at a b
    apply TypeCat.homEquiv.injective
    funext x
    exact PEmpty.elim x
  let x : G.obj (PUnit : Type) :=
    show (PEmpty ⟶ PUnit) from TypeCat.ofHom (fun z => PEmpty.elim z)
  let A : Type := G.obj PUnit
  let iL : A ⟶ A ⨿ A := coprod.inl
  let iR : A ⟶ A ⨿ A := coprod.inr
  have key : iL x = iR x := by
    have h1 := hsub (e.hom (iL x)) (e.hom (iR x))
    have h2 := congrArg e.inv h1
    rwa [← types_comp_apply e.hom e.inv, ← types_comp_apply e.hom e.inv, e.hom_inv_id,
      types_id_apply, types_id_apply] at h2
  let f : A ⟶ Bool := TypeCat.ofHom (fun _ => false)
  let g : A ⟶ Bool := TypeCat.ofHom (fun _ => true)
  have l : (iL ≫ coprod.desc f g) x = f x := by rw [coprod.inl_desc]
  have r : (iR ≫ coprod.desc f g) x = g x := by rw [coprod.inr_desc]
  rw [types_comp_apply, key, ← types_comp_apply, r] at l
  exact Bool.noConfusion l
