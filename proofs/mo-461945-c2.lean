import OMAStatements.S_mo_461945_c2
import Mathlib

namespace MO461945
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj GrpObj Limits
variable {J : Type} [SmallCategory J]

abbrev evGrp (A : J ⥤ Type) [GrpObj A] (j : J) : GrpObj (A.obj j) where
  one := η[A].app j
  mul := μ[A].app j
  one_mul := congr_app (MonObj.one_mul A) j
  mul_one := congr_app (MonObj.mul_one A) j
  mul_assoc := congr_app (MonObj.mul_assoc A) j
  inv := ι[A].app j
  left_inv := congr_app (GrpObj.left_inv A) j
  right_inv := congr_app (GrpObj.right_inv A) j

def evObj (A : CommGrp (J ⥤ Type)) (j : J) : CommGrp (Type) :=
  letI := evGrp A.X j
  { X := A.X.obj j
    grp := evGrp A.X j
    comm := ⟨congr_app (IsCommMonObj.mul_comm A.X) j⟩ }

def F : CommGrp (J ⥤ Type) ⥤ J ⥤ CommGrp (Type) where
  obj A :=
    { obj := evObj A
      map := fun {i j} f => InducedCategory.homMk (Grp.homMk'' (A := (evObj A i).toGrp) (B := (evObj A j).toGrp) (A.X.map f)
        ((η[A.X].naturality f).symm) ((μ[A.X].naturality f).symm))
      map_id := fun i => by ext x; exact ConcreteCategory.congr_hom (A.X.map_id i) x
      map_comp := fun f g => by ext x; exact ConcreteCategory.congr_hom (A.X.map_comp f g) x }
  map {A B} f :=
    { app := fun j => InducedCategory.homMk (Grp.homMk'' (A := (evObj A j).toGrp) (B := (evObj B j).toGrp)
        (f.hom.hom.hom.app j) (congr_app f.hom.hom.isMonHom_hom.one_hom j) (congr_app f.hom.hom.isMonHom_hom.mul_hom j))
      naturality := fun i j g => by ext x; exact ConcreteCategory.congr_hom (f.hom.hom.hom.naturality g) x }


def invObj (G : J ⥤ CommGrp (Type)) : CommGrp (J ⥤ Type) :=
  letI gr : GrpObj (G ⋙ CommGrp.forget _) :=
    { one := { app := fun j => η[(G.obj j).X]
               naturality := fun i j f => ((G.map f).hom.hom.isMonHom_hom.one_hom).symm }
      mul := { app := fun j => μ[(G.obj j).X]
               naturality := fun i j f => ((G.map f).hom.hom.isMonHom_hom.mul_hom).symm }
      one_mul := by apply NatTrans.ext; funext j; exact MonObj.one_mul (G.obj j).X
      mul_one := by apply NatTrans.ext; funext j; exact MonObj.mul_one (G.obj j).X
      mul_assoc := by apply NatTrans.ext; funext j; exact MonObj.mul_assoc (G.obj j).X
      inv := { app := fun j => ι[(G.obj j).X]
               naturality := fun i j f => (GrpObj.inv_hom (G.map f).hom.hom.hom).symm }
      left_inv := by apply NatTrans.ext; funext j; exact GrpObj.left_inv (G.obj j).X
      right_inv := by apply NatTrans.ext; funext j; exact GrpObj.right_inv (G.obj j).X }
  { X := G ⋙ CommGrp.forget _
    grp := gr
    comm := ⟨by apply NatTrans.ext; funext j; exact IsCommMonObj.mul_comm (G.obj j).X⟩ }

def Finv : (J ⥤ CommGrp (Type)) ⥤ CommGrp (J ⥤ Type) where
  obj := invObj
  map {G H} f := InducedCategory.homMk (Grp.homMk'' (A := (invObj G).toGrp) (B := (invObj H).toGrp)
    (Functor.whiskerRight f (CommGrp.forget _))
    (by apply NatTrans.ext; funext j; exact (f.app j).hom.hom.isMonHom_hom.one_hom)
    (by apply NatTrans.ext; funext j; exact (f.app j).hom.hom.isMonHom_hom.mul_hom))
  map_id G := rfl
  map_comp f g := rfl

def eqv : CommGrp (J ⥤ Type) ≌ J ⥤ CommGrp (Type) where
  functor := F
  inverse := Finv
  unitIso := NatIso.ofComponents (fun A => Iso.refl _) (fun f => by rfl)
  counitIso := NatIso.ofComponents (fun G => NatIso.ofComponents (fun j => Iso.refl _) (fun f => by rfl)) (fun f => by rfl)
  functor_unitIso_comp := fun A => by rfl


noncomputable def big (A : Jᵒᵖ ⥤ Type) :
    letI := Over.cartesianMonoidalCategory A
    letI := Over.braidedCategory A
    CommGrp (Over A) ≌ ((CostructuredArrow yoneda A)ᵒᵖ ⥤ CommGrpCat.{0}) :=
  letI := Over.cartesianMonoidalCategory A
  letI := Over.braidedCategory A
  letI e := overEquivPresheafCostructuredArrow A
  letI : e.functor.Braided := .ofChosenFiniteProducts _
  letI : e.inverse.Braided := .ofChosenFiniteProducts _
  e.mapCommGrp.trans (eqv.trans commGrpTypeEquivalenceCommGrp.congrRight)

noncomputable def bigIso (A : Jᵒᵖ ⥤ Type) :
    letI := Over.cartesianMonoidalCategory A
    letI := Over.braidedCategory A
    (big A).functor ⋙ (Functor.whiskeringRight _ _ _).obj (forget CommGrpCat.{0}) ≅
      CommGrp.forget _ ⋙ (overEquivPresheafCostructuredArrow A).functor := Iso.refl _

def fib (A : Jᵒᵖ ⥤ Type) (E : Over A) (c : J) (a : A.obj (Opposite.op c)) :
    ((overEquivPresheafCostructuredArrow A).functor.obj E).obj (Opposite.op (OMA.S_mo_461945_c2.elt A c a)) ≃
      {y : E.left.obj (Opposite.op c) // E.hom.app (Opposite.op c) y = a} where
  toFun u := ⟨u.val, by
    have := u.property.app
    exact this.trans (yonedaEquiv.apply_symm_apply a)⟩
  invFun y := ⟨y.1, ⟨y.2.trans (yonedaEquiv.apply_symm_apply a).symm⟩⟩
  left_inv u := rfl
  right_inv y := rfl

end MO461945

open CategoryTheory MO461945 in
theorem OMA.solution : type_of% @OMA.S_mo_461945_c2.main := by
  refine ⟨fun C _ A => ?_, ?_⟩
  · letI := Over.cartesianMonoidalCategory A
    letI := Over.braidedCategory A
    exact ⟨big A, ⟨bigIso A⟩, fun E c a => ⟨fib A E.X c a⟩⟩
  intro C _ A M x y f
  have : IsIso f.unop := by
    have : IsIso ((CostructuredArrow.proj yoneda A).map f.unop) := inferInstance
    exact isIso_of_reflects_iso f.unop (CostructuredArrow.proj yoneda A)
  have : IsIso f := by
    have := isIso_op f.unop
    exact this
  infer_instance
