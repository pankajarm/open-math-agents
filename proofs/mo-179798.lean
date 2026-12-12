import OMAStatements.S_mo_179798
import Mathlib
-- Credit: @pankajarm

namespace OMA.R85W4cat

open OMA.S_mo_179798

abbrev boolCat : OMA.S_mo_179798.SmallCat where
  Obj := Bool
  Hom X Y := PLift (X ≤ Y)
  id X := ⟨le_rfl⟩
  comp f g := ⟨le_trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

theorem hom_eq {X Y : Bool} (a b : boolCat.Hom X Y) : a = b := by
  cases a; cases b; rfl

def topF : OMA.S_mo_179798.Endo boolCat where
  obj _ := true
  map _ := ⟨le_rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def nt (F G : OMA.S_mo_179798.Endo boolCat) (h : ∀ X : Bool, F.obj X ≤ G.obj X) :
    OMA.S_mo_179798.NatTrans boolCat F G where
  app X := ⟨h X⟩
  naturality _ := hom_eq _ _

def idCom : OMA.S_mo_179798.ComonadOn boolCat (OMA.S_mo_179798.Endo.id boolCat) where
  counit := nt _ _ (fun _ => le_rfl)
  comul := nt _ _ (fun _ => le_rfl)
  left_counit _ := hom_eq _ _
  right_counit _ := hom_eq _ _
  coassoc _ := hom_eq _ _

def bic : OMA.S_mo_179798.Bicomodule boolCat (OMA.S_mo_179798.Endo.id boolCat) idCom topF where
  coactL := nt _ _ (fun _ => le_rfl)
  coactR := nt _ _ (fun _ => le_rfl)
  counitL _ := hom_eq _ _
  counitR _ := hom_eq _ _
  coassocL _ := hom_eq _ _
  coassocR _ := hom_eq _ _
  compat _ := hom_eq _ _

def ic : OMA.S_mo_179798.InternalCategory boolCat where
  ob := OMA.S_mo_179798.Endo.id boolCat
  obComonad := idCom
  arr := topF
  arrBicom := bic
  cotensor :=
    { obj := topF
      incl := nt _ _ (fun _ => le_rfl)
      cond := fun _ => hom_eq _ _
      lift := fun Z _ _ => nt _ _ (fun _ => Bool.le_true _)
      lift_fac := fun _ _ _ _ => hom_eq _ _
      lift_uniq := fun _ _ _ _ _ => hom_eq _ _ }
  idArr := nt _ _ (fun _ => Bool.le_true _)
  idArr_coactL _ := hom_eq _ _
  idArr_coactR _ := hom_eq _ _
  compArr := nt _ _ (fun _ => le_rfl)
  left_id _ _ _ := hom_eq _ _
  right_id _ _ _ := hom_eq _ _
  assoc _ _ _ _ _ _ _ _ _ _ _ := hom_eq _ _

end OMA.R85W4cat

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_179798.main) := by
  intro h
  obtain ⟨F⟩ := h OMA.R85W4cat.boolCat OMA.R85W4cat.ic
  have := (F.toComonad.counit.app false).down
  change true ≤ false at this
  exact absurd this (by decide)
