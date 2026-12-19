import OMAStatements.S_mo_512737
import Mathlib
-- Credit: @pankajarm

namespace OMA.P512737
open OMA.S_mo_512737

section Gpd
variable {C : SmallCat}

theorem zc_assoc {A B D E : C.Obj} (t : ZigZag C D E) (s : ZigZag C B D) (r : ZigZag C A B) :
    zzComp (zzComp t s) r = zzComp t (zzComp s r) := by
  induction t with
  | nil => rfl
  | fwd f t0 ih => exact congrArg (ZigZag.fwd f) ih
  | bwd f t0 ih => exact congrArg (ZigZag.bwd f) ih

theorem zc_nil {A B : C.Obj} (r : ZigZag C A B) : zzComp r (ZigZag.nil A) = r := by
  induction r with
  | nil => rfl
  | fwd f r0 ih => exact congrArg (ZigZag.fwd f) ih
  | bwd f r0 ih => exact congrArg (ZigZag.bwd f) ih

theorem rel_right {A B D : C.Obj} (t : ZigZag C B D) {r1 r2 : ZigZag C A B}
    (h : Pi1Rel C r1 r2) : Pi1Rel C (zzComp t r1) (zzComp t r2) := by
  induction t with
  | nil => exact h
  | fwd k t0 ih => exact Pi1Rel.congrFwd k ih
  | bwd k t0 ih => exact Pi1Rel.congrBwd k ih

theorem rel_left {A B D : C.Obj} {r1 r2 : ZigZag C B D} (s : ZigZag C A B)
    (h : Pi1Rel C r1 r2) : Pi1Rel C (zzComp r1 s) (zzComp r2 s) := by
  induction h with
  | refl _ => exact Pi1Rel.refl _
  | symm _ ih => exact Pi1Rel.symm ih
  | trans _ _ ih1 ih2 => exact Pi1Rel.trans ih1 ih2
  | congrFwd f _ ih => exact Pi1Rel.congrFwd f ih
  | congrBwd f _ ih => exact Pi1Rel.congrBwd f ih
  | id_elim r => exact Pi1Rel.id_elim (zzComp r s)
  | comp_law g f r => exact Pi1Rel.comp_law g f (zzComp r s)
  | invL f r => exact Pi1Rel.invL f (zzComp r s)
  | invR f r => exact Pi1Rel.invR f (zzComp r s)

theorem rel_inv_comp {A B : C.Obj} (p : ZigZag C A B) :
    Pi1Rel C (zzComp (zzInv p) p) (ZigZag.nil A) := by
  induction p with
  | nil => exact Pi1Rel.refl _
  | fwd f p0 ih =>
    show Pi1Rel C (zzComp (zzComp (zzInv p0) (ZigZag.bwd f (ZigZag.nil _))) (ZigZag.fwd f p0)) _
    rw [zc_assoc]
    exact Pi1Rel.trans (rel_right _ (Pi1Rel.invL f p0)) ih
  | bwd f p0 ih =>
    show Pi1Rel C (zzComp (zzComp (zzInv p0) (ZigZag.fwd f (ZigZag.nil _))) (ZigZag.bwd f p0)) _
    rw [zc_assoc]
    exact Pi1Rel.trans (rel_right _ (Pi1Rel.invR f p0)) ih

theorem rel_comp_inv {A B : C.Obj} (p : ZigZag C A B) :
    Pi1Rel C (zzComp p (zzInv p)) (ZigZag.nil B) := by
  induction p with
  | nil => exact Pi1Rel.refl _
  | fwd f p0 ih =>
    show Pi1Rel C (ZigZag.fwd f (zzComp p0 (zzComp (zzInv p0) (ZigZag.bwd f (ZigZag.nil _))))) _
    rw [← zc_assoc]
    exact Pi1Rel.trans (Pi1Rel.congrFwd f (rel_left _ ih)) (Pi1Rel.invR f _)
  | bwd f p0 ih =>
    show Pi1Rel C (ZigZag.bwd f (zzComp p0 (zzComp (zzInv p0) (ZigZag.fwd f (ZigZag.nil _))))) _
    rw [← zc_assoc]
    exact Pi1Rel.trans (Pi1Rel.congrBwd f (rel_left _ ih)) (Pi1Rel.invL f _)

theorem p_assoc {A B D E : C.Obj} (c : Pi1 C D E) (b : Pi1 C B D) (a : Pi1 C A B) :
    pi1Comp (pi1Comp c b) a = pi1Comp c (pi1Comp b a) := by
  induction c using Quot.ind
  induction b using Quot.ind
  induction a using Quot.ind
  exact congrArg (Quot.mk _) (zc_assoc _ _ _)

theorem p_id_comp {A B : C.Obj} (a : Pi1 C A B) : pi1Comp (pi1Id C B) a = a := by
  induction a using Quot.ind
  rfl

theorem p_comp_id {A B : C.Obj} (a : Pi1 C A B) : pi1Comp a (pi1Id C A) = a := by
  induction a using Quot.ind with
  | _ p => exact congrArg (Quot.mk _) (zc_nil p)

theorem p_inv_comp {A B : C.Obj} (a : Pi1 C A B) : pi1Comp (pi1Inv a) a = pi1Id C A := by
  induction a using Quot.ind with
  | _ p => exact Quot.sound (rel_inv_comp p)

theorem p_comp_inv {A B : C.Obj} (a : Pi1 C A B) : pi1Comp a (pi1Inv a) = pi1Id C B := by
  induction a using Quot.ind with
  | _ p => exact Quot.sound (rel_comp_inv p)

theorem p_inv_unique {A B : C.Obj} (a : Pi1 C B A) (b : Pi1 C A B)
    (h : pi1Comp a b = pi1Id C A) : a = pi1Inv b := by
  rw [← p_comp_id a, ← p_comp_inv b, ← p_assoc, h, p_id_comp]

theorem p_inv_unique' {A B : C.Obj} (a : Pi1 C B A) (b : Pi1 C A B)
    (h : pi1Comp a b = pi1Id C A) : b = pi1Inv a := by
  rw [← p_id_comp b, ← p_inv_comp a, p_assoc, h, p_comp_id]

theorem comm_inv {P Q R S : C.Obj} (a : Pi1 C Q R) (b : Pi1 C P Q) (c : Pi1 C S R)
    (d : Pi1 C P S) (h : pi1Comp a b = pi1Comp c d) :
    pi1Comp (pi1Inv c) a = pi1Comp d (pi1Inv b) := by
  rw [← p_comp_id (pi1Comp (pi1Inv c) a), ← p_comp_inv b, ← p_assoc, p_assoc (pi1Inv c), h,
    ← p_assoc, p_inv_comp, p_id_comp]

instance pi1Group (X : C.Obj) : Group (Pi1 C X X) where
  mul := pi1Comp
  one := pi1Id C X
  inv := pi1Inv
  mul_assoc := p_assoc
  one_mul := p_id_comp
  mul_one := p_comp_id
  inv_mul_cancel := p_inv_comp

theorem hom_comp {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    pi1OfHom (C.comp g f) = pi1Comp (pi1OfHom g) (pi1OfHom f) :=
  Quot.sound (Pi1Rel.comp_law g f _)

theorem hom_id (X : C.Obj) : pi1OfHom (C.id X) = pi1Id C X :=
  Quot.sound (Pi1Rel.id_elim _)

theorem mk_fwd {X Y Z : C.Obj} (f : C.Hom Y Z) (p : ZigZag C X Y) :
    (Quot.mk _ (ZigZag.fwd f p) : Pi1 C X Z) = pi1Comp (pi1OfHom f) (Quot.mk _ p) := rfl

theorem mk_bwd {X Y Z : C.Obj} (f : C.Hom Z Y) (p : ZigZag C X Y) :
    (Quot.mk _ (ZigZag.bwd f p) : Pi1 C X Z) = pi1Comp (pi1Inv (pi1OfHom f)) (Quot.mk _ p) := rfl

end Gpd
end OMA.P512737
namespace OMA.P512737
open OMA.S_mo_512737

section Mon
variable (C : StrictMonCat)

def wRz {A B : C.Obj} (X : C.Obj) :
    ZigZag C.toSmallCat A B → ZigZag C.toSmallCat (C.tensorObj A X) (C.tensorObj B X)
  | ZigZag.nil _ => ZigZag.nil _
  | ZigZag.fwd f p => ZigZag.fwd (C.tensorHom f (C.id X)) (wRz X p)
  | ZigZag.bwd f p => ZigZag.bwd (C.tensorHom f (C.id X)) (wRz X p)

def wLz {A B : C.Obj} (X : C.Obj) :
    ZigZag C.toSmallCat A B → ZigZag C.toSmallCat (C.tensorObj X A) (C.tensorObj X B)
  | ZigZag.nil _ => ZigZag.nil _
  | ZigZag.fwd f p => ZigZag.fwd (C.tensorHom (C.id X) f) (wLz X p)
  | ZigZag.bwd f p => ZigZag.bwd (C.tensorHom (C.id X) f) (wLz X p)

theorem wRz_rel {A B : C.Obj} (X : C.Obj) {p q : ZigZag C.toSmallCat A B}
    (h : Pi1Rel C.toSmallCat p q) : Pi1Rel C.toSmallCat (wRz C X p) (wRz C X q) := by
  induction h with
  | refl _ => exact Pi1Rel.refl _
  | symm _ ih => exact Pi1Rel.symm ih
  | trans _ _ ih1 ih2 => exact Pi1Rel.trans ih1 ih2
  | congrFwd f _ ih => exact Pi1Rel.congrFwd _ ih
  | congrBwd f _ ih => exact Pi1Rel.congrBwd _ ih
  | id_elim r =>
    show Pi1Rel _ (ZigZag.fwd (C.tensorHom (C.id _) (C.id X)) (wRz C X r)) _
    rw [C.tensor_id]
    exact Pi1Rel.id_elim _
  | comp_law g f r =>
    show Pi1Rel _ (ZigZag.fwd (C.tensorHom (C.comp g f) (C.id X)) (wRz C X r)) _
    have e : C.tensorHom (C.comp g f) (C.id X) =
        C.comp (C.tensorHom g (C.id X)) (C.tensorHom f (C.id X)) := by
      rw [← C.tensor_comp, C.id_comp]
    rw [e]
    exact Pi1Rel.comp_law _ _ _
  | invL f r => exact Pi1Rel.invL _ _
  | invR f r => exact Pi1Rel.invR _ _

theorem wLz_rel {A B : C.Obj} (X : C.Obj) {p q : ZigZag C.toSmallCat A B}
    (h : Pi1Rel C.toSmallCat p q) : Pi1Rel C.toSmallCat (wLz C X p) (wLz C X q) := by
  induction h with
  | refl _ => exact Pi1Rel.refl _
  | symm _ ih => exact Pi1Rel.symm ih
  | trans _ _ ih1 ih2 => exact Pi1Rel.trans ih1 ih2
  | congrFwd f _ ih => exact Pi1Rel.congrFwd _ ih
  | congrBwd f _ ih => exact Pi1Rel.congrBwd _ ih
  | id_elim r =>
    show Pi1Rel _ (ZigZag.fwd (C.tensorHom (C.id X) (C.id _)) (wLz C X r)) _
    rw [C.tensor_id]
    exact Pi1Rel.id_elim _
  | comp_law g f r =>
    show Pi1Rel _ (ZigZag.fwd (C.tensorHom (C.id X) (C.comp g f)) (wLz C X r)) _
    have e : C.tensorHom (C.id X) (C.comp g f) =
        C.comp (C.tensorHom (C.id X) g) (C.tensorHom (C.id X) f) := by
      rw [← C.tensor_comp, C.id_comp]
    rw [e]
    exact Pi1Rel.comp_law _ _ _
  | invL f r => exact Pi1Rel.invL _ _
  | invR f r => exact Pi1Rel.invR _ _

def WR {A B : C.Obj} (X : C.Obj) (p : Pi1 C.toSmallCat A B) :
    Pi1 C.toSmallCat (C.tensorObj A X) (C.tensorObj B X) :=
  Quot.lift (fun q => Quot.mk _ (wRz C X q)) (fun _ _ h => Quot.sound (wRz_rel C X h)) p

def WL {A B : C.Obj} (X : C.Obj) (p : Pi1 C.toSmallCat A B) :
    Pi1 C.toSmallCat (C.tensorObj X A) (C.tensorObj X B) :=
  Quot.lift (fun q => Quot.mk _ (wLz C X q)) (fun _ _ h => Quot.sound (wLz_rel C X h)) p

theorem wRz_comp {A B D : C.Obj} (X : C.Obj) (q : ZigZag C.toSmallCat B D)
    (p : ZigZag C.toSmallCat A B) : wRz C X (zzComp q p) = zzComp (wRz C X q) (wRz C X p) := by
  induction q with
  | nil => rfl
  | fwd f q0 ih => exact congrArg (ZigZag.fwd _) ih
  | bwd f q0 ih => exact congrArg (ZigZag.bwd _) ih

theorem wLz_comp {A B D : C.Obj} (X : C.Obj) (q : ZigZag C.toSmallCat B D)
    (p : ZigZag C.toSmallCat A B) : wLz C X (zzComp q p) = zzComp (wLz C X q) (wLz C X p) := by
  induction q with
  | nil => rfl
  | fwd f q0 ih => exact congrArg (ZigZag.fwd _) ih
  | bwd f q0 ih => exact congrArg (ZigZag.bwd _) ih

theorem WR_comp {A B D : C.Obj} (X : C.Obj) (q : Pi1 C.toSmallCat B D)
    (p : Pi1 C.toSmallCat A B) : WR C X (pi1Comp q p) = pi1Comp (WR C X q) (WR C X p) := by
  induction q using Quot.ind
  induction p using Quot.ind
  exact congrArg (Quot.mk _) (wRz_comp C X _ _)

theorem WL_comp {A B D : C.Obj} (X : C.Obj) (q : Pi1 C.toSmallCat B D)
    (p : Pi1 C.toSmallCat A B) : WL C X (pi1Comp q p) = pi1Comp (WL C X q) (WL C X p) := by
  induction q using Quot.ind
  induction p using Quot.ind
  exact congrArg (Quot.mk _) (wLz_comp C X _ _)

theorem WR_inv {A B : C.Obj} (X : C.Obj) (p : Pi1 C.toSmallCat A B) :
    WR C X (pi1Inv p) = pi1Inv (WR C X p) := by
  apply p_inv_unique
  rw [← WR_comp, p_inv_comp]
  rfl

theorem WL_inv {A B : C.Obj} (X : C.Obj) (p : Pi1 C.toSmallCat A B) :
    WL C X (pi1Inv p) = pi1Inv (WL C X p) := by
  apply p_inv_unique
  rw [← WL_comp, p_inv_comp]
  rfl

theorem sq {A1 A2 B1 B2 : C.Obj} (f : C.Hom A1 A2) (g : C.Hom B1 B2) :
    pi1Comp (pi1OfHom (C.tensorHom f (C.id B2))) (pi1OfHom (C.tensorHom (C.id A1) g)) =
      pi1Comp (pi1OfHom (C.tensorHom (C.id A2) g)) (pi1OfHom (C.tensorHom f (C.id B1))) := by
  rw [← hom_comp, ← hom_comp, ← C.tensor_comp, ← C.tensor_comp, C.comp_id, C.id_comp,
    C.id_comp, C.comp_id]

theorem edge {A1 A2 : C.Obj} (f : C.Hom A1 A2) {B B' : C.Obj} (q : ZigZag C.toSmallCat B B') :
    pi1Comp (pi1OfHom (C.tensorHom f (C.id B'))) (WL C A1 (Quot.mk _ q)) =
      pi1Comp (WL C A2 (Quot.mk _ q)) (pi1OfHom (C.tensorHom f (C.id B))) := by
  induction q with
  | nil =>
    show pi1Comp _ (pi1Id _ _) = pi1Comp (pi1Id _ _) _
    rw [p_comp_id, p_id_comp]
  | fwd g q0 ih =>
    show pi1Comp _ (pi1Comp (pi1OfHom (C.tensorHom (C.id A1) g)) (WL C A1 (Quot.mk _ q0))) =
      pi1Comp (pi1Comp (pi1OfHom (C.tensorHom (C.id A2) g)) (WL C A2 (Quot.mk _ q0))) _
    rw [← p_assoc, sq, p_assoc, ih, p_assoc]
  | bwd g q0 ih =>
    show pi1Comp _ (pi1Comp (pi1Inv (pi1OfHom (C.tensorHom (C.id A1) g)))
        (WL C A1 (Quot.mk _ q0))) =
      pi1Comp (pi1Comp (pi1Inv (pi1OfHom (C.tensorHom (C.id A2) g)))
        (WL C A2 (Quot.mk _ q0))) _
    rw [← p_assoc, ← comm_inv _ _ _ _ (sq C f g), p_assoc, ih, p_assoc]

theorem interchange_z {A A' : C.Obj} (p : ZigZag C.toSmallCat A A') {B B' : C.Obj}
    (q : Pi1 C.toSmallCat B B') :
    pi1Comp (WR C B' (Quot.mk _ p)) (WL C A q) = pi1Comp (WL C A' q) (WR C B (Quot.mk _ p)) := by
  induction q using Quot.ind with
  | _ q =>
  induction p with
  | nil =>
    show pi1Comp (pi1Id _ _) _ = pi1Comp _ (pi1Id _ _)
    rw [p_comp_id, p_id_comp]
  | fwd f p0 ih =>
    show pi1Comp (pi1Comp (pi1OfHom (C.tensorHom f (C.id B'))) (WR C B' (Quot.mk _ p0))) _ =
      pi1Comp _ (pi1Comp (pi1OfHom (C.tensorHom f (C.id B))) (WR C B (Quot.mk _ p0)))
    rw [p_assoc, ih, ← p_assoc, edge, p_assoc]
  | bwd f p0 ih =>
    show pi1Comp (pi1Comp (pi1Inv (pi1OfHom (C.tensorHom f (C.id B'))))
        (WR C B' (Quot.mk _ p0))) _ =
      pi1Comp _ (pi1Comp (pi1Inv (pi1OfHom (C.tensorHom f (C.id B)))) (WR C B (Quot.mk _ p0)))
    rw [p_assoc, ih, ← p_assoc, comm_inv _ _ _ _ (edge C f q).symm, p_assoc]

theorem interchange {A A' B B' : C.Obj} (p : Pi1 C.toSmallCat A A')
    (q : Pi1 C.toSmallCat B B') :
    pi1Comp (WR C B' p) (WL C A q) = pi1Comp (WL C A' q) (WR C B p) := by
  induction p using Quot.ind with
  | _ p => exact interchange_z C p q

end Mon
end OMA.P512737
namespace OMA.P512737
open OMA.S_mo_512737

section Cast
variable {C : SmallCat}

def castP {X X' Y Y' : C.Obj} (hX : X = X') (hY : Y = Y') (p : Pi1 C X Y) : Pi1 C X' Y' :=
  hX ▸ hY ▸ p

theorem castP_comp {X X' Y Y' Z Z' : C.Obj} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    (q : Pi1 C Y Z) (p : Pi1 C X Y) :
    castP hX hZ (pi1Comp q p) = pi1Comp (castP hY hZ q) (castP hX hY p) := by
  subst hX hY hZ; rfl

theorem castP_hom {X X' Y Y' : C.Obj} (hX : X = X') (hY : Y = Y') (f : C.Hom X Y) :
    castP hX hY (pi1OfHom f) = pi1OfHom (C.homCast hX hY f) := by
  subst hX hY; rfl

theorem castP_inv {X X' Y Y' : C.Obj} (hX : X = X') (hY : Y = Y') (p : Pi1 C X Y) :
    castP hY hX (pi1Inv p) = pi1Inv (castP hX hY p) := by
  subst hX hY; rfl

theorem castP_id {X X' : C.Obj} (hX : X = X') :
    castP hX hX (pi1Id C X) = pi1Id C X' := by
  subst hX; rfl

theorem homCast_comp {X X' Y Y' Z Z' : C.Obj} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.homCast hX hZ (C.comp g f) = C.comp (C.homCast hY hZ g) (C.homCast hX hY f) := by
  subst hX hY hZ; rfl

end Cast

section Mon2
variable (C : StrictMonCat)

theorem castWR {A B : C.Obj} (p : ZigZag C.toSmallCat A B) :
    castP (C.tensor_unit A) (C.tensor_unit B) (WR C C.unit (Quot.mk _ p)) = Quot.mk _ p := by
  induction p with
  | nil => exact castP_id _
  | fwd f p0 ih =>
    show castP _ _ (pi1Comp (pi1OfHom (C.tensorHom f (C.id C.unit))) (WR C C.unit (Quot.mk _ p0))) = _
    rw [castP_comp _ (C.tensor_unit _) _, ih, castP_hom, C.tensor_unit_hom]
    rfl
  | bwd f p0 ih =>
    show castP _ _ (pi1Comp (pi1Inv (pi1OfHom (C.tensorHom f (C.id C.unit))))
      (WR C C.unit (Quot.mk _ p0))) = _
    rw [castP_comp _ (C.tensor_unit _) _, ih, castP_inv, castP_hom, C.tensor_unit_hom]
    rfl

theorem castWL {A B : C.Obj} (p : ZigZag C.toSmallCat A B) :
    castP (C.unit_tensor A) (C.unit_tensor B) (WL C C.unit (Quot.mk _ p)) = Quot.mk _ p := by
  induction p with
  | nil => exact castP_id _
  | fwd f p0 ih =>
    show castP _ _ (pi1Comp (pi1OfHom (C.tensorHom (C.id C.unit) f)) (WL C C.unit (Quot.mk _ p0))) = _
    rw [castP_comp _ (C.unit_tensor _) _, ih, castP_hom, C.unit_tensor_hom]
    rfl
  | bwd f p0 ih =>
    show castP _ _ (pi1Comp (pi1Inv (pi1OfHom (C.tensorHom (C.id C.unit) f)))
      (WL C C.unit (Quot.mk _ p0))) = _
    rw [castP_comp _ (C.unit_tensor _) _, ih, castP_inv, castP_hom, C.unit_tensor_hom]
    rfl

theorem EH (α β : Pi1 C.toSmallCat C.unit C.unit) : pi1Comp α β = pi1Comp β α := by
  induction α using Quot.ind with
  | _ a =>
  induction β using Quot.ind with
  | _ b =>
  have e1 := castWR C a
  have e2 := castWL C b
  have hI : C.tensor_unit C.unit = C.unit_tensor C.unit := rfl
  rw [hI] at e1
  rw [← e1, ← e2, ← castP_comp, ← castP_comp]
  exact congrArg (castP _ _) (interchange C _ _)

theorem tensor_closed (W1 W2 : C.Hom C.unit C.unit) :
    C.comp W1 W2 = C.toSmallCat.homCast (C.unit_tensor C.unit) (C.unit_tensor C.unit)
      (C.tensorHom W1 W2) := by
  have e : C.tensorHom W1 W2 = C.comp (C.tensorHom W1 (C.id C.unit)) (C.tensorHom (C.id C.unit) W2) := by
    rw [← C.tensor_comp, C.comp_id, C.id_comp]
  rw [e, homCast_comp _ (C.unit_tensor C.unit) _, C.unit_tensor_hom]
  have h2 := C.tensor_unit_hom W1
  have hI : C.tensor_unit C.unit = C.unit_tensor C.unit := rfl
  rw [hI] at h2
  rw [h2]

theorem part1 :
      (∀ (α β : Pi1 C.toSmallCat C.unit C.unit), pi1Comp α β = pi1Comp β α) ∧
      (∀ (W1 W2 : C.Hom C.unit C.unit),
        pi1OfHom (C.comp W1 W2) =
          pi1OfHom (C.toSmallCat.homCast (C.unit_tensor C.unit) (C.unit_tensor C.unit)
            (C.tensorHom W1 W2))) :=
  ⟨EH C, fun W1 W2 => by rw [← tensor_closed]⟩

end Mon2

section Dag
variable {C : SmallCat}

def qk {X Y : C.Obj} (p : ZigZag C X Y) : Pi1 C X Y := Quot.mk _ p

theorem qk_fwd {X Y Z : C.Obj} (f : C.Hom Y Z) (p : ZigZag C X Y) :
    qk (ZigZag.fwd f p) = pi1Comp (pi1OfHom f) (qk p) := rfl

theorem qk_bwd {X Y Z : C.Obj} (f : C.Hom Z Y) (p : ZigZag C X Y) :
    qk (ZigZag.bwd f p) = pi1Comp (pi1Inv (pi1OfHom f)) (qk p) := rfl

theorem comm_alg {G : Type} [Group G] (hc : ∀ x y : G, x * y = y * x) (a b c d : G) :
    a * (b⁻¹ * (c * d⁻¹)) = (a * c) * (d * b)⁻¹ := by
  rw [mul_inv_rev, ← mul_assoc b⁻¹ c, hc b⁻¹ c, mul_assoc c, mul_assoc a c]

theorem dag_aux (S : C.Obj) (dagger : ∀ {A B : C.Obj}, C.Hom A B → C.Hom B A)
    (hc : ∀ x y : Pi1 C S S, x * y = y * x) :
    ∀ {A : C.Obj} (p : ZigZag C S A), ∃ (r : C.Hom A S) (Wp Wm : C.Hom S S),
      pi1Comp (pi1OfHom r) (qk p) = pi1Comp (pi1OfHom Wp) (pi1Inv (pi1OfHom Wm)) := by
  intro A p
  induction p with
  | nil =>
    refine ⟨C.id S, C.id S, C.id S, ?_⟩
    rw [hom_id]
    rfl
  | @fwd Y Z f p0 ih =>
    obtain ⟨r, Wp, Wm, h⟩ := ih
    let s : C.Hom S Y := dagger r
    let r' : C.Hom Z S := C.comp r (dagger f)
    refine ⟨r', C.comp (C.comp (C.comp r' f) s) Wp, C.comp Wm (C.comp r s), ?_⟩
    have k1 : pi1Comp (pi1Inv (pi1OfHom (C.comp r s))) (pi1OfHom r) = pi1Inv (pi1OfHom s) := by
      apply p_inv_unique
      rw [p_assoc, ← hom_comp, p_inv_comp]
    have k2 : pi1OfHom (C.comp r' f) = pi1Comp (pi1OfHom (C.comp (C.comp r' f) s))
        (pi1Comp (pi1Inv (pi1OfHom (C.comp r s))) (pi1OfHom r)) := by
      rw [k1, hom_comp (C.comp r' f) s, p_assoc, p_comp_inv, p_comp_id]
    rw [qk_fwd, ← p_assoc, ← hom_comp, k2, p_assoc, p_assoc, h, hom_comp _ Wp, hom_comp Wm]
    exact comm_alg hc _ _ _ _
  | @bwd Y Z f p0 ih =>
    obtain ⟨r, Wp, Wm, h⟩ := ih
    refine ⟨C.comp r f, Wp, Wm, ?_⟩
    rw [qk_bwd, hom_comp, p_assoc, ← p_assoc (pi1OfHom f), p_comp_inv, p_id_comp, h]

theorem dag_full (S : C.Obj) (dagger : ∀ {A B : C.Obj}, C.Hom A B → C.Hom B A)
    (hc : ∀ x y : Pi1 C S S, x * y = y * x) (γ : Pi1 C S S) :
    ∃ Wp Wm : C.Hom S S, γ = pi1Comp (pi1OfHom Wp) (pi1Inv (pi1OfHom Wm)) := by
  have hγ : ∃ (r : C.Hom S S) (Wp Wm : C.Hom S S),
      pi1Comp (pi1OfHom r) γ = pi1Comp (pi1OfHom Wp) (pi1Inv (pi1OfHom Wm)) := by
    induction γ using Quot.ind with
    | _ p => exact dag_aux S dagger hc p
  obtain ⟨r, Wp, Wm, h⟩ := hγ
  refine ⟨Wp, C.comp Wm r, ?_⟩
  have h' : pi1OfHom r * γ = pi1OfHom Wp * (pi1OfHom Wm)⁻¹ := h
  show γ = pi1OfHom Wp * (pi1OfHom (C.comp Wm r))⁻¹
  rw [hom_comp]
  show _ = pi1OfHom Wp * (pi1OfHom Wm * pi1OfHom r)⁻¹
  rw [eq_inv_mul_of_mul_eq h', mul_inv_rev, hc (pi1OfHom r)⁻¹, mul_assoc, hc (pi1OfHom Wm)⁻¹]

end Dag

theorem part2 (C : StrictMonCat) (dagger : ∀ {A B : C.Obj}, C.Hom A B → C.Hom B A) :
      (∀ γ : Pi1 C.toSmallCat C.unit C.unit,
        ∃ Wp Wm : C.Hom C.unit C.unit,
          γ = pi1Comp (pi1OfHom Wp) (pi1Inv (pi1OfHom Wm))) ∧
      ((∀ W : C.Hom C.unit C.unit,
          ∃ W' : C.Hom C.unit C.unit,
            pi1Comp (pi1OfHom W) (pi1OfHom W') = pi1Id C.toSmallCat C.unit) →
        ∀ γ : Pi1 C.toSmallCat C.unit C.unit,
          ∃ W : C.Hom C.unit C.unit, γ = pi1OfHom W) := by
  have hc : ∀ x y : Pi1 C.toSmallCat C.unit C.unit, x * y = y * x := EH C
  refine ⟨dag_full C.unit dagger hc, fun hinv γ => ?_⟩
  obtain ⟨Wp, Wm, h⟩ := dag_full C.unit dagger hc γ
  obtain ⟨W', hW'⟩ := hinv Wm
  refine ⟨C.comp Wp W', ?_⟩
  rw [h, hom_comp, ← p_inv_unique' _ _ hW']

end OMA.P512737
namespace OMA.P512737
open OMA.S_mo_512737

abbrev K : SmallCat := cob2Cat.toSmallCat

def cls {a b : Nat} (e : Cob2Expr a b) : Pi1 K a b := pi1OfHom (C := K) (Quot.mk (@Cob2Rel a b) e)

theorem cq {a b : Nat} {e1 e2 : Cob2Expr a b} (h : Cob2Rel e1 e2) : cls e1 = cls e2 := by
  unfold cls; rw [Quot.sound h]

theorem cls_comp {a b c : Nat} (g : Cob2Expr b c) (f : Cob2Expr a b) :
    cls (Cob2Expr.comp g f) = pi1Comp (cls g) (cls f) :=
  hom_comp (C := K) (Quot.mk _ g) (Quot.mk _ f)

theorem cls_id (n : Nat) : cls (Cob2Expr.id n) = pi1Id K n := hom_id (C := K) n

def T : (n : Nat) → Cob2Expr 0 n
  | 0 => Cob2Expr.id 0
  | n + 1 => Cob2Expr.tensor (T n) Cob2Expr.cup

def tau (n : Nat) : Pi1 K (0 : Nat) n := cls (T n)

def zz : Pi1 K (0 : Nat) (0 : Nat) := cls (Cob2Expr.comp Cob2Expr.cap Cob2Expr.cup)

def psiE : {a b : Nat} → Cob2Expr a b → Int
  | _, _, Cob2Expr.id _ => 0
  | _, _, Cob2Expr.comp g f => psiE g + psiE f
  | _, _, Cob2Expr.tensor f g => psiE f + psiE g
  | _, _, Cob2Expr.cup => 0
  | _, _, Cob2Expr.cap => 1
  | _, _, Cob2Expr.pair => 0
  | _, _, Cob2Expr.copair => -1

theorem Tadd (x : Nat) : ∀ y : Nat,
    Cob2Rel (a := 0) (b := x + y) (Cob2Expr.tensor (T x) (T y)) (T (x + y))
  | 0 => Cob2Rel.tensor_unit_hom (T x)
  | y + 1 => Cob2Rel.trans (Cob2Rel.symm (Cob2Rel.tensor_assoc (T x) (T y) Cob2Expr.cup))
      (Cob2Rel.congrTensor (Tadd x y) (Cob2Rel.refl _))

theorem M4 : Cob2Rel (a := 0) (b := 1) (T 1) Cob2Expr.cup :=
  Cob2Rel.unit_tensor_hom Cob2Expr.cup

theorem T2rel : Cob2Rel (a := 0) (b := 2) (T 2)
    (Cob2Expr.comp (Cob2Expr.tensor Cob2Expr.cup (Cob2Expr.id 1)) Cob2Expr.cup) :=
  Cob2Rel.trans (Cob2Rel.congrTensor M4 (Cob2Rel.refl Cob2Expr.cup))
    (Cob2Rel.trans
      (Cob2Rel.congrTensor (Cob2Rel.symm (Cob2Rel.comp_id Cob2Expr.cup))
        (Cob2Rel.symm (Cob2Rel.id_comp Cob2Expr.cup)))
      (Cob2Rel.trans (Cob2Rel.tensor_comp Cob2Expr.cup (Cob2Expr.id 0) (Cob2Expr.id 1) Cob2Expr.cup)
        (Cob2Rel.congrComp (Cob2Rel.refl _) M4)))

theorem M5 : Cob2Rel (a := 0) (b := 1) (Cob2Expr.comp Cob2Expr.pair (T 2)) (T 1) :=
  Cob2Rel.trans (Cob2Rel.congrComp (Cob2Rel.refl _) T2rel)
    (Cob2Rel.trans (Cob2Rel.symm (Cob2Rel.comp_assoc _ _ _))
      (Cob2Rel.trans (Cob2Rel.congrComp Cob2Rel.unit_law (Cob2Rel.refl _))
        (Cob2Rel.trans (Cob2Rel.id_comp _) (Cob2Rel.symm M4))))

end OMA.P512737
namespace OMA.P512737
open OMA.S_mo_512737

instance G0grp : Group (Pi1 K (0 : Nat) (0 : Nat)) := pi1Group (C := K) (0 : Nat)

def s2e : Cob2Expr 0 0 := Cob2Expr.comp Cob2Expr.cap Cob2Expr.cup

theorem M6 : Cob2Rel (a := 0) (b := 1)
    (Cob2Expr.comp (Cob2Expr.tensor Cob2Expr.cap (Cob2Expr.id 1)) (T 2))
    (Cob2Expr.comp (T 1) s2e) :=
  Cob2Rel.trans (Cob2Rel.congrComp (Cob2Rel.refl _) T2rel)
  (Cob2Rel.trans (Cob2Rel.symm (Cob2Rel.comp_assoc _ _ _))
  (Cob2Rel.trans (Cob2Rel.congrComp
      (Cob2Rel.symm (Cob2Rel.tensor_comp Cob2Expr.cap Cob2Expr.cup (Cob2Expr.id 1) (Cob2Expr.id 1)))
      (Cob2Rel.refl _))
  (Cob2Rel.trans (Cob2Rel.congrComp
      (Cob2Rel.congrTensor (Cob2Rel.refl s2e) (Cob2Rel.id_comp (Cob2Expr.id 1))) (Cob2Rel.refl _))
  (Cob2Rel.trans (Cob2Rel.congrComp (Cob2Rel.refl _) (Cob2Rel.symm M4))
  (Cob2Rel.trans (Cob2Rel.symm (Cob2Rel.tensor_comp s2e (Cob2Expr.id 0) (Cob2Expr.id 1) Cob2Expr.cup))
  (Cob2Rel.trans (Cob2Rel.congrTensor (Cob2Rel.comp_id s2e) (Cob2Rel.id_comp Cob2Expr.cup))
  (Cob2Rel.trans (Cob2Rel.congrTensor (Cob2Rel.symm (Cob2Rel.id_comp s2e))
      (Cob2Rel.symm (Cob2Rel.comp_id Cob2Expr.cup)))
  (Cob2Rel.trans (Cob2Rel.tensor_comp (Cob2Expr.id 0) s2e Cob2Expr.cup (Cob2Expr.id 0))
    (Cob2Rel.congrComp (Cob2Rel.refl _) (Cob2Rel.tensor_unit_hom s2e))))))))))

theorem counitRel : Cob2Rel (a := 1) (b := 1)
    (Cob2Expr.comp (Cob2Expr.tensor Cob2Expr.cap (Cob2Expr.id 1)) Cob2Expr.copair)
    (Cob2Expr.id 1) := Cob2Rel.counit_law

theorem M1 {a b c d : Nat} (f : Cob2Expr a b) (g : Cob2Expr c d) :
    cls (Cob2Expr.tensor f g) = pi1Comp (WR cob2Cat d (cls f)) (WL cob2Cat a (cls g)) := by
  rw [cq (Cob2Rel.trans (Cob2Rel.congrTensor (Cob2Rel.symm (Cob2Rel.comp_id f))
    (Cob2Rel.symm (Cob2Rel.id_comp g))) (Cob2Rel.tensor_comp f (Cob2Expr.id a) (Cob2Expr.id d) g)),
    cls_comp]
  rfl

theorem M2 (x y : Nat) :
    tau (x + y) = pi1Comp (WL cob2Cat x (tau y)) (WR cob2Cat (0 : Nat) (tau x)) := by
  unfold tau
  rw [cq (Cob2Rel.symm (Tadd x y))]
  rw [cq (Cob2Rel.trans (Cob2Rel.congrTensor (Cob2Rel.symm (Cob2Rel.id_comp (T x)))
    (Cob2Rel.symm (Cob2Rel.comp_id (T y)))) (Cob2Rel.tensor_comp (Cob2Expr.id x) (T x) (T y) (Cob2Expr.id 0))),
    cls_comp]
  rfl

def wr0 : Pi1 K (0 : Nat) (0 : Nat) →* Pi1 K (0 : Nat) (0 : Nat) :=
  MonoidHom.mk' (fun x => WR cob2Cat (0 : Nat) x) (fun x y => WR_comp cob2Cat (0 : Nat) x y)

def wl0 : Pi1 K (0 : Nat) (0 : Nat) →* Pi1 K (0 : Nat) (0 : Nat) :=
  MonoidHom.mk' (fun x => WL cob2Cat (0 : Nat) x) (fun x y => WL_comp cob2Cat (0 : Nat) x y)

theorem WR0 (k : Int) : WR cob2Cat (0 : Nat) (zz ^ k) = zz ^ k := by
  have h1 : wr0 zz = zz := cq (Cob2Rel.tensor_unit_hom s2e)
  have h2 := map_zpow wr0 zz k
  rw [h1] at h2
  exact h2

theorem WL0 (k : Int) : WL cob2Cat (0 : Nat) (zz ^ k) = zz ^ k := by
  have h1 : wl0 zz = zz := cq (Cob2Rel.unit_tensor_hom s2e)
  have h2 := map_zpow wl0 zz k
  rw [h1] at h2
  exact h2

theorem Qlem : ∀ {a b : Nat} (e : Cob2Expr a b),
    pi1Comp (cls e) (tau a) = pi1Comp (tau b) (zz ^ psiE e) := by
  intro a b e
  induction e with
  | id n =>
    erw [cls_id, p_id_comp]
  | comp g f ihg ihf =>
    erw [cls_comp, p_assoc, ihf, ← p_assoc, ihg, p_assoc]
    show _ = pi1Comp _ (zz ^ (psiE g + psiE f))
    erw [zpow_add]
    rfl
  | @tensor a b c d f g ihf ihg =>
    erw [M1, M2 a c, M2 b d]
    show _ = pi1Comp _ (zz ^ (psiE f + psiE g))
    erw [p_assoc, ← p_assoc (WL cob2Cat a (cls g)), ← WL_comp, ihg, WL_comp,
      p_assoc (WL cob2Cat a (tau d)), ← interchange cob2Cat (tau a) (zz ^ psiE g), WL0,
      ← p_assoc (WR cob2Cat d (cls f)), interchange cob2Cat (cls f) (tau d),
      p_assoc, ← p_assoc (WR cob2Cat (0 : Nat) (cls f)), ← WR_comp, ihf, WR_comp, WR0, zpow_add]
    exact (congrArg (pi1Comp _) (p_assoc _ _ _)).trans (p_assoc _ _ _).symm
  | cup =>
    show pi1Comp (cls Cob2Expr.cup) (cls (Cob2Expr.id 0)) = pi1Comp (cls (T 1)) (zz ^ (0 : Int))
    erw [cls_id, p_comp_id, zpow_zero, cq M4]
    exact (p_comp_id _).symm
  | cap =>
    show pi1Comp (cls Cob2Expr.cap) (cls (T 1)) = pi1Comp (cls (Cob2Expr.id 0)) (zz ^ (1 : Int))
    erw [cq M4, ← cls_comp, cls_id, p_id_comp, zpow_one]
    rfl
  | pair =>
    show pi1Comp (cls Cob2Expr.pair) (cls (T 2)) = pi1Comp (cls (T 1)) (zz ^ (0 : Int))
    erw [← cls_comp, cq M5, zpow_zero]
    exact (p_comp_id _).symm
  | copair =>
    have hc : pi1Comp (cls (Cob2Expr.tensor Cob2Expr.cap (Cob2Expr.id 1))) (cls Cob2Expr.copair)
        = pi1Id K (1 : Nat) := by
      erw [← cls_comp, cq counitRel, cls_id]
    have h2 : pi1Comp (cls (Cob2Expr.tensor Cob2Expr.cap (Cob2Expr.id 1))) (tau 2) =
        pi1Comp (tau 1) zz := by
      unfold tau
      erw [← cls_comp, cq M6, cls_comp]
      rfl
    have e1 : cls Cob2Expr.copair = pi1Inv (cls (Cob2Expr.tensor Cob2Expr.cap (Cob2Expr.id 1))) :=
      p_inv_unique' _ _ hc
    erw [e1, comm_inv _ _ _ _ h2.symm]
    show _ = pi1Comp _ (zz ^ (-1 : Int))
    erw [zpow_neg_one]
    rfl

end OMA.P512737
namespace OMA.P512737
open OMA.S_mo_512737

theorem psiE_cast {a b a' b' : Nat} (ha : a = a') (hb : b = b') (e : Cob2Expr a b) :
    psiE (Cob2Expr.cast ha hb e) = psiE e := by
  subst ha hb; rfl

theorem psiE_rel {a b : Nat} {e1 e2 : Cob2Expr a b} (h : Cob2Rel e1 e2) : psiE e1 = psiE e2 := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congrComp _ _ ih1 ih2 => simp only [psiE, ih1, ih2]
  | congrTensor _ _ ih1 ih2 => simp only [psiE, ih1, ih2]
  | id_comp f => simp only [psiE, zero_add]
  | comp_id f => simp only [psiE, add_zero]
  | comp_assoc h g f => simp only [psiE, add_assoc]
  | tensor_id a b => simp only [psiE, add_zero]
  | tensor_comp g1 f1 g2 f2 => simp only [psiE]; ring
  | unit_tensor_hom f => rw [psiE_cast]; simp only [psiE, zero_add]
  | tensor_unit_hom f => rw [psiE_cast]; simp only [psiE, add_zero]
  | tensor_assoc x y z => rw [psiE_cast]; simp only [psiE, add_assoc]
  | unit_law => simp only [psiE, psiE_cast]; rfl
  | counit_law => simp only [psiE, psiE_cast]; rfl

def psiH {a b : K.Obj} (f : K.Hom a b) : Int := Quot.lift psiE (fun _ _ h => psiE_rel h) f

noncomputable def psiZ {X Y : K.Obj} (p : ZigZag K X Y) : Int :=
  ZigZag.rec (motive := fun _ _ => Int) 0 (fun f _ ih => psiH f + ih)
    (fun f _ ih => ih - psiH f) p

theorem psiH_comp {a b c : K.Obj} (g : K.Hom b c) (f : K.Hom a b) :
    psiH (K.comp g f) = psiH g + psiH f := by
  induction g using Quot.ind
  induction f using Quot.ind
  rfl

theorem psiZ_rel {X Y : K.Obj} {p q : ZigZag K X Y} (h : Pi1Rel K p q) : psiZ p = psiZ q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congrFwd f _ ih =>
    show psiH f + psiZ _ = psiH f + psiZ _
    rw [ih]
  | congrBwd f _ ih =>
    show psiZ _ - psiH f = psiZ _ - psiH f
    rw [ih]
  | id_elim r =>
    show psiH (Quot.mk _ (Cob2Expr.id _)) + psiZ r = psiZ r
    show (0 : Int) + psiZ r = psiZ r
    simp
  | comp_law g f r =>
    show psiH (K.comp g f) + psiZ r = psiH g + (psiH f + psiZ r)
    rw [psiH_comp, add_assoc]
  | invL f r =>
    show psiH f + psiZ r - psiH f = psiZ r
    ring
  | invR f r =>
    show psiH f + (psiZ r - psiH f) = psiZ r
    ring

noncomputable def phi {X Y : K.Obj} (p : Pi1 K X Y) : Int := Quot.lift psiZ (fun _ _ h => psiZ_rel h) p

theorem psiZ_comp {X Y Z : K.Obj} (q : ZigZag K Y Z) (p : ZigZag K X Y) :
    psiZ (zzComp q p) = psiZ q + psiZ p := by
  induction q with
  | nil => simp [zzComp, psiZ]
  | fwd f q0 ih =>
    show psiH f + psiZ (zzComp q0 p) = psiH f + psiZ q0 + psiZ p
    rw [ih, add_assoc]
  | bwd f q0 ih =>
    show psiZ (zzComp q0 p) - psiH f = psiZ q0 - psiH f + psiZ p
    rw [ih]; ring

theorem phi_comp {X Y Z : K.Obj} (q : Pi1 K Y Z) (p : Pi1 K X Y) :
    phi (pi1Comp q p) = phi q + phi p := by
  induction q using Quot.ind
  induction p using Quot.ind
  exact psiZ_comp _ _

theorem phi_cls {a b : Nat} (e : Cob2Expr a b) : phi (cls e) = psiE e := by
  show psiE e + 0 = psiE e
  simp

theorem pathLem : ∀ {S n : K.Obj} (p : ZigZag K S n),
    qk p = pi1Comp (tau n) (pi1Comp (zz ^ psiZ p) (pi1Inv (tau S))) := by
  intro S n p
  induction p with
  | nil =>
    show pi1Id K S = pi1Comp (tau S) (pi1Comp (zz ^ (0 : Int)) (pi1Inv (tau S)))
    erw [zpow_zero, p_id_comp, p_comp_inv]
  | @fwd Y Z f p0 ih =>
    induction f using Quot.ind with
    | _ e =>
    erw [qk_fwd, ih]
    show pi1Comp (cls e) _ = pi1Comp (tau Z) (pi1Comp (zz ^ (psiE e + psiZ p0)) (pi1Inv (tau S)))
    erw [← p_assoc, Qlem, p_assoc, zpow_add, p_assoc]
  | @bwd Y Z f p0 ih =>
    induction f using Quot.ind with
    | _ e =>
    erw [qk_bwd, ih]
    show pi1Comp (pi1Inv (cls e)) _ =
      pi1Comp (tau Z) (pi1Comp (zz ^ (psiZ p0 - psiE e)) (pi1Inv (tau S)))
    erw [← p_assoc, comm_inv _ _ _ _ (Qlem e).symm, p_assoc,
      show psiZ p0 - psiE e = -psiE e + psiZ p0 by ring, zpow_add, zpow_neg, p_assoc]
    rfl

theorem loopLem (γ : Pi1 K (0 : Nat) (0 : Nat)) : γ = zz ^ phi γ := by
  induction γ using Quot.ind with
  | _ p =>
  have h := pathLem p
  have h0 : tau 0 = pi1Id K (0 : Nat) := cls_id 0
  erw [h0, p_id_comp] at h
  exact h.trans (p_comp_id _)

theorem phi_one : phi (1 : Pi1 K (0 : Nat) (0 : Nat)) = 0 := rfl

theorem phi_mul (x y : Pi1 K (0 : Nat) (0 : Nat)) : phi (x * y) = phi x + phi y := phi_comp x y

theorem phi_z : phi zz = 1 := rfl

theorem phi_zpow (k : Int) : phi (zz ^ k) = k := by
  induction k using Int.induction_on with
  | zero => rw [zpow_zero]; rfl
  | succ n ih => rw [zpow_add_one, phi_mul, ih, phi_z]
  | pred n ih =>
    have hi : phi zz⁻¹ = -1 := by
      have := phi_mul zz⁻¹ zz
      rw [inv_mul_cancel, phi_one, phi_z] at this
      omega
    rw [zpow_sub_one, phi_mul, ih, hi]
    ring

theorem phi_inj (x y : Pi1 K (0 : Nat) (0 : Nat)) (h : phi x = phi y) : x = y := by
  rw [loopLem x, loopLem y, h]

theorem chi_psi : ∀ {a b : Nat} (e : Cob2Expr a b), chiExpr e + (a : Int) - (b : Int) = 2 * psiE e := by
  intro a b e
  induction e with
  | id n => simp [chiExpr, psiE]
  | comp g f ihg ihf => simp only [chiExpr, psiE]; omega
  | tensor f g ihf ihg => simp only [chiExpr, psiE]; push_cast; omega
  | cup => simp [chiExpr, psiE]
  | cap => simp [chiExpr, psiE]
  | pair => simp [chiExpr, psiE]
  | copair => simp [chiExpr, psiE]

theorem psi_handle : ∀ g : Nat, psiE (handlePow g) = -(g : Int)
  | 0 => rfl
  | g + 1 => by
    show psiE Cob2Expr.pair + psiE Cob2Expr.copair + psiE (handlePow g) = _
    rw [psi_handle g]
    simp [psiE]

def s2pow : Nat → Cob2Expr 0 0
  | 0 => Cob2Expr.id 0
  | n + 1 => Cob2Expr.comp s2e (s2pow n)

theorem psi_s2pow : ∀ n : Nat, psiE (s2pow n) = n
  | 0 => rfl
  | n + 1 => by
    show psiE s2e + psiE (s2pow n) = _
    rw [psi_s2pow n]
    show (1 : Int) + 0 + n = _
    push_cast; ring

def closedOf : Int → Cob2Expr 0 0
  | Int.ofNat n => s2pow n
  | Int.negSucc n => Cob2Expr.comp Cob2Expr.cap (Cob2Expr.comp (handlePow (n + 2)) Cob2Expr.cup)

theorem psi_closedOf (k : Int) : psiE (closedOf k) = k := by
  cases k with
  | ofNat n => exact psi_s2pow n
  | negSucc n =>
    show psiE Cob2Expr.cap + (psiE (handlePow (n + 2)) + psiE Cob2Expr.cup) = _
    rw [psi_handle]
    simp [psiE, Int.negSucc_eq]
    ring

theorem phi_genus (g : Nat) : phi (pi1OfHom (C := K) (genusSurf g)) = 1 - Int.ofNat g := by
  show phi (cls (Cob2Expr.comp Cob2Expr.cap (Cob2Expr.comp (handlePow g) Cob2Expr.cup))) = _
  rw [phi_cls]
  show psiE Cob2Expr.cap + (psiE (handlePow g) + psiE Cob2Expr.cup) = _
  rw [psi_handle]
  simp [psiE]
  ring

theorem part3 :
    (pi1OfHom (genusSurf 1) = pi1Id cob2Cat.toSmallCat cob2Cat.unit ∧
     pi1Comp (pi1OfHom (genusSurf 2)) (pi1OfHom s2Cob) = pi1Id cob2Cat.toSmallCat cob2Cat.unit ∧
     (∀ γ : Pi1 cob2Cat.toSmallCat cob2Cat.unit cob2Cat.unit,
       ∃ W : cob2Cat.Hom cob2Cat.unit cob2Cat.unit, γ = pi1OfHom W) ∧
     ∃ φ : Pi1 cob2Cat.toSmallCat cob2Cat.unit cob2Cat.unit → Int,
       (∀ α β, φ (pi1Comp α β) = φ α + φ β) ∧
       (∀ α β, φ α = φ β → α = β) ∧
       (∀ k : Int, ∃ α, φ α = k) ∧
       φ (pi1OfHom s2Cob) = 1 ∧
       φ (pi1OfHom (genusSurf 1)) = 0 ∧
       (∀ g : Nat, φ (pi1OfHom (genusSurf g)) = 1 - Int.ofNat g) ∧
       (∀ e : Cob2Expr 0 0, 2 * φ (pi1OfHom (Quot.mk (@Cob2Rel 0 0) e)) = chiExpr e)) := by
  refine ⟨?_, ?_, ?_, ⟨fun x => phi x, fun α β => phi_comp α β, fun α β h => phi_inj α β h,
    fun k => ⟨zz ^ k, phi_zpow k⟩, rfl, ?_, phi_genus, fun e => ?_⟩⟩
  · apply phi_inj
    exact (phi_genus 1).trans (by rfl)
  · apply phi_inj
    have h1 := phi_genus 2
    have h2 := phi_comp (pi1OfHom (C := K) (genusSurf 2)) (pi1OfHom (C := K) s2Cob)
    erw [h2, h1]
  · intro γ
    refine ⟨Quot.mk _ (closedOf (phi γ)), phi_inj _ _ ?_⟩
    show phi γ = phi (cls (closedOf (phi γ)))
    rw [phi_cls, psi_closedOf]
  · exact (phi_genus 1).trans (by rfl)
  · show 2 * phi (cls e) = chiExpr e
    rw [phi_cls, ← chi_psi]
    simp

end OMA.P512737

theorem OMA.solution : type_of% @OMA.S_mo_512737.main :=
  ⟨fun C => OMA.P512737.part1 C, fun C dagger => OMA.P512737.part2 C dagger, OMA.P512737.part3⟩
