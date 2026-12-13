import OMAStatements.S_mo_483387
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_483387

section Gen
variable (C : PointedShiftCat)

/-- iterated suspension on morphisms -/
def ssh : (n : Nat) → {A B : C.Obj} → C.Hom A B → C.Hom (iterSusp C n A) (iterSusp C n B)
  | 0, _, _, f => f
  | n + 1, _, _, f => C.suspMap (ssh n f)

/-- shift of a graded morphism -/
def sh : (m : Nat) → {n : Nat} → {Y Z : C.Obj} → C.Hom Y (iterSusp C n Z) →
    C.Hom (iterSusp C m Y) (iterSusp C (n + m) Z)
  | 0, _, _, _, g => g
  | m + 1, _, _, _, g => C.suspMap (sh m g)

def zmap (A B : C.Obj) : C.Hom A B := C.comp (C.fromZero B) (C.toZero A)

def IsZ (Z : C.Obj) : Prop :=
  (∀ A (f g : C.Hom A Z), f = g) ∧ (∀ B (f g : C.Hom Z B), f = g)

end Gen

theorem zero_isZ (C : PointedShiftCat) : IsZ C C.zero :=
  ⟨fun _ f g => (C.toZero_unique f).trans (C.toZero_unique g).symm,
   fun _ f g => (C.fromZero_unique f).trans (C.fromZero_unique g).symm⟩

theorem susp_isZ (C : PointedShiftCat) (Z : C.Obj) (hZ : IsZ C Z) : IsZ C (C.suspObj Z) := by
  -- loop (susp Z) is zero-like via the unit isomorphism
  have hL : IsZ C (C.loopObj (C.suspObj Z)) := by
    constructor
    · intro A f g
      have hf : f = C.comp (C.unit Z) (C.comp (C.unitInv Z) f) := by
        rw [C.comp_assoc, C.inv_unit, C.id_comp]
      have hg : g = C.comp (C.unit Z) (C.comp (C.unitInv Z) g) := by
        rw [C.comp_assoc, C.inv_unit, C.id_comp]
      rw [hf, hg, hZ.1 A (C.comp (C.unitInv Z) f) (C.comp (C.unitInv Z) g)]
    · intro B f g
      have hf : f = C.comp (C.comp f (C.unit Z)) (C.unitInv Z) := by
        rw [← C.comp_assoc, C.inv_unit, C.comp_id]
      have hg : g = C.comp (C.comp g (C.unit Z)) (C.unitInv Z) := by
        rw [← C.comp_assoc, C.inv_unit, C.comp_id]
      rw [hf, hg, hZ.2 B (C.comp f (C.unit Z)) (C.comp g (C.unit Z))]
  constructor
  · intro A f g
    have key : ∀ h : C.Hom A (C.suspObj Z),
        h = C.comp (C.comp (C.counit (C.suspObj Z)) (C.suspMap (C.loopMap h))) (C.counitInv A) := by
      intro h
      rw [← C.counit_nat, ← C.comp_assoc, C.counit_inv, C.comp_id]
    rw [key f, key g, hL.1 _ (C.loopMap f) (C.loopMap g)]
  · intro B f g
    have key : ∀ h : C.Hom (C.suspObj Z) B,
        h = C.comp (C.comp (C.counit B) (C.suspMap (C.loopMap h))) (C.counitInv (C.suspObj Z)) := by
      intro h
      rw [← C.counit_nat, ← C.comp_assoc, C.counit_inv, C.comp_id]
    rw [key f, key g, hL.2 _ (C.loopMap f) (C.loopMap g)]

theorem iter_isZ (C : PointedShiftCat) (n : Nat) : IsZ C (iterSusp C n C.zero) := by
  induction n with
  | zero => exact zero_isZ C
  | succ n ih => exact susp_isZ C _ ih

theorem zmap_comp_left (C : PointedShiftCat) {A B D : C.Obj} (f : C.Hom A B) :
    C.comp (zmap C B D) f = zmap C A D := by
  unfold zmap
  rw [← C.comp_assoc, C.toZero_unique (C.comp (C.toZero B) f)]

theorem zmap_comp_right (C : PointedShiftCat) {A B D : C.Obj} (g : C.Hom B D) :
    C.comp g (zmap C A B) = zmap C A D := by
  unfold zmap
  rw [C.comp_assoc, C.fromZero_unique (C.comp g (C.fromZero B))]

theorem ssh_id (C : PointedShiftCat) (n : Nat) (A : C.Obj) : ssh C n (C.id A) = C.id (iterSusp C n A) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ssh, ih, C.susp_id]; rfl

theorem ssh_comp (C : PointedShiftCat) (n : Nat) {A B D : C.Obj} (g : C.Hom B D) (f : C.Hom A B) :
    ssh C n (C.comp g f) = C.comp (ssh C n g) (ssh C n f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ssh]; rw [ih, C.susp_comp]; rfl

theorem sh_comp (C : PointedShiftCat) (m : Nat) {n : Nat} {B V Z : C.Obj}
    (a : C.Hom V (iterSusp C n Z)) (b : C.Hom B V) :
    sh C m (C.comp a b) = C.comp (sh C m a) (ssh C m b) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sh, ssh]; rw [ih, C.susp_comp]; rfl

theorem sh_ssh (C : PointedShiftCat) (m : Nat) {n : Nat} {B X Y : C.Obj}
    (f : C.Hom X Y) (x : C.Hom B (iterSusp C n X)) :
    sh C m (C.comp (ssh C n f) x) = C.comp (ssh C (n + m) f) (sh C m x) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sh, ssh, ih, C.susp_comp]; rfl

theorem sh_zmap (C : PointedShiftCat) (m : Nat) {n : Nat} {B Z : C.Obj} :
    ∃ u : C.Hom (iterSusp C m B) (iterSusp C m C.zero), ∃ v : C.Hom (iterSusp C m C.zero) (iterSusp C (n + m) Z),
      sh C m (zmap C B (iterSusp C n Z)) = C.comp v u := by
  refine ⟨ssh C m (C.toZero B), sh C m (C.fromZero (iterSusp C n Z)), ?_⟩
  unfold zmap
  rw [sh_comp]

theorem comp_through_Z (C : PointedShiftCat) {A B D Z : C.Obj} (hZ : IsZ C Z)
    (v : C.Hom Z D) (u : C.Hom B Z) (f : C.Hom A B) :
    C.comp (C.comp v u) f = zmap C A D := by
  have e1 : C.comp u f = C.comp (C.fromZero Z) (C.toZero A) := hZ.1 _ _ _
  have e2 : C.comp v (C.fromZero Z) = C.fromZero D := C.fromZero_unique _
  rw [← C.comp_assoc, e1, C.comp_assoc, e2]; rfl

theorem sh_zmap_comp (C : PointedShiftCat) (m : Nat) {n : Nat} {A B Z : C.Obj}
    (f : C.Hom A (iterSusp C m B)) :
    C.comp (sh C m (zmap C B (iterSusp C n Z))) f = zmap C A (iterSusp C (n + m) Z) := by
  obtain ⟨u, v, e⟩ := sh_zmap C m (n := n) (B := B) (Z := Z)
  rw [e]
  exact comp_through_Z C (iter_isZ C m) v u f

theorem susp_heq (C : PointedShiftCat) {A B B' : C.Obj} (h : B = B') (g : C.Hom A B) (g' : C.Hom A B')
    (hg : HEq g g') : HEq (C.suspMap g) (C.suspMap g') := by
  subst h; cases eq_of_heq hg; rfl

theorem comp_heq_left (C : PointedShiftCat) {A B D D' : C.Obj} (h : D = D') (a : C.Hom B D)
    (a' : C.Hom B D') (ha : HEq a a') (f : C.Hom A B) : HEq (C.comp a f) (C.comp a' f) := by
  subst h; cases eq_of_heq ha; rfl

theorem iterSusp_add (C : PointedShiftCat) (a b : Nat) (Y : C.Obj) (h : a = b) :
    iterSusp C a Y = iterSusp C b Y := by rw [h]

theorem sh_id_heq (C : PointedShiftCat) (m : Nat) (Y : C.Obj) :
    HEq (sh C m (n := 0) (Z := Y) (C.id Y)) (C.id (iterSusp C m Y)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sh]
    have e : C.id (iterSusp C (m+1) Y) = C.suspMap (C.id (iterSusp C m Y)) := (C.susp_id _).symm
    rw [e]
    exact susp_heq C (iterSusp_add C _ _ Y (Nat.zero_add m)) _ _ ih

theorem sh_sh_heq (C : PointedShiftCat) (m : Nat) {n k : Nat} {X Y Z : C.Obj}
    (h : C.Hom Y (iterSusp C k Z)) (g : C.Hom X (iterSusp C n Y)) :
    HEq (C.comp (sh C (n + m) h) (sh C m g)) (C.comp (sh C m (sh C n h)) (ssh C m g)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show HEq (C.comp (C.suspMap (sh C (n + m) h)) (C.suspMap (sh C m g)))
      (C.comp (C.suspMap (sh C m (sh C n h))) (C.suspMap (ssh C m g)))
    rw [← C.susp_comp, ← C.susp_comp]
    exact susp_heq C (iterSusp_add C _ _ Z (Nat.add_assoc k n m).symm) _ _ ih

def chi (C : PointedShiftCat) : (n : Nat) → (Y : C.Obj) →
    C.Hom (C.suspObj (iterSusp C n Y)) (iterSusp C n (C.suspObj Y))
  | 0, Y => C.id (C.suspObj Y)
  | n + 1, Y => C.suspMap (chi C n Y)

def chiInv (C : PointedShiftCat) : (n : Nat) → (Y : C.Obj) →
    C.Hom (iterSusp C n (C.suspObj Y)) (C.suspObj (iterSusp C n Y))
  | 0, Y => C.id (C.suspObj Y)
  | n + 1, Y => C.suspMap (chiInv C n Y)

theorem chi_chiInv (C : PointedShiftCat) (n : Nat) (Y : C.Obj) :
    C.comp (chi C n Y) (chiInv C n Y) = C.id _ := by
  induction n with
  | zero => exact C.id_comp _
  | succ n ih =>
    exact (C.susp_comp (chi C n Y) (chiInv C n Y)).symm.trans (by rw [ih]; exact C.susp_id _)

theorem chiInv_chi (C : PointedShiftCat) (n : Nat) (Y : C.Obj) :
    C.comp (chiInv C n Y) (chi C n Y) = C.id _ := by
  induction n with
  | zero => exact C.id_comp _
  | succ n ih =>
    exact (C.susp_comp (chiInv C n Y) (chi C n Y)).symm.trans (by rw [ih]; exact C.susp_id _)

def psi (C : PointedShiftCat) (Y : C.Obj) :
    C.Hom (C.loopObj (C.suspObj Y)) (C.suspObj (C.loopObj Y)) :=
  C.comp (C.counitInv Y) (C.unitInv Y)

def phi (C : PointedShiftCat) : (n : Nat) → (Y : C.Obj) →
    C.Hom (C.loopObj (iterSusp C n Y)) (iterSusp C n (C.loopObj Y))
  | 0, Y => C.id (C.loopObj Y)
  | n + 1, Y => C.comp (C.suspMap (phi C n Y)) (psi C (iterSusp C n Y))

theorem unitInv_nat (C : PointedShiftCat) {A B : C.Obj} (h : C.Hom A B) :
    C.comp (C.unitInv B) (C.loopMap (C.suspMap h)) = C.comp h (C.unitInv A) := by
  calc C.comp (C.unitInv B) (C.loopMap (C.suspMap h))
      = C.comp (C.unitInv B) (C.comp (C.comp (C.loopMap (C.suspMap h)) (C.unit A)) (C.unitInv A)) := by
        rw [← C.comp_assoc (C.loopMap (C.suspMap h)), C.inv_unit, C.comp_id]
    _ = C.comp h (C.unitInv A) := by
        rw [C.unit_nat, ← C.comp_assoc, C.comp_assoc (C.unitInv B), C.unit_inv, C.id_comp]

theorem counitInv_nat (C : PointedShiftCat) {A B : C.Obj} (h : C.Hom A B) :
    C.comp (C.counitInv B) h = C.comp (C.suspMap (C.loopMap h)) (C.counitInv A) := by
  calc C.comp (C.counitInv B) h
      = C.comp (C.counitInv B) (C.comp (C.comp h (C.counit A)) (C.counitInv A)) := by
        rw [← C.comp_assoc h, C.counit_inv, C.comp_id]
    _ = C.comp (C.suspMap (C.loopMap h)) (C.counitInv A) := by
        rw [C.counit_nat, ← C.comp_assoc, C.comp_assoc (C.counitInv B), C.inv_counit, C.id_comp]

theorem psi_nat (C : PointedShiftCat) {A B : C.Obj} (h : C.Hom A B) :
    C.comp (psi C B) (C.loopMap (C.suspMap h)) = C.comp (C.suspMap (C.loopMap h)) (psi C A) := by
  unfold psi
  rw [← C.comp_assoc, unitInv_nat, C.comp_assoc, counitInv_nat, ← C.comp_assoc]

theorem chi_sh (C : PointedShiftCat) (m : Nat) {n : Nat} {Y Z : C.Obj}
    (g : C.Hom Y (iterSusp C n Z)) :
    C.comp (chi C (n + m) Z) (C.suspMap (sh C m g)) =
      C.comp (sh C m (C.comp (chi C n Z) (C.suspMap g))) (chi C m Y) := by
  induction m with
  | zero => exact (C.comp_id _).symm
  | succ m ih =>
    show C.comp (C.suspMap (chi C (n + m) Z)) (C.suspMap (C.suspMap (sh C m g))) =
      C.comp (C.suspMap (sh C m (C.comp (chi C n Z) (C.suspMap g)))) (C.suspMap (chi C m Y))
    rw [← C.susp_comp, ih, C.susp_comp]

theorem phi_sh (C : PointedShiftCat) (m : Nat) {n : Nat} {Y Z : C.Obj}
    (g : C.Hom Y (iterSusp C n Z)) :
    C.comp (phi C (n + m) Z) (C.loopMap (sh C m g)) =
      C.comp (sh C m (C.comp (phi C n Z) (C.loopMap g))) (phi C m Y) := by
  induction m with
  | zero => exact (C.comp_id _).symm
  | succ m ih =>
    show C.comp (C.comp (C.suspMap (phi C (n + m) Z)) (psi C (iterSusp C (n + m) Z)))
        (C.loopMap (C.suspMap (sh C m g))) =
      C.comp (C.suspMap (sh C m (C.comp (phi C n Z) (C.loopMap g))))
        (C.comp (C.suspMap (phi C m Y)) (psi C (iterSusp C m Y)))
    rw [← C.comp_assoc, psi_nat, C.comp_assoc, ← C.susp_comp, ih, C.susp_comp, C.comp_assoc]

theorem chiInv_sh_heq (C : PointedShiftCat) (m : Nat) {n : Nat} {X Y : C.Obj}
    (g : C.Hom X (iterSusp C n (C.suspObj Y))) :
    HEq (sh C m (n := n + 1) (C.comp (chiInv C n Y) g)) (C.comp (chiInv C (n + m) Y) (sh C m g)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show HEq (C.suspMap (sh C m (n := n + 1) (C.comp (chiInv C n Y) g)))
      (C.comp (C.suspMap (chiInv C (n + m) Y)) (C.suspMap (sh C m g)))
    rw [← C.susp_comp]
    exact susp_heq C (iterSusp_add C _ _ Y (Nat.succ_add n m)) _ _ ih

theorem zmap_zero_eq (C : PointedShiftCat) (X : C.Obj) : zmap C C.zero X = C.fromZero X := by
  unfold zmap
  rw [C.toZero_unique (C.toZero C.zero), (zero_isZ C).1 _ (C.toZero C.zero) (C.id C.zero), C.comp_id]

def specOf (C : PointedShiftCat) : SpecEnrichedCat where
  Obj := C.Obj
  Map X Y n := C.Hom X (iterSusp C n Y)
  pt X Y n := zmap C X (iterSusp C n Y)
  id X := C.id X
  comp g f := C.comp (sh C _ g) f
  id_comp := by
    intro X Y m f
    apply eq_of_heq
    refine (cast_heq _ _).trans ?_
    have := comp_heq_left C (iterSusp_add C _ _ Y (Nat.zero_add m)) _ _ (sh_id_heq C m Y) f
    exact this.trans (by rw [C.id_comp])
  comp_id := by intro X Y n f; exact C.comp_id f
  comp_assoc := by
    intro W X Y Z m n k h g f
    apply eq_of_heq
    refine HEq.trans ?_ (cast_heq _ _).symm
    show HEq (C.comp (sh C (n + m) h) (C.comp (sh C m g) f))
      (C.comp (sh C m (C.comp (sh C n h) g)) f)
    rw [sh_comp, C.comp_assoc]
    exact comp_heq_left C (iterSusp_add C _ _ Z (Nat.add_assoc k n m).symm) _ _ (sh_sh_heq C m h g) f
  comp_pt_left := by intro X Y Z m n f; exact sh_zmap_comp C m f
  comp_pt_right := by intro X Y Z m n g; exact zmap_comp_right C _
  zero := C.zero
  toZero_unique := by intro X n f; exact (iter_isZ C n).1 _ _ _
  fromZero_unique := by
    intro X n f
    show f = zmap C C.zero (iterSusp C n X)
    rw [zmap_zero_eq]; exact C.fromZero_unique f
  suspObj := C.suspObj
  suspMap {X Y n} f := C.comp (chi C n Y) (C.suspMap f)
  susp_id := by intro X; show C.comp (C.id _) (C.suspMap (C.id X)) = C.id _; rw [C.id_comp, C.susp_id]
  susp_comp := by
    intro X Y Z m n g f
    show C.comp (chi C (n + m) Z) (C.suspMap (C.comp (sh C m g) f)) =
      C.comp (sh C m (C.comp (chi C n Z) (C.suspMap g))) (C.comp (chi C m Y) (C.suspMap f))
    rw [C.susp_comp, C.comp_assoc, chi_sh, C.comp_assoc]
  loopObj := C.loopObj
  loopMap {X Y n} f := C.comp (phi C n Y) (C.loopMap f)
  loop_id := by intro X; show C.comp (C.id _) (C.loopMap (C.id X)) = C.id _; rw [C.id_comp, C.loop_id]
  loop_comp := by
    intro X Y Z m n g f
    show C.comp (phi C (n + m) Z) (C.loopMap (C.comp (sh C m g) f)) =
      C.comp (sh C m (C.comp (phi C n Z) (C.loopMap g))) (C.comp (phi C m Y) (C.loopMap f))
    rw [C.loop_comp, C.comp_assoc, phi_sh, C.comp_assoc]
  unit X := C.unit X
  unitInv X := C.unitInv X
  unit_inv X := C.unit_inv X
  inv_unit X := C.inv_unit X
  unit_nat := by
    intro X Y f
    show C.comp (C.comp (C.id _) (C.loopMap (C.comp (C.id _) (C.suspMap f)))) (C.unit X) = C.comp (C.unit Y) f
    rw [C.id_comp, C.id_comp, C.unit_nat]; rfl
  counit X := C.counit X
  counitInv X := C.counitInv X
  counit_inv X := C.counit_inv X
  inv_counit X := C.inv_counit X
  counit_nat := by
    intro X Y f
    show C.comp f (C.counit X) = C.comp (C.counit Y) (C.comp (C.id _) (C.suspMap (C.comp (C.id _) (C.loopMap f))))
    rw [C.id_comp, C.id_comp, C.counit_nat]; rfl
  shiftFwd {X Y n} f := C.comp (chiInv C n Y) f
  shiftBwd {X Y n} f := C.comp (chi C n Y) f
  shift_bwd_fwd := by
    intro X Y n f
    show C.comp (chi C n Y) (C.comp (chiInv C n Y) f) = f
    rw [C.comp_assoc, chi_chiInv, C.id_comp]
  shift_fwd_bwd := by
    intro X Y n f
    show C.comp (chiInv C n Y) (C.comp (chi C n Y) f) = f
    exact (C.comp_assoc (chiInv C n Y) (chi C n Y) f).trans (by rw [chiInv_chi]; exact C.id_comp f)
  shift_nat_left := by
    intro W X Y m n g f
    apply eq_of_heq
    refine HEq.trans ?_ (cast_heq _ _).symm
    show HEq (C.comp (chiInv C (n + m) Y) (C.comp (sh C m g) f))
      (C.comp (sh C m (n := n + 1) (C.comp (chiInv C n Y) g)) f)
    rw [C.comp_assoc]
    exact (comp_heq_left C (iterSusp_add C _ _ Y (Nat.succ_add n m)) _ _ (chiInv_sh_heq C m g) f).symm

def subOf (S : PointedShiftCat) (U : FullShiftSubcat S) : PointedShiftCat where
  Obj := { X : S.Obj // U.P X }
  Hom X Y := S.Hom X.1 Y.1
  id X := S.id X.1
  comp g f := S.comp g f
  id_comp f := S.id_comp f
  comp_id f := S.comp_id f
  comp_assoc h g f := S.comp_assoc h g f
  zero := ⟨S.zero, U.zero_mem⟩
  toZero X := S.toZero X.1
  fromZero X := S.fromZero X.1
  toZero_unique f := S.toZero_unique f
  fromZero_unique f := S.fromZero_unique f
  suspObj X := ⟨S.suspObj X.1, U.susp_mem X.2⟩
  suspMap f := S.suspMap f
  susp_id X := S.susp_id X.1
  susp_comp g f := S.susp_comp g f
  loopObj X := ⟨S.loopObj X.1, U.loop_mem X.2⟩
  loopMap f := S.loopMap f
  loop_id X := S.loop_id X.1
  loop_comp g f := S.loop_comp g f
  unit X := S.unit X.1
  unitInv X := S.unitInv X.1
  unit_inv X := S.unit_inv X.1
  inv_unit X := S.inv_unit X.1
  unit_nat f := S.unit_nat f
  counit X := S.counit X.1
  counitInv X := S.counitInv X.1
  counit_inv X := S.counit_inv X.1
  inv_counit X := S.inv_counit X.1
  counit_nat f := S.counit_nat f

def underOf (E : SpecEnrichedCat) : PointedShiftCat where
  Obj := E.Obj
  Hom X Y := E.Map X Y 0
  id X := E.id X
  comp g f := E.comp g f
  id_comp f := by have := E.id_comp f; rw [cast_eq] at this; exact this
  comp_id f := E.comp_id f
  comp_assoc h g f := by have := E.comp_assoc h g f; rw [cast_eq] at this; exact this
  zero := E.zero
  toZero X := E.pt X E.zero 0
  fromZero X := E.pt E.zero X 0
  toZero_unique f := E.toZero_unique f
  fromZero_unique f := E.fromZero_unique f
  suspObj := E.suspObj
  suspMap f := E.suspMap f
  susp_id X := E.susp_id X
  susp_comp g f := E.susp_comp g f
  loopObj := E.loopObj
  loopMap f := E.loopMap f
  loop_id X := E.loop_id X
  loop_comp g f := E.loop_comp g f
  unit X := E.unit X
  unitInv X := E.unitInv X
  unit_inv X := E.unit_inv X
  inv_unit X := E.inv_unit X
  unit_nat f := E.unit_nat f
  counit X := E.counit X
  counitInv X := E.counitInv X
  counit_inv X := E.counit_inv X
  inv_counit X := E.inv_counit X
  counit_nat f := E.counit_nat f

def tsp (E : SpecEnrichedCat) (X Y : E.Obj) : (n k : Nat) →
    E.Map X (specIterSusp E n Y) k → E.Map X Y (k + n)
  | 0, _, f => f
  | n + 1, k, f => cast (congrArg (E.Map X Y) (show k + 1 + n = k + (n + 1) by omega))
      (tsp E X Y n (k + 1) (E.shiftFwd f))

def osp (E : SpecEnrichedCat) (X Y : E.Obj) : (n k : Nat) →
    E.Map X Y (k + n) → E.Map X (specIterSusp E n Y) k
  | 0, _, g => g
  | n + 1, k, g => E.shiftBwd (osp E X Y n (k + 1)
      (cast (congrArg (E.Map X Y) (show k + (n + 1) = k + 1 + n by omega)) g))

theorem osp_tsp (E : SpecEnrichedCat) (X Y : E.Obj) (n : Nat) : ∀ k f, osp E X Y n k (tsp E X Y n k f) = f := by
  induction n with
  | zero => intro k f; rfl
  | succ n ih =>
    intro k f
    simp only [osp, tsp, cast_cast, cast_eq, ih]
    exact E.shift_bwd_fwd f

theorem tsp_osp (E : SpecEnrichedCat) (X Y : E.Obj) (n : Nat) : ∀ k g, tsp E X Y n k (osp E X Y n k g) = g := by
  induction n with
  | zero => intro k g; rfl
  | succ n ih =>
    intro k g
    simp only [osp, tsp, E.shift_fwd_bwd, ih, cast_cast, cast_eq]

theorem part2b (E : SpecEnrichedCat) :
    ∃ (C : PointedShiftCat) (hObj : C.Obj = E.Obj)
        (toSpec : ∀ X Y n, E.Map X (specIterSusp E n Y) 0 → E.Map X Y n)
        (ofSpec : ∀ X Y n, E.Map X Y n → E.Map X (specIterSusp E n Y) 0),
        (∀ X Y, C.Hom (cast hObj.symm X) (cast hObj.symm Y) = E.Map X Y 0) ∧
        (∀ X, C.suspObj (cast hObj.symm X) = cast hObj.symm (E.suspObj X)) ∧
        (∀ X Y n f, ofSpec X Y n (toSpec X Y n f) = f) ∧
        (∀ X Y n g, toSpec X Y n (ofSpec X Y n g) = g) := by
  refine ⟨underOf E, rfl,
    fun X Y n f => cast (congrArg (E.Map X Y) (Nat.zero_add n)) (tsp E X Y n 0 f),
    fun X Y n g => osp E X Y n 0 (cast (congrArg (E.Map X Y) (Nat.zero_add n).symm) g),
    fun X Y => rfl, fun X => rfl, ?_, ?_⟩
  · intro X Y n f; simp only [cast_cast, cast_eq, osp_tsp]
  · intro X Y n g; simp only [tsp_osp, cast_cast, cast_eq]

def yo (C : PointedShiftCat) (X : C.Obj) : SpecPresheaf C where
  val A n := C.Hom A (iterSusp C n X)
  pt A n := zmap C A (iterSusp C n X)
  gmap {A B m n} f x := C.comp (sh C m x) f
  gmap_id A n x := C.comp_id x
  gmap_comp g f x := C.comp_assoc x g f
  gmap_pt f := sh_zmap_comp C _ f

def ofHomY (C : PointedShiftCat) {X Y : C.Obj} (f : C.Hom X Y) : SpecPresheafHom (yo C X) (yo C Y) where
  app A n x := C.comp (ssh C n f) x
  nat := by
    intro A B m n f' (x : C.Hom B (iterSusp C n X))
    show C.comp (ssh C (n + m) f) (C.comp (sh C m x) f') = C.comp (sh C m (C.comp (ssh C n f) x)) f'
    rw [sh_ssh, C.comp_assoc]
  pres_pt A n := zmap_comp_right C _

theorem sh_ssh0_heq (C : PointedShiftCat) (m : Nat) {X Y : C.Obj} (t : C.Hom X Y) :
    HEq (sh C m (n := 0) (Z := Y) t) (ssh C m t) := by
  induction m with
  | zero => rfl
  | succ m ih => exact susp_heq C (iterSusp_add C _ _ Y (Nat.zero_add m)) _ _ ih

theorem app_heq (C : PointedShiftCat) {F G : SpecPresheaf C} (α : SpecPresheafHom F G) (A : C.Obj)
    {n : Nat} (x : F.val A n) : ∀ (k : Nat) (hk : k = n) (z : F.val A k), HEq z x →
      HEq (α.app A k z) (α.app A n x) := by
  intro k hk z hz; subst hk; cases eq_of_heq hz; rfl

theorem presheafHom_ext (C : PointedShiftCat) {F G : SpecPresheaf C} (α β : SpecPresheafHom F G)
    (h : ∀ A n x, α.app A n x = β.app A n x) : α = β := by
  cases α; cases β
  congr
  funext A n x
  exact h A n x

theorem ofHom_toHom (C : PointedShiftCat) {X Y : C.Obj} (α : SpecPresheafHom (yo C X) (yo C Y)) :
    ofHomY C (α.app X 0 (C.id X)) = α := by
  apply presheafHom_ext
  intro A n (x : C.Hom A (iterSusp C n X))
  show C.comp (ssh C n (α.app X 0 (C.id X))) x = α.app A n x
  have hnat := α.nat (A := A) (B := X) (m := n) (n := 0) x (C.id X)
  have h1 : HEq ((yo C X).gmap (m := n) (n := 0) x (C.id X)) x := by
    show HEq (C.comp (sh C n (n := 0) (Z := X) (C.id X)) x) x
    have := comp_heq_left C (iterSusp_add C _ _ X (Nat.zero_add n)) _ _ (sh_id_heq C n X) x
    exact this.trans (by rw [C.id_comp])
  have h2 := app_heq C α A x (0 + n) (Nat.zero_add n) _ h1
  rw [hnat] at h2
  apply eq_of_heq
  refine HEq.trans ?_ h2
  show HEq (C.comp (ssh C n (α.app X 0 (C.id X))) x) (C.comp (sh C n (n := 0) (α.app X 0 (C.id X))) x)
  exact (comp_heq_left C (iterSusp_add C _ _ Y (Nat.zero_add n)) _ _ (sh_ssh0_heq C n _) x).symm

def homOfInv (C : PointedShiftCat) {F G : SpecPresheaf C} (ψ : SpecPresheafHom G F)
    (φ : ∀ A n, F.val A n → G.val A n) (h1 : ∀ A n x, ψ.app A n (φ A n x) = x)
    (h2 : ∀ A n y, φ A n (ψ.app A n y) = y) : SpecPresheafHom F G where
  app := φ
  nat := by
    intro A B m n f x
    conv_lhs => rw [← h1 B n x]
    rw [← ψ.nat, h2]
  pres_pt A n := by rw [← ψ.pres_pt, h2]

theorem iso_of_inv (C : PointedShiftCat) {F G : SpecPresheaf C} (ψ : SpecPresheafHom G F)
    (φ : ∀ A n, F.val A n → G.val A n) (h1 : ∀ A n x, ψ.app A n (φ A n x) = x)
    (h2 : ∀ A n y, φ A n (ψ.app A n y) = y) : SpecPresheafIso F G :=
  ⟨homOfInv C ψ φ h1 h2, ψ, h1, h2⟩

def zeroToY (C : PointedShiftCat) : SpecPresheafHom (zeroPresheaf C) (yo C C.zero) where
  app A n _ := zmap C A (iterSusp C n C.zero)
  nat := by intro A B m n f x; exact (sh_zmap_comp C m f).symm
  pres_pt A n := rfl

def ySuspToShift (C : PointedShiftCat) (X : C.Obj) :
    SpecPresheafHom (yo C (C.suspObj X)) (shiftPresheaf (yo C X)) where
  app A n x := C.comp (chiInv C n X) x
  nat := by
    intro A B m n f (x : C.Hom B (iterSusp C n (C.suspObj X)))
    apply eq_of_heq
    refine HEq.trans ?_ (cast_heq _ _).symm
    show HEq (C.comp (chiInv C (n + m) X) (C.comp (sh C m x) f))
      (C.comp (sh C m (n := n + 1) (C.comp (chiInv C n X) x)) f)
    rw [C.comp_assoc]
    exact (comp_heq_left C (iterSusp_add C _ _ X (Nat.succ_add n m)) _ _ (chiInv_sh_heq C m x) f).symm
  pres_pt A n := zmap_comp_right C _

theorem homOfInv' (C : PointedShiftCat) {F G : SpecPresheaf C} (φ : SpecPresheafHom F G)
    (ψ : ∀ A n, G.val A n → F.val A n) (h1 : ∀ A n x, ψ A n (φ.app A n x) = x)
    (h2 : ∀ A n y, φ.app A n (ψ A n y) = y) : SpecPresheafIso F G :=
  ⟨φ, homOfInv C φ ψ h2 h1, h1, h2⟩

def yToShiftLoop (C : PointedShiftCat) (X : C.Obj) :
    SpecPresheafHom (yo C X) (shiftPresheaf (yo C (C.loopObj X))) where
  app A n x := C.comp (chiInv C n (C.loopObj X)) (C.comp (ssh C n (C.counitInv X)) x)
  nat := by
    intro A B m n f (x : C.Hom B (iterSusp C n X))
    apply eq_of_heq
    refine HEq.trans ?_ (cast_heq _ _).symm
    show HEq (C.comp (chiInv C (n + m) (C.loopObj X)) (C.comp (ssh C (n + m) (C.counitInv X)) (C.comp (sh C m x) f)))
      (C.comp (sh C m (n := n + 1) (C.comp (chiInv C n (C.loopObj X)) (C.comp (ssh C n (C.counitInv X)) x))) f)
    rw [C.comp_assoc (ssh C (n + m) (C.counitInv X)), ← sh_ssh, C.comp_assoc]
    exact (comp_heq_left C (iterSusp_add C _ _ _ (Nat.succ_add n m)) _ _ (chiInv_sh_heq C m _) f).symm
  pres_pt A n := by
    show C.comp _ (C.comp _ (zmap C A _)) = zmap C A _
    rw [zmap_comp_right]; exact zmap_comp_right C _

end OMA.S_mo_483387

namespace OMA.S_mo_483387

theorem part3 (C : PointedShiftCat) :
    ∃ (y : C.Obj → SpecPresheaf C)
        (toHom : ∀ {X Y}, SpecPresheafHom (y X) (y Y) → C.Hom X Y)
        (ofHom : ∀ {X Y}, C.Hom X Y → SpecPresheafHom (y X) (y Y)),
        (∀ {X Y} (α : SpecPresheafHom (y X) (y Y)), ofHom (toHom α) = α) ∧
        (∀ {X Y} (f : C.Hom X Y), toHom (ofHom f) = f) ∧
        (∀ X A n x, (ofHom (C.id X)).app A n x = x) ∧
        (∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y) A n x,
          (ofHom (C.comp g f)).app A n x = (ofHom g).app A n ((ofHom f).app A n x)) ∧
        SpecPresheafIso (y C.zero) (zeroPresheaf C) ∧
        (∀ X, SpecPresheafIso (y (C.suspObj X)) (shiftPresheaf (y X))) ∧
        (∀ X, SpecPresheafIso (shiftPresheaf (y (C.loopObj X))) (y X)) := by
  refine ⟨yo C, fun α => α.app _ 0 (C.id _), fun f => ofHomY C f,
    fun α => ofHom_toHom C α, fun f => C.comp_id f, ?_, ?_, ?_, ?_, ?_⟩
  · intro X A n (x : C.Hom A (iterSusp C n X))
    show C.comp (ssh C n (C.id X)) x = x
    rw [ssh_id, C.id_comp]
  · intro X Y Z g f A n (x : C.Hom A (iterSusp C n X))
    show C.comp (ssh C n (C.comp g f)) x = C.comp (ssh C n g) (C.comp (ssh C n f) x)
    rw [ssh_comp, C.comp_assoc]
  · refine iso_of_inv C (zeroToY C) (fun _ _ _ => PUnit.unit) ?_ ?_
    · intro A n x; exact (iter_isZ C n).1 _ _ _
    · intro A n y; rfl
  · intro X
    refine homOfInv' C (ySuspToShift C X) (fun A n y => C.comp (chi C n X) y) ?_ ?_
    · intro A n (x : C.Hom A (iterSusp C n (C.suspObj X)))
      show C.comp (chi C n X) (C.comp (chiInv C n X) x) = x
      rw [C.comp_assoc, chi_chiInv, C.id_comp]
    · intro A n (y : C.Hom A (C.suspObj (iterSusp C n X)))
      show C.comp (chiInv C n X) (C.comp (chi C n X) y) = y
      rw [C.comp_assoc, chiInv_chi, C.id_comp]
  · intro X
    refine iso_of_inv C (yToShiftLoop C X)
      (fun A n x => C.comp (ssh C n (C.counit X)) (C.comp (chi C n (C.loopObj X)) x)) ?_ ?_
    · intro A n (x : C.Hom A (C.suspObj (iterSusp C n (C.loopObj X))))
      show C.comp (chiInv C n (C.loopObj X)) (C.comp (ssh C n (C.counitInv X))
        (C.comp (ssh C n (C.counit X)) (C.comp (chi C n (C.loopObj X)) x))) = x
      rw [C.comp_assoc (ssh C n (C.counitInv X)), ← ssh_comp, C.inv_counit, ssh_id, C.id_comp,
        C.comp_assoc, chiInv_chi, C.id_comp]
    · intro A n (y : C.Hom A (iterSusp C n X))
      show C.comp (ssh C n (C.counit X)) (C.comp (chi C n (C.loopObj X))
        (C.comp (chiInv C n (C.loopObj X)) (C.comp (ssh C n (C.counitInv X)) y))) = y
      rw [C.comp_assoc (chi C n (C.loopObj X)), chi_chiInv, C.id_comp, C.comp_assoc, ← ssh_comp,
        C.counit_inv, ssh_id, C.id_comp]

end OMA.S_mo_483387

theorem OMA.solution : type_of% @OMA.S_mo_483387.main := by
  refine ⟨fun S U => ⟨OMA.S_mo_483387.subOf S U, rfl, fun X Y => ⟨fun f => f, fun f => f,
      fun _ => rfl, fun _ => rfl⟩⟩,
    fun C => ⟨OMA.S_mo_483387.specOf C, rfl, fun X Y n => rfl, fun X => rfl⟩,
    OMA.S_mo_483387.part2b, OMA.S_mo_483387.part3⟩
