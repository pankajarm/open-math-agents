import OMAStatements.S_mo_411860
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_411860

def toRat : Q → ℚ :=
  Quotient.lift (fun a : QRep => (a.num : ℚ) / (a.den : ℚ)) (by
    intro a b h
    have h' : a.num * (b.den : ℤ) = b.num * (a.den : ℤ) := h
    have ha : (a.den : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp a.den_pos)
    have hb : (b.den : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp b.den_pos)
    show (a.num : ℚ) / (a.den : ℚ) = (b.num : ℚ) / (b.den : ℚ)
    rw [div_eq_div_iff ha hb]
    exact_mod_cast h')

theorem toRat_inj {x y : Q} (h : toRat x = toRat y) : x = y := by
  induction x using Quotient.inductionOn with
  | h a =>
  induction y using Quotient.inductionOn with
  | h b =>
  apply Quotient.sound
  have ha : (a.den : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp a.den_pos)
  have hb : (b.den : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp b.den_pos)
  have h2 : (a.num : ℚ) / (a.den : ℚ) = (b.num : ℚ) / (b.den : ℚ) := h
  rw [div_eq_div_iff ha hb] at h2
  show a.num * (b.den : ℤ) = b.num * (a.den : ℤ)
  exact_mod_cast h2

theorem toRat_add (x y : Q) : toRat (Q.add x y) = toRat x + toRat y := by
  induction x using Quotient.inductionOn with
  | h a =>
  induction y using Quotient.inductionOn with
  | h b =>
  have ha : (a.den : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp a.den_pos)
  have hb : (b.den : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp b.den_pos)
  show (((a.num * (b.den : ℤ) + b.num * (a.den : ℤ) : ℤ)) : ℚ) / (((a.den * b.den : ℕ)) : ℚ) =
    (a.num : ℚ) / (a.den : ℚ) + (b.num : ℚ) / (b.den : ℚ)
  push_cast
  field_simp

theorem toRat_mul (x y : Q) : toRat (Q.mul x y) = toRat x * toRat y := by
  induction x using Quotient.inductionOn with
  | h a =>
  induction y using Quotient.inductionOn with
  | h b =>
  show (((a.num * b.num : ℤ)) : ℚ) / (((a.den * b.den : ℕ)) : ℚ) =
    (a.num : ℚ) / (a.den : ℚ) * ((b.num : ℚ) / (b.den : ℚ))
  push_cast
  rw [div_mul_div_comm]

theorem toRat_neg (x : Q) : toRat (Q.neg x) = - toRat x := by
  induction x using Quotient.inductionOn with
  | h a =>
  show (((-a.num : ℤ)) : ℚ) / (a.den : ℚ) = -((a.num : ℚ) / (a.den : ℚ))
  push_cast
  ring

theorem toRat_zero : toRat Q.zero = 0 := by
  show ((0 : ℤ) : ℚ) / ((1 : ℕ) : ℚ) = 0
  simp

theorem toRat_one : toRat Q.one = 1 := by
  show ((1 : ℤ) : ℚ) / ((1 : ℕ) : ℚ) = 1
  simp

theorem Q_mul_comm (x y : Q) : Q.mul x y = Q.mul y x := by
  apply toRat_inj; simp only [toRat_mul]; ring

theorem Q_mul_zero (x : Q) : Q.mul x Q.zero = Q.zero := by
  apply toRat_inj; simp only [toRat_mul, toRat_zero]; ring

theorem Q_zero_mul (x : Q) : Q.mul Q.zero x = Q.zero := by
  apply toRat_inj; simp only [toRat_mul, toRat_zero]; ring

theorem Q_mul_one (x : Q) : Q.mul x Q.one = x := by
  apply toRat_inj; simp only [toRat_mul, toRat_one]; ring

theorem Q_one_mul (x : Q) : Q.mul Q.one x = x := by
  apply toRat_inj; simp only [toRat_mul, toRat_one]; ring

theorem Q_add_zero (x : Q) : Q.add x Q.zero = x := by
  apply toRat_inj; simp only [toRat_add, toRat_zero]; ring

theorem Q_zero_add (x : Q) : Q.add Q.zero x = x := by
  apply toRat_inj; simp only [toRat_add, toRat_zero]; ring

theorem Q_zero_ne_one : Q.zero ≠ Q.one := by
  intro h; have := congrArg toRat h; rw [toRat_zero, toRat_one] at this; norm_num at this

theorem Q_one_ne_neg_one : Q.one ≠ Q.neg Q.one := by
  intro h; have := congrArg toRat h; rw [toRat_neg, toRat_one] at this; norm_num at this

theorem ContQ_ext {X : Type} {T : TopSpace X} {f g : ContQ T} (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

theorem ContQ_ext' {X : Type} {T : TopSpace X} {f g : ContQ T} (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := ContQ_ext (funext h)

/-- build a ring iso from a ring hom with a two-sided inverse function -/
def mkIso {R S : RingData.{u}} (f : RingHom R S) (g : S.carrier → R.carrier)
    (hl : ∀ x, g (f.toFun x) = x) (hr : ∀ y, f.toFun (g y) = y) : RingIso R S where
  toHom := f
  invHom :=
    { toFun := g
      map_zero := by rw [← f.map_zero, hl]
      map_one := by rw [← f.map_one, hl]
      map_add := fun x y => by
        conv_lhs => rw [← hr x, ← hr y, ← f.map_add, hl]
      map_mul := fun x y => by
        conv_lhs => rw [← hr x, ← hr y, ← f.map_mul, hl] }
  left_inv := hl
  right_inv := hr

def DtoF : DSpace → FO2
  | DSpace.o2 => FO2.o2
  | DSpace.dih n => FO2.dih n

def restrictToD (f : ContQ FO2Top) : ContQ DTop :=
  ⟨fun d => f.toFun (DtoF d), fun q h => f.cont q h⟩

def glueF (q : Q) (g : ContQ DTop) : ContQ FO2Top :=
  ⟨fun x => match x with
    | FO2.so2 => q
    | FO2.o2 => g.toFun DSpace.o2
    | FO2.dih n => g.toFun (DSpace.dih n), fun q' h => g.cont q' h⟩

def tomDieckHom : RingHom (ContQRing FO2Top) (RingProd QRing (ContQRing DTop)) where
  toFun := fun f => (f.toFun FO2.so2, restrictToD f)
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

def tomDieckIso : RingIso (ContQRing FO2Top) (RingProd QRing (ContQRing DTop)) :=
  mkIso tomDieckHom (fun p => glueF p.1 p.2)
    (fun f => ContQ_ext' (fun x => by cases x <;> rfl))
    (fun p => Prod.ext rfl (ContQ_ext' (fun x => by cases x <;> rfl)))

def seqIso : RingIso (ContQRing DOpenTop) QSeqRing :=
  mkIso ⟨fun f => f.toFun, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    (fun s => ⟨s, fun _ => trivial⟩) (fun f => ContQ_ext rfl) (fun s => rfl)

theorem pillar1 :
    (FO2Top.IsOpen (fun x => x = FO2.so2) ∧
     (∀ n : Nat, FO2Top.IsOpen (fun x => x = FO2.dih n)) ∧
     (¬ FO2Top.IsOpen (fun x => x = FO2.o2)) ∧
     (∀ U : FO2 → Prop, FO2Top.IsOpen U → U FO2.o2 → ∃ N : Nat, ∀ n : Nat, N ≤ n → U (FO2.dih n)) ∧
     (ContQRing FO2Top).mul eC eC = eC ∧
     (ContQRing FO2Top).mul eD eD = eD ∧
     (ContQRing FO2Top).mul eC eD = (ContQRing FO2Top).zero ∧
     (ContQRing FO2Top).add eC eD = (ContQRing FO2Top).one ∧
     Nonempty (RingIso (ContQRing FO2Top) (RingProd QRing (ContQRing DTop))) ∧
     (∀ f : DSpace → Q,
       (∃ g : ContQ DTop, g.toFun = f) ↔
       ∃ N : Nat, ∀ n : Nat, N ≤ n → f (DSpace.dih n) = f DSpace.o2) ∧
     Nonempty (RingIso (ContQRing DOpenTop) QSeqRing)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨tomDieckIso⟩, ?_, ⟨seqIso⟩⟩
  · intro h; cases h
  · intro n h; cases h
  · intro h
    obtain ⟨N, hN⟩ := h rfl
    cases hN N (le_refl N)
  · intro U hU hU2; exact hU hU2
  · apply ContQ_ext'; intro x; cases x <;> simp [ContQRing, eC, Q_mul_one, Q_mul_zero]
  · apply ContQ_ext'; intro x; cases x <;> simp [ContQRing, eD, Q_mul_one, Q_mul_zero]
  · apply ContQ_ext'; intro x; cases x <;> simp [ContQRing, eC, eD, Q_mul_one, Q_mul_zero, Q_zero_mul]
  · apply ContQ_ext'; intro x; cases x <;> simp [ContQRing, eC, eD, Q_add_zero, Q_zero_add]
  · intro f
    constructor
    · rintro ⟨g, rfl⟩
      exact g.cont (g.toFun DSpace.o2) rfl
    · rintro ⟨N, hN⟩
      exact ⟨⟨f, fun q hq => ⟨N, fun n hn => (hN n hn).trans hq⟩⟩, rfl⟩

end OMA.S_mo_411860
namespace OMA.S_mo_411860

def constQ (q : Q) : ContQ DTop := ⟨fun _ => q, fun _ h => ⟨0, fun _ _ => h⟩⟩

section Abstract
variable {C : PreAddCat.{0}} (M : DihedralStableModel C)

theorem PA_add_neg_eq {X Y : C.Obj} {s t : C.Hom X Y} (h : C.add s (C.neg t) = C.zero X Y) : s = t := by
  have h2 : C.add (C.add s (C.neg t)) t = C.add (C.zero X Y) t := by rw [h]
  rw [C.add_assoc, C.add_left_neg, C.add_zero, C.zero_add] at h2
  exact h2

theorem PA_comp_neg {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp g (C.neg f) = C.neg (C.comp g f) := by
  have h : C.add (C.comp g (C.neg f)) (C.comp g f) = C.zero X Z := by
    rw [← C.comp_add, C.add_left_neg, C.comp_zero]
  have h2 : C.add (C.add (C.comp g (C.neg f)) (C.comp g f)) (C.neg (C.comp g f)) =
      C.add (C.zero X Z) (C.neg (C.comp g f)) := by rw [h]
  rw [C.add_assoc, C.add_comm (C.comp g f), C.add_left_neg, C.add_zero, C.zero_add] at h2
  exact h2

theorem PA_neg_comp {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (C.neg g) f = C.neg (C.comp g f) := by
  have h : C.add (C.comp (C.neg g) f) (C.comp g f) = C.zero X Z := by
    rw [← C.add_comp, C.add_left_neg, C.zero_comp]
  have h2 : C.add (C.add (C.comp (C.neg g) f) (C.comp g f)) (C.neg (C.comp g f)) =
      C.add (C.zero X Z) (C.neg (C.comp g f)) := by rw [h]
  rw [C.add_assoc, C.add_comm (C.comp g f), C.add_left_neg, C.add_zero, C.zero_add] at h2
  exact h2

/-- `e_n` in `End(S)` -/
def eS (n : Nat) : C.Hom M.S M.S := M.tomDieck.invHom.toFun (eDih n)

theorem T_comp (x y : C.Hom M.S M.S) :
    M.tomDieck.toHom.toFun (C.comp x y) =
      (ContQRing DTop).mul (M.tomDieck.toHom.toFun x) (M.tomDieck.toHom.toFun y) :=
  M.tomDieck.toHom.map_mul x y

theorem T_add (x y : C.Hom M.S M.S) :
    M.tomDieck.toHom.toFun (C.add x y) =
      (ContQRing DTop).add (M.tomDieck.toHom.toFun x) (M.tomDieck.toHom.toFun y) :=
  M.tomDieck.toHom.map_add x y

theorem T_zero : M.tomDieck.toHom.toFun (C.zero M.S M.S) = (ContQRing DTop).zero :=
  M.tomDieck.toHom.map_zero

theorem eS_eq (n : Nat) : eS M n = C.comp (M.split n).incl (M.split n).retr :=
  (M.split n).incl_retr.symm

theorem T_eS (n : Nat) : M.tomDieck.toHom.toFun (eS M n) = eDih n := M.tomDieck.right_inv _

/-- conjugated morphism -/
def conj {n m : Nat} (s : C.Hom (M.split n).obj (M.split m).obj) : C.Hom M.S M.S :=
  C.comp (M.split m).incl (C.comp s (M.split n).retr)

theorem conj_eq {n m : Nat} (s : C.Hom (M.split n).obj (M.split m).obj) :
    conj M s = C.comp (eS M m) (C.comp (conj M s) (eS M n)) := by
  unfold conj
  rw [eS_eq, eS_eq]
  simp only [C.comp_assoc]
  rw [← C.comp_assoc (M.split n).retr (M.split n).incl, (M.split n).retr_incl, C.id_comp]
  rw [← C.comp_assoc (M.split m).retr (M.split m).incl, (M.split m).retr_incl, C.id_comp]

theorem T_conj_val {n m : Nat} (s : C.Hom (M.split n).obj (M.split m).obj) (x : DSpace) :
    (M.tomDieck.toHom.toFun (conj M s)).toFun x =
      Q.mul ((eDih m).toFun x)
        (Q.mul ((M.tomDieck.toHom.toFun (conj M s)).toFun x) ((eDih n).toFun x)) := by
  conv_lhs => rw [conj_eq M s]
  rw [T_comp, T_comp, T_eS, T_eS]
  rfl

theorem conj_zero_of {n m : Nat} (s : C.Hom (M.split n).obj (M.split m).obj)
    (h : ∀ x, (M.tomDieck.toHom.toFun (conj M s)).toFun x = Q.zero) : s = C.zero _ _ := by
  have h1 : M.tomDieck.toHom.toFun (conj M s) = (ContQRing DTop).zero := ContQ_ext' h
  have h2 : conj M s = C.zero M.S M.S := by
    have := M.tomDieck.left_inv (conj M s)
    erw [h1, M.tomDieck.invHom.map_zero] at this
    exact this.symm
  have h3 : s = C.comp (M.split m).retr (C.comp (conj M s) (M.split n).incl) := by
    unfold conj
    simp only [C.comp_assoc, (M.split n).retr_incl, C.comp_id]
    rw [← C.comp_assoc, (M.split m).retr_incl, C.id_comp]
  rw [h3, h2, C.zero_comp, C.comp_zero]

theorem offdiag {n m : Nat} (hnm : m ≠ n) (s : C.Hom (M.split n).obj (M.split m).obj) :
    s = C.zero _ _ := by
  apply conj_zero_of
  intro x
  rw [T_conj_val]
  cases x with
  | o2 => exact Q_zero_mul _
  | dih k =>
    show Q.mul (if k = m then Q.one else Q.zero) (Q.mul _ (if k = n then Q.one else Q.zero)) = Q.zero
    by_cases hk : k = m
    · have : k ≠ n := by omega
      simp only [this, if_false, Q_mul_zero]
    · simp only [hk, if_false, Q_zero_mul]

/-- scalar of an endomorphism of `S_n` -/
def phiS (n : Nat) (s : C.Hom (M.split n).obj (M.split n).obj) : Q :=
  (M.tomDieck.toHom.toFun (conj M s)).toFun (DSpace.dih n)

def Tinv (f : ContQ DTop) : C.Hom M.S M.S := M.tomDieck.invHom.toFun f

theorem T_Tinv (f : ContQ DTop) : M.tomDieck.toHom.toFun (Tinv M f) = f := M.tomDieck.right_inv f

def psiS (n : Nat) (q : Q) : C.Hom (M.split n).obj (M.split n).obj :=
  C.comp (M.split n).retr (C.comp (Tinv M (constQ q)) (M.split n).incl)

theorem conj_comp (n : Nat) (s t : C.Hom (M.split n).obj (M.split n).obj) :
    conj M (C.comp s t) = C.comp (conj M s) (conj M t) := by
  unfold conj
  simp only [C.comp_assoc]
  rw [← C.comp_assoc (M.split n).retr (M.split n).incl, (M.split n).retr_incl, C.id_comp]

theorem phiS_comp (n : Nat) (s t : C.Hom (M.split n).obj (M.split n).obj) :
    phiS M n (C.comp s t) = Q.mul (phiS M n s) (phiS M n t) := by
  unfold phiS
  rw [conj_comp, T_comp]
  rfl

theorem conj_add (n : Nat) (s t : C.Hom (M.split n).obj (M.split n).obj) :
    conj M (C.add s t) = C.add (conj M s) (conj M t) := by
  unfold conj
  rw [C.add_comp, C.comp_add]

theorem phiS_add (n : Nat) (s t : C.Hom (M.split n).obj (M.split n).obj) :
    phiS M n (C.add s t) = Q.add (phiS M n s) (phiS M n t) := by
  unfold phiS
  rw [conj_add, T_add]
  rfl

theorem phiS_id (n : Nat) : phiS M n (C.id _) = Q.one := by
  unfold phiS conj
  rw [C.id_comp, ← eS_eq, T_eS]
  show (if n = n then Q.one else Q.zero) = Q.one
  simp

theorem phiS_zero (n : Nat) : phiS M n (C.zero _ _) = Q.zero := by
  unfold phiS conj
  rw [C.zero_comp, C.comp_zero, T_zero]
  rfl

theorem phiS_psiS (n : Nat) (q : Q) : phiS M n (psiS M n q) = q := by
  unfold phiS psiS conj
  have : C.comp (M.split n).incl (C.comp (C.comp (M.split n).retr
      (C.comp (Tinv M (constQ q)) (M.split n).incl)) (M.split n).retr) =
      C.comp (eS M n) (C.comp (Tinv M (constQ q)) (eS M n)) := by
    rw [eS_eq]
    simp only [C.comp_assoc]
  rw [this, T_comp, T_comp, T_eS, T_Tinv]
  show Q.mul (if n = n then Q.one else Q.zero) (Q.mul q (if n = n then Q.one else Q.zero)) = q
  simp [Q_one_mul, Q_mul_one]

theorem phiS_inj (n : Nat) (s t : C.Hom (M.split n).obj (M.split n).obj)
    (h : phiS M n s = phiS M n t) : s = t := by
  apply PA_add_neg_eq
  apply conj_zero_of
  have hneg : phiS M n (C.neg t) = Q.neg (phiS M n t) := by
    have h1 := phiS_add M n (C.neg t) t
    rw [C.add_left_neg, phiS_zero] at h1
    apply toRat_inj
    have h2 := congrArg toRat h1
    rw [toRat_zero, toRat_add] at h2
    rw [toRat_neg]; linarith
  have hv : phiS M n (C.add s (C.neg t)) = Q.zero := by
    rw [phiS_add, hneg, h]
    apply toRat_inj; rw [toRat_add, toRat_neg, toRat_zero]; ring
  intro x
  rw [T_conj_val]
  cases x with
  | o2 => exact Q_zero_mul _
  | dih k =>
    show Q.mul (if k = n then Q.one else Q.zero) (Q.mul _ (if k = n then Q.one else Q.zero)) = Q.zero
    by_cases hk : k = n
    · subst hk
      simp only [if_true, Q_one_mul, Q_mul_one]
      exact hv
    · simp only [hk, if_false, Q_zero_mul]

theorem psiS_phiS (n : Nat) (s : C.Hom (M.split n).obj (M.split n).obj) :
    psiS M n (phiS M n s) = s :=
  phiS_inj M n _ _ (phiS_psiS M n _)

/-- projection `EF -> S_n` -/
def projE (n : Nat) : C.Hom M.EF.coprod (M.split n).obj := C.comp (M.split n).retr M.toSphere

theorem toSphere_inj (m : Nat) : C.comp M.toSphere (M.EF.inj m) = (M.split m).incl :=
  M.EF.desc_inj _ m

theorem projE_inj_self (n : Nat) : C.comp (projE M n) (M.EF.inj n) = C.id _ := by
  unfold projE
  rw [C.comp_assoc, toSphere_inj, (M.split n).retr_incl]

theorem foldl_diag (n : Nat) (c : ∀ m : Nat, C.Hom (M.split n).obj (M.split m).obj)
    (L : List Nat) (c0 : C.Hom (M.split n).obj (M.split n).obj) :
    ∃ c1, L.foldl (fun acc m => C.add acc (C.comp (M.EF.inj m) (c m))) (C.comp (M.EF.inj n) c0) =
      C.comp (M.EF.inj n) c1 := by
  induction L generalizing c0 with
  | nil => exact ⟨c0, rfl⟩
  | cons m L ih =>
    simp only [List.foldl_cons]
    by_cases hm : m = n
    · subst hm
      rw [← C.comp_add]
      exact ih _
    · rw [offdiag M hm (c m), C.comp_zero, C.add_zero]
      exact ih c0

theorem diag (n : Nat) (h : C.Hom (M.split n).obj M.EF.coprod) :
    h = C.comp (M.EF.inj n) (C.comp (projE M n) h) := by
  obtain ⟨N, c, hc⟩ := M.EF.compact n h
  obtain ⟨c1, hc1⟩ := foldl_diag M n c (List.range N) (C.zero _ _)
  rw [C.comp_zero] at hc1
  rw [hc1] at hc
  rw [hc, ← C.comp_assoc (projE M n), projE_inj_self, C.id_comp]

def PhiE (beta : C.Hom M.EF.coprod M.EF.coprod) : ContQ DOpenTop :=
  ⟨fun n => phiS M n (C.comp (projE M n) (C.comp beta (M.EF.inj n))), fun _ => trivial⟩

def PhiEHom : RingHom (EndRing C M.EF.coprod) (ContQRing DOpenTop) where
  toFun := PhiE M
  map_zero := by
    apply ContQ_ext'; intro n
    show phiS M n (C.comp (projE M n) (C.comp (C.zero _ _) (M.EF.inj n))) = Q.zero
    rw [C.zero_comp, C.comp_zero, phiS_zero]
  map_one := by
    apply ContQ_ext'; intro n
    show phiS M n (C.comp (projE M n) (C.comp (C.id _) (M.EF.inj n))) = Q.one
    rw [C.id_comp, projE_inj_self, phiS_id]
  map_add := fun (x y : C.Hom M.EF.coprod M.EF.coprod) => by
    apply ContQ_ext'; intro n
    show phiS M n (C.comp (projE M n) (C.comp (C.add x y) (M.EF.inj n))) =
      Q.add (phiS M n (C.comp (projE M n) (C.comp x (M.EF.inj n))))
        (phiS M n (C.comp (projE M n) (C.comp y (M.EF.inj n))))
    rw [C.add_comp, C.comp_add, phiS_add]
  map_mul := fun (x y : C.Hom M.EF.coprod M.EF.coprod) => by
    apply ContQ_ext'; intro n
    show phiS M n (C.comp (projE M n) (C.comp (C.comp x y) (M.EF.inj n))) =
      Q.mul (phiS M n (C.comp (projE M n) (C.comp x (M.EF.inj n))))
        (phiS M n (C.comp (projE M n) (C.comp y (M.EF.inj n))))
    rw [← phiS_comp]
    congr 1
    have hd := diag M n (C.comp y (M.EF.inj n))
    conv_lhs => rw [C.comp_assoc x y, hd]
    simp only [C.comp_assoc]

def PsiE (a : ContQ DOpenTop) : C.Hom M.EF.coprod M.EF.coprod :=
  M.EF.desc (fun n => C.comp (M.EF.inj n) (psiS M n (a.toFun n)))

def PhiEIso : RingIso (EndRing C M.EF.coprod) (ContQRing DOpenTop) :=
  mkIso (PhiEHom M) (PsiE M)
    (fun beta => by
      apply M.EF.desc_uniq
      intro n
      show C.comp (PsiE M (PhiE M beta)) (M.EF.inj n) = C.comp beta (M.EF.inj n)
      unfold PsiE
      rw [M.EF.desc_inj]
      show C.comp (M.EF.inj n) (psiS M n (phiS M n _)) = _
      rw [psiS_phiS, ← diag])
    (fun a => by
      apply ContQ_ext'; intro n
      show phiS M n (C.comp (projE M n) (C.comp (PsiE M a) (M.EF.inj n))) = a.toFun n
      unfold PsiE
      rw [M.EF.desc_inj, ← C.comp_assoc, projE_inj_self, C.id_comp, phiS_psiS])

theorem pillar2_one :
    ∃ iso : RingIso (EndRing C M.EF.coprod) (ContQRing DOpenTop),
        ∀ (alpha : C.Hom M.S M.S) (beta : C.Hom M.EF.coprod M.EF.coprod),
          C.comp M.toSphere beta = C.comp alpha M.toSphere →
          iso.toHom.toFun beta = restrictDToOpen.toFun (M.tomDieck.toHom.toFun alpha) := by
  refine ⟨PhiEIso M, fun alpha beta hab => ?_⟩
  apply ContQ_ext'; intro n
  show phiS M n (C.comp (projE M n) (C.comp beta (M.EF.inj n))) =
    (M.tomDieck.toHom.toFun alpha).toFun (DSpace.dih n)
  set c := C.comp (projE M n) (C.comp beta (M.EF.inj n)) with hcdef
  have hd := diag M n (C.comp beta (M.EF.inj n))
  rw [← hcdef] at hd
  have h1 : C.comp (M.split n).incl c = C.comp alpha (M.split n).incl := by
    rw [← toSphere_inj, C.comp_assoc, ← hd, ← C.comp_assoc, hab, C.comp_assoc, toSphere_inj]
  have h2 : conj M c = C.comp alpha (eS M n) := by
    unfold conj
    rw [eS_eq, ← C.comp_assoc, h1, C.comp_assoc]
  unfold phiS
  rw [h2, T_comp, T_eS]
  show Q.mul _ (if n = n then Q.one else Q.zero) = _
  simp [Q_mul_one]

end Abstract

end OMA.S_mo_411860
namespace OMA.S_mo_411860

theorem DModHom_ext {M N : DMod} {f g : DModHom M N} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  obtain ⟨f, f1, f2, f3⟩ := f
  obtain ⟨g, g1, g2, g3⟩ := g
  have : f = g := funext h
  subst this
  rfl

theorem EF_ext {a b : EFMod.carrier} (h : ∀ x, a.1.toFun x = b.1.toFun x) : a = b :=
  Subtype.ext (ContQ_ext' h)

theorem DMod_smul_zero (Y : DMod) (r : ContQ DTop) : Y.smul r Y.zero = Y.zero := by
  have h1 := Y.smul_add r Y.zero Y.zero
  rw [Y.zero_add] at h1
  have h2 : Y.add (Y.neg (Y.smul r Y.zero)) (Y.smul r Y.zero) =
      Y.add (Y.neg (Y.smul r Y.zero)) (Y.add (Y.smul r Y.zero) (Y.smul r Y.zero)) := by
    rw [← h1]
  rw [Y.add_left_neg, ← Y.add_assoc, Y.add_left_neg, Y.zero_add] at h2
  exact h2.symm

theorem Q_add_eq_toRat {x y z : Q} (h : toRat x + toRat y = toRat z) : Q.add x y = z := by
  apply toRat_inj; rw [toRat_add]; exact h

abbrev Rg : RingData := ContQRing DTop

theorem Rg_mul_comm (f g : ContQ DTop) : Rg.mul f g = Rg.mul g f :=
  ContQ_ext' (fun x => Q_mul_comm _ _)

theorem Rg_mul_one (f : ContQ DTop) : Rg.mul f Rg.one = f :=
  ContQ_ext' (fun x => Q_mul_one _)

def rmul (r : ContQ DTop) : DModHom SphereMod SphereMod where
  toFun := fun x => Rg.mul x r
  map_zero := ContQ_ext' (fun x => Q_zero_mul _)
  map_add := fun x y => Rg.right_distrib x y r
  map_smul := fun s x => Rg.mul_assoc s x r

def tdHom : RingHom (EndRing DModCat SphereMod) (ContQRing DTop) where
  toFun := fun f => (f : DModHom SphereMod SphereMod).toFun Rg.one
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun (f g : DModHom SphereMod SphereMod) => by
    show f.toFun (g.toFun Rg.one) = Rg.mul (f.toFun Rg.one) (g.toFun Rg.one)
    have h := f.map_smul (g.toFun Rg.one) Rg.one
    have h2 : SphereMod.smul (g.toFun Rg.one) Rg.one = g.toFun Rg.one := Rg_mul_one _
    rw [h2] at h
    rw [h]
    exact Rg_mul_comm _ _

theorem hom_eq_rmul (f : DModHom SphereMod SphereMod) (x : ContQ DTop) :
    f.toFun x = Rg.mul x (f.toFun Rg.one) := by
  have h := f.map_smul x Rg.one
  have h2 : SphereMod.smul x Rg.one = x := Rg_mul_one _
  rw [h2] at h
  exact h

def tdIso : RingIso (EndRing DModCat SphereMod) (ContQRing DTop) :=
  mkIso tdHom rmul
    (fun f => DModHom_ext (fun x => (hom_eq_rmul f x).symm))
    (fun r => ContQ_ext' (fun x => Q_one_mul _))

def Pn (n : Nat) : DMod where
  carrier := Q
  zero := Q.zero
  add := Q.add
  neg := Q.neg
  smul := fun r q => Q.mul (r.toFun (DSpace.dih n)) q
  add_assoc := QRing.add_assoc
  zero_add := QRing.zero_add
  add_zero := QRing.add_zero
  add_left_neg := QRing.add_left_neg
  add_comm := QRing.add_comm
  smul_add := fun r => QRing.left_distrib (r.toFun (DSpace.dih n))
  add_smul := fun r s => QRing.right_distrib (r.toFun (DSpace.dih n)) (s.toFun (DSpace.dih n))
  mul_smul := fun r s => QRing.mul_assoc (r.toFun (DSpace.dih n)) (s.toFun (DSpace.dih n))
  one_smul := QRing.one_mul

/-- `q * e_n` -/
def qe (n : Nat) (q : Q) : ContQ DTop := Rg.mul (constQ q) (eDih n)

theorem qe_val (n : Nat) (q : Q) (x : DSpace) : (qe n q).toFun x = Q.mul q ((eDih n).toFun x) := rfl

theorem eDih_o2 (n : Nat) : (eDih n).toFun DSpace.o2 = Q.zero := rfl

theorem eDih_dih (n m : Nat) : (eDih n).toFun (DSpace.dih m) = if m = n then Q.one else Q.zero := rfl

theorem qe_add (n : Nat) (q q' : Q) : qe n (Q.add q q') = Rg.add (qe n q) (qe n q') := by
  apply ContQ_ext'; intro x
  show Q.mul (Q.add q q') _ = Q.add (Q.mul q _) (Q.mul q' _)
  apply toRat_inj; simp only [toRat_add, toRat_mul]; ring

theorem qe_smul (n : Nat) (r : ContQ DTop) (q : Q) :
    qe n (Q.mul (r.toFun (DSpace.dih n)) q) = Rg.mul r (qe n q) := by
  apply ContQ_ext'; intro x
  show Q.mul (Q.mul (r.toFun (DSpace.dih n)) q) ((eDih n).toFun x) =
    Q.mul (r.toFun x) (Q.mul q ((eDih n).toFun x))
  cases x with
  | o2 => rw [eDih_o2, Q_mul_zero, Q_mul_zero, Q_mul_zero]
  | dih m =>
    rw [eDih_dih]
    by_cases hm : m = n
    · subst hm; simp only [if_true]
      apply toRat_inj; simp only [toRat_mul]; ring
    · simp only [hm, if_false, Q_mul_zero]

def inclP (n : Nat) : DModHom (Pn n) SphereMod where
  toFun := qe n
  map_zero := ContQ_ext' (fun x => Q_zero_mul _)
  map_add := qe_add n
  map_smul := qe_smul n

def retrP (n : Nat) : DModHom SphereMod (Pn n) where
  toFun := fun f => f.toFun (DSpace.dih n)
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

def splitP (n : Nat) : IdemSplit DModCat (tdIso.invHom.toFun (eDih n)) where
  obj := Pn n
  incl := inclP n
  retr := retrP n
  retr_incl := DModHom_ext (fun q => by
    show Q.mul q ((eDih n).toFun (DSpace.dih n)) = q
    rw [eDih_dih, if_pos rfl]; exact Q_mul_one _)
  incl_retr := DModHom_ext (fun (f : ContQ DTop) => by
    apply ContQ_ext'; intro x
    show Q.mul (f.toFun (DSpace.dih n)) ((eDih n).toFun x) = Q.mul (f.toFun x) ((eDih n).toFun x)
    cases x with
    | o2 => rw [eDih_o2, Q_mul_zero, Q_mul_zero]
    | dih m =>
      rw [eDih_dih]
      by_cases hm : m = n
      · subst hm; rfl
      · simp only [hm, if_false, Q_mul_zero])

def injE (n : Nat) : DModHom (Pn n) EFMod where
  toFun := fun q => ⟨qe n q, Q_mul_zero q⟩
  map_zero := EF_ext (fun x => Q_zero_mul _)
  map_add := fun q q' => Subtype.ext (qe_add n q q')
  map_smul := fun r q => Subtype.ext (qe_smul n r q)

theorem EF_bound (a : EFMod.carrier) : ∃ N : Nat, ∀ n : Nat, N ≤ n → a.1.toFun (DSpace.dih n) = Q.zero :=
  a.1.cont Q.zero a.2

noncomputable def bnd (a : EFMod.carrier) : Nat := Classical.choose (EF_bound a)

theorem bnd_spec (a : EFMod.carrier) : ∀ n : Nat, bnd a ≤ n → a.1.toFun (DSpace.dih n) = Q.zero :=
  Classical.choose_spec (EF_bound a)

def sumTo {Y : DMod} (f : ∀ n : Nat, DModHom (Pn n) Y) (a : EFMod.carrier) : Nat → Y.carrier
  | 0 => Y.zero
  | N + 1 => Y.add (sumTo f a N) ((f N).toFun (a.1.toFun (DSpace.dih N)))

theorem sumTo_stable {Y : DMod} (f : ∀ n : Nat, DModHom (Pn n) Y) (a : EFMod.carrier) (K : Nat)
    (hK : ∀ n : Nat, K ≤ n → a.1.toFun (DSpace.dih n) = Q.zero) :
    ∀ N, K ≤ N → sumTo f a N = sumTo f a K := by
  intro N hN
  induction N with
  | zero => have : K = 0 := by omega
            subst this; rfl
  | succ N ih =>
    rcases Nat.eq_or_lt_of_le hN with h | h
    · rw [h]
    · show Y.add (sumTo f a N) ((f N).toFun (a.1.toFun (DSpace.dih N))) = _
      rw [hK N (by omega), ih (by omega)]
      have := (f N).map_zero
      erw [this, Y.add_zero]

noncomputable def descF {Y : DMod} (f : ∀ n : Nat, DModHom (Pn n) Y) (a : EFMod.carrier) : Y.carrier :=
  sumTo f a (bnd a)

theorem descF_eq {Y : DMod} (f : ∀ n : Nat, DModHom (Pn n) Y) (a : EFMod.carrier) (N : Nat)
    (hN : ∀ n : Nat, N ≤ n → a.1.toFun (DSpace.dih n) = Q.zero) : descF f a = sumTo f a N := by
  unfold descF
  rw [← sumTo_stable f a (bnd a) (bnd_spec a) (max N (bnd a)) (le_max_right _ _),
    ← sumTo_stable f a N hN (max N (bnd a)) (le_max_left _ _)]

theorem sumTo_zero {Y : DMod} (f : ∀ n : Nat, DModHom (Pn n) Y) (N : Nat) :
    sumTo f EFMod.zero N = Y.zero := by
  induction N with
  | zero => rfl
  | succ N ih =>
    show Y.add (sumTo f EFMod.zero N) ((f N).toFun Q.zero) = Y.zero
    have := (f N).map_zero
    erw [ih, this, Y.add_zero]

theorem sumTo_add {Y : DMod} (f : ∀ n : Nat, DModHom (Pn n) Y) (a b : EFMod.carrier) (N : Nat) :
    sumTo f (EFMod.add a b) N = Y.add (sumTo f a N) (sumTo f b N) := by
  induction N with
  | zero => exact (Y.add_zero Y.zero).symm
  | succ N ih =>
    show Y.add (sumTo f (EFMod.add a b) N)
        ((f N).toFun (Q.add (a.1.toFun (DSpace.dih N)) (b.1.toFun (DSpace.dih N)))) =
      Y.add (Y.add (sumTo f a N) ((f N).toFun (a.1.toFun (DSpace.dih N))))
        (Y.add (sumTo f b N) ((f N).toFun (b.1.toFun (DSpace.dih N))))
    have := (f N).map_add (a.1.toFun (DSpace.dih N)) (b.1.toFun (DSpace.dih N))
    erw [ih, this]
    rw [Y.add_assoc, Y.add_assoc]
    congr 1
    rw [← Y.add_assoc, ← Y.add_assoc, Y.add_comm (sumTo f b N) _]

theorem sumTo_smul {Y : DMod} (f : ∀ n : Nat, DModHom (Pn n) Y) (r : ContQ DTop) (a : EFMod.carrier)
    (N : Nat) : sumTo f (EFMod.smul r a) N = Y.smul r (sumTo f a N) := by
  induction N with
  | zero => exact (DMod_smul_zero Y r).symm
  | succ N ih =>
    show Y.add (sumTo f (EFMod.smul r a) N)
        ((f N).toFun (Q.mul (r.toFun (DSpace.dih N)) (a.1.toFun (DSpace.dih N)))) =
      Y.smul r (Y.add (sumTo f a N) ((f N).toFun (a.1.toFun (DSpace.dih N))))
    have := (f N).map_smul r (a.1.toFun (DSpace.dih N))
    erw [ih, this, Y.smul_add]

theorem bound_add (a b : EFMod.carrier) : ∀ n : Nat, max (bnd a) (bnd b) ≤ n →
    (EFMod.add a b).1.toFun (DSpace.dih n) = Q.zero := by
  intro n hn
  show Q.add (a.1.toFun (DSpace.dih n)) (b.1.toFun (DSpace.dih n)) = Q.zero
  rw [bnd_spec a n (le_of_max_le_left hn), bnd_spec b n (le_of_max_le_right hn), Q_add_zero]

theorem bound_smul (r : ContQ DTop) (a : EFMod.carrier) : ∀ n : Nat, bnd a ≤ n →
    (EFMod.smul r a).1.toFun (DSpace.dih n) = Q.zero := by
  intro n hn
  show Q.mul (r.toFun (DSpace.dih n)) (a.1.toFun (DSpace.dih n)) = Q.zero
  rw [bnd_spec a n hn, Q_mul_zero]

noncomputable def descE {Y : DMod} (f : ∀ n : Nat, DModHom (Pn n) Y) : DModHom EFMod Y where
  toFun := descF f
  map_zero := by
    rw [descF_eq f EFMod.zero 0 (fun _ _ => rfl), sumTo_zero]
  map_add := fun a b => by
    rw [descF_eq f _ _ (bound_add a b), descF_eq f a (max (bnd a) (bnd b))
      (fun n hn => bnd_spec a n (le_of_max_le_left hn)),
      descF_eq f b (max (bnd a) (bnd b)) (fun n hn => bnd_spec b n (le_of_max_le_right hn)),
      sumTo_add]
  map_smul := fun r a => by
    rw [descF_eq f _ _ (bound_smul r a), descF_eq f a (bnd a) (bnd_spec a), sumTo_smul]

theorem sumTo_vanish {Y : DMod} (f : ∀ n : Nat, DModHom (Pn n) Y) (a : EFMod.carrier) (N : Nat)
    (h : ∀ m, m < N → a.1.toFun (DSpace.dih m) = Q.zero) : sumTo f a N = Y.zero := by
  induction N with
  | zero => rfl
  | succ N ih =>
    show Y.add (sumTo f a N) ((f N).toFun (a.1.toFun (DSpace.dih N))) = Y.zero
    rw [ih (fun m hm => h m (by omega)), h N (by omega)]
    have := (f N).map_zero
    erw [this, Y.add_zero]

theorem sumTo_map {X Y : DMod} (f : ∀ n : Nat, DModHom (Pn n) X) (g : DModHom X Y)
    (a : EFMod.carrier) (N : Nat) :
    g.toFun (sumTo f a N) = sumTo (fun n => DModCat.comp g (f n)) a N := by
  induction N with
  | zero => exact g.map_zero
  | succ N ih =>
    show g.toFun (X.add (sumTo f a N) ((f N).toFun (a.1.toFun (DSpace.dih N)))) =
      Y.add (sumTo (fun n => DModCat.comp g (f n)) a N) (g.toFun ((f N).toFun (a.1.toFun (DSpace.dih N))))
    rw [g.map_add, ih]

theorem sumTo_inj_val (a : EFMod.carrier) (N : Nat) (k : Nat) :
    (sumTo injE a N).1.toFun (DSpace.dih k) =
      if k < N then a.1.toFun (DSpace.dih k) else Q.zero := by
  induction N with
  | zero => rfl
  | succ N ih =>
    show Q.add ((sumTo injE a N).1.toFun (DSpace.dih k))
      (Q.mul (a.1.toFun (DSpace.dih N)) ((eDih N).toFun (DSpace.dih k))) = _
    rw [ih, eDih_dih]
    by_cases hk : k = N
    · subst hk; simp [Q_mul_one, Q_zero_add]
    · by_cases hk2 : k < N
      · have : k < N + 1 := by omega
        simp [hk, hk2, this, Q_mul_zero, Q_add_zero]
      · have : ¬ k < N + 1 := by omega
        simp [hk, hk2, this, Q_mul_zero, Q_add_zero]

theorem sumTo_inj_o2 (a : EFMod.carrier) (N : Nat) :
    (sumTo injE a N).1.toFun DSpace.o2 = Q.zero := by
  induction N with
  | zero => rfl
  | succ N ih =>
    show Q.add ((sumTo injE a N).1.toFun DSpace.o2) (Q.mul (a.1.toFun (DSpace.dih N)) Q.zero) = Q.zero
    rw [ih, Q_mul_zero, Q_add_zero]

theorem sumTo_inj_self (a : EFMod.carrier) : sumTo injE a (bnd a) = a := by
  apply EF_ext; intro x
  cases x with
  | o2 => rw [sumTo_inj_o2]; exact a.2.symm
  | dih k =>
    rw [sumTo_inj_val]
    by_cases hk : k < bnd a
    · simp [hk]
    · simp only [hk, if_false]; exact (bnd_spec a k (by omega)).symm

end OMA.S_mo_411860
namespace OMA.S_mo_411860

theorem qe_dih_ne (n m : Nat) (q : Q) (h : m ≠ n) : (qe n q).toFun (DSpace.dih m) = Q.zero := by
  rw [qe_val, eDih_dih, if_neg h, Q_mul_zero]

theorem desc_inj_E {Y : DMod} (f : ∀ n : Nat, DModHom (Pn n) Y) (n : Nat) :
    DModCat.comp (descE f) (injE n) = f n := by
  apply DModHom_ext; intro q
  show descF f (injE n |>.toFun q) = (f n).toFun q
  rw [descF_eq f _ (n + 1) (fun m hm => qe_dih_ne n m q (by omega))]
  show Y.add (sumTo f _ n) ((f n).toFun (Q.mul q ((eDih n).toFun (DSpace.dih n)))) = _
  rw [sumTo_vanish f _ n (fun m hm => qe_dih_ne n m q (by omega)), Y.zero_add, eDih_dih, if_pos rfl]
  exact congrArg (f n).toFun (Q_mul_one (q : Q))

theorem desc_uniq_E {Y : DMod} (g₁ g₂ : DModHom EFMod Y)
    (h : ∀ n : Nat, DModCat.comp g₁ (injE n) = DModCat.comp g₂ (injE n)) : g₁ = g₂ := by
  apply DModHom_ext; intro a
  have hf : (fun n => DModCat.comp g₁ (injE n)) = (fun n => DModCat.comp g₂ (injE n)) := funext h
  rw [← sumTo_inj_self a, sumTo_map, sumTo_map]
  erw [hf]

def cmap (n m : Nat) (b : Q) (hb : m ≠ n → b = Q.zero) : DModHom (Pn n) (Pn m) where
  toFun := fun q => Q.mul q b
  map_zero := Q_zero_mul b
  map_add := fun (x y : Q) => by
    show Q.mul (Q.add x y) b = Q.add (Q.mul x b) (Q.mul y b)
    apply toRat_inj; simp only [toRat_add, toRat_mul]; ring
  map_smul := fun r (x : Q) => by
    show Q.mul (Q.mul (r.toFun (DSpace.dih n)) x) b = Q.mul (r.toFun (DSpace.dih m)) (Q.mul x b)
    by_cases hm : m = n
    · subst hm; apply toRat_inj; simp only [toRat_mul]; ring
    · rw [hb hm, Q_mul_zero, Q_mul_zero, Q_mul_zero]

theorem fold_val (n : Nat) (c : ∀ m : Nat, DModHom (Pn n) (Pn m)) (b : Nat → Q)
    (hc : ∀ m (q : Q), (c m).toFun q = Q.mul q (b m)) (q : Q) (N : Nat) :
    (∀ k, ((((List.range N).foldl (fun acc m => DModCat.add acc (DModCat.comp (injE m) (c m)))
      (DModCat.zero (Pn n) EFMod)) : DModHom (Pn n) EFMod).toFun q).1.toFun (DSpace.dih k) =
        if k < N then Q.mul q (b k) else Q.zero) ∧
    ((((List.range N).foldl (fun acc m => DModCat.add acc (DModCat.comp (injE m) (c m)))
      (DModCat.zero (Pn n) EFMod)) : DModHom (Pn n) EFMod).toFun q).1.toFun DSpace.o2 = Q.zero := by
  induction N with
  | zero => exact ⟨fun k => rfl, rfl⟩
  | succ N ih =>
    rw [List.range_succ]
    erw [List.foldl_append]
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨fun k => ?_, ?_⟩
    · show Q.add _ (Q.mul ((c N).toFun q) ((eDih N).toFun (DSpace.dih k))) = _
      rw [ih1, hc, eDih_dih]
      by_cases hk : k = N
      · subst hk; simp [Q_mul_one, Q_zero_add]
      · by_cases hk2 : k < N
        · have : k < N + 1 := by omega
          simp [hk, hk2, this, Q_mul_zero, Q_add_zero]
        · have : ¬ k < N + 1 := by omega
          simp [hk, hk2, this, Q_mul_zero, Q_add_zero]
    · show Q.add _ (Q.mul ((c N).toFun q) Q.zero) = _
      rw [ih2, hc, Q_mul_zero, Q_add_zero]

def ev (z : EFMod.carrier) (x : DSpace) : Q := z.1.toFun x

theorem compact_E (n : Nat) (h : DModHom (Pn n) EFMod) :
    ∃ (N : Nat) (c : ∀ m : Nat, DModHom (Pn n) (Pn m)),
      h = (List.range N).foldl (fun acc m => DModCat.add acc (DModCat.comp (injE m) (c m)))
        (DModCat.zero (Pn n) EFMod) := by
  obtain ⟨a, ha_def⟩ : ∃ a, a = h.toFun Q.one := ⟨_, rfl⟩
  have hq : ∀ (q : Q) x, ev (h.toFun q) x = Q.mul q (ev a x) := by
    intro q x
    have := h.map_smul (constQ q) Q.one
    have h2 : (Pn n).smul (constQ q) Q.one = q := Q_mul_one q
    rw [h2, ← ha_def] at this
    rw [this]
    rfl
  have ha : ∀ m, m ≠ n → a.1.toFun (DSpace.dih m) = Q.zero := by
    intro m hm
    have := h.map_smul (eDih n) Q.one
    have h2 : (Pn n).smul (eDih n) Q.one = Q.one := by
      show Q.mul ((eDih n).toFun (DSpace.dih n)) Q.one = Q.one
      rw [eDih_dih, if_pos rfl, Q_mul_one]
    rw [h2, ← ha_def] at this
    have h3 : ev a (DSpace.dih m) = ev (EFMod.smul (eDih n) a) (DSpace.dih m) := by rw [← this]
    refine h3.trans ?_
    show Q.mul ((eDih n).toFun (DSpace.dih m)) _ = Q.zero
    rw [eDih_dih, if_neg hm, Q_zero_mul]
  refine ⟨n + 1, fun m => cmap n m (a.1.toFun (DSpace.dih m)) (ha m), ?_⟩
  apply DModHom_ext; intro (q : Q)
  have hv := fold_val n (fun m => cmap n m (a.1.toFun (DSpace.dih m)) (ha m))
    (fun m => a.1.toFun (DSpace.dih m)) (fun m q => rfl) q (n + 1)
  apply EF_ext; intro x
  show ev (h.toFun q) x = _
  rw [hq]
  cases x with
  | o2 =>
    refine Eq.trans ?_ hv.2.symm
    show Q.mul q (a.1.toFun DSpace.o2) = Q.zero
    rw [a.2, Q_mul_zero]
  | dih k =>
    refine Eq.trans ?_ (hv.1 k).symm
    show Q.mul q (a.1.toFun (DSpace.dih k)) = _
    by_cases hk : k < n + 1
    · rw [if_pos hk]
    · rw [if_neg hk, ha k (by omega), Q_mul_zero]

noncomputable def modelEF : CompactCountableCoprod DModCat (fun n => (splitP n).obj) where
  coprod := EFMod
  inj := injE
  desc := fun {_} f => descE f
  desc_inj := fun f n => desc_inj_E f n
  desc_uniq := fun g₁ g₂ h => desc_uniq_E g₁ g₂ h
  compact := fun n h => compact_E n h

noncomputable def modelD : DihedralStableModel DModCat where
  S := SphereMod
  tomDieck := tdIso
  split := splitP
  EF := modelEF

def chi (N : Nat) : ContQ DTop :=
  ⟨fun x => match x with
    | DSpace.o2 => Q.zero
    | DSpace.dih m => if m < N then Q.one else Q.zero,
   fun q h => ⟨N, fun m hm => by
     show (if m < N then Q.one else Q.zero) = q
     rw [if_neg (by omega)]; exact h⟩⟩

theorem chi_smul (a : EFMod.carrier) : EFMod.smul (chi (bnd a)) a = a := by
  apply EF_ext; intro x
  show Q.mul ((chi (bnd a)).toFun x) (a.1.toFun x) = a.1.toFun x
  cases x with
  | o2 => rw [a.2]; exact Q_mul_zero _
  | dih m =>
    show Q.mul (if m < bnd a then Q.one else Q.zero) _ = _
    by_cases hm : m < bnd a
    · rw [if_pos hm, Q_one_mul]
    · rw [if_neg hm, bnd_spec a m (by omega), Q_mul_zero]

theorem pillar3 :
    ((∃ M : DihedralStableModel DModCat, M.S = SphereMod ∧ M.EF.coprod = EFMod) ∧
     (∀ a b : EFMod.carrier, efIncl.toFun a = efIncl.toFun b → a = b) ∧
     (∀ f : SphereMod.carrier, sphereToEtilde.toFun f = Q.zero ↔ ∃ a : EFMod.carrier, efIncl.toFun a = f) ∧
     (∀ q : Q, ∃ f : SphereMod.carrier, sphereToEtilde.toFun f = q) ∧
     (∀ psi : DModHom EFMod EtildeFMod, psi = DModCat.zero EFMod EtildeFMod) ∧
     (∀ f g : ContQ DTop, restrictDToOpen.toFun f = restrictDToOpen.toFun g → f = g) ∧
     (∃ h : ContQ DOpenTop, ∀ f : ContQ DTop, restrictDToOpen.toFun f ≠ h)) := by
  refine ⟨⟨modelD, rfl, rfl⟩, fun a b h => Subtype.ext h, fun f => ⟨fun h => ⟨⟨f, h⟩, rfl⟩, ?_⟩,
    fun q => ⟨constQ q, rfl⟩, ?_, ?_, ?_⟩
  · rintro ⟨a, rfl⟩; exact a.2
  · intro psi
    apply DModHom_ext; intro a
    show psi.toFun a = Q.zero
    have := psi.map_smul (chi (bnd a)) a
    rw [chi_smul] at this
    rw [this]
    exact Q_zero_mul _
  · intro f g hfg
    have h1 : ∀ n, f.toFun (DSpace.dih n) = g.toFun (DSpace.dih n) := fun n =>
      congrFun (congrArg ContQ.toFun hfg) n
    apply ContQ_ext'; intro x
    cases x with
    | dih n => exact h1 n
    | o2 =>
      obtain ⟨N1, hN1⟩ := f.cont (f.toFun DSpace.o2) rfl
      obtain ⟨N2, hN2⟩ := g.cont (g.toFun DSpace.o2) rfl
      rw [← hN1 (max N1 N2) (le_max_left _ _), ← hN2 (max N1 N2) (le_max_right _ _)]
      exact h1 _
  · refine ⟨⟨fun n => if n % 2 = 0 then Q.one else Q.neg Q.one, fun _ => trivial⟩, ?_⟩
    intro f hf
    have h1 : ∀ n, f.toFun (DSpace.dih n) = if n % 2 = 0 then Q.one else Q.neg Q.one := fun n =>
      congrFun (congrArg ContQ.toFun hf) n
    obtain ⟨N, hN⟩ := f.cont (f.toFun DSpace.o2) rfl
    have e1 : f.toFun (DSpace.dih (2 * N)) = f.toFun DSpace.o2 := hN (2 * N) (by omega)
    have e2 : f.toFun (DSpace.dih (2 * N + 1)) = f.toFun DSpace.o2 := hN (2 * N + 1) (by omega)
    rw [h1] at e1 e2
    have p1 : (2 * N) % 2 = 0 := by omega
    have p2 : ¬ (2 * N + 1) % 2 = 0 := by omega
    rw [if_pos p1] at e1
    rw [if_neg p2] at e2
    exact Q_one_ne_neg_one (e1.trans e2.symm)

theorem eDih_mul_val (n : Nat) (f : ContQ DTop) (hf : Rg.mul (eDih n) f = f) (x : DSpace)
    (hx : x ≠ DSpace.dih n) : f.toFun x = Q.zero := by
  have this : (Rg.mul (eDih n) f).toFun x = f.toFun x := congrArg (fun z : ContQ DTop => z.toFun x) hf
  rw [← this]
  show Q.mul ((eDih n).toFun x) _ = Q.zero
  cases x with
  | o2 => exact Q_zero_mul _
  | dih m =>
    have : m ≠ n := fun h => hx (h ▸ rfl)
    rw [eDih_dih, if_neg this, Q_zero_mul]

theorem qe_recover (n : Nat) (f : ContQ DTop) (hf : Rg.mul (eDih n) f = f) :
    qe n (f.toFun (DSpace.dih n)) = f := by
  apply ContQ_ext'; intro x
  rw [qe_val]
  by_cases hx : x = DSpace.dih n
  · subst hx; rw [eDih_dih, if_pos rfl, Q_mul_one]
  · rw [eDih_mul_val n f hf x hx]
    cases x with
    | o2 => exact Q_mul_zero _
    | dih m =>
      have : m ≠ n := fun h => hx (h ▸ rfl)
      rw [eDih_dih, if_neg this, Q_mul_zero]

theorem qe_idem (n : Nat) (q : Q) : Rg.mul (eDih n) (qe n q) = qe n q := by
  apply ContQ_ext'; intro x
  show Q.mul ((eDih n).toFun x) (Q.mul q ((eDih n).toFun x)) = Q.mul q ((eDih n).toFun x)
  cases x with
  | o2 => rw [eDih_o2, Q_zero_mul, Q_mul_zero]
  | dih m =>
    rw [eDih_dih]
    by_cases hm : m = n
    · rw [if_pos hm, Q_one_mul]
    · rw [if_neg hm, Q_zero_mul, Q_mul_zero]

theorem phi_val (phi : DModHom EFMod EFMod) (a : EFMod.carrier) (m : Nat) :
    (phi.toFun a).1.toFun (DSpace.dih m) =
      Q.mul (a.1.toFun (DSpace.dih m)) ((phi.toFun ⟨eDih m, rfl⟩).1.toFun (DSpace.dih m)) := by
  have e1 : EFMod.smul (eDih m) a = EFMod.smul (constQ (a.1.toFun (DSpace.dih m))) ⟨eDih m, rfl⟩ := by
    apply EF_ext; intro x
    show Q.mul ((eDih m).toFun x) (a.1.toFun x) =
      Q.mul (a.1.toFun (DSpace.dih m)) ((eDih m).toFun x)
    cases x with
    | o2 => rw [eDih_o2, Q_zero_mul, Q_mul_zero]
    | dih k =>
      rw [eDih_dih]
      by_cases hk : k = m
      · subst hk; rw [if_pos rfl, Q_one_mul, Q_mul_one]
      · rw [if_neg hk, Q_zero_mul, Q_mul_zero]
  have e3 : ev (EFMod.smul (eDih m) (phi.toFun a)) (DSpace.dih m) =
      ev (EFMod.smul (constQ (a.1.toFun (DSpace.dih m))) (phi.toFun ⟨eDih m, rfl⟩)) (DSpace.dih m) :=
    congrArg (fun z => ev z (DSpace.dih m))
      ((phi.map_smul (eDih m) a).symm.trans ((congrArg phi.toFun e1).trans (phi.map_smul _ _)))
  have e4 : Q.mul ((eDih m).toFun (DSpace.dih m)) ((phi.toFun a).1.toFun (DSpace.dih m)) =
      Q.mul (a.1.toFun (DSpace.dih m)) ((phi.toFun ⟨eDih m, rfl⟩).1.toFun (DSpace.dih m)) := e3
  rw [eDih_dih, if_pos rfl, Q_one_mul] at e4
  exact e4

theorem pillar4 :
    ((∀ n : Nat,
        (∃ (toQ : PhiDih n EFMod → Q) (fromQ : Q → PhiDih n EFMod),
          (∀ x, fromQ (toQ x) = x) ∧ (∀ q, toQ (fromQ q) = q)) ∧
        (∃ (toQ : PhiDih n SphereMod → Q) (fromQ : Q → PhiDih n SphereMod),
          (∀ x, fromQ (toQ x) = x) ∧ (∀ q, toQ (fromQ q) = q))) ∧
     PhiO2Vanishes EFMod ∧
     (¬ PhiO2Vanishes SphereMod) ∧
     (∀ (phi₁ phi₂ : DModHom EFMod EFMod),
       (∀ n : Nat,
         (phi₁.toFun ⟨eDih n, rfl⟩).1.toFun (DSpace.dih n) =
         (phi₂.toFun ⟨eDih n, rfl⟩).1.toFun (DSpace.dih n)) →
       phi₁ = phi₂)) := by
  refine ⟨fun n => ⟨?_, ?_⟩, fun x => ⟨⟨chi (bnd x), rfl⟩, chi_smul x⟩, ?_, ?_⟩
  · refine ⟨fun x => x.1.1.toFun (DSpace.dih n),
      fun q => ⟨(injE n).toFun q, Subtype.ext (qe_idem n q)⟩, fun x => ?_, fun q => ?_⟩
    · apply Subtype.ext; apply Subtype.ext
      exact qe_recover n x.1.1 (congrArg Subtype.val x.2)
    · show Q.mul q ((eDih n).toFun (DSpace.dih n)) = q
      rw [eDih_dih, if_pos rfl, Q_mul_one]
  · refine ⟨fun x => x.1.toFun (DSpace.dih n),
      fun q => ⟨qe n q, qe_idem n q⟩, fun x => ?_, fun q => ?_⟩
    · apply Subtype.ext
      exact qe_recover n x.1 x.2
    · show Q.mul q ((eDih n).toFun (DSpace.dih n)) = q
      rw [eDih_dih, if_pos rfl, Q_mul_one]
  · intro h
    obtain ⟨f, hf⟩ := h Rg.one
    have h2 : Q.mul (f.1.toFun DSpace.o2) Q.one = Q.one :=
      congrArg (fun z : ContQ DTop => z.toFun DSpace.o2) hf
    rw [f.2, Q_zero_mul] at h2
    exact Q_zero_ne_one h2
  · intro phi₁ phi₂ h
    apply DModHom_ext; intro a
    apply EF_ext; intro x
    cases x with
    | o2 => rw [(phi₁.toFun a).2, (phi₂.toFun a).2]
    | dih m => rw [phi_val, phi_val, h m]

end OMA.S_mo_411860

theorem OMA.solution : type_of% @OMA.S_mo_411860.main :=
  ⟨OMA.S_mo_411860.pillar1, fun _ M => OMA.S_mo_411860.pillar2_one M,
    OMA.S_mo_411860.pillar3, OMA.S_mo_411860.pillar4⟩
