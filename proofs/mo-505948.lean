import OMAStatements.S_mo_505948
import Mathlib
-- Credit: @pankajarm

namespace OMA.X505948

open OMA.S_mo_505948

instance abAdd (G : AbGroup) : Add G.carrier := ⟨G.add⟩
instance abZero (G : AbGroup) : Zero G.carrier := ⟨G.zero⟩
instance abNeg (G : AbGroup) : Neg G.carrier := ⟨G.neg⟩

instance abInst (G : AbGroup) : AddCommGroup G.carrier where
  add_assoc := G.add_assoc
  zero_add := G.zero_add
  add_zero := fun a => by
    change G.add a G.zero = a
    rw [G.add_comm]; exact G.zero_add a
  neg_add_cancel := G.add_left_neg
  add_comm := G.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  sub_eq_add_neg := fun _ _ => rfl

@[simp] theorem add_def (G : AbGroup) (a b : G.carrier) : G.add a b = a + b := rfl
@[simp] theorem neg_def (G : AbGroup) (a : G.carrier) : G.neg a = -a := rfl
@[simp] theorem zero_def (G : AbGroup) : G.zero = (0 : G.carrier) := rfl

@[simp] theorem hom_add {G H : AbGroup} (f : AbHom G H) (a b : G.carrier) :
    f.toFun (a + b) = f.toFun a + f.toFun b := f.map_add a b

@[simp] theorem hom_zero {G H : AbGroup} (f : AbHom G H) : f.toFun 0 = 0 := by
  have h := f.map_add 0 0
  change f.toFun (0 + 0) = f.toFun 0 + f.toFun 0 at h
  rw [add_zero] at h
  exact (left_eq_add.mp h)

@[simp] theorem hom_neg {G H : AbGroup} (f : AbHom G H) (a : G.carrier) :
    f.toFun (-a) = -f.toFun a := by
  have h := f.map_add (-a) a
  change f.toFun (-a + a) = f.toFun (-a) + f.toFun a at h
  rw [neg_add_cancel, hom_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

@[simp] theorem hom_sub {G H : AbGroup} (f : AbHom G H) (a b : G.carrier) :
    f.toFun (a - b) = f.toFun a - f.toFun b := by
  rw [sub_eq_add_neg, hom_add, hom_neg, ← sub_eq_add_neg]

theorem part1 {A B : Chain2} (j : ChainMap2 A B) (ν : B.deg0.carrier) (β : LiftCocycle j ν) :
      (∀ η : HoLift j ν, normalPsi j ν β (normalPhi j ν β η) = η) ∧
      (∀ y : HoFib j, normalPhi j ν β (normalPsi j ν β y) = y) := by
  constructor
  · intro η
    induction η using Quot.ind with
    | _ x =>
      apply Quot.sound
      refine ⟨0, ?_, ?_⟩
      · simp [shiftCocycle, diffCocycle]
      · simp [shiftCocycle, diffCocycle]
  · intro y
    induction y using Quot.ind with
    | _ c =>
      apply Quot.sound
      refine ⟨0, ?_, ?_⟩
      · simp [shiftCocycle, diffCocycle]
      · simp [shiftCocycle, diffCocycle]

theorem part2a {AM BM AE BE : Chain2} (jM : ChainMap2 AM BM) (jE : ChainMap2 AE BE)
      (f : PullbackMap jM jE) (νM : BM.deg0.carrier) (νE : BE.deg0.carrier)
      (v : LiftCocycle jE (BE.deg0.add νE (BE.deg0.neg (f.fB.f0.toFun νM))))
      (βM : LiftCocycle jM νM) (βE : LiftCocycle jE νE) (η : HoLift jM νM) :
        normalPhi jE νE βE (pullbackLift f νM νE v η) =
          fibAdd jE (pullbackFib f (normalPhi jM νM βM η)) (defect f νM νE v βM βE) := by
  induction η using Quot.ind with
  | _ x =>
    apply Quot.sound
    refine ⟨0, ?_, ?_⟩
    · simp [diffCocycle, pullbackLiftCocycle, fibAddCocycle, pullbackFibCocycle]; abel
    · simp [diffCocycle, pullbackLiftCocycle, fibAddCocycle, pullbackFibCocycle]; abel

theorem fibAdd_zero {A B : Chain2} (j : ChainMap2 A B) (y : HoFib j) :
    fibAdd j y (fibZero j) = y := by
  induction y using Quot.ind with
  | _ c =>
    apply Quot.sound
    refine ⟨0, ?_, ?_⟩
    · simp [fibAddCocycle, fibZeroCocycle]
    · simp [fibAddCocycle, fibZeroCocycle]

theorem part2 {AM BM AE BE : Chain2} (jM : ChainMap2 AM BM) (jE : ChainMap2 AE BE)
      (f : PullbackMap jM jE) (νM : BM.deg0.carrier) (νE : BE.deg0.carrier)
      (v : LiftCocycle jE (BE.deg0.add νE (BE.deg0.neg (f.fB.f0.toFun νM))))
      (βM : LiftCocycle jM νM) (βE : LiftCocycle jE νE) :
      (∀ η : HoLift jM νM,
        normalPhi jE νE βE (pullbackLift f νM νE v η) =
          fibAdd jE (pullbackFib f (normalPhi jM νM βM η)) (defect f νM νE v βM βE)) ∧
      ((∀ η : HoLift jM νM,
        normalPhi jE νE βE (pullbackLift f νM νE v η) =
          pullbackFib f (normalPhi jM νM βM η)) ↔
        defect f νM νE v βM βE = fibZero jE) := by
  refine ⟨part2a jM jE f νM νE v βM βE, ⟨fun h => ?_, fun h η => ?_⟩⟩
  · have h1 := h (Quot.mk _ βM)
    change defect f νM νE v βM βE = _ at h1
    rw [h1]
    apply Quot.sound
    refine ⟨0, ?_, ?_⟩
    · simp [diffCocycle, pullbackFibCocycle, fibZeroCocycle]
    · simp [diffCocycle, pullbackFibCocycle, fibZeroCocycle]
  · rw [part2a jM jE f νM νE v βM βE η, h, fibAdd_zero]

theorem part3 {AM BM AE BE : Chain2} (jM : ChainMap2 AM BM) (jE : ChainMap2 AE BE)
      (f : PullbackMap jM jE) (νM : BM.deg0.carrier) (νE : BE.deg0.carrier)
      (v : LiftCocycle jE (BE.deg0.add νE (BE.deg0.neg (f.fB.f0.toFun νM))))
      (βM : LiftCocycle jM νM) (η : HoLift jM νM) :
      normalPhi jE νE (pullbackLiftCocycle f νM νE v βM) (pullbackLift f νM νE v η) =
        pullbackFib f (normalPhi jM νM βM η) := by
  induction η using Quot.ind with
  | _ x =>
    apply Quot.sound
    refine ⟨0, ?_, ?_⟩
    · simp [diffCocycle, pullbackLiftCocycle, pullbackFibCocycle]
    · simp [diffCocycle, pullbackLiftCocycle, pullbackFibCocycle]

/-- abelian group from a Mathlib additive commutative group -/
def ofACG (α : Type) [AddCommGroup α] : AbGroup where
  carrier := α
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  add_left_neg := neg_add_cancel

/-- zero homomorphism -/
def zHom (G H : AbGroup) : AbHom G H := ⟨fun _ => H.zero, fun _ _ => (H.zero_add _).symm⟩

/-- identity homomorphism -/
def iHom (G : AbGroup) : AbHom G G := ⟨fun x => x, fun _ _ => rfl⟩

/-- integer chain -/
def Zc : Chain2 := ⟨ofACG ℤ, ofACG PUnit, zHom _ _⟩

/-- trivial chain -/
def Tc : Chain2 := ⟨ofACG PUnit, ofACG PUnit, zHom _ _⟩

/-- zero chain map -/
def zCM (A B : Chain2) : ChainMap2 A B :=
  ⟨zHom _ _, zHom _ _, fun u => by
    exact (hom_zero B.d).symm⟩

/-- identity chain map -/
def iCM (A : Chain2) : ChainMap2 A A := ⟨iHom _, iHom _, fun _ => rfl⟩

/-- identity pullback -/
def iPB {A B : Chain2} (j : ChainMap2 A B) : PullbackMap j j :=
  ⟨iCM A, iCM B, fun _ => rfl, fun _ => rfl⟩

/-- invariant of normal lifts -/
def liftInv {B : Chain2} (j : ChainMap2 Zc B) (ν : B.deg0.carrier) : HoLift j ν → ℤ :=
  Quot.lift (fun x => (x.xi : ℤ)) (fun a b h => by
    obtain ⟨u, h1, _⟩ := h
    have h2 : (0 : ℤ) = @id ℤ a.xi + -(@id ℤ b.xi) := h1
    change @id ℤ a.xi = @id ℤ b.xi
    omega)

/-- invariant of fiber classes -/
def fibInv {B : Chain2} (j : ChainMap2 Zc B) : HoFib j → ℤ :=
  Quot.lift (fun x => (x.alpha : ℤ)) (fun a b h => by
    obtain ⟨u, h1, _⟩ := h
    have h2 : (0 : ℤ) = @id ℤ a.alpha + -(@id ℤ b.alpha) := h1
    change @id ℤ a.alpha = @id ℤ b.alpha
    omega)

/-- a lift cocycle into the trivial target with given xi -/
def tLift (ν : Tc.deg0.carrier) (n : ℤ) : LiftCocycle (zCM Zc Tc) ν :=
  ⟨n, PUnit.unit, rfl⟩

theorem part4a : ∃ (AM BM AE BE : Chain2) (jM : ChainMap2 AM BM) (jE : ChainMap2 AE BE)
        (f : PullbackMap jM jE) (νM : BM.deg0.carrier) (νE : BE.deg0.carrier)
        (v : LiftCocycle jE (BE.deg0.add νE (BE.deg0.neg (f.fB.f0.toFun νM))))
        (βM : LiftCocycle jM νM) (βE : LiftCocycle jE νE)
        (η1 η2 : HoLift jM νM),
        η1 ≠ η2 ∧
        pullbackLift f νM νE v η1 ≠ pullbackLift f νM νE v η2 ∧
        (∀ η : HoLift jM νM,
          normalPhi jE νE βE (pullbackLift f νM νE v η) =
            pullbackFib f (normalPhi jM νM βM η)) := by
  refine ⟨Zc, Tc, Zc, Tc, zCM Zc Tc, zCM Zc Tc, iPB _, PUnit.unit, PUnit.unit,
    tLift _ 0, tLift _ 0, pullbackLiftCocycle (iPB _) PUnit.unit PUnit.unit (tLift _ 0) (tLift _ 0),
    Quot.mk _ (tLift _ 0), Quot.mk _ (tLift _ 1), ?_, ?_, ?_⟩
  · intro h
    have := congrArg (liftInv _ _) h
    change (0 : ℤ) = 1 at this
    omega
  · intro h
    have := congrArg (liftInv _ _) h
    change (0 : ℤ) + 0 = 1 + 0 at this
    omega
  · intro η
    exact part3 _ _ _ _ _ _ _ η

theorem part4b : ∃ (AM BM AE BE : Chain2) (jM : ChainMap2 AM BM) (jE : ChainMap2 AE BE)
        (f : PullbackMap jM jE) (νM : BM.deg0.carrier) (νE : BE.deg0.carrier)
        (v : LiftCocycle jE (BE.deg0.add νE (BE.deg0.neg (f.fB.f0.toFun νM))))
        (βM : LiftCocycle jM νM) (βE : LiftCocycle jE νE),
        defect f νM νE v βM βE ≠ fibZero jE ∧
        (∀ η : HoLift jM νM,
          normalPhi jE νE βE (pullbackLift f νM νE v η) ≠
            pullbackFib f (normalPhi jM νM βM η)) := by
  refine ⟨Zc, Tc, Zc, Tc, zCM Zc Tc, zCM Zc Tc, iPB _, PUnit.unit, PUnit.unit,
    tLift _ 1, tLift _ 0, tLift _ 0, ?_, ?_⟩
  · intro h
    have := congrArg (fibInv _) h
    change ((0 : ℤ) + 1) + -0 = 0 at this
    omega
  · intro η
    induction η using Quot.ind with
    | _ x =>
      intro h
      have := congrArg (fibInv _) h
      change (@id ℤ x.xi + 1) + -0 = @id ℤ x.xi + -0 at this
      omega

theorem part4c : ∃ (AE BE : Chain2) (jE : ChainMap2 AE BE) (νE : BE.deg0.carrier)
        (y1 y2 : HoFib jE),
        y1 ≠ y2 ∧ (HoLift jE νE → False) := by
  refine ⟨Zc, Zc, zCM Zc Zc, (1 : ℤ), Quot.mk _ ⟨(0 : ℤ), PUnit.unit, rfl⟩,
    Quot.mk _ ⟨(1 : ℤ), PUnit.unit, rfl⟩, ?_, ?_⟩
  · intro h
    have := congrArg (fibInv _) h
    change (0 : ℤ) = 1 at this
    omega
  · intro η
    induction η using Quot.ind with
    | _ x =>
      have h : (0 : ℤ) = (0 : ℤ) + -(1 : ℤ) := x.cond
      omega

end OMA.X505948

theorem OMA.solution : type_of% @OMA.S_mo_505948.main :=
  ⟨fun j ν β => OMA.X505948.part1 j ν β, fun jM jE f νM νE v βM βE =>
    OMA.X505948.part2 jM jE f νM νE v βM βE,
   fun jM jE f νM νE v βM η => OMA.X505948.part3 jM jE f νM νE v βM η,
   OMA.X505948.part4a, OMA.X505948.part4b, OMA.X505948.part4c⟩
