import OMAStatements.S_mo_201791
import Mathlib.Tactic

namespace W24P
open OMA.S_mo_201791

variable {R : Type} [CommRing R]

instance rmodACG (M : RMod R) : AddCommGroup M.carrier :=
  letI : Zero M.carrier := ⟨M.zero⟩
  letI : Add M.carrier := ⟨M.add⟩
  letI : Neg M.carrier := ⟨M.neg⟩
  { add_assoc := M.add_assoc
    zero_add := M.zero_add
    add_zero := M.add_zero
    add_comm := M.add_comm
    neg_add_cancel := M.neg_add_cancel
    nsmul := nsmulRec
    zsmul := zsmulRec }

theorem radd (M : RMod R) (a b : M.carrier) : M.add a b = a + b := rfl
theorem rneg (M : RMod R) (a : M.carrier) : M.neg a = -a := rfl
theorem rzero (M : RMod R) : M.zero = 0 := rfl

theorem rsmul_zero (M : RMod R) (r : R) : M.smul r M.zero = M.zero := by
  have h := M.mul_smul r 0 M.zero
  rw [mul_zero, M.zero_smul] at h
  exact h.symm

theorem lmap_zero {M N : RMod R} (f : LinMap M N) : f.toFun M.zero = N.zero := by
  have h := f.map_smul 0 M.zero
  rw [M.zero_smul, N.zero_smul] at h
  exact h

/-! Part 1 -/

def parW (n : ℤ) : Bool := decide (n % 2 = 0)

def BBW (M : Per2Complex R) : Bool → RMod R
  | true => M.even
  | false => M.odd

def dBBW (M : Per2Complex R) : (b : Bool) → LinMap (BBW M b) (BBW M (!b))
  | true => M.d0
  | false => M.d1

def trBBW (M : Per2Complex R) {b c : Bool} (e : b = c) : LinMap (BBW M b) (BBW M c) :=
  e ▸ LinMap.id (BBW M b)

theorem parW_sub (n : ℤ) : (!parW n) = parW (n - 1) := by
  unfold parW
  by_cases h : n % 2 = 0
  · have : ¬ (n - 1) % 2 = 0 := by omega
    simp [h, this]
  · have : (n - 1) % 2 = 0 := by omega
    simp [h, this]

theorem parW_add (n : ℤ) : parW n = parW (n + 2) := by
  unfold parW
  by_cases h : n % 2 = 0
  · have : (n + 2) % 2 = 0 := by omega
    simp [h, this]
  · have : ¬ (n + 2) % 2 = 0 := by omega
    simp [h, this]

theorem trBBW_inv (M : Per2Complex R) {b c : Bool} (e : b = c) (x : (BBW M b).carrier) :
    (trBBW M e.symm).toFun ((trBBW M e).toFun x) = x := by subst e; rfl

theorem trBBW_inv' (M : Per2Complex R) {b c : Bool} (e : b = c) (x : (BBW M c).carrier) :
    (trBBW M e).toFun ((trBBW M e.symm).toFun x) = x := by subst e; rfl

theorem dsqW (M : Per2Complex R) : ∀ (b c c' : Bool) (e1 : (!b) = c) (e2 : (!c) = c')
    (x : (BBW M b).carrier),
    (trBBW M e2).toFun ((dBBW M c).toFun ((trBBW M e1).toFun ((dBBW M b).toFun x))) =
      (BBW M c').zero := by
  intro b c c' e1 e2 x
  subst e1; subst e2
  cases b
  · exact M.d0_d1 x
  · exact M.d1_d0 x

theorem bcW (M : Per2Complex R) : ∀ (b b2 c c2 d : Bool) (e1 : b = b2) (e2 : (!b2) = d)
    (e3 : (!b) = c) (e4 : c = c2) (e5 : c2 = d) (x : (BBW M b).carrier),
    (trBBW M e2).toFun ((dBBW M b2).toFun ((trBBW M e1).toFun x)) =
      (trBBW M e5).toFun ((trBBW M e4).toFun ((trBBW M e3).toFun ((dBBW M b).toFun x))) := by
  intro b b2 c c2 d e1 e2 e3 e4 e5 x
  subst e1; subst e3; subst e4; subst e5
  rfl

theorem eqrecW (M : Per2Complex R) {a b : ℤ} (h : a = b) (y : (BBW M (parW a)).carrier) :
    @Eq.rec ℤ a (fun k _ => (BBW M (parW k)).carrier) y b h =
      (trBBW M (congrArg parW h)).toFun y := by
  subst h; rfl

def toBottW (M : Per2Complex R) : BottDGMod R where
  obj n := BBW M (parW n)
  diff n := (trBBW M (parW_sub n)).comp (dBBW M (parW n))
  diff_sq n x := dsqW M _ _ _ (parW_sub n) (parW_sub (n - 1)) x
  beta n := trBBW M (parW_add n)
  betaInv n := trBBW M (parW_add n).symm
  beta_left_inv n x := trBBW_inv M _ x
  beta_right_inv n y := trBBW_inv' M _ y
  beta_comm n x := by
    refine Eq.trans ?_ (eqrecW M _ _).symm
    exact bcW M _ _ _ _ _ (parW_add n) (parW_sub (n + 2)) (parW_sub n) (parW_add (n - 1)) _ x

def ofBottW (C : BottDGMod R) : Per2Complex R where
  even := C.obj 0
  odd := C.obj 1
  d0 := (C.beta (-1)).comp (C.diff 0)
  d1 := C.diff 1
  d1_d0 x := by
    have h1 := C.beta_comm (Int.negSucc 0) ((C.diff 0).toFun x)
    have h2 := C.diff_sq 0 x
    refine h1.trans ?_
    show (C.beta (Int.negSucc 0 - 1)).toFun ((C.diff (0 - 1)).toFun ((C.diff 0).toFun x)) = _
    rw [h2]
    exact lmap_zero _
  d0_d1 y := by
    have h2 := C.diff_sq 1 y
    show (C.beta (Int.negSucc 0)).toFun ((C.diff (1 - 1)).toFun ((C.diff 1).toFun y)) = _
    rw [h2]
    exact lmap_zero _

theorem ofto (M : Per2Complex R) : ofBottW (toBottW M) = M := rfl


/-! extension of base maps to all degrees -/

def extPW (X Y : BottDGMod R) (g0 : LinMap (X.obj 0) (Y.obj 0)) (g1 : LinMap (X.obj 1) (Y.obj 1)) :
    (k : ℕ) → LinMap (X.obj (Int.ofNat k)) (Y.obj (Int.ofNat k))
  | 0 => g0
  | 1 => g1
  | k + 2 => (Y.beta (Int.ofNat k)).comp ((extPW X Y g0 g1 k).comp (X.betaInv (Int.ofNat k)))

def extNW (X Y : BottDGMod R) (g0 : LinMap (X.obj 0) (Y.obj 0)) (g1 : LinMap (X.obj 1) (Y.obj 1)) :
    (k : ℕ) → LinMap (X.obj (Int.negSucc k)) (Y.obj (Int.negSucc k))
  | 0 => (Y.betaInv (Int.negSucc 0)).comp (g1.comp (X.beta (Int.negSucc 0)))
  | 1 => (Y.betaInv (Int.negSucc 1)).comp (g0.comp (X.beta (Int.negSucc 1)))
  | k + 2 => (Y.betaInv (Int.negSucc (k + 2))).comp
      ((extNW X Y g0 g1 k).comp (X.beta (Int.negSucc (k + 2))))

def extW (X Y : BottDGMod R) (g0 : LinMap (X.obj 0) (Y.obj 0)) (g1 : LinMap (X.obj 1) (Y.obj 1)) :
    (n : ℤ) → LinMap (X.obj n) (Y.obj n)
  | Int.ofNat k => extPW X Y g0 g1 k
  | Int.negSucc k => extNW X Y g0 g1 k

theorem extW_beta (X Y : BottDGMod R) (g0 : LinMap (X.obj 0) (Y.obj 0))
    (g1 : LinMap (X.obj 1) (Y.obj 1)) : ∀ (n : ℤ) (x : (X.obj n).carrier),
    (Y.beta n).toFun ((extW X Y g0 g1 n).toFun x) =
      (extW X Y g0 g1 (n + 2)).toFun ((X.beta n).toFun x)
  | Int.ofNat k, x => by
      show _ = (Y.beta (Int.ofNat k)).toFun ((extPW X Y g0 g1 k).toFun
        ((X.betaInv (Int.ofNat k)).toFun ((X.beta (Int.ofNat k)).toFun x)))
      rw [X.beta_left_inv]; rfl
  | Int.negSucc 0, x => by
      show (Y.beta (Int.negSucc 0)).toFun ((Y.betaInv (Int.negSucc 0)).toFun
        (g1.toFun ((X.beta (Int.negSucc 0)).toFun x))) = g1.toFun ((X.beta (Int.negSucc 0)).toFun x)
      rw [Y.beta_right_inv]
  | Int.negSucc 1, x => by
      show (Y.beta (Int.negSucc 1)).toFun ((Y.betaInv (Int.negSucc 1)).toFun
        (g0.toFun ((X.beta (Int.negSucc 1)).toFun x))) = g0.toFun ((X.beta (Int.negSucc 1)).toFun x)
      rw [Y.beta_right_inv]
  | Int.negSucc (k + 2), x => by
      show (Y.beta (Int.negSucc (k + 2))).toFun ((Y.betaInv (Int.negSucc (k + 2))).toFun
        ((extNW X Y g0 g1 k).toFun ((X.beta (Int.negSucc (k + 2))).toFun x))) =
        (extNW X Y g0 g1 k).toFun ((X.beta (Int.negSucc (k + 2))).toFun x)
      rw [Y.beta_right_inv]

theorem extPW_inv (X Y : BottDGMod R) (g0 : LinMap (X.obj 0) (Y.obj 0))
    (g1 : LinMap (X.obj 1) (Y.obj 1)) (h0 : LinMap (Y.obj 0) (X.obj 0))
    (h1 : LinMap (Y.obj 1) (X.obj 1)) (hi0 : ∀ x, h0.toFun (g0.toFun x) = x)
    (hi1 : ∀ x, h1.toFun (g1.toFun x) = x) : ∀ (k : ℕ) (x : (X.obj (Int.ofNat k)).carrier),
    (extPW Y X h0 h1 k).toFun ((extPW X Y g0 g1 k).toFun x) = x
  | 0, x => hi0 x
  | 1, x => hi1 x
  | k + 2, x => by
      show (X.beta (Int.ofNat k)).toFun ((extPW Y X h0 h1 k).toFun
        ((Y.betaInv (Int.ofNat k)).toFun ((Y.beta (Int.ofNat k)).toFun ((extPW X Y g0 g1 k).toFun
        ((X.betaInv (Int.ofNat k)).toFun x))))) = x
      rw [Y.beta_left_inv, extPW_inv X Y g0 g1 h0 h1 hi0 hi1 k, X.beta_right_inv]

theorem extNW_inv (X Y : BottDGMod R) (g0 : LinMap (X.obj 0) (Y.obj 0))
    (g1 : LinMap (X.obj 1) (Y.obj 1)) (h0 : LinMap (Y.obj 0) (X.obj 0))
    (h1 : LinMap (Y.obj 1) (X.obj 1)) (hi0 : ∀ x, h0.toFun (g0.toFun x) = x)
    (hi1 : ∀ x, h1.toFun (g1.toFun x) = x) : ∀ (k : ℕ) (x : (X.obj (Int.negSucc k)).carrier),
    (extNW Y X h0 h1 k).toFun ((extNW X Y g0 g1 k).toFun x) = x
  | 0, x => by
      show (X.betaInv (Int.negSucc 0)).toFun (h1.toFun ((Y.beta (Int.negSucc 0)).toFun
        ((Y.betaInv (Int.negSucc 0)).toFun (g1.toFun ((X.beta (Int.negSucc 0)).toFun x))))) = x
      rw [Y.beta_right_inv, hi1, X.beta_left_inv]
  | 1, x => by
      show (X.betaInv (Int.negSucc 1)).toFun (h0.toFun ((Y.beta (Int.negSucc 1)).toFun
        ((Y.betaInv (Int.negSucc 1)).toFun (g0.toFun ((X.beta (Int.negSucc 1)).toFun x))))) = x
      rw [Y.beta_right_inv, hi0, X.beta_left_inv]
  | k + 2, x => by
      show (X.betaInv (Int.negSucc (k + 2))).toFun ((extNW Y X h0 h1 k).toFun
        ((Y.beta (Int.negSucc (k + 2))).toFun ((Y.betaInv (Int.negSucc (k + 2))).toFun
        ((extNW X Y g0 g1 k).toFun ((X.beta (Int.negSucc (k + 2))).toFun x))))) = x
      rw [Y.beta_right_inv, extNW_inv X Y g0 g1 h0 h1 hi0 hi1 k, X.beta_left_inv]

theorem extW_inv (X Y : BottDGMod R) (g0 : LinMap (X.obj 0) (Y.obj 0))
    (g1 : LinMap (X.obj 1) (Y.obj 1)) (h0 : LinMap (Y.obj 0) (X.obj 0))
    (h1 : LinMap (Y.obj 1) (X.obj 1)) (hi0 : ∀ x, h0.toFun (g0.toFun x) = x)
    (hi1 : ∀ x, h1.toFun (g1.toFun x) = x) : ∀ (n : ℤ) (x : (X.obj n).carrier),
    (extW Y X h0 h1 n).toFun ((extW X Y g0 g1 n).toFun x) = x
  | Int.ofNat k, x => extPW_inv X Y g0 g1 h0 h1 hi0 hi1 k x
  | Int.negSucc k, x => extNW_inv X Y g0 g1 h0 h1 hi0 hi1 k x

theorem extW_rec (X Y : BottDGMod R) (g0 : LinMap (X.obj 0) (Y.obj 0))
    (g1 : LinMap (X.obj 1) (Y.obj 1)) {a b : ℤ} (h : a = b) (z : (X.obj a).carrier) :
    @Eq.rec ℤ a (fun k _ => (Y.obj k).carrier) ((extW X Y g0 g1 a).toFun z) b h =
      (extW X Y g0 g1 b).toFun (@Eq.rec ℤ a (fun k _ => (X.obj k).carrier) z b h) := by
  subst h; rfl

theorem eqrec_injW (F : ℤ → RMod R) {a b : ℤ} (h : a = b) {u v : (F a).carrier}
    (huv : @Eq.rec ℤ a (fun k _ => (F k).carrier) u b h =
      @Eq.rec ℤ a (fun k _ => (F k).carrier) v b h) : u = v := by
  subst h; exact huv

def DiffPW (X Y : BottDGMod R) (g0 : LinMap (X.obj 0) (Y.obj 0))
    (g1 : LinMap (X.obj 1) (Y.obj 1)) (n : ℤ) : Prop :=
  ∀ x : (X.obj n).carrier, (Y.diff n).toFun ((extW X Y g0 g1 n).toFun x) =
    (extW X Y g0 g1 (n - 1)).toFun ((X.diff n).toFun x)

theorem diffP_up (X Y : BottDGMod R) (g0 : LinMap (X.obj 0) (Y.obj 0))
    (g1 : LinMap (X.obj 1) (Y.obj 1)) (n : ℤ) (hP : DiffPW X Y g0 g1 n) :
    DiffPW X Y g0 g1 (n + 2) := by
  intro y
  rw [← X.beta_right_inv n y]
  generalize (X.betaInv n).toFun y = x
  rw [← extW_beta, Y.beta_comm, hP, extW_beta, X.beta_comm, extW_rec]

theorem diffP_down (X Y : BottDGMod R) (g0 : LinMap (X.obj 0) (Y.obj 0))
    (g1 : LinMap (X.obj 1) (Y.obj 1)) (n : ℤ) (hP : DiffPW X Y g0 g1 (n + 2)) :
    DiffPW X Y g0 g1 n := by
  intro x
  have key := hP ((X.beta n).toFun x)
  rw [← extW_beta, Y.beta_comm, X.beta_comm, ← extW_rec, ← extW_beta] at key
  have key2 := eqrec_injW _ _ key
  have := congrArg (Y.betaInv (n - 1)).toFun key2
  rwa [Y.beta_left_inv, Y.beta_left_inv] at this

theorem diffP_all (X Y : BottDGMod R) (g0 : LinMap (X.obj 0) (Y.obj 0))
    (g1 : LinMap (X.obj 1) (Y.obj 1)) (hb0 : DiffPW X Y g0 g1 0) (hb1 : DiffPW X Y g0 g1 1) :
    ∀ n, DiffPW X Y g0 g1 n := by
  have hpos : ∀ k : ℕ, DiffPW X Y g0 g1 (Int.ofNat k) ∧ DiffPW X Y g0 g1 (Int.ofNat (k + 1)) := by
    intro k
    induction k with
    | zero => exact ⟨hb0, hb1⟩
    | succ k ih => exact ⟨ih.2, diffP_up X Y g0 g1 (Int.ofNat k) ih.1⟩
  have hneg : ∀ k : ℕ, DiffPW X Y g0 g1 (Int.negSucc k) ∧
      DiffPW X Y g0 g1 (Int.negSucc (k + 1)) := by
    intro k
    induction k with
    | zero => exact ⟨diffP_down X Y g0 g1 (Int.negSucc 0) hb1,
        diffP_down X Y g0 g1 (Int.negSucc 1) hb0⟩
    | succ k ih => exact ⟨ih.2, diffP_down X Y g0 g1 (Int.negSucc (k + 2)) ih.1⟩
  intro n
  cases n with
  | ofNat k => exact (hpos k).1
  | negSucc k => exact (hneg k).1

theorem part1W : ∃ (toBott : Per2Complex R → BottDGMod R) (ofBott : BottDGMod R → Per2Complex R),
    (∀ M, ofBott (toBott M) = M) ∧ (∀ C, Nonempty (BottDGIso (toBott (ofBott C)) C)) := by
  refine ⟨toBottW, ofBottW, fun M => rfl, fun C => ?_⟩
  let D := toBottW (ofBottW C)
  let g0 : LinMap (D.obj 0) (C.obj 0) := LinMap.id (C.obj 0)
  let g1 : LinMap (D.obj 1) (C.obj 1) := LinMap.id (C.obj 1)
  let h0 : LinMap (C.obj 0) (D.obj 0) := LinMap.id (C.obj 0)
  let h1 : LinMap (C.obj 1) (D.obj 1) := LinMap.id (C.obj 1)
  have hb0 : DiffPW D C g0 g1 0 := by
    intro x
    show (C.diff 0).toFun x = (C.betaInv (Int.negSucc 0)).toFun ((C.beta (Int.negSucc 0)).toFun
      ((C.diff 0).toFun x))
    rw [C.beta_left_inv]
  have hb1 : DiffPW D C g0 g1 1 := fun x => rfl
  exact ⟨{ toFun := extW D C g0 g1
           invFun := extW C D h0 h1
           left_inv := extW_inv D C g0 g1 h0 h1 (fun _ => rfl) (fun _ => rfl)
           right_inv := extW_inv C D h0 h1 g0 g1 (fun _ => rfl) (fun _ => rfl)
           comm_diff := diffP_all D C g0 g1 hb0 hb1
           comm_beta := extW_beta D C g0 g1 }⟩

/-! basic algebra -/

theorem lmap_zero' {M N : RMod R} (f : LinMap M N) : f.toFun 0 = 0 := lmap_zero f

theorem lmap_add {M N : RMod R} (f : LinMap M N) (x y : M.carrier) :
    f.toFun (x + y) = f.toFun x + f.toFun y := f.map_add x y

theorem lmap_neg {M N : RMod R} (f : LinMap M N) (x : M.carrier) :
    f.toFun (-x) = -(f.toFun x) := by
  have h : f.toFun (-x) + f.toFun x = 0 := by rw [← lmap_add, neg_add_cancel, lmap_zero']
  exact eq_neg_of_add_eq_zero_left h

theorem rsmul_neg (M : RMod R) (r : R) (x : M.carrier) : M.smul r (-x) = -(M.smul r x) := by
  have h : M.smul r (-x) + M.smul r x = 0 := by
    rw [← radd, ← M.smul_add, radd, neg_add_cancel, ← rzero, rsmul_zero]
  exact eq_neg_of_add_eq_zero_left h

def zeroLW (M N : RMod R) : LinMap M N where
  toFun _ := N.zero
  map_add _ _ := (N.add_zero N.zero).symm
  map_smul r _ := (rsmul_zero N r).symm

/-! Part 2 -/

def shsh1W (M : Per2Complex R) : Per2Hom (Per2Shift (Per2Shift M)) M where
  f0 := LinMap.id _
  f1 := LinMap.id _
  comm0 x := by
    show M.d0.toFun x = M.odd.neg (M.odd.neg (M.d0.toFun x))
    rw [rneg, rneg, neg_neg]
  comm1 y := by
    show M.d1.toFun y = M.even.neg (M.even.neg (M.d1.toFun y))
    rw [rneg, rneg, neg_neg]

def shsh2W (M : Per2Complex R) : Per2Hom M (Per2Shift (Per2Shift M)) where
  f0 := LinMap.id _
  f1 := LinMap.id _
  comm0 x := by
    show M.odd.neg (M.odd.neg (M.d0.toFun x)) = M.d0.toFun x
    rw [rneg, rneg, neg_neg]
  comm1 y := by
    show M.even.neg (M.even.neg (M.d1.toFun y)) = M.d1.toFun y
    rw [rneg, rneg, neg_neg]

def zeroHW {M N : Per2Complex R} (f g : Per2Hom M N) (h0 : ∀ x, f.f0.toFun x = g.f0.toFun x)
    (h1 : ∀ y, f.f1.toFun y = g.f1.toFun y) : Per2Homotopy f g where
  s0 := zeroLW _ _
  s1 := zeroLW _ _
  htpy0 x := by
    show N.even.add (f.f0.toFun x) (N.even.neg (g.f0.toFun x)) =
      N.even.add (N.d1.toFun N.odd.zero) N.even.zero
    rw [h0, lmap_zero, radd, radd, rneg, rzero, add_neg_cancel, add_zero]
  htpy1 y := by
    show N.odd.add (f.f1.toFun y) (N.odd.neg (g.f1.toFun y)) =
      N.odd.add (N.d0.toFun N.even.zero) N.odd.zero
    rw [h1, lmap_zero, radd, radd, rneg, rzero, add_neg_cancel, add_zero]

theorem part2W (M : Per2Complex R) : Nonempty (Per2HomotopyEquiv (Per2Shift (Per2Shift M)) M) :=
  ⟨⟨shsh1W M, shsh2W M, zeroHW _ _ (fun _ => rfl) (fun _ => rfl),
    zeroHW _ _ (fun _ => rfl) (fun _ => rfl)⟩⟩

/-! Part 3 -/

theorem part3W (F : Per2ExactFunctor R) (M N : Per2Complex R)
    (h : Nonempty (Per2HomotopyEquiv M N)) :
    Nonempty (Per2HomotopyEquiv (F.mapObj M) (F.mapObj N)) := by
  obtain ⟨e⟩ := h
  refine ⟨⟨F.mapHom e.toFun, F.mapHom e.invFun, ?_, ?_⟩⟩
  · have := F.map_htpy e.leftHtpy
    rw [F.map_comp, F.map_id] at this
    exact this
  · have := F.map_htpy e.rightHtpy
    rw [F.map_comp, F.map_id] at this
    exact this

/-! Part 4 -/

theorem linComb_consW (M : RMod R) (g : ℕ → M.carrier) (t : R × ℕ) (L : List (R × ℕ)) :
    linComb M g (t :: L) = M.add (M.smul t.1 (g t.2)) (linComb M g L) := rfl

theorem linComb_nilW (M : RMod R) (g : ℕ → M.carrier) : linComb M g [] = M.zero := rfl

theorem linComb_appendW (M : RMod R) (g : ℕ → M.carrier) (L1 L2 : List (R × ℕ)) :
    linComb M g (L1 ++ L2) = M.add (linComb M g L1) (linComb M g L2) := by
  induction L1 with
  | nil => rw [List.nil_append, linComb_nilW, M.zero_add]
  | cons t L ih => rw [List.cons_append, linComb_consW, linComb_consW, ih, M.add_assoc]

theorem linComb_mapW (M : RMod R) (g : ℕ → M.carrier) (f : ℕ → ℕ) (L : List (R × ℕ)) :
    linComb M g (L.map (fun t => (t.1, f t.2))) = linComb M (fun n => g (f n)) L := by
  induction L with
  | nil => rfl
  | cons t L ih => rw [List.map_cons, linComb_consW, linComb_consW, ih]

theorem linComb_linW {M N : RMod R} (e : LinMap M N) (g : ℕ → M.carrier) (L : List (R × ℕ)) :
    e.toFun (linComb M g L) = linComb N (fun n => e.toFun (g n)) L := by
  induction L with
  | nil => exact lmap_zero e
  | cons t L ih => rw [linComb_consW, linComb_consW, e.map_add, e.map_smul, ih]

theorem linComb_zeroW (M : RMod R) (L : List (R × ℕ)) : linComb M (fun _ => M.zero) L = M.zero := by
  induction L with
  | nil => rfl
  | cons t L ih => rw [linComb_consW, ih, rsmul_zero, M.add_zero]

theorem linComb_prodW (M N : RMod R) (g : ℕ → M.carrier × N.carrier) (L : List (R × ℕ)) :
    linComb (RMod.prod M N) g L = (linComb M (fun n => (g n).1) L, linComb N (fun n => (g n).2) L) := by
  induction L with
  | nil => rfl
  | cons t L ih => rw [linComb_consW, ih]; rfl

theorem surjCSW {M N : RMod R} (e : LinMap M N) (hs : ∀ y, ∃ x, e.toFun x = y)
    (hM : CountablySpanned M) : CountablySpanned N := by
  obtain ⟨g, hg⟩ := hM
  refine ⟨fun n => e.toFun (g n), fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hs y
  obtain ⟨cs, rfl⟩ := hg x
  exact ⟨cs, (linComb_linW e g cs).symm⟩

theorem prodCSW {M N : RMod R} (hM : CountablySpanned M) (hN : CountablySpanned N) :
    CountablySpanned (RMod.prod M N) := by
  obtain ⟨g, hg⟩ := hM
  obtain ⟨h, hh⟩ := hN
  let gen : ℕ → M.carrier × N.carrier :=
    fun n => if n % 2 = 0 then (g (n / 2), N.zero) else (M.zero, h (n / 2))
  have e0 : ∀ j, gen (2 * j) = (g j, N.zero) := by
    intro j
    have h1 : 2 * j % 2 = 0 := by omega
    have h2 : 2 * j / 2 = j := by omega
    simp only [gen, h1, h2, if_true]
  have e1 : ∀ j, gen (2 * j + 1) = (M.zero, h j) := by
    intro j
    have h1 : ¬ (2 * j + 1) % 2 = 0 := by omega
    have h2 : (2 * j + 1) / 2 = j := by omega
    simp only [gen, h1, h2, if_false]
  refine ⟨gen, fun p => ?_⟩
  obtain ⟨c1, hc1⟩ := hg p.1
  obtain ⟨c2, hc2⟩ := hh p.2
  refine ⟨c1.map (fun t => (t.1, 2 * t.2)) ++ c2.map (fun t => (t.1, 2 * t.2 + 1)), ?_⟩
  rw [linComb_prodW, linComb_appendW, linComb_appendW, linComb_mapW M _ (fun j => 2 * j),
    linComb_mapW M _ (fun j => 2 * j + 1), linComb_mapW N _ (fun j => 2 * j),
    linComb_mapW N _ (fun j => 2 * j + 1)]
  simp only [e0, e1]
  rw [linComb_zeroW, linComb_zeroW, hc1, hc2, M.add_zero, N.zero_add]

def consLW (M : RMod R) (n : ℕ) : LinMap (RMod.prod M (M.pow n)) (M.pow (n + 1)) where
  toFun p := Fin.cons p.1 p.2
  map_add p q := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl
  map_smul r p := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl

theorem powCSW {M : RMod R} (hM : CountablySpanned M) : ∀ n, CountablySpanned (M.pow n)
  | 0 => ⟨fun _ => fun i => i.elim0, fun x => ⟨[], funext fun i => i.elim0⟩⟩
  | n + 1 => surjCSW (consLW M n) (fun y => ⟨(y 0, Fin.tail y), Fin.cons_self_tail y⟩)
      (prodCSW hM (powCSW hM n))

/-! Part 5 -/

def tiltToW (M : Per2Complex R) : Per2Hom (tiltComplex M) M where
  f0 := { toFun := fun p => p.1, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  f1 := { toFun := fun q => q.1, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  comm0 _ := rfl
  comm1 _ := rfl

def tiltFromW (M : Per2Complex R) : Per2Hom M (tiltComplex M) where
  f0 := { toFun := fun x => (x, (M.even.zero, M.odd.zero))
          map_add := fun x y => Prod.ext rfl (Prod.ext (M.even.add_zero _).symm (M.odd.add_zero _).symm)
          map_smul := fun r x => Prod.ext rfl (Prod.ext (rsmul_zero _ r).symm (rsmul_zero _ r).symm) }
  f1 := { toFun := fun y => (y, (M.odd.zero, M.even.zero))
          map_add := fun x y => Prod.ext rfl (Prod.ext (M.odd.add_zero _).symm (M.even.add_zero _).symm)
          map_smul := fun r x => Prod.ext rfl (Prod.ext (rsmul_zero _ r).symm (rsmul_zero _ r).symm) }
  comm0 x := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show M.odd.add (M.d0.toFun M.even.zero) M.odd.zero = M.odd.zero
      rw [lmap_zero, M.odd.add_zero]
    · show M.even.neg (M.d1.toFun M.odd.zero) = M.even.zero
      rw [lmap_zero, rneg, rzero, neg_zero]
  comm1 y := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show M.even.add (M.d1.toFun M.odd.zero) M.even.zero = M.even.zero
      rw [lmap_zero, M.even.add_zero]
    · show M.odd.neg (M.d0.toFun M.even.zero) = M.odd.zero
      rw [lmap_zero, rneg, rzero, neg_zero]

def tiltS0W (M : Per2Complex R) : LinMap (tiltComplex M).even (tiltComplex M).odd where
  toFun p := (M.odd.zero, (M.odd.zero, M.even.neg p.2.1))
  map_add p q := by
    refine Prod.ext (M.odd.add_zero _).symm (Prod.ext (M.odd.add_zero _).symm ?_)
    show M.even.neg (M.even.add p.2.1 q.2.1) = M.even.add (M.even.neg p.2.1) (M.even.neg q.2.1)
    simp only [radd, rneg]; abel
  map_smul r p := by
    refine Prod.ext (rsmul_zero _ r).symm (Prod.ext (rsmul_zero _ r).symm ?_)
    show M.even.neg (M.even.smul r p.2.1) = M.even.smul r (M.even.neg p.2.1)
    rw [rneg, rneg, rsmul_neg]

def tiltS1W (M : Per2Complex R) : LinMap (tiltComplex M).odd (tiltComplex M).even where
  toFun q := (M.even.zero, (M.even.zero, M.odd.neg q.2.1))
  map_add p q := by
    refine Prod.ext (M.even.add_zero _).symm (Prod.ext (M.even.add_zero _).symm ?_)
    show M.odd.neg (M.odd.add p.2.1 q.2.1) = M.odd.add (M.odd.neg p.2.1) (M.odd.neg q.2.1)
    simp only [radd, rneg]; abel
  map_smul r p := by
    refine Prod.ext (rsmul_zero _ r).symm (Prod.ext (rsmul_zero _ r).symm ?_)
    show M.odd.neg (M.odd.smul r p.2.1) = M.odd.smul r (M.odd.neg p.2.1)
    rw [rneg, rneg, rsmul_neg]

def tiltLeftW (M : Per2Complex R) :
    Per2Homotopy ((tiltFromW M).comp (tiltToW M)) (Per2Hom.id (tiltComplex M)) where
  s0 := tiltS0W M
  s1 := tiltS1W M
  htpy0 p := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show M.even.add p.1 (M.even.neg p.1) = M.even.add (M.d1.toFun M.odd.zero) M.even.zero
      simp only [lmap_zero, lmap_zero', radd, rneg, rzero]; abel
    · show M.even.add M.even.zero (M.even.neg p.2.1) =
        M.even.add (M.even.add (M.d1.toFun M.odd.zero) (M.even.neg p.2.1)) M.even.zero
      simp only [lmap_zero, lmap_zero', radd, rneg, rzero]; abel
    · show M.odd.add M.odd.zero (M.odd.neg p.2.2) =
        M.odd.add (M.odd.neg (M.d0.toFun (M.even.neg p.2.1)))
          (M.odd.neg (M.odd.add (M.d0.toFun p.2.1) p.2.2))
      simp only [radd, rneg, rzero, lmap_neg]; abel
  htpy1 q := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show M.odd.add q.1 (M.odd.neg q.1) = M.odd.add (M.d0.toFun M.even.zero) M.odd.zero
      simp only [lmap_zero, lmap_zero', radd, rneg, rzero]; abel
    · show M.odd.add M.odd.zero (M.odd.neg q.2.1) =
        M.odd.add (M.odd.add (M.d0.toFun M.even.zero) (M.odd.neg q.2.1)) M.odd.zero
      simp only [lmap_zero, lmap_zero', radd, rneg, rzero]; abel
    · show M.even.add M.even.zero (M.even.neg q.2.2) =
        M.even.add (M.even.neg (M.d1.toFun (M.odd.neg q.2.1)))
          (M.even.neg (M.even.add (M.d1.toFun q.2.1) q.2.2))
      simp only [radd, rneg, rzero, lmap_neg]; abel

theorem part5W (M : Per2Complex R) : Nonempty (Per2HomotopyEquiv (tiltComplex M) M) :=
  ⟨⟨tiltToW M, tiltFromW M, tiltLeftW M, zeroHW _ _ (fun _ => rfl) (fun _ => rfl)⟩⟩

end W24P


theorem OMA.solution : type_of% @OMA.S_mo_201791.main := by
  refine ⟨fun R _ => W24P.part1W, fun R _ M => W24P.part2W M, fun R _ F M N h => W24P.part3W F M N h,
    fun R _ r0 r1 M he ho => ⟨W24P.prodCSW (W24P.powCSW he r0) (W24P.powCSW ho r1),
      W24P.prodCSW (W24P.powCSW ho r0) (W24P.powCSW he r1)⟩,
    fun R _ M => ⟨W24P.part5W M, fun he ho => ⟨W24P.prodCSW he (W24P.prodCSW he ho),
      W24P.prodCSW ho (W24P.prodCSW ho he)⟩⟩⟩
