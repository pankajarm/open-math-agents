import OMAStatements.S_mo_268685
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_268685

namespace OMA.P268685

theorem cr_mul_zero {R : Type} (r : CRing R) (a : R) : r.mul a r.zero = r.zero := by
  have h1 := r.left_distrib a r.zero r.zero
  rw [r.zero_add] at h1
  calc r.mul a r.zero
      = r.add (r.add (r.neg (r.mul a r.zero)) (r.mul a r.zero)) (r.mul a r.zero) := by
        rw [r.add_left_neg, r.zero_add]
    _ = r.add (r.neg (r.mul a r.zero)) (r.add (r.mul a r.zero) (r.mul a r.zero)) :=
        r.add_assoc _ _ _
    _ = r.add (r.neg (r.mul a r.zero)) (r.mul a r.zero) := by rw [← h1]
    _ = r.zero := r.add_left_neg _

abbrev CR {R : Type} (r : CRing R) : CommRing R where
  add := r.add
  zero := r.zero
  neg := r.neg
  mul := r.mul
  one := r.one
  add_assoc := r.add_assoc
  zero_add := r.zero_add
  add_zero := r.add_zero
  add_comm := r.add_comm
  neg_add_cancel := r.add_left_neg
  mul_assoc := r.mul_assoc
  one_mul := r.one_mul
  mul_one := r.mul_one
  mul_comm := r.mul_comm
  left_distrib := r.left_distrib
  right_distrib := r.right_distrib
  zero_mul := fun a => (r.mul_comm _ _).trans (cr_mul_zero r a)
  mul_zero := fun a => cr_mul_zero r a
  nsmul := @nsmulRec R ⟨r.zero⟩ ⟨r.add⟩
  zsmul := @zsmulRec R ⟨r.zero⟩ ⟨r.add⟩ ⟨r.neg⟩ (@nsmulRec R ⟨r.zero⟩ ⟨r.add⟩)
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

example {R : Type} (r : CRing R) (a b : R) : letI := CR r; crSub r a b = a - b := rfl
example {R : Type} (r : CRing R) : letI := CR r; r.zero = 0 := rfl

end OMA.P268685

namespace OMA.P268685

abbrev AG {R M : Type} {r : CRing R} (m : RMod r M) : AddCommGroup M where
  add := m.add
  zero := m.zero
  neg := m.neg
  add_assoc := m.add_assoc
  zero_add := m.zero_add
  add_zero := m.add_zero
  add_comm := m.add_comm
  neg_add_cancel := m.add_left_neg
  nsmul := @nsmulRec M ⟨m.zero⟩ ⟨m.add⟩
  zsmul := @zsmulRec M ⟨m.zero⟩ ⟨m.add⟩ ⟨m.neg⟩ (@nsmulRec M ⟨m.zero⟩ ⟨m.add⟩)
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

/-- additive maps send zero to zero (ring target) -/
theorem add_map_zero {R S : Type} (r : CRing R) (s : CRing S) (F : R → S)
    (hF : ∀ a b, F (r.add a b) = s.add (F a) (F b)) : F r.zero = s.zero := by
  letI := CR s
  have h := hF r.zero r.zero
  rw [r.zero_add] at h
  have h' : F r.zero + F r.zero = F r.zero + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h'

theorem add_map_neg {R S : Type} (r : CRing R) (s : CRing S) (F : R → S)
    (hF : ∀ a b, F (r.add a b) = s.add (F a) (F b)) (a : R) : F (r.neg a) = s.neg (F a) := by
  letI := CR s
  have h := hF (r.neg a) a
  rw [r.add_left_neg, add_map_zero r s F hF] at h
  have h' : F (r.neg a) + F a = 0 := h.symm
  exact eq_neg_of_add_eq_zero_left h'

theorem vadd_map_zero {R S M : Type} {r : CRing R} (m : RMod r M) (s : CRing S) (F : M → S)
    (hF : ∀ a b, F (m.add a b) = s.add (F a) (F b)) : F m.zero = s.zero := by
  letI := CR s
  have h := hF m.zero m.zero
  rw [m.zero_add] at h
  have h' : F m.zero + F m.zero = F m.zero + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h'

theorem vadd_map_neg {R S M : Type} {r : CRing R} (m : RMod r M) (s : CRing S) (F : M → S)
    (hF : ∀ a b, F (m.add a b) = s.add (F a) (F b)) (a : M) : F (m.neg a) = s.neg (F a) := by
  letI := CR s
  have h := hF (m.neg a) a
  rw [m.add_left_neg, vadd_map_zero m s F hF] at h
  have h' : F (m.neg a) + F a = 0 := h.symm
  exact eq_neg_of_add_eq_zero_left h'

theorem cv_add {R : Type} (r : CRing R) (a b : R) : r.add a b = (letI := CR r; a + b) := rfl
theorem cv_neg {R : Type} (r : CRing R) (a : R) : r.neg a = (letI := CR r; -a) := rfl
theorem cv_mul {R : Type} (r : CRing R) (a b : R) : r.mul a b = (letI := CR r; a * b) := rfl
theorem cv_sub {R : Type} (r : CRing R) (a b : R) : crSub r a b = (letI := CR r; a - b) := rfl
theorem cv_zero {R : Type} (r : CRing R) : r.zero = (letI := CR r; (0 : R)) := rfl
theorem cv_one {R : Type} (r : CRing R) : r.one = (letI := CR r; (1 : R)) := rfl

section gen
variable {A V : Type} (L : LieRinehart A V)

theorem act_zero (X : V) : L.act X L.ring.zero = L.ring.zero :=
  add_map_zero L.ring L.ring (L.act X) (L.act_add_right X)

theorem act_neg (X : V) (f : A) : L.act X (L.ring.neg f) = L.ring.neg (L.act X f) :=
  add_map_neg L.ring L.ring (L.act X) (L.act_add_right X) f

theorem act_zeroV (f : A) : L.act L.mod.zero f = L.ring.zero :=
  vadd_map_zero L.mod L.ring (fun X => L.act X f) (fun X Y => L.act_add_left X Y f)

theorem act_negV (X : V) (f : A) : L.act (L.mod.neg X) f = L.ring.neg (L.act X f) :=
  vadd_map_neg L.mod L.ring (fun X => L.act X f) (fun X Y => L.act_add_left X Y f) X

theorem br_anti (X Y : V) : L.bracket X Y = L.mod.neg (L.bracket Y X) := by
  letI := AG L.mod
  have h := L.bracket_self (L.mod.add X Y)
  rw [L.bracket_add_left, L.bracket_add_right, L.bracket_add_right, L.bracket_self,
    L.bracket_self] at h
  have h' : (0 + L.bracket X Y) + (L.bracket Y X + 0) = 0 := h
  rw [zero_add, add_zero] at h'
  exact eq_neg_of_add_eq_zero_left h'

theorem f1_zero (α : Form1 L) : α.eval L.mod.zero = L.ring.zero :=
  vadd_map_zero L.mod L.ring α.eval α.map_add

theorem f1_neg (α : Form1 L) (X : V) : α.eval (L.mod.neg X) = L.ring.neg (α.eval X) :=
  vadd_map_neg L.mod L.ring α.eval α.map_add X

theorem f2_negL (ω : Form2 L) (X Y : V) : ω.eval (L.mod.neg X) Y = L.ring.neg (ω.eval X Y) :=
  vadd_map_neg L.mod L.ring (fun X => ω.eval X Y) (fun X Z => ω.map_add_left X Z Y) X

theorem f2_negR (ω : Form2 L) (X Y : V) : ω.eval X (L.mod.neg Y) = L.ring.neg (ω.eval X Y) :=
  vadd_map_neg L.mod L.ring (fun Y => ω.eval X Y) (fun Y Z => ω.map_add_right X Y Z) Y

theorem f2_zeroL (ω : Form2 L) (Y : V) : ω.eval L.mod.zero Y = L.ring.zero :=
  vadd_map_zero L.mod L.ring (fun X => ω.eval X Y) (fun X Z => ω.map_add_left X Z Y)

theorem f2_skew (ω : Form2 L) (X Y : V) : ω.eval X Y = L.ring.neg (ω.eval Y X) := by
  letI := CR L.ring
  have h := ω.alt (L.mod.add X Y)
  rw [ω.map_add_left, ω.map_add_right, ω.map_add_right, ω.alt, ω.alt] at h
  have h' : (0 + ω.eval X Y) + (ω.eval Y X + 0) = 0 := h
  rw [zero_add, add_zero] at h'
  exact eq_neg_of_add_eq_zero_left h'

theorem p1a (f : A) (X Y : V) : d1Eval L (d0 L f) X Y = L.ring.zero := by
  letI := CR L.ring
  simp only [d1Eval, d0, L.bracket_act]
  show _ - _ - (_ - _) = (0 : A)
  ring

theorem f2_brL (ω : Form2 L) (X Y Z : V) :
    ω.eval (L.bracket X Y) Z = L.ring.neg (ω.eval (L.bracket Y X) Z) := by
  rw [br_anti L X Y, f2_negL]

theorem f1_brneg (α : Form1 L) (Y W : V) :
    α.eval (L.bracket Y (L.mod.neg W)) = L.ring.neg (α.eval (L.bracket Y W)) :=
  vadd_map_neg L.mod L.ring (fun W => α.eval (L.bracket Y W))
    (fun a b => by simp only [L.bracket_add_right, α.map_add]) W

theorem p1b (α : Form1 L) (X Y Z : V) : d2Raw L (d1Eval L α) X Y Z = L.ring.zero := by
  have hJ := congrArg α.eval (L.bracket_jacobi X Y Z)
  rw [α.map_add, α.map_add, f1_zero] at hJ
  have e1 : α.eval (L.bracket (L.bracket X Y) Z) =
      L.ring.neg (α.eval (L.bracket Z (L.bracket X Y))) := by
    rw [br_anti L (L.bracket X Y) Z, f1_neg]
  have e2 : α.eval (L.bracket (L.bracket X Z) Y) = α.eval (L.bracket Y (L.bracket Z X)) := by
    rw [br_anti L (L.bracket X Z) Y, f1_neg, br_anti L X Z, f1_brneg]
    letI := CR L.ring
    exact neg_neg _
  have e3 : α.eval (L.bracket (L.bracket Y Z) X) =
      L.ring.neg (α.eval (L.bracket X (L.bracket Y Z))) := by
    rw [br_anti L (L.bracket Y Z) X, f1_neg]
  simp only [d2Raw, d1Eval, crSub, L.act_add_right, act_neg, L.bracket_act, α.map_add,
    f1_neg] at hJ e1 e3 ⊢
  simp only [cv_add, cv_neg, cv_zero] at hJ e1 e2 e3 ⊢
  letI := CR L.ring
  linear_combination e1 - e2 + e3 - hJ

end gen

end OMA.P268685

namespace OMA.P268685

section gen2
variable {A V : Type} (L : LieRinehart A V)

theorem p1c (X : V) (α : Form1 L) (Y : V) :
    lie1Eval L X α Y = L.ring.add ((d0 L (iota1 L X α)).eval Y) (d1Eval L α X Y) := by
  simp only [lie1Eval, d0, iota1, d1Eval, cv_add, cv_sub]
  letI := CR L.ring
  ring

theorem p1d (X : V) (ω : Form2 L) (Y Z : V) :
    lie2Eval L X ω Y Z = L.ring.add (d1Eval L (iota2 L X ω) Y Z) (d2Eval L ω X Y Z) := by
  have s1 := f2_skew L ω Y (L.bracket X Z)
  have s2 := f2_skew L ω X (L.bracket Y Z)
  simp only [lie2Eval, d1Eval, iota2, d2Eval, d2Raw, cv_add, cv_sub, cv_neg] at s1 s2 ⊢
  letI := CR L.ring
  linear_combination s2 - s1

theorem p1e (X Y : V) (ω : Form2 L) (Z : V) :
    (iota2 L (L.bracket X Y) ω).eval Z =
      crSub L.ring (lie1Eval L X (iota2 L Y ω) Z) (lie2Eval L X ω Y Z) := by
  simp only [iota2, lie1Eval, lie2Eval, cv_sub]
  letI := CR L.ring
  ring

theorem p2i (S : AlmostSymplectic L) (f : A) (Y Z : V) :
    lie2Eval L (hamVec S f) S.ω Y Z = d2Eval L S.ω (hamVec S f) Y Z := by
  rw [p1d]
  have h : d1Eval L (iota2 L (hamVec S f) S.ω) Y Z = L.ring.zero := by
    have h0 := p1a L f Y Z
    simp only [d1Eval, iota2, hamVec, S.iota_sharp] at h0 ⊢
    exact h0
  rw [h]
  exact L.ring.zero_add _

theorem p2ii (S : AlmostSymplectic L) (f g : A) (Z : V) :
    crSub L.ring
      ((iota2 L (L.bracket (hamVec S f) (hamVec S g)) S.ω).eval Z)
      ((iota2 L (hamVec S (poisson S f g)) S.ω).eval Z) =
    L.ring.neg (d2Eval L S.ω (hamVec S f) (hamVec S g) Z) := by
  rw [p1e, p2i]
  simp only [lie1Eval, iota2, hamVec, S.iota_sharp, d0, poisson, L.bracket_act, cv_sub, cv_neg]
  letI := CR L.ring
  ring

theorem p2iii (S : AlmostSymplectic L) (f g h : A) :
    jacobiSum S f g h = d2Eval L S.ω (hamVec S f) (hamVec S g) (hamVec S h) := by
  have k1 := f2_skew L S.ω (L.bracket (hamVec S f) (hamVec S g)) (hamVec S h)
  have k2 := f2_skew L S.ω (L.bracket (hamVec S f) (hamVec S h)) (hamVec S g)
  have k3 := f2_skew L S.ω (L.bracket (hamVec S g) (hamVec S h)) (hamVec S f)
  have k4 := f2_skew L S.ω (hamVec S h) (hamVec S f)
  simp only [hamVec, S.iota_sharp, d0] at k4
  have k5 := congrArg (L.act (hamVec S g)) k4
  rw [act_neg] at k5
  show L.ring.add (L.ring.add (poisson S f (poisson S g h)) (poisson S g (poisson S h f)))
    (poisson S h (poisson S f g)) = _
  simp only [poisson, d2Eval, d2Raw, hamVec, S.iota_sharp, d0, L.bracket_act,
    cv_add, cv_sub, cv_neg] at k1 k2 k3 k5 ⊢
  letI := CR L.ring
  linear_combination k1 - k2 + k3 + k5

theorem p2iv (ω0 ω1 ωt : Form2 L) (α : Form1 L) (X : V)
    (hα : ∀ Y Z, d1Eval L α Y Z = crSub L.ring (ω1.eval Y Z) (ω0.eval Y Z))
    (hX : ∀ Y, (iota2 L X ωt).eval Y = L.ring.neg (α.eval Y)) (Y Z : V) :
    L.ring.add (crSub L.ring (ω1.eval Y Z) (ω0.eval Y Z)) (lie2Eval L X ωt Y Z) =
      d2Eval L ωt X Y Z := by
  rw [p1d]
  have h := hα Y Z
  simp only [d1Eval, hX, act_neg] at h ⊢
  simp only [cv_add, cv_sub, cv_neg] at h ⊢
  letI := CR L.ring
  linear_combination -h

end gen2

section gen3

theorem p3a {A1 V1 A2 V2 : Type} (L1 : LieRinehart A1 V1) (L2 : LieRinehart A2 V2)
    (φ : LRMor L1 L2) (ω : Form2 L2) (X Y Z : V1) :
    d2Eval L1 (pullForm2 φ ω) X Y Z = φ.pull (d2Eval L2 ω (φ.push X) (φ.push Y) (φ.push Z)) := by
  simp only [d2Eval, d2Raw, pullForm2, crSub, φ.pull_add, φ.pull_neg, ← φ.intertwine,
    φ.push_bracket]

theorem p3b {A1 V1 A2 V2 : Type} (L1 : LieRinehart A1 V1) (L2 : LieRinehart A2 V2)
    (φ : LRMor L1 L2) (ω : Form2 L2) (h : IsClosed2 L2 ω) : IsClosed2 L1 (pullForm2 φ ω) := by
  intro X Y Z
  rw [p3a, h]
  exact add_map_zero L2.ring L1.ring φ.pull φ.pull_add

end gen3

end OMA.P268685

namespace OMA.P268685

def finSumR {R : Type} (r : CRing R) : ∀ {n : Nat}, (Fin n → R) → R
  | 0, _ => r.zero
  | _ + 1, f => r.add (f ⟨0, Nat.zero_lt_succ _⟩) (finSumR r (fun i => f i.succ))

theorem map_finSum {R S M : Type} {r : CRing R} (m : RMod r M) (s : CRing S) (P : M → S)
    (hP : ∀ a b, P (m.add a b) = s.add (P a) (P b)) :
    ∀ {n : Nat} (f : Fin n → M), P (finSumMod m f) = finSumR s (fun i => P (f i))
  | 0, _ => vadd_map_zero m s P hP
  | n + 1, f => by
    show P (m.add _ _) = s.add _ _
    rw [hP, map_finSum m s P hP (fun i => f i.succ)]

theorem finSumR_zero {R : Type} (r : CRing R) :
    ∀ {n : Nat} (f : Fin n → R), (∀ i, f i = r.zero) → finSumR r f = r.zero
  | 0, _, _ => rfl
  | n + 1, f, hf => by
    show r.add _ _ = _
    rw [hf, finSumR_zero r (fun i => f i.succ) (fun i => hf _), r.zero_add]

theorem finSumR_congr {R : Type} (r : CRing R) {n : Nat} (f g : Fin n → R)
    (h : ∀ i, f i = g i) : finSumR r f = finSumR r g := by
  have : f = g := funext h
  rw [this]

section gen4
variable {A V : Type} (L : LieRinehart A V)

theorem f1_ext {α β : Form1 L} (h : ∀ X, α.eval X = β.eval X) : α = β := by
  obtain ⟨e1, _, _⟩ := α
  obtain ⟨e2, _, _⟩ := β
  have : e1 = e2 := funext h
  subst this
  rfl

theorem f2_ext {α β : Form2 L} (h : ∀ X Y, α.eval X Y = β.eval X Y) : α = β := by
  obtain ⟨e1, _, _, _, _, _⟩ := α
  obtain ⟨e2, _, _, _, _, _⟩ := β
  have : e1 = e2 := funext fun X => funext fun Y => h X Y
  subst this
  rfl

theorem iota_inj (S : AlmostSymplectic L) (U W : V) (h : ∀ Y, S.ω.eval U Y = S.ω.eval W Y) :
    U = W := by
  rw [← S.sharp_iota U, ← S.sharp_iota W]
  congr 1
  exact f1_ext L h

theorem span_ham {n : Nat} (F : CoordFrame L n) (S : AlmostSymplectic L) (X : V) :
    X = finSumMod L.mod (fun j => L.mod.smul (S.ω.eval X (F.basis j)) (hamVec S (F.coord j))) := by
  apply iota_inj L S
  intro Y
  have hY := congrArg (S.ω.eval X) (F.expand Y)
  rw [hY, map_finSum L.mod L.ring (S.ω.eval X) (S.ω.map_add_right X),
    map_finSum L.mod L.ring (fun U => S.ω.eval U Y) (fun U W => S.ω.map_add_left U W Y)]
  apply finSumR_congr
  intro i
  simp only [S.ω.map_smul_right, S.ω.map_smul_left, hamVec, S.iota_sharp, d0]
  exact L.ring.mul_comm _ _

theorem f2_brsmul (ω : Form2 L) (a : A) (X W Z : V) :
    ω.eval (L.bracket (L.mod.smul a X) W) Z =
      L.ring.neg (L.ring.add (L.ring.mul (L.act W a) (ω.eval X Z))
        (L.ring.mul a (L.ring.neg (ω.eval (L.bracket X W) Z)))) := by
  rw [br_anti L (L.mod.smul a X) W, L.bracket_smul_right, f2_negL, ω.map_add_left,
    ω.map_smul_left, ω.map_smul_left, f2_brL L ω W X]

theorem d2_add (ω : Form2 L) (X1 X2 Y Z : V) :
    d2Eval L ω (L.mod.add X1 X2) Y Z = L.ring.add (d2Eval L ω X1 Y Z) (d2Eval L ω X2 Y Z) := by
  simp only [d2Eval, d2Raw, L.act_add_left, ω.map_add_left, ω.map_add_right, L.bracket_add_left,
    L.act_add_right]
  simp only [cv_add, cv_sub, cv_neg]
  letI := CR L.ring
  ring

theorem d2_smul (ω : Form2 L) (a : A) (X Y Z : V) :
    d2Eval L ω (L.mod.smul a X) Y Z = L.ring.mul a (d2Eval L ω X Y Z) := by
  simp only [d2Eval, d2Raw, f2_brsmul, L.act_smul_left, ω.map_smul_left, ω.map_smul_right,
    L.act_mul_right]
  simp only [cv_add, cv_sub, cv_neg, cv_mul]
  letI := CR L.ring
  ring

theorem d2_swap12 (ω : Form2 L) (X Y Z : V) :
    d2Eval L ω Y X Z = L.ring.neg (d2Eval L ω X Y Z) := by
  simp only [d2Eval, d2Raw]
  rw [f2_skew L ω Y X, act_neg, f2_brL L ω Y X]
  simp only [cv_add, cv_sub, cv_neg]
  letI := CR L.ring
  ring

theorem d2_swap23 (ω : Form2 L) (X Y Z : V) :
    d2Eval L ω X Z Y = L.ring.neg (d2Eval L ω X Y Z) := by
  simp only [d2Eval, d2Raw]
  rw [f2_skew L ω Z Y, act_neg, f2_brL L ω Z Y]
  simp only [cv_add, cv_sub, cv_neg]
  letI := CR L.ring
  ring

theorem neg_eq_zero' (a : A) (h : a = L.ring.zero) : L.ring.neg a = L.ring.zero := by
  rw [h]
  letI := CR L.ring
  exact neg_zero

theorem span_zero {n : Nat} (P : V → A) (hadd : ∀ X Y, P (L.mod.add X Y) = L.ring.add (P X) (P Y))
    (hsm : ∀ a X, P (L.mod.smul a X) = L.ring.mul a (P X)) (c : Fin n → A) (v : Fin n → V)
    (hv : ∀ i, P (v i) = L.ring.zero) :
    P (finSumMod L.mod (fun i => L.mod.smul (c i) (v i))) = L.ring.zero := by
  rw [map_finSum L.mod L.ring P hadd]
  apply finSumR_zero
  intro i
  rw [hsm, hv]
  exact cr_mul_zero L.ring _

theorem slot1 {n : Nat} (F : CoordFrame L n) (S : AlmostSymplectic L) (ω : Form2 L) (Y Z : V)
    (H : ∀ g, d2Eval L ω (hamVec S g) Y Z = L.ring.zero) (X : V) :
    d2Eval L ω X Y Z = L.ring.zero := by
  rw [span_ham L F S X]
  exact span_zero L (fun X => d2Eval L ω X Y Z) (fun X1 X2 => d2_add L ω X1 X2 Y Z)
    (fun a X => d2_smul L ω a X Y Z) _ _ (fun i => H _)

theorem closed_of_h1 {n : Nat} (F : CoordFrame L n) (S : AlmostSymplectic L)
    (h1 : ∀ f g Z, d2Eval L S.ω (hamVec S f) (hamVec S g) Z = L.ring.zero) : IsClosed2 L S.ω := by
  have h2 : ∀ f Y Z, d2Eval L S.ω (hamVec S f) Y Z = L.ring.zero := by
    intro f Y Z
    rw [d2_swap12]
    exact neg_eq_zero' L _ (slot1 L F S S.ω (hamVec S f) Z (fun g => h1 g f Z) Y)
  intro X Y Z
  exact slot1 L F S S.ω Y Z (fun g => h2 g Y Z) X

theorem p2B {n : Nat} (F : CoordFrame L n) (S : AlmostSymplectic L) :
      (IsClosed2 L S.ω ↔ ∀ (f : A) (Y Z : V), lie2Eval L (hamVec S f) S.ω Y Z = L.ring.zero) ∧
      (IsClosed2 L S.ω ↔ ∀ (f g : A), L.bracket (hamVec S f) (hamVec S g) = hamVec S (poisson S f g)) ∧
      (IsClosed2 L S.ω ↔ ∀ (f g h : A), jacobiSum S f g h = L.ring.zero) ∧
      (IsClosed2 L S.ω ↔
        ∀ (ω1 : Form2 L) (α : Form1 L) (X : V),
          (∀ Y Z, d1Eval L α Y Z = crSub L.ring (ω1.eval Y Z) (S.ω.eval Y Z)) →
          (∀ Y, (iota2 L X S.ω).eval Y = L.ring.neg (α.eval Y)) →
          ∀ Y Z, L.ring.add (crSub L.ring (ω1.eval Y Z) (S.ω.eval Y Z)) (lie2Eval L X S.ω Y Z) = L.ring.zero) := by
  have i1 : IsClosed2 L S.ω ↔ ∀ (f : A) (Y Z : V), lie2Eval L (hamVec S f) S.ω Y Z = L.ring.zero := by
    constructor
    · intro hc f Y Z
      rw [p2i]
      exact hc _ _ _
    · intro H
      intro X Y Z
      exact slot1 L F S S.ω Y Z (fun g => by rw [← p2i]; exact H g Y Z) X
  refine ⟨i1, ?_, ?_, ?_⟩
  · constructor
    · intro hc f g
      apply iota_inj L S
      intro Z
      have h := p2ii L S f g Z
      rw [hc (hamVec S f) (hamVec S g) Z] at h
      simp only [iota2, cv_sub, cv_neg, cv_zero] at h
      letI := CR L.ring
      exact sub_eq_zero.mp (h.trans neg_zero)
    · intro H
      apply closed_of_h1 L F S
      intro f g Z
      have h := p2ii L S f g Z
      rw [H f g] at h
      simp only [iota2, cv_sub, cv_neg, cv_zero] at h ⊢
      letI := CR L.ring
      rw [sub_self] at h
      exact neg_eq_zero.mp h.symm
  · constructor
    · intro hc f g h
      rw [p2iii]
      exact hc _ _ _
    · intro H
      apply closed_of_h1 L F S
      intro f g Z
      have e3 : ∀ h, d2Eval L S.ω (hamVec S h) (hamVec S f) (hamVec S g) = L.ring.zero := by
        intro h
        rw [d2_swap12, d2_swap23, ← p2iii, H]
        exact neg_eq_zero' L _ (neg_eq_zero' L _ rfl)
      have e4 := slot1 L F S S.ω (hamVec S f) (hamVec S g) e3 Z
      rw [d2_swap23, d2_swap12, e4]
      exact neg_eq_zero' L _ (neg_eq_zero' L _ rfl)
  · constructor
    · intro hc ω1 α X h1 h2 Y Z
      rw [p2iv L S.ω ω1 S.ω α X h1 h2]
      exact hc _ _ _
    · intro H
      apply i1.mpr
      intro f Y Z
      have hh := H S.ω (d0 L (L.ring.neg f)) (hamVec S f)
        (fun Y Z => by
          rw [p1a]
          simp only [cv_sub, cv_zero]
          letI := CR L.ring
          exact (sub_self _).symm)
        (fun Y => by
          show S.ω.eval (S.sharp (d0 L f)) Y = L.ring.neg (L.act Y (L.ring.neg f))
          rw [S.iota_sharp, act_neg]
          simp only [d0, cv_neg]
          letI := CR L.ring
          exact (neg_neg _).symm) Y Z
      simp only [cv_add, cv_sub, cv_zero] at hh
      letI := CR L.ring
      rw [sub_self, zero_add] at hh
      exact hh

end gen4

end OMA.P268685

namespace OMA.P268685

abbrev MM : Type := MvPowerSeries (Fin 4) ℤ

noncomputable def crOf (R : Type) [CommRing R] : CRing R where
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_left_neg := neg_add_cancel
  add_comm := add_comm
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  mul_comm := mul_comm
  left_distrib := mul_add
  right_distrib := add_mul

noncomputable def modM : RMod (crOf MM) (Fin 4 → MM) where
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  smul := fun a X k => a * X k
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_left_neg := neg_add_cancel
  add_comm := add_comm
  smul_add := fun r x y => funext fun k => mul_add r (x k) (y k)
  add_smul := fun r s x => funext fun k => add_mul r s (x k)
  mul_smul := fun r s x => funext fun k => mul_assoc r s (x k)
  one_smul := fun x => funext fun k => one_mul (x k)

noncomputable def DD (i : Fin 4) (f : MM) : MM := MvPowerSeries.pderiv ℤ i f

theorem DD_add (i : Fin 4) (f g : MM) : DD i (f + g) = DD i f + DD i g := map_add _ f g
theorem DD_sub (i : Fin 4) (f g : MM) : DD i (f - g) = DD i f - DD i g := map_sub _ f g
theorem DD_neg (i : Fin 4) (f : MM) : DD i (-f) = -DD i f := map_neg _ f
theorem DD_mul (i : Fin 4) (f g : MM) : DD i (f * g) = DD i f * g + f * DD i g := by
  unfold DD
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring
theorem DD_zero (i : Fin 4) : DD i 0 = 0 := map_zero _
theorem DD_one (i : Fin 4) : DD i 1 = 0 := MvPowerSeries.pderiv_one

theorem DD_comm (i j : Fin 4) (f : MM) : DD i (DD j f) = DD j (DD i f) := by
  ext n
  simp only [DD, MvPowerSeries.coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply]
  rw [add_right_comm n (Finsupp.single i 1) (Finsupp.single j 1)]
  by_cases h : i = j
  · subst h; rfl
  · simp only [if_neg h, if_neg (Ne.symm h)]
    simp only [add_zero]
    ring

noncomputable def actM (X : Fin 4 → MM) (f : MM) : MM :=
  X 0 * DD 0 f + X 1 * DD 1 f + X 2 * DD 2 f + X 3 * DD 3 f

noncomputable def brM (X Y : Fin 4 → MM) : Fin 4 → MM := fun k => actM X (Y k) - actM Y (X k)

theorem brM_apply (X Y : Fin 4 → MM) (k : Fin 4) : brM X Y k = actM X (Y k) - actM Y (X k) := rfl

theorem actM_sub (X : Fin 4 → MM) (f g : MM) : actM X (f - g) = actM X f - actM X g := by
  simp only [actM, DD_sub]; ring

theorem actM_br (X Y : Fin 4 → MM) (f : MM) :
    actM (brM X Y) f = actM X (actM Y f) - actM Y (actM X f) := by
  simp only [actM, brM, DD_add, DD_mul]
  rw [DD_comm 1 0, DD_comm 2 0, DD_comm 3 0, DD_comm 2 1, DD_comm 3 1, DD_comm 3 2]
  ring

noncomputable def LRM : LieRinehart MM (Fin 4 → MM) where
  ring := crOf MM
  mod := modM
  act := actM
  act_add_left := fun X Y f => by
    show actM (X + Y) f = actM X f + actM Y f
    simp only [actM, Pi.add_apply]; ring
  act_smul_left := fun a X f => by
    show actM (fun k => a * X k) f = a * actM X f
    simp only [actM]; ring
  act_add_right := fun X f g => by
    show actM X (f + g) = actM X f + actM X g
    simp only [actM, DD_add]; ring
  act_mul_right := fun X f g => by
    show actM X (f * g) = actM X f * g + f * actM X g
    simp only [actM, DD_mul]; ring
  bracket := brM
  bracket_self := fun X => funext fun k => sub_self _
  bracket_add_left := fun X Y Z => funext fun k => by
    show actM (X + Y) (Z k) - actM Z (X k + Y k) =
      (actM X (Z k) - actM Z (X k)) + (actM Y (Z k) - actM Z (Y k))
    simp only [actM, Pi.add_apply, DD_add]; ring
  bracket_add_right := fun X Y Z => funext fun k => by
    show actM X (Y k + Z k) - actM (Y + Z) (X k) =
      (actM X (Y k) - actM Y (X k)) + (actM X (Z k) - actM Z (X k))
    simp only [actM, Pi.add_apply, DD_add]; ring
  bracket_smul_right := fun X a Y => funext fun k => by
    show actM X (a * Y k) - actM (fun k => a * Y k) (X k) =
      actM X a * Y k + a * (actM X (Y k) - actM Y (X k))
    simp only [actM, DD_mul]; ring
  bracket_act := fun X Y f => actM_br X Y f
  bracket_jacobi := fun X Y Z => funext fun k => by
    show brM X (brM Y Z) k + brM Y (brM Z X) k + brM Z (brM X Y) k = 0
    simp only [brM_apply, actM_br, actM_sub]
    ring

end OMA.P268685

namespace OMA.P268685

noncomputable def trLR {A V M W : Type} (e : A ≃ M) (eV : V ≃ W) (L : LieRinehart M W) :
    LieRinehart A V where
  ring := {
    zero := e.symm L.ring.zero
    one := e.symm L.ring.one
    add := fun a b => e.symm (L.ring.add (e a) (e b))
    neg := fun a => e.symm (L.ring.neg (e a))
    mul := fun a b => e.symm (L.ring.mul (e a) (e b))
    add_assoc := fun a b c => by simp only [Equiv.apply_symm_apply, L.ring.add_assoc]
    zero_add := fun a => by
      simp only [Equiv.apply_symm_apply, L.ring.zero_add, Equiv.symm_apply_apply]
    add_zero := fun a => by
      simp only [Equiv.apply_symm_apply, L.ring.add_zero, Equiv.symm_apply_apply]
    add_left_neg := fun a => by simp only [Equiv.apply_symm_apply, L.ring.add_left_neg]
    add_comm := fun a b => by simp only [L.ring.add_comm (e a)]
    mul_assoc := fun a b c => by simp only [Equiv.apply_symm_apply, L.ring.mul_assoc]
    one_mul := fun a => by
      simp only [Equiv.apply_symm_apply, L.ring.one_mul, Equiv.symm_apply_apply]
    mul_one := fun a => by
      simp only [Equiv.apply_symm_apply, L.ring.mul_one, Equiv.symm_apply_apply]
    mul_comm := fun a b => by simp only [L.ring.mul_comm (e a)]
    left_distrib := fun a b c => by simp only [Equiv.apply_symm_apply, L.ring.left_distrib]
    right_distrib := fun a b c => by simp only [Equiv.apply_symm_apply, L.ring.right_distrib] }
  mod := {
    zero := eV.symm L.mod.zero
    add := fun X Y => eV.symm (L.mod.add (eV X) (eV Y))
    neg := fun X => eV.symm (L.mod.neg (eV X))
    smul := fun a X => eV.symm (L.mod.smul (e a) (eV X))
    add_assoc := fun a b c => by simp only [Equiv.apply_symm_apply, L.mod.add_assoc]
    zero_add := fun a => by
      simp only [Equiv.apply_symm_apply, L.mod.zero_add, Equiv.symm_apply_apply]
    add_zero := fun a => by
      simp only [Equiv.apply_symm_apply, L.mod.add_zero, Equiv.symm_apply_apply]
    add_left_neg := fun a => by simp only [Equiv.apply_symm_apply, L.mod.add_left_neg]
    add_comm := fun a b => by simp only [L.mod.add_comm (eV a)]
    smul_add := fun r x y => by simp only [Equiv.apply_symm_apply, L.mod.smul_add]
    add_smul := fun r s x => by simp only [Equiv.apply_symm_apply, L.mod.add_smul]
    mul_smul := fun r s x => by simp only [Equiv.apply_symm_apply, L.mod.mul_smul]
    one_smul := fun x => by
      simp only [Equiv.apply_symm_apply, L.mod.one_smul, Equiv.symm_apply_apply] }
  act := fun X f => e.symm (L.act (eV X) (e f))
  act_add_left := fun X Y f => by simp only [Equiv.apply_symm_apply, L.act_add_left]
  act_smul_left := fun a X f => by simp only [Equiv.apply_symm_apply, L.act_smul_left]
  act_add_right := fun X f g => by simp only [Equiv.apply_symm_apply, L.act_add_right]
  act_mul_right := fun X f g => by simp only [Equiv.apply_symm_apply, L.act_mul_right]
  bracket := fun X Y => eV.symm (L.bracket (eV X) (eV Y))
  bracket_self := fun X => by simp only [L.bracket_self]
  bracket_add_left := fun X Y Z => by simp only [Equiv.apply_symm_apply, L.bracket_add_left]
  bracket_add_right := fun X Y Z => by simp only [Equiv.apply_symm_apply, L.bracket_add_right]
  bracket_smul_right := fun X a Y => by
    simp only [Equiv.apply_symm_apply, L.bracket_smul_right]
  bracket_act := fun X Y f => by
    simp only [crSub, Equiv.apply_symm_apply, L.bracket_act]
  bracket_jacobi := fun X Y Z => by
    simp only [Equiv.apply_symm_apply, L.bracket_jacobi]

def toMv (f : FPS4) : MM := fun m => f (m 0) (m 1) (m 2) (m 3)

noncomputable def ofMv (g : MM) : FPS4 := fun a b c d =>
  g (Finsupp.equivFunOnFinite.symm ![a, b, c, d])

noncomputable def eA : FPS4 ≃ MM where
  toFun := toMv
  invFun := ofMv
  left_inv := fun f => by
    funext a b c d
    simp [toMv, ofMv]
  right_inv := fun g => by
    funext m
    show g (Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3]) = g m
    congr 1
    ext i
    fin_cases i <;> simp

noncomputable def eVA : (Fin 4 → FPS4) ≃ (Fin 4 → MM) where
  toFun := fun X k => eA (X k)
  invFun := fun W k => eA.symm (W k)
  left_inv := fun X => funext fun k => eA.symm_apply_apply _
  right_inv := fun W => funext fun k => eA.apply_symm_apply _

noncomputable def L4 : LieRinehart FPS4 (Fin 4 → FPS4) := trLR eA eVA LRM

theorem e_add (a b : FPS4) : eA (L4.ring.add a b) = eA a + eA b := eA.apply_symm_apply _
theorem e_mul (a b : FPS4) : eA (L4.ring.mul a b) = eA a * eA b := eA.apply_symm_apply _
theorem e_neg (a : FPS4) : eA (L4.ring.neg a) = -eA a := eA.apply_symm_apply _
theorem e_zero : eA L4.ring.zero = 0 := eA.apply_symm_apply _
theorem e_one : eA L4.ring.one = 1 := eA.apply_symm_apply _
theorem e_act (X : Fin 4 → FPS4) (f : FPS4) : eA (L4.act X f) = actM (fun k => eA (X k)) (eA f) :=
  eA.apply_symm_apply _
theorem cm_add (X Y : Fin 4 → FPS4) (k : Fin 4) : L4.mod.add X Y k = L4.ring.add (X k) (Y k) := rfl
theorem cm_smul (a : FPS4) (X : Fin 4 → FPS4) (k : Fin 4) :
    L4.mod.smul a X k = L4.ring.mul a (X k) := rfl
theorem cm_zero (k : Fin 4) : L4.mod.zero k = L4.ring.zero := rfl
theorem cm_br (X Y : Fin 4 → FPS4) (k : Fin 4) :
    L4.bracket X Y k = crSub L4.ring (L4.act X (Y k)) (L4.act Y (X k)) := by
  apply eA.injective
  show eA (eA.symm (brM _ _ k)) = _
  rw [eA.apply_symm_apply, brM_apply]
  simp only [crSub, e_add, e_neg, e_act]
  rfl

end OMA.P268685

namespace OMA.P268685

theorem fs_zero (a b c d : ℕ) :
    Finsupp.equivFunOnFinite.symm ![a, b, c, d] = 0 ↔ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) := by
  constructor
  · intro h
    have h0 := congrArg (fun m : Fin 4 →₀ ℕ => m 0) h
    have h1 := congrArg (fun m : Fin 4 →₀ ℕ => m 1) h
    have h2 := congrArg (fun m : Fin 4 →₀ ℕ => m 2) h
    have h3 := congrArg (fun m : Fin 4 →₀ ℕ => m 3) h
    simp at h0 h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    ext i
    fin_cases i <;> simp

theorem L4_zero : L4.ring.zero = (fun _ _ _ _ => 0) := rfl

theorem L4_one : L4.ring.one =
    (fun n1 n2 n3 n4 => if n1 = 0 ∧ n2 = 0 ∧ n3 = 0 ∧ n4 = 0 then 1 else 0) := by
  funext a b c d
  show MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![a, b, c, d]) (1 : MM) = _
  rw [MvPowerSeries.coeff_one]
  exact if_congr (fs_zero a b c d) rfl rfl

theorem L4_add (f g : FPS4) (n1 n2 n3 n4 : ℕ) :
    L4.ring.add f g n1 n2 n3 n4 = f n1 n2 n3 n4 + g n1 n2 n3 n4 := by
  show MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![n1, n2, n3, n4]) (toMv f + toMv g) = _
  rw [map_add]
  show toMv f _ + toMv g _ = _
  simp [toMv]

theorem eA_app (f : FPS4) (n : Fin 4 →₀ ℕ) : eA f n = f (n 0) (n 1) (n 2) (n 3) := rfl

theorem DDe (i : Fin 4) (f : FPS4) : DD i (eA f) = eA (fps4PartDeriv i f) := by
  ext n
  simp only [DD, MvPowerSeries.coeff_pderiv]
  show (eA f) (n + Finsupp.single i 1) * _ = (eA (fps4PartDeriv i f)) n
  simp only [eA_app, Finsupp.add_apply, Finsupp.single_apply]
  fin_cases i <;> simp [fps4PartDeriv] <;> ring

theorem basis_eq (i k : Fin 4) :
    fps4Basis i k = if i.val = k.val then L4.ring.one else L4.ring.zero := by
  rw [L4_one, L4_zero]
  rfl

theorem dual_eq (i j : Fin 4) :
    fps4PartDeriv i (fps4Coord j) = if i.val = j.val then L4.ring.one else L4.ring.zero := by
  rw [L4_one, L4_zero]
  fin_cases i <;> fin_cases j <;> funext n1 n2 n3 n4 <;>
    simp [fps4PartDeriv, fps4Coord] <;> omega

theorem act_basis (i : Fin 4) (f : FPS4) : L4.act (fps4Basis i) f = fps4PartDeriv i f := by
  apply eA.injective
  rw [e_act, ← DDe]
  have hb : (fun k => eA (fps4Basis i k)) = fun k => if i = k then 1 else 0 := by
    funext k
    rw [basis_eq]
    by_cases h : i = k
    · rw [if_pos (congrArg Fin.val h), if_pos h, e_one]
    · rw [if_neg (fun h' => h (Fin.ext h')), if_neg h, e_zero]
  rw [hb]
  fin_cases i <;> simp [actM]

end OMA.P268685

namespace OMA.P268685

theorem act_one {A V : Type} (L : LieRinehart A V) (X : V) : L.act X L.ring.one = L.ring.zero := by
  have h := L.act_mul_right X L.ring.one L.ring.one
  rw [L.ring.one_mul] at h
  simp only [cv_add, cv_mul, cv_one, cv_zero] at h ⊢
  letI := CR L.ring
  linear_combination -h

theorem br_basis (i j : Fin 4) : L4.bracket (fps4Basis i) (fps4Basis j) = L4.mod.zero := by
  funext k
  rw [cm_br, cm_zero, basis_eq j k, basis_eq i k]
  have h1 : ∀ (c : Prop) [Decidable c] (X : Fin 4 → FPS4),
      L4.act X (if c then L4.ring.one else L4.ring.zero) = L4.ring.zero := by
    intro c _ X
    split_ifs
    · exact act_one L4 X
    · exact act_zero L4 X
  rw [h1, h1]
  simp only [cv_sub, cv_zero]
  letI := CR L4.ring
  exact sub_self _

theorem act_coord (Y : Fin 4 → FPS4) (i : Fin 4) : L4.act Y (fps4Coord i) = Y i := by
  apply eA.injective
  rw [e_act]
  simp only [actM, DDe, dual_eq]
  fin_cases i <;> simp [e_one, e_zero]

theorem finSumMod4 {R M : Type} {r : CRing R} (m : RMod r M) (f : Fin 4 → M) :
    finSumMod m f = m.add (f 0) (m.add (f 1) (m.add (f 2) (m.add (f 3) m.zero))) := rfl

theorem finSumR4 {R : Type} (r : CRing R) (f : Fin 4 → R) :
    finSumR r f = r.add (f 0) (r.add (f 1) (r.add (f 2) (r.add (f 3) r.zero))) := rfl

noncomputable def F4 : CoordFrame L4 4 where
  coord := fps4Coord
  basis := fps4Basis
  dual := fun i j => by rw [act_basis, dual_eq]
  expand := fun X => by
    funext k
    simp only [act_coord, finSumMod4, cm_add, cm_smul, cm_zero, basis_eq]
    fin_cases k <;> norm_num <;>
      simp only [L4.ring.mul_one, cr_mul_zero, L4.ring.add_zero, L4.ring.zero_add] <;> rfl

end OMA.P268685

namespace OMA.P268685

theorem ext4 {T : Type} (X Y : Fin 4 → T) (h0 : X 0 = Y 0) (h1 : X 1 = Y 1) (h2 : X 2 = Y 2)
    (h3 : X 3 = Y 3) : X = Y := by
  funext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3

def vec4 {A : Type} (a b c d : A) : Fin 4 → A := ![a, b, c, d]
theorem vec4_0 {A : Type} (a b c d : A) : vec4 a b c d 0 = a := rfl
theorem vec4_1 {A : Type} (a b c d : A) : vec4 a b c d 1 = b := rfl
theorem vec4_2 {A : Type} (a b c d : A) : vec4 a b c d 2 = c := rfl
theorem vec4_3 {A : Type} (a b c d : A) : vec4 a b c d 3 = d := rfl

section g4
variable {A : Type} (L : LieRinehart A (Fin 4 → A))

def wg (p : A) (hadd : ∀ X Y k, L.mod.add X Y k = L.ring.add (X k) (Y k))
    (hsmul : ∀ a X k, L.mod.smul a X k = L.ring.mul a (X k)) : Form2 L where
  eval := fun X Y => L.ring.add
    (L.ring.mul p (crSub L.ring (L.ring.mul (X 0) (Y 1)) (L.ring.mul (X 1) (Y 0))))
    (crSub L.ring (L.ring.mul (X 2) (Y 3)) (L.ring.mul (X 3) (Y 2)))
  alt := fun X => by
    simp only [cv_add, cv_sub, cv_mul, cv_zero]
    letI := CR L.ring
    ring
  map_add_left := fun X Y Z => by
    simp only [hadd, cv_add, cv_sub, cv_mul]
    letI := CR L.ring
    ring
  map_smul_left := fun a X Y => by
    simp only [hsmul, cv_add, cv_sub, cv_mul]
    letI := CR L.ring
    ring
  map_add_right := fun X Y Z => by
    simp only [hadd, cv_add, cv_sub, cv_mul]
    letI := CR L.ring
    ring
  map_smul_right := fun a X Y => by
    simp only [hsmul, cv_add, cv_sub, cv_mul]
    letI := CR L.ring
    ring

theorem wg_eval (p : A) (hadd : ∀ X Y k, L.mod.add X Y k = L.ring.add (X k) (Y k))
    (hsmul : ∀ a X k, L.mod.smul a X k = L.ring.mul a (X k)) (X Y : Fin 4 → A) :
    (wg L p hadd hsmul).eval X Y = L.ring.add
    (L.ring.mul p (crSub L.ring (L.ring.mul (X 0) (Y 1)) (L.ring.mul (X 1) (Y 0))))
    (crSub L.ring (L.ring.mul (X 2) (Y 3)) (L.ring.mul (X 3) (Y 2))) := rfl

/-- generic almost-symplectic structure for `p * dx1∧dx2 + dx3∧dx4` with inverse `u` of `p` -/
def Sg (p u : A) (hpu : L.ring.mul p u = L.ring.one)
    (hadd : ∀ X Y k, L.mod.add X Y k = L.ring.add (X k) (Y k))
    (hsmul : ∀ a X k, L.mod.smul a X k = L.ring.mul a (X k))
    (E : Fin 4 → Fin 4 → A) (hE : ∀ i k, E i k = if i = k then L.ring.one else L.ring.zero)
    (hexp : ∀ (α : Form1 L) (Y : Fin 4 → A), α.eval Y =
      L.ring.add (L.ring.mul (Y 0) (α.eval (E 0))) (L.ring.add (L.ring.mul (Y 1) (α.eval (E 1)))
        (L.ring.add (L.ring.mul (Y 2) (α.eval (E 2)))
          (L.ring.add (L.ring.mul (Y 3) (α.eval (E 3))) L.ring.zero)))) :
    AlmostSymplectic L where
  ω := wg L p hadd hsmul
  sharp := fun α => vec4 (L.ring.mul u (α.eval (E 1)))
    (L.ring.neg (L.ring.mul u (α.eval (E 0))))
    (α.eval (E 3)) (L.ring.neg (α.eval (E 2)))
  iota_sharp := fun α Y => by
    have h := hpu
    rw [hexp α Y, wg_eval]
    simp only [vec4_0, vec4_1, vec4_2, vec4_3, cv_add, cv_sub, cv_mul, cv_neg, cv_zero,
      cv_one] at h ⊢
    letI := CR L.ring
    linear_combination (Y 0 * α.eval (E 0) + Y 1 * α.eval (E 1)) * h
  sharp_iota := fun X => by
    have h := hpu
    simp only [cv_mul, cv_one] at h
    apply ext4
    all_goals simp only [vec4_0, vec4_1, vec4_2, vec4_3, iota2, wg_eval, hE]
    all_goals simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]
    all_goals simp only [cv_add, cv_sub, cv_mul, cv_neg, cv_zero, cv_one]
    · letI := CR L.ring; linear_combination X 0 * h
    · letI := CR L.ring; linear_combination X 1 * h
    · letI := CR L.ring; ring
    · letI := CR L.ring; ring

end g4

end OMA.P268685

namespace OMA.P268685

section g5
variable {A : Type} (L : LieRinehart A (Fin 4 → A))

theorem G1 (hadd : ∀ X Y k, L.mod.add X Y k = L.ring.add (X k) (Y k))
    (hsmul : ∀ a X k, L.mod.smul a X k = L.ring.mul a (X k))
    (hbr : ∀ X Y k, L.bracket X Y k = crSub L.ring (L.act X (Y k)) (L.act Y (X k))) :
    IsClosed2 L (wg L L.ring.one hadd hsmul) := by
  intro X Y Z
  simp only [d2Eval, d2Raw, wg_eval, hbr, crSub, L.act_add_right, act_neg, L.act_mul_right,
    act_one]
  simp only [cv_add, cv_mul, cv_neg, cv_zero, cv_one]
  letI := CR L.ring
  ring

theorem G2 (p : A) (hadd : ∀ X Y k, L.mod.add X Y k = L.ring.add (X k) (Y k))
    (hsmul : ∀ a X k, L.mod.smul a X k = L.ring.mul a (X k))
    (E : Fin 4 → Fin 4 → A) (hE : ∀ i k, E i k = if i = k then L.ring.one else L.ring.zero)
    (hbrE : ∀ i j, L.bracket (E i) (E j) = L.mod.zero) (hzero : ∀ k, L.mod.zero k = L.ring.zero) :
    d2Eval L (wg L p hadd hsmul) (E 2) (E 0) (E 1) = L.act (E 2) p := by
  simp only [d2Eval, d2Raw, hbrE, wg_eval, hE, hzero]
  simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]
  simp only [crSub, L.act_add_right, act_neg, L.act_mul_right, act_one, act_zero]
  simp only [cv_add, cv_mul, cv_neg, cv_zero, cv_one]
  letI := CR L.ring
  ring

theorem Ghx (p u : A) (hpu : L.ring.mul p u = L.ring.one)
    (hadd : ∀ X Y k, L.mod.add X Y k = L.ring.add (X k) (Y k))
    (hsmul : ∀ a X k, L.mod.smul a X k = L.ring.mul a (X k))
    (E : Fin 4 → Fin 4 → A) (hE : ∀ i k, E i k = if i = k then L.ring.one else L.ring.zero)
    (hexp : ∀ (α : Form1 L) (Y : Fin 4 → A), α.eval Y =
      L.ring.add (L.ring.mul (Y 0) (α.eval (E 0))) (L.ring.add (L.ring.mul (Y 1) (α.eval (E 1)))
        (L.ring.add (L.ring.mul (Y 2) (α.eval (E 2)))
          (L.ring.add (L.ring.mul (Y 3) (α.eval (E 3))) L.ring.zero))))
    (c : Fin 4 → A) (hdual : ∀ i j, L.act (E i) (c j) = if i = j then L.ring.one else L.ring.zero) :
    hamVec (Sg L p u hpu hadd hsmul E hE hexp) (c 0) = L.mod.smul (L.ring.neg u) (E 1) ∧
    hamVec (Sg L p u hpu hadd hsmul E hE hexp) (c 1) = L.mod.smul u (E 0) ∧
    hamVec (Sg L p u hpu hadd hsmul E hE hexp) (c 3) = E 2 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply ext4
    all_goals simp only [hamVec, Sg, d0, vec4_0, vec4_1, vec4_2, vec4_3, hdual, hsmul, hE]
    all_goals simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]
    all_goals simp only [cv_add, cv_mul, cv_neg, cv_zero, cv_one]
    all_goals (letI := CR L.ring; ring)

theorem G3 (p u : A) (hpu : L.ring.mul p u = L.ring.one)
    (hadd : ∀ X Y k, L.mod.add X Y k = L.ring.add (X k) (Y k))
    (hsmul : ∀ a X k, L.mod.smul a X k = L.ring.mul a (X k))
    (E : Fin 4 → Fin 4 → A) (hE : ∀ i k, E i k = if i = k then L.ring.one else L.ring.zero)
    (hexp : ∀ (α : Form1 L) (Y : Fin 4 → A), α.eval Y =
      L.ring.add (L.ring.mul (Y 0) (α.eval (E 0))) (L.ring.add (L.ring.mul (Y 1) (α.eval (E 1)))
        (L.ring.add (L.ring.mul (Y 2) (α.eval (E 2)))
          (L.ring.add (L.ring.mul (Y 3) (α.eval (E 3))) L.ring.zero))))
    (c : Fin 4 → A) (hdual : ∀ i j, L.act (E i) (c j) = if i = j then L.ring.one else L.ring.zero) :
    jacobiSum (Sg L p u hpu hadd hsmul E hE hexp) (c 0) (c 1) (c 3) =
      L.ring.mul (L.ring.mul u u) (d2Eval L (wg L p hadd hsmul) (E 2) (E 0) (E 1)) := by
  obtain ⟨h1, h2, h3⟩ := Ghx L p u hpu hadd hsmul E hE hexp c hdual
  rw [p2iii, h1, h2, h3]
  show d2Eval L (wg L p hadd hsmul) _ _ _ = _
  rw [d2_smul, d2_swap12 L _ (L.mod.smul u (E 0)) (E 1) (E 2), d2_smul,
    d2_swap23 L _ (E 0) (E 2) (E 1), d2_swap12 L _ (E 2) (E 0) (E 1)]
  simp only [cv_mul, cv_neg]
  letI := CR L.ring
  ring

end g5

end OMA.P268685

namespace OMA.P268685

theorem f1_expand (α : Form1 L4) (Y : Fin 4 → FPS4) :
    α.eval Y = L4.ring.add (L4.ring.mul (Y 0) (α.eval (fps4Basis 0)))
      (L4.ring.add (L4.ring.mul (Y 1) (α.eval (fps4Basis 1)))
        (L4.ring.add (L4.ring.mul (Y 2) (α.eval (fps4Basis 2)))
          (L4.ring.add (L4.ring.mul (Y 3) (α.eval (fps4Basis 3))) L4.ring.zero))) := by
  have h := congrArg α.eval (F4.expand Y)
  rw [map_finSum L4.mod L4.ring α.eval α.map_add, finSumR4] at h
  have hc : F4.coord = fps4Coord := rfl
  have hb : F4.basis = fps4Basis := rfl
  simp only [α.map_smul, hc, hb, act_coord] at h
  exact h

theorem hE4 (i k : Fin 4) : fps4Basis i k = if i = k then L4.ring.one else L4.ring.zero := by
  rw [basis_eq]
  exact if_congr Fin.val_inj rfl rfl

theorem hdual4 (i j : Fin 4) :
    L4.act (fps4Basis i) (fps4Coord j) = if i = j then L4.ring.one else L4.ring.zero := by
  rw [act_basis, dual_eq]
  exact if_congr Fin.val_inj rfl rfl

noncomputable def uu : FPS4 := eA.symm (MvPowerSeries.invOfUnit (eA fps4OnePlusX3) 1)

theorem cc_one : MvPowerSeries.constantCoeff (eA fps4OnePlusX3) = ((1 : ℤˣ) : ℤ) := by
  show (eA fps4OnePlusX3) 0 = _
  rw [eA_app]
  simp [fps4OnePlusX3]

theorem hu : L4.ring.mul fps4OnePlusX3 uu = L4.ring.one := by
  apply eA.injective
  rw [e_mul, e_one, uu, eA.apply_symm_apply]
  exact MvPowerSeries.mul_invOfUnit _ _ cc_one

noncomputable def S0 : AlmostSymplectic L4 :=
  Sg L4 L4.ring.one L4.ring.one (L4.ring.one_mul _) cm_add cm_smul fps4Basis hE4 f1_expand

noncomputable def Snc : AlmostSymplectic L4 :=
  Sg L4 fps4OnePlusX3 uu hu cm_add cm_smul fps4Basis hE4 f1_expand

theorem dOnePlus : L4.act (fps4Basis 2) fps4OnePlusX3 = L4.ring.one := by
  rw [act_basis, L4_one]
  funext n1 n2 n3 n4
  simp [fps4PartDeriv, fps4OnePlusX3]
  split_ifs <;> omega

theorem D_val : d2Eval L4 (wg L4 fps4OnePlusX3 cm_add cm_smul) (fps4Basis 2) (fps4Basis 0)
    (fps4Basis 1) = L4.ring.one :=
  (G2 L4 fps4OnePlusX3 cm_add cm_smul fps4Basis hE4 br_basis cm_zero).trans dOnePlus

theorem ev0_eq (g : FPS4) : fps4Eval0 g = MvPowerSeries.constantCoeff (eA g) := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  show g 0 0 0 0 = eA g 0
  rw [eA_app]
  rfl

theorem ev_one : fps4Eval0 L4.ring.one = 1 := by
  rw [L4_one]
  simp [fps4Eval0]

theorem p4 : ∃ (L4 : LieRinehart FPS4 (Fin 4 → FPS4))
       (F4 : CoordFrame L4 4)
       (S0 Snc : AlmostSymplectic L4),
      L4.ring.zero = (fun _ _ _ _ => 0) ∧
      L4.ring.one = (fun n1 n2 n3 n4 => if n1 = 0 ∧ n2 = 0 ∧ n3 = 0 ∧ n4 = 0 then 1 else 0) ∧
      (∀ f g n1 n2 n3 n4, L4.ring.add f g n1 n2 n3 n4 = f n1 n2 n3 n4 + g n1 n2 n3 n4) ∧
      (∀ i f, L4.act (fps4Basis i) f = fps4PartDeriv i f) ∧
      (∀ i j, L4.bracket (fps4Basis i) (fps4Basis j) = L4.mod.zero) ∧
      F4.coord = fps4Coord ∧
      F4.basis = fps4Basis ∧
      (∀ X Y, S0.ω.eval X Y =
        L4.ring.add
          (crSub L4.ring (L4.ring.mul (X 0) (Y 1)) (L4.ring.mul (X 1) (Y 0)))
          (crSub L4.ring (L4.ring.mul (X 2) (Y 3)) (L4.ring.mul (X 3) (Y 2)))) ∧
      (∀ X Y, Snc.ω.eval X Y =
        L4.ring.add
          (L4.ring.mul fps4OnePlusX3
            (crSub L4.ring (L4.ring.mul (X 0) (Y 1)) (L4.ring.mul (X 1) (Y 0))))
          (crSub L4.ring (L4.ring.mul (X 2) (Y 3)) (L4.ring.mul (X 3) (Y 2)))) ∧
      IsClosed2 L4 S0.ω ∧
      fps4Eval0 (d2Eval L4 Snc.ω (fps4Basis 2) (fps4Basis 0) (fps4Basis 1)) = 1 ∧
      fps4Eval0 (lie2Eval L4 (hamVec Snc (fps4Coord 3)) Snc.ω (fps4Basis 0) (fps4Basis 1)) = 1 ∧
      fps4Eval0 (jacobiSum Snc (fps4Coord 0) (fps4Coord 1) (fps4Coord 3)) = 1 ∧
      (∀ {A2 V2 : Type} (L2 : LieRinehart A2 V2) (φ : LRMor L4 L2) (ω0 : Form2 L2),
        IsClosed2 L2 ω0 →
        ¬ (∀ X Y, (pullForm2 φ ω0).eval X Y = Snc.ω.eval X Y)) := by
  refine ⟨L4, F4, S0, Snc, L4_zero, L4_one, L4_add, act_basis, br_basis, rfl, rfl, ?_, ?_,
    G1 L4 cm_add cm_smul cm_br, ?_, ?_, ?_, ?_⟩
  · intro X Y
    show (wg L4 L4.ring.one cm_add cm_smul).eval X Y = _
    rw [wg_eval, L4.ring.one_mul]
  · intro X Y
    rfl
  · show fps4Eval0 (d2Eval L4 (wg L4 fps4OnePlusX3 cm_add cm_smul) _ _ _) = 1
    rw [D_val, ev_one]
  · rw [show Snc = Sg L4 fps4OnePlusX3 uu hu cm_add cm_smul fps4Basis hE4 f1_expand from rfl,
      p2i, (Ghx L4 fps4OnePlusX3 uu hu cm_add cm_smul fps4Basis hE4 f1_expand fps4Coord
      hdual4).2.2]
    show fps4Eval0 (d2Eval L4 (wg L4 fps4OnePlusX3 cm_add cm_smul) _ _ _) = 1
    rw [D_val, ev_one]
  · rw [show Snc = Sg L4 fps4OnePlusX3 uu hu cm_add cm_smul fps4Basis hE4 f1_expand from rfl,
      G3 L4 fps4OnePlusX3 uu hu cm_add cm_smul fps4Basis hE4 f1_expand fps4Coord hdual4, D_val]
    rw [ev0_eq, e_mul, e_mul, e_one, uu, eA.apply_symm_apply, map_mul, map_mul,
      MvPowerSeries.constantCoeff_invOfUnit, map_one]
    simp
  · intro A2 V2 L2 φ ω0 hc heq
    have h1 := p3b L4 L2 φ ω0 hc
    have h2 : pullForm2 φ ω0 = Snc.ω := f2_ext L4 (fun X Y => heq X Y)
    rw [h2] at h1
    have h3 := h1 (fps4Basis 2) (fps4Basis 0) (fps4Basis 1)
    have h4 : d2Eval L4 (wg L4 fps4OnePlusX3 cm_add cm_smul) (fps4Basis 2) (fps4Basis 0)
        (fps4Basis 1) = L4.ring.zero := h3
    rw [D_val] at h4
    have h5 := congrArg fps4Eval0 h4
    rw [ev_one, L4_zero] at h5
    exact absurd h5 (by simp [fps4Eval0])

end OMA.P268685

theorem OMA.solution : type_of% @OMA.S_mo_268685.main :=
  ⟨fun L => ⟨OMA.P268685.p1a L, OMA.P268685.p1b L, OMA.P268685.p1c L, OMA.P268685.p1d L,
      fun X Y ω Z => OMA.P268685.p1e L X Y ω Z⟩,
    fun L S => ⟨OMA.P268685.p2i L S, OMA.P268685.p2ii L S, OMA.P268685.p2iii L S,
      fun ω0 ω1 ωt α X h1 h2 Y Z => OMA.P268685.p2iv L ω0 ω1 ωt α X h1 h2 Y Z⟩,
    fun L _ F S => OMA.P268685.p2B L F S,
    fun L1 L2 φ ω => ⟨OMA.P268685.p3a L1 L2 φ ω, OMA.P268685.p3b L1 L2 φ ω⟩,
    OMA.P268685.p4⟩
