import OMAStatements.S_mo_324134
import Mathlib

namespace W20L
open OMA.S_mo_324134

instance iAdd (V : QVec) : Add V.carrier := ⟨V.add⟩
instance iZero (V : QVec) : Zero V.carrier := ⟨V.zero⟩
instance iNeg (V : QVec) : Neg V.carrier := ⟨V.neg⟩
instance iSMul (V : QVec) : SMul ℚ V.carrier := ⟨V.smul⟩

instance iACG (V : QVec) : AddCommGroup V.carrier where
  add_assoc := V.add_assoc
  zero_add := V.zero_add
  add_zero := fun a => by
    show V.add a V.zero = a
    rw [V.add_comm]; exact V.zero_add a
  add_comm := V.add_comm
  neg_add_cancel := V.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem hadd (V : QVec) (a b : V.carrier) : V.add a b = a + b := rfl
theorem hzero (V : QVec) : V.zero = 0 := rfl
theorem hneg (V : QVec) (a : V.carrier) : V.neg a = -a := rfl
theorem hsmul (V : QVec) (r : ℚ) (a : V.carrier) : V.smul r a = r • a := rfl

theorem zsm (V : QVec) (a : V.carrier) : V.smul 0 a = 0 := by
  have h := V.add_smul 0 0 a
  rw [add_zero, hadd] at h
  have : V.smul 0 a + V.smul 0 a = V.smul 0 a + 0 := by rw [← h, add_zero]
  exact add_left_cancel this

theorem smz (V : QVec) (r : ℚ) : V.smul r 0 = 0 := by
  have h := V.smul_add r 0 0
  rw [hadd, add_zero, hadd] at h
  have : V.smul r 0 + V.smul r 0 = V.smul r 0 + 0 := by rw [← h, add_zero]
  exact add_left_cancel this

instance iMod (V : QVec) : Module ℚ V.carrier where
  smul := V.smul
  one_smul := V.one_smul
  mul_smul := V.mul_smul
  smul_zero := smz V
  smul_add := V.smul_add
  add_smul := V.add_smul
  zero_smul := zsm V

section
variable (L : LInf3)

theorem l1a (a b : L.V.carrier) : L.l₁ (a + b) = L.l₁ a + L.l₁ b := L.l₁_add a b
theorem l1s (r : ℚ) (a : L.V.carrier) : L.l₁ (r • a) = r • L.l₁ a := L.l₁_smul r a
theorem l1z : L.l₁ 0 = 0 := by
  have h := l1s L 0 0
  rw [zero_smul, zero_smul] at h
  exact h
theorem l2c (a b : L.V.carrier) : L.l₂ a b = L.l₂ b a := L.l₂_comm a b
theorem l2a1 (a b c : L.V.carrier) : L.l₂ (a + b) c = L.l₂ a c + L.l₂ b c := L.l₂_add_left a b c
theorem l2a2 (a b c : L.V.carrier) : L.l₂ c (a + b) = L.l₂ c a + L.l₂ c b := by
  rw [l2c L c, l2a1, l2c L a, l2c L b]
theorem l2s1 (r : ℚ) (a b : L.V.carrier) : L.l₂ (r • a) b = r • L.l₂ a b := L.l₂_smul_left r a b
theorem l2s2 (r : ℚ) (a b : L.V.carrier) : L.l₂ b (r • a) = r • L.l₂ b a := by
  rw [l2c L b, l2s1, l2c L a]
theorem l2z1 (b : L.V.carrier) : L.l₂ 0 b = 0 := by
  have h := l2s1 L 0 0 b
  rw [zero_smul, zero_smul] at h
  exact h
theorem l2z2 (b : L.V.carrier) : L.l₂ b 0 = 0 := by
  rw [l2c, l2z1]
theorem l3s12 (a b c : L.V.carrier) : L.l₃ a b c = L.l₃ b a c := L.l₃_swap12 a b c
theorem l3s23 (a b c : L.V.carrier) : L.l₃ a b c = L.l₃ a c b := L.l₃_swap23 a b c
theorem l3a1 (a b c d : L.V.carrier) : L.l₃ (a + b) c d = L.l₃ a c d + L.l₃ b c d :=
  L.l₃_add_1 a b c d
theorem l3a2 (a b c d : L.V.carrier) : L.l₃ c (a + b) d = L.l₃ c a d + L.l₃ c b d := by
  rw [l3s12 L c, l3a1, l3s12 L a, l3s12 L b]
theorem l3a3 (a b c d : L.V.carrier) : L.l₃ c d (a + b) = L.l₃ c d a + L.l₃ c d b := by
  rw [l3s23 L c, l3a2, l3s23 L c a, l3s23 L c b]
theorem l3sm1 (r : ℚ) (a b c : L.V.carrier) : L.l₃ (r • a) b c = r • L.l₃ a b c :=
  L.l₃_smul_1 r a b c
theorem l3sm2 (r : ℚ) (a b c : L.V.carrier) : L.l₃ b (r • a) c = r • L.l₃ b a c := by
  rw [l3s12 L b, l3sm1, l3s12 L a]
theorem l3sm3 (r : ℚ) (a b c : L.V.carrier) : L.l₃ b c (r • a) = r • L.l₃ b c a := by
  rw [l3s23 L b, l3sm2, l3s23 L b a]
theorem l3z1 (b c : L.V.carrier) : L.l₃ 0 b c = 0 := by
  have h := l3sm1 L 0 0 b c
  rw [zero_smul, zero_smul] at h
  exact h
theorem l3z2 (b c : L.V.carrier) : L.l₃ b 0 c = 0 := by
  rw [l3s12, l3z1]
theorem l3z3 (b c : L.V.carrier) : L.l₃ b c 0 = 0 := by
  rw [l3s23, l3z2]
end

theorem p1 (L : LInf3) (x y : L.V.carrier) :
      mcCurv L (L.V.add x y) =
        L.V.add (L.V.add (L.V.add (mcCurv L x) (twist1 L x y))
                         (L.V.smul (1 / 2) (twist2 L x y y)))
                (L.V.smul (1 / 6) (L.l₃ y y y)) := by
  simp only [mcCurv, twist1, twist2, hadd, hsmul, l1a, l2a1, l2a2,
    l3a1, l3a2, l3a3, smul_add, l2c L, l3s12 L, l3s23 L]
  module


theorem p2 (L : LInf3) (x y : L.V.carrier) (hx : IsStrictMC L x) :
      (IsHomotopyMC L (L.V.add x y) ↔
        L.V.add (L.V.add (L.V.add (L.V.smul (1 / 6) (L.l₃ x x x)) (twist1 L x y))
                         (L.V.smul (1 / 2) (twist2 L x y y)))
                (L.V.smul (1 / 6) (L.l₃ y y y)) = L.V.zero) := by
  unfold IsHomotopyMC
  rw [p1 L x y]
  unfold mcCurv
  unfold IsStrictMC at hx
  rw [hx, L.V.zero_add]

theorem p3 (L : LInf3) (x y : L.V.carrier) (hx : IsHomotopyMC L x) :
      (IsHomotopyMC L (L.V.add x y) ↔
        L.V.add (L.V.add (twist1 L x y) (L.V.smul (1 / 2) (twist2 L x y y)))
                (L.V.smul (1 / 6) (L.l₃ y y y)) = L.V.zero) := by
  unfold IsHomotopyMC at hx ⊢
  rw [p1 L x y, hx, L.V.zero_add]

theorem p4a (L : LInf3) (x y : L.V.carrier) :
    L.V.add (twist1 L x (twist1 L x y)) (twist2 L x (mcCurv L x) y) = L.V.zero := by
  have e1 := L.st1 y
  have e2 := L.st2 x y
  have e3 := L.st3 x x y
  have e4 := L.st4 x x x y
  have e5 := L.st5 x x x x y
  simp only [twist1, twist2, mcCurv, hadd, hsmul, hzero, l1a, l1s, l1z, l2a1, l2a2, l2s1, l2s2,
    l2z1, l2z2, l3a1, l3a2, l3a3, l3sm1, l3sm2, l3sm3, l3z1, l3z2, l3z3, smul_add,
    l2c L, l3s12 L, l3s23 L] at e1 e2 e3 e4 e5 ⊢
  linear_combination (norm := module) e1 + e2 + (1 / 2 : ℚ) • e3 + (1 / 6 : ℚ) • e4
    + (1 / 24 : ℚ) • e5

theorem p4b (L : LInf3) (x y z : L.V.carrier) :
    L.V.add (L.V.add (L.V.add (twist1 L x (twist2 L x y z))
                              (twist2 L x (twist1 L x y) z))
                     (twist2 L x y (twist1 L x z)))
            (L.l₃ (mcCurv L x) y z) = L.V.zero := by
  have e2 := L.st2 y z
  have e3 := L.st3 x y z
  have e4 := L.st4 x x y z
  have e5 := L.st5 x x x y z
  simp only [twist1, twist2, mcCurv, hadd, hsmul, hzero, l1a, l1s, l1z, l2a1, l2a2, l2s1, l2s2,
    l2z1, l2z2, l3a1, l3a2, l3a3, l3sm1, l3sm2, l3sm3, l3z1, l3z2, l3z3, smul_add,
    l2c L, l3s12 L, l3s23 L] at e2 e3 e4 e5 ⊢
  linear_combination (norm := module) e2 + e3 + (1 / 2 : ℚ) • e4 + (1 / 6 : ℚ) • e5

theorem p4 (L : LInf3) (x : L.V.carrier) :
      (∀ y : L.V.carrier,
        L.V.add (twist1 L x (twist1 L x y)) (twist2 L x (mcCurv L x) y) = L.V.zero) ∧
      (∀ y z : L.V.carrier,
        L.V.add (L.V.add (L.V.add (twist1 L x (twist2 L x y z))
                                  (twist2 L x (twist1 L x y) z))
                         (twist2 L x y (twist1 L x z)))
                (L.l₃ (mcCurv L x) y z) = L.V.zero) ∧
      (IsHomotopyMC L x →
        (∀ y : L.V.carrier, twist1 L x (twist1 L x y) = L.V.zero) ∧
        (∀ y z : L.V.carrier,
          L.V.add (L.V.add (twist1 L x (twist2 L x y z))
                           (twist2 L x (twist1 L x y) z))
                  (twist2 L x y (twist1 L x z)) = L.V.zero)) := by
  refine ⟨p4a L x, p4b L x, fun hx => ⟨fun y => ?_, fun y z => ?_⟩⟩
  · have h := p4a L x y
    unfold IsHomotopyMC at hx
    rw [hx] at h
    simpa only [twist2, hadd, hzero, l2z1, l3z2, add_zero] using h
  · have h := p4b L x y z
    unfold IsHomotopyMC at hx
    rw [hx] at h
    simpa only [hadd, hzero, l3z1, add_zero] using h

def Vq : QVec where
  carrier := ℚ × ℚ
  zero := ((0 : ℚ), (0 : ℚ))
  add := fun a b => (a.1 + b.1, a.2 + b.2)
  neg := fun a => (-a.1, -a.2)
  smul := fun r a => (r * a.1, r * a.2)
  add_assoc := fun a b c => Prod.ext (add_assoc a.1 b.1 c.1) (add_assoc a.2 b.2 c.2)
  zero_add := fun a => Prod.ext (zero_add a.1) (zero_add a.2)
  add_comm := fun a b => Prod.ext (add_comm a.1 b.1) (add_comm a.2 b.2)
  add_left_neg := fun a => Prod.ext (neg_add_cancel a.1) (neg_add_cancel a.2)
  one_smul := fun a => Prod.ext (one_mul a.1) (one_mul a.2)
  mul_smul := fun r s a => Prod.ext (mul_assoc r s a.1) (mul_assoc r s a.2)
  smul_add := fun r a b => Prod.ext (mul_add r a.1 b.1) (mul_add r a.2 b.2)
  add_smul := fun r s a => Prod.ext (add_mul r s a.1) (add_mul r s a.2)

def Lq : LInf3 where
  V := Vq
  l₁ := fun (_ : ℚ × ℚ) => ((0 : ℚ), (0 : ℚ))
  l₂ := fun (_ _ : ℚ × ℚ) => ((0 : ℚ), (0 : ℚ))
  l₃ := fun (a b c : ℚ × ℚ) => ((0 : ℚ), a.1 * b.1 * c.1)
  l₁_add := by intros; simp [Vq]
  l₁_smul := by intros; simp [Vq]
  l₂_comm := by intros; rfl
  l₂_add_left := by intros; simp [Vq]
  l₂_smul_left := by intros; simp [Vq]
  l₃_swap12 := by
    intro a b c
    simp only [Vq, Prod.mk.injEq, true_and]
    ring
  l₃_swap23 := by
    intro a b c
    simp only [Vq, Prod.mk.injEq, true_and]
    ring
  l₃_add_1 := by intros; simp [Vq] <;> ring
  l₃_smul_1 := by
    intro r a b c
    simp only [Vq, Prod.mk.injEq]
    constructor <;> ring
  st1 := by intros; rfl
  st2 := by intros; simp [Vq]
  st3 := by intros; simp [Vq]
  st4 := by intros; simp [Vq]
  st5 := by intros; simp [Vq]

theorem p5 : ∃ (L : LInf3) (x y : L.V.carrier),
      x ≠ L.V.zero ∧ y ≠ L.V.zero ∧
      IsStrictMC L x ∧ ¬ IsHomotopyMC L x ∧ IsHomotopyMC L (L.V.add x y) := by
  refine ⟨Lq, ((1 : ℚ), (0 : ℚ)), ((-1 : ℚ), (0 : ℚ)), ?_, ?_, ?_, ?_, ?_⟩
  · simp [Lq, Vq]
  · simp [Lq, Vq]
  · simp [IsStrictMC, Lq, Vq]
  · simp [IsHomotopyMC, mcCurv, Lq, Vq]
  · simp [IsHomotopyMC, mcCurv, Lq, Vq]

end W20L

theorem OMA.solution : type_of% @OMA.S_mo_324134.main :=
  ⟨W20L.p1, W20L.p2, W20L.p3, W20L.p4, W20L.p5⟩
