import OMAStatements.S_mo_508118

namespace Mo508118Proof

open Classical

section AltDivChar2

universe u

variable {R : Type u} [NonAssocRing R]

/-! ### Part 1: Basic characteristic-2 alternative ring identities -/

def Assoc (x y z : R) : R := x * y * z + x * (y * z)

def Comm (x y : R) : R := x * y + y * x

def Kf (w x y z : R) : R := Assoc (w * x) y z + x * Assoc w y z + Assoc x y z * w

lemma add_self_c2 (h2 : (2 : R) = 0) (x : R) : x + x = 0 := by
  have h : (2 : R) * x = x + x := two_mul x
  rw [h2, zero_mul] at h
  exact h.symm

lemma neg_eq_self_c2 (h2 : (2 : R) = 0) (x : R) : -x = x :=
  (eq_neg_of_add_eq_zero_left (add_self_c2 h2 x)).symm

lemma eq_of_add_eq_zero_c2 (h2 : (2 : R) = 0) {x y : R} (h : x + y = 0) : x = y := by
  have h1 : x = -y := eq_neg_of_add_eq_zero_left h
  rw [h1, neg_eq_self_c2 h2]

lemma add_cancel_twice_c2 (h2 : (2 : R) = 0) (x y : R) : x + y + y = x := by
  rw [add_assoc, add_self_c2 h2, add_zero]

lemma add_cancel_left_c2 (h2 : (2 : R) = 0) (x y : R) : x + (x + y) = y := by
  rw [← add_assoc, add_self_c2 h2, zero_add]

lemma assoc_add_left (x₁ x₂ y z : R) :
    Assoc (x₁ + x₂) y z = Assoc x₁ y z + Assoc x₂ y z := by
  simp only [Assoc, add_mul, mul_add]; abel

lemma assoc_add_mid (x y₁ y₂ z : R) :
    Assoc x (y₁ + y₂) z = Assoc x y₁ z + Assoc x y₂ z := by
  simp only [Assoc, add_mul, mul_add]; abel

lemma assoc_add_right (x y z₁ z₂ : R) :
    Assoc x y (z₁ + z₂) = Assoc x y z₁ + Assoc x y z₂ := by
  simp only [Assoc, add_mul, mul_add]; abel

lemma assoc_zero_left (y z : R) : Assoc (0 : R) y z = 0 := by simp [Assoc]
lemma assoc_zero_mid (x z : R) : Assoc x (0 : R) z = 0 := by simp [Assoc]
lemma assoc_zero_right (x y : R) : Assoc x y (0 : R) = 0 := by simp [Assoc]

lemma assoc_one_left (h2 : (2 : R) = 0) (y z : R) : Assoc (1 : R) y z = 0 := by
  simp only [Assoc, one_mul]; exact add_self_c2 h2 (y * z)

lemma comm_symm (x y : R) : Comm x y = Comm y x := by simp only [Comm, add_comm]
lemma comm_self (h2 : (2 : R) = 0) (x : R) : Comm x x = 0 := add_self_c2 h2 (x * x)

lemma comm_add_left (x₁ x₂ y : R) : Comm (x₁ + x₂) y = Comm x₁ y + Comm x₂ y := by
  simp only [Comm, add_mul, mul_add]; abel

lemma comm_add_right (x y₁ y₂ : R) : Comm x (y₁ + y₂) = Comm x y₁ + Comm x y₂ := by
  simp only [Comm, add_mul, mul_add]; abel

lemma comm_zero_left (y : R) : Comm (0 : R) y = 0 := by simp [Comm]
lemma comm_zero_right (x : R) : Comm x (0 : R) = 0 := by simp [Comm]

lemma assoc_self_left (h2 : (2 : R) = 0) (hl : ∀ x y : R, x * x * y = x * (x * y)) (x y : R) :
    Assoc x x y = 0 := by
  simp only [Assoc, hl x y]; exact add_self_c2 h2 _

lemma assoc_self_right (h2 : (2 : R) = 0) (hr : ∀ x y : R, y * x * x = y * (x * x)) (x y : R) :
    Assoc y x x = 0 := by
  simp only [Assoc, hr x y]; exact add_self_c2 h2 _

lemma assoc_swap12 (h2 : (2 : R) = 0) (hl : ∀ x y : R, x * x * y = x * (x * y)) (x y z : R) :
    Assoc x y z = Assoc y x z := by
  have h := assoc_self_left h2 hl (x + y) z
  rw [assoc_add_left, assoc_add_mid, assoc_add_mid,
      assoc_self_left h2 hl x z, assoc_self_left h2 hl y z, zero_add, add_zero] at h
  exact eq_of_add_eq_zero_c2 h2 h

lemma assoc_swap23 (h2 : (2 : R) = 0) (hr : ∀ x y : R, y * x * x = y * (x * x)) (x y z : R) :
    Assoc x y z = Assoc x z y := by
  have h := assoc_self_right h2 hr (y + z) x
  rw [assoc_add_mid, assoc_add_right, assoc_add_right,
      assoc_self_right h2 hr y x, assoc_self_right h2 hr z x, zero_add, add_zero] at h
  exact eq_of_add_eq_zero_c2 h2 h

lemma assoc_swap13 (h2 : (2 : R) = 0)
    (hl : ∀ x y : R, x * x * y = x * (x * y))
    (hr : ∀ x y : R, y * x * x = y * (x * x)) (x y z : R) :
    Assoc x y z = Assoc z y x := by
  rw [assoc_swap12 h2 hl, assoc_swap23 h2 hr, assoc_swap12 h2 hl]

lemma assoc_cyc1 (h2 : (2 : R) = 0)
    (hl : ∀ x y : R, x * x * y = x * (x * y))
    (hr : ∀ x y : R, y * x * x = y * (x * x)) (x y z : R) :
    Assoc x y z = Assoc y z x := by
  rw [assoc_swap12 h2 hl, assoc_swap23 h2 hr]

lemma assoc_self_mid (h2 : (2 : R) = 0)
    (hl : ∀ x y : R, x * x * y = x * (x * y))
    (hr : ∀ x y : R, y * x * x = y * (x * x)) (x y : R) :
    Assoc x y x = 0 := by
  rw [assoc_swap23 h2 hr, assoc_self_left h2 hl]

lemma flex_law (h2 : (2 : R) = 0)
    (hl : ∀ x y : R, x * x * y = x * (x * y))
    (hr : ∀ x y : R, y * x * x = y * (x * x)) (x y : R) :
    x * y * x = x * (y * x) :=
  eq_of_add_eq_zero_c2 h2 (assoc_self_mid h2 hl hr x y)

lemma mul_assoc_eq_add (h2 : (2 : R) = 0) (x y z : R) :
    x * y * z = x * (y * z) + Assoc x y z := by
  simp only [Assoc]
  rw [← add_assoc, add_comm (x * (y * z)) (x * y * z), add_assoc, add_self_c2 h2, add_zero]

lemma teichmuller (h2 : (2 : R) = 0) (w x y z : R) :
    Assoc (w * x) y z + Assoc w (x * y) z + Assoc w x (y * z) =
    w * Assoc x y z + Assoc w x y * z := by
  simp only [Assoc, mul_add, add_mul]
  have h2' : w * x * (y * z) + w * x * (y * z) = 0 := add_self_c2 h2 _
  calc
    w * x * y * z + w * x * (y * z) + (w * (x * y) * z + w * (x * y * z)) +
        (w * x * (y * z) + w * (x * (y * z)))
      = (w * x * (y * z) + w * x * (y * z)) +
        (w * x * y * z + w * (x * y) * z + w * (x * y * z) + w * (x * (y * z))) := by abel
    _ = w * (x * y * z) + w * (x * (y * z)) + (w * x * y * z + w * (x * y) * z) := by
        rw [h2', zero_add]; abel

lemma assoc_pull_right_l (h2 : (2 : R) = 0)
    (hl : ∀ x y : R, x * x * y = x * (x * y))
    (hr : ∀ x y : R, y * x * x = y * (x * x)) (x y z : R) :
    Assoc x y (x * z) = Assoc x y z * x := by
  have t1 := teichmuller h2 y x x z
  rw [assoc_self_left h2 hl x z, assoc_self_right h2 hr x y, mul_zero, zero_mul, add_zero] at t1
  have t2 := teichmuller h2 z y x x
  rw [assoc_self_right h2 hr x (z * y), zero_add, assoc_self_right h2 hr x y, mul_zero, zero_add] at t2
  have s1 : Assoc (y * x) x z = Assoc z (y * x) x := by
    rw [assoc_swap13 h2 hl hr, assoc_swap23 h2 hr]
  have s2 : Assoc y (x * x) z = Assoc z y (x * x) := by
    rw [assoc_swap13 h2 hl hr, assoc_swap23 h2 hr]
  have s3 : Assoc y x (x * z) = Assoc x y (x * z) := assoc_swap12 h2 hl y x (x * z)
  have s4 : Assoc z y x = Assoc x y z := assoc_swap13 h2 hl hr z y x
  rw [s1, s2, s3] at t1
  rw [s4] at t2
  rw [t2] at t1
  exact (eq_of_add_eq_zero_c2 h2 t1).symm

lemma assoc_pull_left_r (h2 : (2 : R) = 0)
    (hl : ∀ x y : R, x * x * y = x * (x * y))
    (hr : ∀ x y : R, y * x * x = y * (x * x)) (x y z : R) :
    Assoc (y * x) x z = x * Assoc x y z := by
  have t1 := teichmuller h2 x x y z
  rw [assoc_self_left h2 hl x (y * z), add_zero, assoc_self_left h2 hl x y, zero_mul, add_zero] at t1
  have t2 := teichmuller h2 y x x z
  rw [assoc_self_left h2 hl x z, assoc_self_right h2 hr x y, mul_zero, zero_mul, add_zero] at t2
  have hpull : Assoc y x (x * z) = Assoc x (x * y) z := by
    rw [assoc_swap12 h2 hl y x (x * z), assoc_pull_right_l h2 hl hr x y z]
    have h1 := assoc_pull_right_l h2 hl hr x z y
    rw [assoc_swap23 h2 hr x z y] at h1
    rw [← h1, assoc_swap23 h2 hr x z (x * y)]
  rw [assoc_swap12 h2 hl y (x * x) z, hpull] at t2
  have t3 : Assoc (x * x) y z + Assoc x (x * y) z + Assoc (y * x) x z = 0 := by
    calc Assoc (x * x) y z + Assoc x (x * y) z + Assoc (y * x) x z
        = Assoc (y * x) x z + Assoc (x * x) y z + Assoc x (x * y) z := by abel
      _ = 0 := t2
  rw [t1] at t3
  exact (eq_of_add_eq_zero_c2 h2 t3).symm

lemma assoc_pull_left_l (h2 : (2 : R) = 0)
    (hl : ∀ x y : R, x * x * y = x * (x * y))
    (hr : ∀ x y : R, y * x * x = y * (x * x)) (x y z : R) :
    Assoc (x * y) x z = Assoc x y z * x := by
  have h := assoc_pull_right_l h2 hl hr x z y
  rw [assoc_swap23 h2 hr x z y] at h
  rw [assoc_swap12 h2 hl (x * y) x z, assoc_swap23 h2 hr x (x * y) z]
  exact h

lemma assoc_pull_right_r (h2 : (2 : R) = 0)
    (hl : ∀ x y : R, x * x * y = x * (x * y))
    (hr : ∀ x y : R, y * x * x = y * (x * x)) (x y z : R) :
    Assoc x y (z * x) = x * Assoc x y z := by
  have h := assoc_pull_left_r h2 hl hr x z y
  rw [assoc_swap23 h2 hr x z y] at h
  rw [assoc_swap13 h2 hl hr x y (z * x), assoc_swap23 h2 hr (z * x) y x]
  exact h

lemma moufang_left (h2 : (2 : R) = 0)
    (hl : ∀ x y : R, x * x * y = x * (x * y))
    (hr : ∀ x y : R, y * x * x = y * (x * x)) (x y z : R) :
    x * y * x * z = x * (y * (x * z)) := by
  apply eq_of_add_eq_zero_c2 h2
  have h : x * y * x * z + x * (y * (x * z)) = Assoc (x * y) x z + Assoc x y (x * z) := by
    simp only [Assoc]
    have hc := add_self_c2 h2 (x * y * (x * z))
    calc x * y * x * z + x * (y * (x * z))
        = x * y * x * z + (x * y * (x * z) + x * y * (x * z)) + x * (y * (x * z)) := by
            rw [hc, add_zero]
      _ = x * y * x * z + x * y * (x * z) + (x * y * (x * z) + x * (y * (x * z))) := by abel
  rw [h, assoc_pull_left_l h2 hl hr, assoc_pull_right_l h2 hl hr, add_self_c2 h2]

lemma moufang_right (h2 : (2 : R) = 0)
    (hl : ∀ x y : R, x * x * y = x * (x * y))
    (hr : ∀ x y : R, y * x * x = y * (x * x)) (x y z : R) :
    z * x * y * x = z * (x * (y * x)) := by
  apply eq_of_add_eq_zero_c2 h2
  have h : z * x * y * x + z * (x * (y * x)) = Assoc (z * x) y x + Assoc z x (y * x) := by
    simp only [Assoc]
    have hc := add_self_c2 h2 (z * x * (y * x))
    calc z * x * y * x + z * (x * (y * x))
        = z * x * y * x + (z * x * (y * x) + z * x * (y * x)) + z * (x * (y * x)) := by
            rw [hc, add_zero]
      _ = z * x * y * x + z * x * (y * x) + (z * x * (y * x) + z * (x * (y * x))) := by abel
  rw [h, assoc_swap23 h2 hr (z * x) y x, assoc_pull_left_r h2 hl hr x z y,
      assoc_swap12 h2 hl z x (y * x), assoc_pull_right_r h2 hl hr x z y, add_self_c2 h2]

lemma moufang_mid (h2 : (2 : R) = 0)
    (hl : ∀ x y : R, x * x * y = x * (x * y))
    (hr : ∀ x y : R, y * x * x = y * (x * x)) (x y z : R) :
    x * y * (z * x) = x * (y * z * x) := by
  apply eq_of_add_eq_zero_c2 h2
  have h : x * y * (z * x) + x * (y * z * x) = Assoc x y (z * x) + x * Assoc y z x := by
    simp only [Assoc, mul_add]
    have hc := add_self_c2 h2 (x * (y * (z * x)))
    calc x * y * (z * x) + x * (y * z * x)
        = x * y * (z * x) + (x * (y * (z * x)) + x * (y * (z * x))) + x * (y * z * x) := by
            rw [hc, add_zero]
      _ = x * y * (z * x) + x * (y * (z * x)) + (x * (y * z * x) + x * (y * (z * x))) := by abel
  rw [h, assoc_pull_right_r h2 hl hr, assoc_cyc1 h2 hl hr x y z, add_self_c2 h2]

lemma assoc_sq (h2 : (2 : R) = 0)
    (hl : ∀ x y : R, x * x * y = x * (x * y))
    (hr : ∀ x y : R, y * x * x = y * (x * x)) (x y z : R) :
    Assoc (x * x) y z = Comm x (Assoc x y z) := by
  have t1 := teichmuller h2 x x y z
  rw [assoc_self_left h2 hl x (y * z), add_zero, assoc_self_left h2 hl x y, zero_mul, add_zero] at t1
  have h1 : Assoc x (x * y) z = Assoc x y z * x := by
    rw [assoc_swap12 h2 hl, assoc_pull_left_l h2 hl hr]
  rw [h1] at t1
  have h2' := congrArg (· + Assoc x y z * x) t1
  rw [add_cancel_twice_c2 h2] at h2'
  exact h2'

lemma kf_add1 (w₁ w₂ x y z : R) : Kf (w₁ + w₂) x y z = Kf w₁ x y z + Kf w₂ x y z := by
  simp only [Kf, add_mul, mul_add, assoc_add_left]; abel

lemma kf_add2 (w x₁ x₂ y z : R) : Kf w (x₁ + x₂) y z = Kf w x₁ y z + Kf w x₂ y z := by
  simp only [Kf, add_mul, mul_add, assoc_add_left]; abel

lemma kf_add3 (w x y₁ y₂ z : R) : Kf w x (y₁ + y₂) z = Kf w x y₁ z + Kf w x y₂ z := by
  simp only [Kf, add_mul, mul_add, assoc_add_mid]; abel

lemma kf_self12 (h2 : (2 : R) = 0)
    (hl : ∀ x y : R, x * x * y = x * (x * y))
    (hr : ∀ x y : R, y * x * x = y * (x * x)) (x y z : R) :
    Kf x x y z = 0 := by
  simp only [Kf, assoc_sq h2 hl hr, Comm]
  calc x * Assoc x y z + Assoc x y z * x + x * Assoc x y z + Assoc x y z * x
      = (x * Assoc x y z + x * Assoc x y z) + (Assoc x y z * x + Assoc x y z * x) := by abel
    _ = 0 := by rw [add_self_c2 h2, add_self_c2 h2, add_zero]

lemma kf_swap12 (h2 : (2 : R) = 0)
    (hl : ∀ x y : R, x * x * y = x * (x * y))
    (hr : ∀ x y : R, y * x * x = y * (x * x)) (w x y z : R) :
    Kf w x y z = Kf x w y z := by
  have h := kf_self12 h2 hl hr (w + x) y z
  rw [kf_add1, kf_add2, kf_add2, kf_self12 h2 hl hr w y z, kf_self12 h2 hl hr x y z,
      zero_add, add_zero] at h
  exact eq_of_add_eq_zero_c2 h2 h

lemma kf_self23 (h2 : (2 : R) = 0)
    (hl : ∀ x y : R, x * x * y = x * (x * y))
    (hr : ∀ x y : R, y * x * x = y * (x * x)) (w x z : R) :
    Kf w x x z = 0 := by
  simp only [Kf, assoc_self_left h2 hl x z, zero_mul, add_zero,
      assoc_pull_left_r h2 hl hr x w z, assoc_swap12 h2 hl x w z]
  exact add_self_c2 h2 _

lemma kf_swap23 (h2 : (2 : R) = 0)
    (hl : ∀ x y : R, x * x * y = x * (x * y))
    (hr : ∀ x y : R, y * x * x = y * (x * x)) (w x y z : R) :
    Kf w x y z = Kf w y x z := by
  have h := kf_self23 h2 hl hr w (x + y) z
  rw [kf_add2, kf_add3, kf_add3, kf_self23 h2 hl hr w x z, kf_self23 h2 hl hr w y z,
      zero_add, add_zero] at h
  exact eq_of_add_eq_zero_c2 h2 h

lemma kf_swap34 (h2 : (2 : R) = 0)
    (hr : ∀ x y : R, y * x * x = y * (x * x)) (w x y z : R) :
    Kf w x y z = Kf w x z y := by
  simp only [Kf, assoc_swap23 h2 hr _ y z]

lemma kf_self13 (h2 : (2 : R) = 0)
    (hl : ∀ x y : R, x * x * y = x * (x * y))
    (hr : ∀ x y : R, y * x * x = y * (x * x)) (w x z : R) :
    Kf w x w z = 0 := by
  rw [kf_swap12 h2 hl hr, kf_self23 h2 hl hr]

lemma assoc_comm (h2 : (2 : R) = 0)
    (hl : ∀ x y : R, x * x * y = x * (x * y))
    (hr : ∀ x y : R, y * x * x = y * (x * x)) (w x y z : R) :
    Assoc (Comm w x) y z = Comm x (Assoc w y z) + Comm w (Assoc x y z) := by
  have h := kf_swap12 h2 hl hr w x y z
  simp only [Kf] at h
  apply eq_of_add_eq_zero_c2 h2
  simp only [Comm, assoc_add_left, mul_add, add_mul]
  have h0 : Assoc (w * x) y z + x * Assoc w y z + Assoc x y z * w +
      (Assoc (x * w) y z + w * Assoc x y z + Assoc w y z * x) = 0 := by
    rw [h, add_self_c2 h2]
  calc
    Assoc (w * x) y z + Assoc (x * w) y z +
        (x * Assoc w y z + Assoc w y z * x + (w * Assoc x y z + Assoc x y z * w))
      = Assoc (w * x) y z + x * Assoc w y z + Assoc x y z * w +
        (Assoc (x * w) y z + w * Assoc x y z + Assoc w y z * x) := by abel
    _ = 0 := h0

lemma assoc_comm_self (h2 : (2 : R) = 0)
    (hl : ∀ x y : R, x * x * y = x * (x * y))
    (hr : ∀ x y : R, y * x * x = y * (x * x)) (x y z : R) :
    Assoc (Comm x y) x z = Assoc (x * x) y z := by
  rw [assoc_comm h2 hl hr, assoc_self_left h2 hl x z, comm_zero_right, zero_add,
      assoc_swap12 h2 hl y x z, assoc_sq h2 hl hr]

lemma kf_eq_assoc_comm (h2 : (2 : R) = 0)
    (hl : ∀ x y : R, x * x * y = x * (x * y))
    (hr : ∀ x y : R, y * x * x = y * (x * x)) (w x y z : R) :
    Kf w x y z = Assoc (Comm w x) y z + Assoc (Comm y z) w x := by
  have ht := teichmuller h2 w x y z
  have h1 : Assoc (w * x) y z = Kf w x y z + x * Assoc w y z + Assoc x y z * w := by
    simp only [Kf]
    calc Assoc (w * x) y z
        = Assoc (w * x) y z + (x * Assoc w y z + x * Assoc w y z) +
          (Assoc x y z * w + Assoc x y z * w) := by
            rw [add_self_c2 h2, add_self_c2 h2, add_zero, add_zero]
      _ = Assoc (w * x) y z + x * Assoc w y z + Assoc x y z * w +
          x * Assoc w y z + Assoc x y z * w := by abel
  have h2' : Assoc w (x * y) z = Kf w x y z + y * Assoc x w z + Assoc y w z * x := by
    have hk : Kf x y w z = Kf w x y z := by
      rw [kf_swap23 h2 hl hr x y w z, kf_swap12 h2 hl hr x w y z, kf_swap23 h2 hl hr w x y z]
    rw [assoc_swap12 h2 hl w (x * y) z, ← hk]
    simp only [Kf]
    calc Assoc (x * y) w z
        = Assoc (x * y) w z + (y * Assoc x w z + y * Assoc x w z) +
          (Assoc y w z * x + Assoc y w z * x) := by
            rw [add_self_c2 h2, add_self_c2 h2, add_zero, add_zero]
      _ = Assoc (x * y) w z + y * Assoc x w z + Assoc y w z * x +
          y * Assoc x w z + Assoc y w z * x := by abel
  have h3 : Assoc w x (y * z) = Kf w x y z + z * Assoc y w x + Assoc z w x * y := by
    have hk : Kf y z w x = Kf w x y z := by
      rw [kf_swap23 h2 hl hr y z w x, kf_swap12 h2 hl hr y w z x,
          kf_swap34 h2 hr w y z x, kf_swap23 h2 hl hr w y x z, kf_swap34 h2 hr w x y z]
    rw [assoc_swap13 h2 hl hr w x (y * z), assoc_swap23 h2 hr (y * z) x w, ← hk]
    simp only [Kf]
    calc Assoc (y * z) w x
        = Assoc (y * z) w x + (z * Assoc y w x + z * Assoc y w x) +
          (Assoc z w x * y + Assoc z w x * y) := by
            rw [add_self_c2 h2, add_self_c2 h2, add_zero, add_zero]
      _ = Assoc (y * z) w x + z * Assoc y w x + Assoc z w x * y +
          z * Assoc y w x + Assoc z w x * y := by abel
  rw [h1, h2', h3] at ht
  have h3k : Kf w x y z + Kf w x y z + Kf w x y z = Kf w x y z := by
    rw [add_self_c2 h2, zero_add]
  have hs1 : Assoc x w z = Assoc z w x := assoc_swap13 h2 hl hr x w z
  have hs2 : Assoc y w z = Assoc w y z := assoc_swap12 h2 hl y w z
  have hs3 : Assoc y w x = Assoc w x y := by rw [assoc_swap12 h2 hl, assoc_swap23 h2 hr]
  rw [hs1, hs2, hs3] at ht
  rw [assoc_comm h2 hl hr w x y z, assoc_comm h2 hl hr y z w x, hs3]
  apply eq_of_add_eq_zero_c2 h2
  simp only [Comm]
  have ht0 : Kf w x y z + x * Assoc w y z + Assoc x y z * w +
      (Kf w x y z + y * Assoc z w x + Assoc w y z * x) +
      (Kf w x y z + z * Assoc w x y + Assoc z w x * y) +
      (w * Assoc x y z + Assoc w x y * z) = 0 := by
    rw [ht, add_self_c2 h2]
  calc Kf w x y z +
        (x * Assoc w y z + Assoc w y z * x + (w * Assoc x y z + Assoc x y z * w) +
          (z * Assoc w x y + Assoc w x y * z + (y * Assoc z w x + Assoc z w x * y)))
      = (Kf w x y z + Kf w x y z + Kf w x y z) +
        (x * Assoc w y z + Assoc w y z * x + (w * Assoc x y z + Assoc x y z * w) +
          (z * Assoc w x y + Assoc w x y * z + (y * Assoc z w x + Assoc z w x * y))) := by
            rw [h3k]
    _ = Kf w x y z + x * Assoc w y z + Assoc x y z * w +
        (Kf w x y z + y * Assoc z w x + Assoc w y z * x) +
        (Kf w x y z + z * Assoc w x y + Assoc z w x * y) +
        (w * Assoc x y z + Assoc w x y * z) := by abel
    _ = 0 := ht0

lemma comm_mul_self_left (h2 : (2 : R) = 0)
    (hl : ∀ x y : R, x * x * y = x * (x * y))
    (hr : ∀ x y : R, y * x * x = y * (x * x)) (x y : R) :
    Comm x (x * y) = x * Comm x y := by
  simp only [Comm, mul_add, flex_law h2 hl hr x y]

lemma kf_sq (h2 : (2 : R) = 0)
    (hl : ∀ x y : R, x * x * y = x * (x * y))
    (hr : ∀ x y : R, y * x * x = y * (x * x)) (x y z : R) :
    Kf x y (x * x) z = 0 := by
  have h1 : Assoc (x * x) (x * y) z = Assoc (x * x) y z * x := by
    rw [← assoc_comm_self h2 hl hr x (x * y) z, comm_mul_self_left h2 hl hr,
        assoc_pull_left_l h2 hl hr x (Comm x y) z, assoc_swap12 h2 hl x (Comm x y) z,
        assoc_comm_self h2 hl hr]
  have h2' : Kf x y (x * x) z =
      Assoc (x * y) (x * x) z + y * Assoc x (x * x) z + Assoc y (x * x) z * x := rfl
  have hxsq : Assoc x (x * x) z = 0 := by
    rw [assoc_swap12 h2 hl, assoc_sq h2 hl hr, assoc_self_left h2 hl, comm_zero_right]
  rw [hxsq, mul_zero, add_zero, assoc_swap12 h2 hl (x * y) (x * x) z, h1,
      assoc_swap12 h2 hl y (x * x) z, add_self_c2 h2] at h2'
  exact h2'

lemma kf_comm_self (h2 : (2 : R) = 0)
    (hl : ∀ x y : R, x * x * y = x * (x * y))
    (hr : ∀ x y : R, y * x * x = y * (x * x)) (x y z : R) :
    Kf x y (Comm x y) z = 0 := by
  have h := kf_sq h2 hl hr (x + y) y z
  have hsq : (x + y) * (x + y) = x * x + y * y + Comm x y := by
    simp only [mul_add, add_mul, Comm]; abel
  rw [kf_add1, kf_self12 h2 hl hr y ((x + y) * (x + y)) z, add_zero, hsq, kf_add3, kf_add3,
      kf_sq h2 hl hr x y z] at h
  have hy : Kf x y (y * y) z = 0 := by
    rw [kf_swap12 h2 hl hr, kf_sq h2 hl hr y x z]
  rw [hy, zero_add, zero_add] at h
  exact h

lemma comm_assoc_self (h2 : (2 : R) = 0)
    (hl : ∀ x y : R, x * x * y = x * (x * y))
    (hr : ∀ x y : R, y * x * x = y * (x * x)) (x y z : R) :
    Comm (Comm x y) (Assoc x y z) = 0 := by
  have h1 : Kf x y (Comm x y) z = 0 := kf_comm_self h2 hl hr x y z
  rw [kf_eq_assoc_comm h2 hl hr, assoc_self_left h2 hl (Comm x y) z, zero_add,
      assoc_comm h2 hl hr] at h1
  have h2' : Assoc (Comm x y) x y = 0 := by
    rw [assoc_comm_self h2 hl hr, assoc_self_right h2 hr y (x * x)]
  rw [h2', comm_zero_right, zero_add, assoc_cyc1 h2 hl hr z x y] at h1
  exact h1

lemma assoc_comm_sq_eq (h2 : (2 : R) = 0)
    (hl : ∀ x y : R, x * x * y = x * (x * y))
    (hr : ∀ x y : R, y * x * x = y * (x * x)) (x y r s : R) :
    Assoc (Comm x y * Comm x y) r s = Comm (Comm x y) (Kf x y r s) := by
  rw [assoc_sq h2 hl hr]
  have hk : Assoc (Comm x y) r s = Kf x y r s + Assoc (Comm r s) x y := by
    have h := kf_eq_assoc_comm h2 hl hr x y r s
    calc Assoc (Comm x y) r s
        = Assoc (Comm x y) r s + (Assoc (Comm r s) x y + Assoc (Comm r s) x y) := by
            rw [add_self_c2 h2, add_zero]
      _ = (Assoc (Comm x y) r s + Assoc (Comm r s) x y) + Assoc (Comm r s) x y := by abel
      _ = Kf x y r s + Assoc (Comm r s) x y := by rw [← h]
  rw [hk, comm_add_right, assoc_cyc1 h2 hl hr (Comm r s) x y,
      comm_assoc_self h2 hl hr, add_zero]

lemma assoc_comm_sq_left (h2 : (2 : R) = 0)
    (hl : ∀ x y : R, x * x * y = x * (x * y))
    (hr : ∀ x y : R, y * x * x = y * (x * x)) (x y z : R) :
    Assoc (Comm x y * Comm x y) x z = 0 := by
  rw [assoc_comm_sq_eq h2 hl hr, kf_self13 h2 hl hr, comm_zero_right]

lemma assoc_comm_sq_right (h2 : (2 : R) = 0)
    (hl : ∀ x y : R, x * x * y = x * (x * y))
    (hr : ∀ x y : R, y * x * x = y * (x * x)) (x y z : R) :
    Assoc (Comm x y * Comm x y) y z = 0 := by
  rw [comm_symm x y]
  exact assoc_comm_sq_left h2 hl hr y x z

lemma assoc_mul_right_of_zero_assoc (h2 : (2 : R) = 0)
    (hl : ∀ x y : R, x * x * y = x * (x * y))
    (hr : ∀ x y : R, y * x * x = y * (x * x))
    {a x : R} (hax : ∀ w : R, Assoc a x w = 0) (r s : R) :
    Assoc a (r * x) s = x * Assoc a r s := by
  have h1 : x * Assoc a r s = Assoc (x * a) r s + Assoc x r s * a := by
    have hk1 : Kf a x r s = Assoc (a * x) r s + x * Assoc a r s + Assoc x r s * a := rfl
    have hk2 : Kf a x r s = Assoc (Comm a x) r s + Assoc (Comm r s) a x :=
      kf_eq_assoc_comm h2 hl hr a x r s
    have hz : Assoc (Comm r s) a x = 0 := by
      rw [assoc_cyc1 h2 hl hr]; exact hax (Comm r s)
    rw [hz, add_zero, Comm, assoc_add_left] at hk2
    have heq := hk1.symm.trans hk2
    apply eq_of_add_eq_zero_c2 h2
    have hc := add_self_c2 h2 (Assoc (a * x) r s)
    calc x * Assoc a r s + (Assoc (x * a) r s + Assoc x r s * a)
        = (Assoc (a * x) r s + Assoc (a * x) r s) +
          (x * Assoc a r s + (Assoc (x * a) r s + Assoc x r s * a)) := by rw [hc, zero_add]
      _ = (Assoc (a * x) r s + x * Assoc a r s + Assoc x r s * a) +
          (Assoc (a * x) r s + Assoc (x * a) r s) := by abel
      _ = 0 := by rw [heq, add_self_c2 h2]
  have ht := teichmuller h2 s r x a
  have hz1 : Assoc (s * r) x a = 0 := by
    rw [assoc_swap13 h2 hl hr]; exact hax (s * r)
  have hz2 : Assoc r x a = 0 := by
    rw [assoc_swap13 h2 hl hr]; exact hax r
  rw [hz1, zero_add, hz2, mul_zero, zero_add] at ht
  have hs1 : Assoc s (r * x) a = Assoc a (r * x) s := assoc_swap13 h2 hl hr s (r * x) a
  have hs2 : Assoc s r (x * a) = Assoc (x * a) r s := assoc_swap13 h2 hl hr s r (x * a)
  have hs3 : Assoc s r x = Assoc x r s := assoc_swap13 h2 hl hr s r x
  rw [hs1, hs2, hs3] at ht
  rw [h1]
  have hfinal := congrArg (· + Assoc (x * a) r s) ht
  rw [add_cancel_twice_c2 h2] at hfinal
  rw [hfinal, add_comm]

lemma comm_mul_assoc_eq_zero (h2 : (2 : R) = 0)
    (hl : ∀ x y : R, x * x * y = x * (x * y))
    (hr : ∀ x y : R, y * x * x = y * (x * x))
    {a x y : R} (hax : ∀ w : R, Assoc a x w = 0) (hay : ∀ w : R, Assoc a y w = 0)
    (r s : R) :
    Comm x y * Assoc a r s = 0 := by
  have hcomm : ∀ u : R, Comm x y * u = x * (y * u) + y * (x * u) := by
    intro u
    simp only [Comm, add_mul]
    rw [mul_assoc_eq_add h2 x y u, mul_assoc_eq_add h2 y x u, assoc_swap12 h2 hl y x u]
    calc x * (y * u) + Assoc x y u + (y * (x * u) + Assoc x y u)
        = (Assoc x y u + Assoc x y u) + (x * (y * u) + y * (x * u)) := by abel
      _ = x * (y * u) + y * (x * u) := by rw [add_self_c2 h2, zero_add]
  rw [hcomm]
  have h1 : x * (y * Assoc a r s) = Assoc a (r * x) (s * y) := by
    have hy : y * Assoc a r s = Assoc a r (s * y) := by
      rw [assoc_swap23 h2 hr a r s, assoc_swap23 h2 hr a r (s * y)]
      exact (assoc_mul_right_of_zero_assoc h2 hl hr hay s r).symm
    rw [hy]
    exact (assoc_mul_right_of_zero_assoc h2 hl hr hax r (s * y)).symm
  have h2' : y * (x * Assoc a r s) = Assoc a (r * x) (s * y) := by
    have hx : x * Assoc a r s = Assoc a (r * x) s :=
      (assoc_mul_right_of_zero_assoc h2 hl hr hax r s).symm
    rw [hx, assoc_swap23 h2 hr a (r * x) s, assoc_swap23 h2 hr a (r * x) (s * y)]
    exact (assoc_mul_right_of_zero_assoc h2 hl hr hay s (r * x)).symm
  rw [h1, h2', add_self_c2 h2]

/-! ### Part 2: Alternative division ring inverses and `N(R) = Z(R)` -/

structure AltDivC2 (R : Type u) [NonAssocRing R] : Prop where
  one_ne_zero : (1 : R) ≠ 0
  left_alt : ∀ x y : R, x * x * y = x * (x * y)
  right_alt : ∀ x y : R, y * x * x = y * (x * x)
  div_uniq : ∀ a b : R, a ≠ 0 → (∃! x : R, a * x = b) ∧ ∃! y : R, y * a = b
  char_two : (2 : R) = 0

def IsNuc (n : R) : Prop := ∀ x y : R, Assoc n x y = 0

lemma isNuc_zero : IsNuc (0 : R) := fun _ _ => assoc_zero_left _ _

lemma isNuc_add {m n : R} (hm : IsNuc m) (hn : IsNuc n) : IsNuc (m + n) := by
  intro x y; rw [assoc_add_left, hm, hn, add_zero]

structure SubAlgQ (R : Type u) [NonAssocRing R] where
  carrier : Set R
  one_mem : (1 : R) ∈ carrier
  add_mem : ∀ {p q}, p ∈ carrier → q ∈ carrier → p + q ∈ carrier
  mul_mem : ∀ {p q}, p ∈ carrier → q ∈ carrier → p * q ∈ carrier
  nuc_mul_mem : ∀ {c p}, IsNuc c → p ∈ carrier → c * p ∈ carrier

lemma SubAlgQ.zero_mem (Q : SubAlgQ R) : (0 : R) ∈ Q.carrier := by
  have h := Q.nuc_mul_mem isNuc_zero Q.one_mem
  rw [zero_mul] at h; exact h

lemma SubAlgQ.nuc_mem (Q : SubAlgQ R) {c : R} (hc : IsNuc c) : c ∈ Q.carrier := by
  have h := Q.nuc_mul_mem hc Q.one_mem
  rw [mul_one] at h; exact h

section WithDiv

variable (D : AltDivC2 R)
include D

lemma mul_left_cancel_D {a x y : R} (ha : a ≠ 0) (h : a * x = a * y) : x = y := by
  obtain ⟨⟨_, _, huniq⟩, _⟩ := D.div_uniq a (a * y) ha
  exact (huniq x h).trans (huniq y rfl).symm

lemma mul_right_cancel_D {a x y : R} (ha : a ≠ 0) (h : x * a = y * a) : x = y := by
  obtain ⟨_, ⟨_, _, huniq⟩⟩ := D.div_uniq a (y * a) ha
  exact (huniq x h).trans (huniq y rfl).symm

lemma mul_eq_zero_D {a b : R} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · exact Or.inr (mul_left_cancel_D D ha (by rw [h, mul_zero]))

lemma mul_ne_zero_D {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases mul_eq_zero_D D h with rfl | rfl <;> contradiction

noncomputable def dinv (a : R) : R :=
  if ha : a = 0 then 0 else Classical.choose (D.div_uniq a 1 ha).1

lemma mul_dinv_D {a : R} (ha : a ≠ 0) : a * dinv D a = 1 := by
  simp only [dinv, dif_neg ha]
  exact (Classical.choose_spec (D.div_uniq a 1 ha).1).1

lemma dinv_mul_D {a : R} (ha : a ≠ 0) : dinv D a * a = 1 := by
  apply mul_left_cancel_D D ha
  rw [mul_one, ← flex_law D.char_two D.left_alt D.right_alt a (dinv D a), mul_dinv_D D ha, one_mul]

lemma dinv_ne_zero_D {a : R} (ha : a ≠ 0) : dinv D a ≠ 0 := by
  intro h
  have h1 := mul_dinv_D D ha
  rw [h, mul_zero] at h1
  exact D.one_ne_zero h1.symm

lemma dinv_mul_cancel_left_D {a : R} (ha : a ≠ 0) (x : R) :
    dinv D a * (a * x) = x := by
  apply mul_left_cancel_D D ha
  rw [← moufang_left D.char_two D.left_alt D.right_alt a (dinv D a) x, mul_dinv_D D ha, one_mul]

lemma mul_dinv_cancel_left_D {a : R} (ha : a ≠ 0) (x : R) :
    a * (dinv D a * x) = x := by
  apply mul_left_cancel_D D (dinv_ne_zero_D D ha)
  rw [dinv_mul_cancel_left_D D ha]

lemma mul_dinv_cancel_right_D {a : R} (ha : a ≠ 0) (x : R) :
    x * a * dinv D a = x := by
  apply mul_right_cancel_D D ha
  rw [moufang_right D.char_two D.left_alt D.right_alt a (dinv D a) x, dinv_mul_D D ha, mul_one]

lemma dinv_mul_cancel_right_D {a : R} (ha : a ≠ 0) (x : R) :
    x * dinv D a * a = x := by
  apply mul_right_cancel_D D (dinv_ne_zero_D D ha)
  rw [mul_dinv_cancel_right_D D ha]

lemma dinv_dinv_D {a : R} (ha : a ≠ 0) : dinv D (dinv D a) = a := by
  apply mul_left_cancel_D D (dinv_ne_zero_D D ha)
  rw [mul_dinv_D D (dinv_ne_zero_D D ha), dinv_mul_D D ha]

lemma dinv_mul_eq_D {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    dinv D (a * b) = dinv D b * dinv D a := by
  set w := dinv D (a * b)
  have h1 : a * (b * w * a) = a := by
    rw [← moufang_mid D.char_two D.left_alt D.right_alt a b w,
        mul_dinv_cancel_left_D D (mul_ne_zero_D D ha hb) a]
  have h2 : b * w * a = 1 := mul_left_cancel_D D ha (by rw [h1, mul_one])
  have h3 : b * w = dinv D a := by
    rw [← mul_dinv_cancel_right_D D ha (b * w), h2, one_mul]
  rw [← dinv_mul_cancel_left_D D hb w, h3]

lemma isNuc_assoc_left {n : R} (hn : IsNuc n) (x y : R) : n * x * y = n * (x * y) :=
  eq_of_add_eq_zero_c2 D.char_two (hn x y)

lemma isNuc_assoc_mid {n : R} (hn : IsNuc n) (x y : R) : x * n * y = x * (n * y) :=
  eq_of_add_eq_zero_c2 D.char_two (by
    change Assoc x n y = 0
    rw [assoc_swap12 D.char_two D.left_alt]; exact hn x y)

lemma isNuc_assoc_right {n : R} (hn : IsNuc n) (x y : R) : x * y * n = x * (y * n) :=
  eq_of_add_eq_zero_c2 D.char_two (by
    change Assoc x y n = 0
    rw [assoc_swap13 D.char_two D.left_alt D.right_alt]; exact hn y x)

lemma isNuc_one : IsNuc (1 : R) := fun _ _ => assoc_one_left D.char_two _ _

lemma assoc_mul_nuc_left {n : R} (hn : IsNuc n) (x y z : R) :
    Assoc (n * x) y z = n * Assoc x y z := by
  have ht := teichmuller D.char_two n x y z
  rw [hn (x * y) z, hn x (y * z), hn x y, add_zero, add_zero, zero_mul, add_zero] at ht
  exact ht

lemma assoc_mul_nuc_right {n : R} (hn : IsNuc n) (x y z : R) :
    Assoc (x * n) y z = n * Assoc x y z := by
  have ht := teichmuller D.char_two x n y z
  have h1 : Assoc x n (y * z) = 0 := by rw [assoc_swap12 D.char_two D.left_alt]; exact hn x (y * z)
  have h2 : Assoc x n y = 0 := by rw [assoc_swap12 D.char_two D.left_alt]; exact hn x y
  rw [h1, h2, hn y z, mul_zero, zero_mul, add_zero, add_zero] at ht
  have heq := eq_of_add_eq_zero_c2 D.char_two ht
  rw [heq, assoc_swap12 D.char_two D.left_alt, assoc_mul_nuc_left D hn y x z,
      assoc_swap12 D.char_two D.left_alt]

lemma isNuc_mul {m n : R} (hm : IsNuc m) (hn : IsNuc n) : IsNuc (m * n) := by
  intro x y; rw [assoc_mul_nuc_left D hm, hn, mul_zero]

lemma isNuc_dinv {n : R} (hn : IsNuc n) (hn0 : n ≠ 0) : IsNuc (dinv D n) := by
  intro x y
  apply mul_left_cancel_D D hn0
  rw [mul_zero, ← assoc_mul_nuc_left D hn, mul_dinv_D D hn0, assoc_one_left D.char_two]

lemma isNuc_comm (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) {n : R} (hn : IsNuc n) (x : R) :
    n * x = x * n := by
  have hcomm_nuc : ∀ u : R, IsNuc (Comm n u) := by
    intro u y z
    rw [Comm, assoc_add_left, assoc_mul_nuc_left D hn, assoc_mul_nuc_right D hn,
        add_self_c2 D.char_two]
  have hderiv : ∀ u v : R, Comm n (u * v) = Comm n u * v + u * Comm n v := by
    intro u v
    simp only [Comm, mul_add, add_mul]
    rw [← isNuc_assoc_left D hn u v, isNuc_assoc_right D hn u v, isNuc_assoc_mid D hn u v]
    calc n * u * v + u * (v * n)
        = n * u * v + (u * (n * v) + u * (n * v)) + u * (v * n) := by
            rw [add_self_c2 D.char_two, add_zero]
      _ = n * u * v + u * (n * v) + (u * (n * v) + u * (v * n)) := by abel
  have hnotnuc_comm : ∀ u : R, ¬ IsNuc u → Comm n u = 0 := by
    intro u hu
    by_contra hcu
    apply hu
    intro v z
    have h0 : Assoc (Comm n (u * v)) u z = 0 := hcomm_nuc (u * v) u z
    rw [hderiv u v, assoc_add_left, assoc_mul_nuc_left D (hcomm_nuc u) v u z,
        assoc_mul_nuc_right D (hcomm_nuc v) u u z,
        assoc_self_left D.char_two D.left_alt, mul_zero, add_zero] at h0
    rcases mul_eq_zero_D D h0 with hc | ha
    · exact (hcu hc).elim
    · rw [assoc_swap12 D.char_two D.left_alt]; exact ha
  have hex : ∃ w : R, ¬ IsNuc w := by
    by_contra hall
    push_neg at hall
    exact hnon fun a b c => hall a b c
  obtain ⟨w, hw⟩ := hex
  apply eq_of_add_eq_zero_c2 D.char_two
  change Comm n x = 0
  by_cases hx : IsNuc x
  · have hxw : ¬ IsNuc (x + w) := by
      intro hsum
      apply hw
      have heq : w = (x + w) + x := by rw [add_comm x w, add_cancel_twice_c2 D.char_two]
      rw [heq]; exact isNuc_add hsum hx
    have h1 := hnotnuc_comm (x + w) hxw
    rw [comm_add_right, hnotnuc_comm w hw, add_zero] at h1
    exact h1
  · exact hnotnuc_comm x hx

/-! ### Part 3: `[x, y]^2 ∈ N(R)`, Quadraticity, Trace `tr`, and Norm `nrm` -/

lemma comm_sq_isNuc (x y : R) : IsNuc (Comm x y * Comm x y) := by
  by_cases hxy : Comm x y = 0
  · rw [hxy, mul_zero]; exact isNuc_zero
  · intro r s
    have h := comm_mul_assoc_eq_zero D.char_two D.left_alt D.right_alt
      (assoc_comm_sq_left D.char_two D.left_alt D.right_alt x y)
      (assoc_comm_sq_right D.char_two D.left_alt D.right_alt x y) r s
    rcases mul_eq_zero_D D h with hc | ha
    · exact (hxy hc).elim
    · exact ha

lemma exists_quadratic (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x : R) :
    ∃ t n : R, IsNuc t ∧ IsNuc n ∧ x * x + t * x + n = 0 := by
  by_cases hcomm : ∀ y : R, Comm x y = 0
  · refine ⟨0, x * x, isNuc_zero, ?_, ?_⟩
    · intro y z
      rw [← assoc_comm_self D.char_two D.left_alt D.right_alt x y z, hcomm y, assoc_zero_left]
    · rw [zero_mul, add_zero, add_self_c2 D.char_two]
  · push_neg at hcomm
    obtain ⟨y, hv0⟩ := hcomm
    set v := Comm x y with hv_def
    have hv2_nuc : IsNuc (v * v) := comm_sq_isNuc D x y
    have hv2_ne : v * v ≠ 0 := mul_ne_zero_D D hv0 hv0
    have hxv_comm : x * v = Comm x (x * y) :=
      (comm_mul_self_left D.char_two D.left_alt D.right_alt x y).symm
    have hxv2_nuc : IsNuc (x * v * (x * v)) := by
      rw [hxv_comm]; exact comm_sq_isNuc D x (x * y)
    have hx1v_comm : (x + 1) * v = Comm x ((x + 1) * y) := by
      rw [add_mul, one_mul, add_mul, one_mul, comm_add_right, ← hxv_comm]
    have hx1v2_nuc : IsNuc (((x + 1) * v) * ((x + 1) * v)) := by
      rw [hx1v_comm]; exact comm_sq_isNuc D x ((x + 1) * y)
    have hcv_eq : Comm x v * v = ((x + 1) * v) * ((x + 1) * v) + x * v * (x * v) + v * v := by
      have hexp : ((x + 1) * v) * ((x + 1) * v) =
          x * v * (x * v) + v * v + (x * v * v + v * (x * v)) := by
        rw [add_mul, one_mul, mul_add, add_mul, add_mul]; abel
      rw [hexp]
      have hmid : x * v * v + v * (x * v) = Comm x v * v := by
        rw [Comm, add_mul, flex_law D.char_two D.left_alt D.right_alt v x]
      rw [hmid]
      calc Comm x v * v
          = (x * v * (x * v) + x * v * (x * v)) + (v * v + v * v) + Comm x v * v := by
              rw [add_self_c2 D.char_two, add_self_c2 D.char_two, zero_add, zero_add]
        _ = x * v * (x * v) + v * v + Comm x v * v + x * v * (x * v) + v * v := by abel
    have hcv_nuc : IsNuc (Comm x v * v) := by
      rw [hcv_eq]; exact isNuc_add (isNuc_add hx1v2_nuc hxv2_nuc) hv2_nuc
    set t := Comm x v * v * dinv D (v * v) with ht_def
    have ht_nuc : IsNuc t := isNuc_mul D hcv_nuc (isNuc_dinv D hv2_nuc hv2_ne)
    have htv : Comm x v = t * v := by
      apply mul_right_cancel_D D hv0
      rw [isNuc_assoc_left D ht_nuc v v, ht_def, dinv_mul_cancel_right_D D hv2_ne]
    have hvx : v * x = (x + t) * v := by
      rw [add_mul]
      have h1 : x * v + v * x = t * v := htv
      calc v * x = (x * v + x * v) + v * x := by rw [add_self_c2 D.char_two, zero_add]
        _ = x * v + (x * v + v * x) := by abel
        _ = x * v + t * v := by rw [h1]
    have hxv_sq : x * v * (x * v) = (x * x + t * x) * (v * v) := by
      have h1 : x * v * (x * v) = x * (v * x * v) := by
        have hm := moufang_left D.char_two D.left_alt D.right_alt x v v
        rw [← flex_law D.char_two D.left_alt D.right_alt v x] at hm
        have ha : Assoc (x * v) x v = 0 := by
          rw [assoc_pull_left_l D.char_two D.left_alt D.right_alt x v v,
              assoc_self_right D.char_two D.right_alt v x, zero_mul]
        exact (eq_of_add_eq_zero_c2 D.char_two ha).symm.trans hm
      rw [h1, hvx, add_mul, add_mul, D.right_alt v x, isNuc_assoc_left D ht_nuc v v,
          ← add_mul, ← isNuc_assoc_right D hv2_nuc x (x + t), mul_add,
          isNuc_comm D hnon ht_nuc x]
    set n := x * v * (x * v) * dinv D (v * v) with hn_def
    have hn_nuc : IsNuc n := isNuc_mul D hxv2_nuc (isNuc_dinv D hv2_nuc hv2_ne)
    refine ⟨t, n, ht_nuc, hn_nuc, ?_⟩
    have hEq : x * x + t * x = n := by
      apply mul_right_cancel_D D hv2_ne
      rw [← hxv_sq, hn_def, dinv_mul_cancel_right_D D hv2_ne]
    rw [hEq, add_self_c2 D.char_two]

noncomputable def tr (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x : R) : R :=
  if hx : IsNuc x then 0 else Classical.choose (exists_quadratic D hnon x)

noncomputable def nrm (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x : R) : R :=
  if hx : IsNuc x then x * x else Classical.choose (Classical.choose_spec (exists_quadratic D hnon x))

lemma tr_isNuc (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x : R) : IsNuc (tr D hnon x) := by
  unfold tr
  split_ifs with hx
  · exact isNuc_zero
  · exact (Classical.choose_spec (Classical.choose_spec (exists_quadratic D hnon x))).1

lemma nrm_isNuc (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x : R) : IsNuc (nrm D hnon x) := by
  unfold nrm
  split_ifs with hx
  · exact isNuc_mul D hx hx
  · exact (Classical.choose_spec (Classical.choose_spec (exists_quadratic D hnon x))).2.1

lemma quad_eq (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x : R) :
    x * x + tr D hnon x * x + nrm D hnon x = 0 := by
  unfold tr nrm
  split_ifs with hx
  · rw [zero_mul, add_zero, add_self_c2 D.char_two]
  · exact (Classical.choose_spec (Classical.choose_spec (exists_quadratic D hnon x))).2.2

lemma sq_eq_tr_add_nrm (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x : R) :
    x * x = tr D hnon x * x + nrm D hnon x :=
  eq_of_add_eq_zero_c2 D.char_two (by rw [← add_assoc]; exact quad_eq D hnon x)

lemma tr_of_isNuc (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) {c : R} (hc : IsNuc c) :
    tr D hnon c = 0 := by simp [tr, hc]

lemma nrm_of_isNuc (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) {c : R} (hc : IsNuc c) :
    nrm D hnon c = c * c := by simp [nrm, hc]

lemma tr_nrm_unique (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) {x t n : R}
    (hx : ¬ IsNuc x) (ht : IsNuc t) (hn : IsNuc n) (heq : x * x + t * x + n = 0) :
    t = tr D hnon x ∧ n = nrm D hnon x := by
  have h1 : t * x + n = tr D hnon x * x + nrm D hnon x := by
    have ha := eq_of_add_eq_zero_c2 D.char_two (by rw [← add_assoc]; exact heq)
    exact ha.symm.trans (sq_eq_tr_add_nrm D hnon x)
  have h2 : (t + tr D hnon x) * x = n + nrm D hnon x := by
    rw [add_mul]
    apply eq_of_add_eq_zero_c2 D.char_two
    calc t * x + tr D hnon x * x + (n + nrm D hnon x)
        = (t * x + n) + (tr D hnon x * x + nrm D hnon x) := by abel
      _ = 0 := by rw [h1, add_self_c2 D.char_two]
  have ht_eq : t = tr D hnon x := by
    apply eq_of_add_eq_zero_c2 D.char_two
    by_contra hne
    have hxn : IsNuc x := by
      have hx_eq : x = dinv D (t + tr D hnon x) * (n + nrm D hnon x) := by
        rw [← h2, dinv_mul_cancel_left_D D hne]
      rw [hx_eq]
      exact isNuc_mul D (isNuc_dinv D (isNuc_add ht (tr_isNuc D hnon x)) hne)
        (isNuc_add hn (nrm_isNuc D hnon x))
    exact hx hxn
  refine ⟨ht_eq, ?_⟩
  rw [ht_eq, add_self_c2 D.char_two, zero_mul] at h2
  exact eq_of_add_eq_zero_c2 D.char_two h2.symm

lemma mul_nuc_sq (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) {c : R} (hc : IsNuc c) (x : R) :
    (c * x) * (c * x) = c * c * (x * x) := by
  calc (c * x) * (c * x) = c * (x * (c * x)) := isNuc_assoc_left D hc _ _
    _ = c * (x * c * x) := by rw [isNuc_assoc_mid D hc]
    _ = c * (c * x * x) := by rw [← isNuc_comm D hnon hc x]
    _ = c * (c * (x * x)) := by rw [isNuc_assoc_left D hc]
    _ = c * c * (x * x) := (isNuc_assoc_left D hc _ _).symm

lemma tr_mul_nuc (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) {c : R} (hc : IsNuc c) (x : R) :
    tr D hnon (c * x) = c * tr D hnon x := by
  by_cases hc0 : c = 0
  · subst hc0; rw [zero_mul, zero_mul, tr_of_isNuc D hnon isNuc_zero]
  by_cases hx : IsNuc x
  · rw [tr_of_isNuc D hnon (isNuc_mul D hc hx), tr_of_isNuc D hnon hx, mul_zero]
  · have hcx : ¬ IsNuc (c * x) := by
      intro h; apply hx
      rw [← dinv_mul_cancel_left_D D hc0 x]
      exact isNuc_mul D (isNuc_dinv D hc hc0) h
    have hsq : (c * x) * (c * x) + (c * tr D hnon x) * (c * x) + c * c * nrm D hnon x = 0 := by
      have h1 : (c * x) * (c * x) = c * c * (x * x) := mul_nuc_sq D hnon hc x
      have h2 : (c * tr D hnon x) * (c * x) = c * c * (tr D hnon x * x) := by
        calc (c * tr D hnon x) * (c * x)
            = c * (tr D hnon x * (c * x)) := isNuc_assoc_left D hc _ _
          _ = c * (tr D hnon x * c * x) := by rw [isNuc_assoc_left D (tr_isNuc D hnon x)]
          _ = c * (c * tr D hnon x * x) := by rw [isNuc_comm D hnon (tr_isNuc D hnon x) c]
          _ = c * (c * (tr D hnon x * x)) := by rw [isNuc_assoc_left D hc]
          _ = c * c * (tr D hnon x * x) := (isNuc_assoc_left D hc _ _).symm
      rw [h1, h2, ← mul_add, ← mul_add, quad_eq D hnon x, mul_zero]
    exact (tr_nrm_unique D hnon hcx (isNuc_mul D hc (tr_isNuc D hnon x))
      (isNuc_mul D (isNuc_mul D hc hc) (nrm_isNuc D hnon x)) hsq).1.symm

lemma nrm_mul_nuc (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) {c : R} (hc : IsNuc c) (x : R) :
    nrm D hnon (c * x) = c * c * nrm D hnon x := by
  by_cases hc0 : c = 0
  · subst hc0; rw [zero_mul, zero_mul, zero_mul, nrm_of_isNuc D hnon isNuc_zero, mul_zero]
  by_cases hx : IsNuc x
  · rw [nrm_of_isNuc D hnon (isNuc_mul D hc hx), nrm_of_isNuc D hnon hx]
    exact mul_nuc_sq D hnon hc x
  · have hcx : ¬ IsNuc (c * x) := by
      intro h; apply hx
      rw [← dinv_mul_cancel_left_D D hc0 x]
      exact isNuc_mul D (isNuc_dinv D hc hc0) h
    have hsq : (c * x) * (c * x) + (c * tr D hnon x) * (c * x) + c * c * nrm D hnon x = 0 := by
      have h1 : (c * x) * (c * x) = c * c * (x * x) := mul_nuc_sq D hnon hc x
      have h2 : (c * tr D hnon x) * (c * x) = c * c * (tr D hnon x * x) := by
        calc (c * tr D hnon x) * (c * x)
            = c * (tr D hnon x * (c * x)) := isNuc_assoc_left D hc _ _
          _ = c * (tr D hnon x * c * x) := by rw [isNuc_assoc_left D (tr_isNuc D hnon x)]
          _ = c * (c * tr D hnon x * x) := by rw [isNuc_comm D hnon (tr_isNuc D hnon x) c]
          _ = c * (c * (tr D hnon x * x)) := by rw [isNuc_assoc_left D hc]
          _ = c * c * (tr D hnon x * x) := (isNuc_assoc_left D hc _ _).symm
      rw [h1, h2, ← mul_add, ← mul_add, quad_eq D hnon x, mul_zero]
    exact (tr_nrm_unique D hnon hcx (isNuc_mul D hc (tr_isNuc D hnon x))
      (isNuc_mul D (isNuc_mul D hc hc) (nrm_isNuc D hnon x)) hsq).2.symm

lemma tr_add_nuc (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x : R) {c : R} (hc : IsNuc c) :
    tr D hnon (x + c) = tr D hnon x := by
  by_cases hx : IsNuc x
  · rw [tr_of_isNuc D hnon (isNuc_add hx hc), tr_of_isNuc D hnon hx]
  · have hxc : ¬ IsNuc (x + c) := by
      intro h; apply hx
      rw [← add_cancel_twice_c2 D.char_two x c]
      exact isNuc_add h hc
    have hsq : (x + c) * (x + c) + tr D hnon x * (x + c) +
        (nrm D hnon x + tr D hnon x * c + c * c) = 0 := by
      have hxc_sq : (x + c) * (x + c) = x * x + c * c := by
        rw [mul_add, add_mul, add_mul, isNuc_comm D hnon hc x]
        calc x * x + x * c + (x * c + c * c)
            = x * x + (x * c + x * c) + c * c := by abel
          _ = x * x + c * c := by rw [add_self_c2 D.char_two, add_zero]
      rw [hxc_sq, mul_add]
      calc x * x + c * c + (tr D hnon x * x + tr D hnon x * c) +
            (nrm D hnon x + tr D hnon x * c + c * c)
          = (x * x + tr D hnon x * x + nrm D hnon x) +
            (tr D hnon x * c + tr D hnon x * c) + (c * c + c * c) := by abel
        _ = 0 := by simp [quad_eq D hnon x, add_self_c2 D.char_two]
    exact (tr_nrm_unique D hnon hxc (tr_isNuc D hnon x)
      (isNuc_add (isNuc_add (nrm_isNuc D hnon x) (isNuc_mul D (tr_isNuc D hnon x) hc))
        (isNuc_mul D hc hc)) hsq).1.symm

lemma assoc_sq_eq_tr (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x y z : R) :
    Assoc (x * x) y z = tr D hnon x * Assoc x y z := by
  rw [sq_eq_tr_add_nrm D hnon x, assoc_add_left, assoc_mul_nuc_left D (tr_isNuc D hnon x),
      nrm_isNuc D hnon x y z, add_zero]

lemma tr_add (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x y : R) :
    tr D hnon (x + y) = tr D hnon x + tr D hnon y := by
  by_cases hx : IsNuc x
  · rw [add_comm x y, tr_add_nuc D hnon y hx, tr_of_isNuc D hnon hx, zero_add]
  by_cases hy : IsNuc y
  · rw [tr_add_nuc D hnon x hy, tr_of_isNuc D hnon hy, add_zero]
  by_cases hy_dep : ∃ α β : R, IsNuc α ∧ IsNuc β ∧ y = α * x + β
  · obtain ⟨α, β, hα, hβ, rfl⟩ := hy_dep
    rw [← add_assoc, tr_add_nuc D hnon _ hβ, tr_add_nuc D hnon _ hβ]
    have h1 : x + α * x = (1 + α) * x := by rw [add_mul, one_mul]
    rw [h1, tr_mul_nuc D hnon (isNuc_add (isNuc_one D) hα),
        tr_mul_nuc D hnon hα, add_mul, one_mul]
  have hlin : ∀ α β γ : R, IsNuc α → IsNuc β → IsNuc γ → α * x + β * y + γ = 0 →
      α = 0 ∧ β = 0 ∧ γ = 0 := by
    intro α β γ hα hβ hγ hsum
    by_cases hβ0 : β = 0
    · subst hβ0
      rw [zero_mul, add_zero] at hsum
      by_cases hα0 : α = 0
      · subst hα0; rw [zero_mul, zero_add] at hsum; exact ⟨rfl, rfl, hsum⟩
      · exfalso; apply hx
        have h1 : x = dinv D α * γ := by
          rw [← dinv_mul_cancel_left_D D hα0 x, eq_of_add_eq_zero_c2 D.char_two hsum]
        rw [h1]; exact isNuc_mul D (isNuc_dinv D hα hα0) hγ
    · exfalso; apply hy_dep
      refine ⟨dinv D β * α, dinv D β * γ, isNuc_mul D (isNuc_dinv D hβ hβ0) hα,
        isNuc_mul D (isNuc_dinv D hβ hβ0) hγ, ?_⟩
      have h1 : β * y = α * x + γ := by
        apply eq_of_add_eq_zero_c2 D.char_two
        calc β * y + (α * x + γ) = α * x + β * y + γ := by abel
          _ = 0 := hsum
      rw [← dinv_mul_cancel_left_D D hβ0 y, h1, mul_add,
          isNuc_assoc_left D (isNuc_dinv D hβ hβ0) α x]
  have hcomm_eq : Comm x y =
      (tr D hnon (x + y) + tr D hnon x) * x + (tr D hnon (x + y) + tr D hnon y) * y +
      (nrm D hnon (x + y) + nrm D hnon x + nrm D hnon y) := by
    have h1 : (x + y) * (x + y) = x * x + y * y + Comm x y := by
      simp only [mul_add, add_mul, Comm]; abel
    have h2 := sq_eq_tr_add_nrm D hnon (x + y)
    rw [h1, sq_eq_tr_add_nrm D hnon x, sq_eq_tr_add_nrm D hnon y, mul_add] at h2
    apply eq_of_add_eq_zero_c2 D.char_two
    simp only [add_mul]
    have h0 : tr D hnon x * x + nrm D hnon x + (tr D hnon y * y + nrm D hnon y) + Comm x y +
        (tr D hnon (x + y) * x + tr D hnon (x + y) * y + nrm D hnon (x + y)) = 0 := by
      rw [h2, add_self_c2 D.char_two]
    calc Comm x y + (tr D hnon (x + y) * x + tr D hnon x * x +
          (tr D hnon (x + y) * y + tr D hnon y * y) +
          (nrm D hnon (x + y) + nrm D hnon x + nrm D hnon y))
        = tr D hnon x * x + nrm D hnon x + (tr D hnon y * y + nrm D hnon y) + Comm x y +
          (tr D hnon (x + y) * x + tr D hnon (x + y) * y + nrm D hnon (x + y)) := by abel
      _ = 0 := h0
  by_cases hass : ∃ z : R, Assoc x y z ≠ 0
  · obtain ⟨z, hz⟩ := hass
    have h1 : Assoc (Comm x y) x z = tr D hnon x * Assoc x y z := by
      rw [assoc_comm_self D.char_two D.left_alt D.right_alt, assoc_sq_eq_tr D hnon]
    have h2 : Assoc (Comm x y) x z = (tr D hnon (x + y) + tr D hnon y) * Assoc x y z := by
      rw [hcomm_eq, assoc_add_left, assoc_add_left,
          assoc_mul_nuc_left D (isNuc_add (tr_isNuc D hnon (x + y)) (tr_isNuc D hnon x)),
          assoc_self_left D.char_two D.left_alt, mul_zero, zero_add,
          assoc_mul_nuc_left D (isNuc_add (tr_isNuc D hnon (x + y)) (tr_isNuc D hnon y)),
          assoc_swap12 D.char_two D.left_alt y x z,
          isNuc_add (isNuc_add (nrm_isNuc D hnon (x + y)) (nrm_isNuc D hnon x)) (nrm_isNuc D hnon y),
          add_zero]
    have h3 : tr D hnon x = tr D hnon (x + y) + tr D hnon y :=
      mul_right_cancel_D D hz (h1.symm.trans h2)
    calc tr D hnon (x + y)
        = (tr D hnon (x + y) + tr D hnon y) + tr D hnon y := (add_cancel_twice_c2 D.char_two _ _).symm
      _ = tr D hnon x + tr D hnon y := by rw [← h3]
  · push_neg at hass
    have hcomm0 : Comm x y = 0 := by
      have hne : ∃ r s : R, Assoc x r s ≠ 0 := by
        by_contra hall; push_neg at hall; exact hx hall
      obtain ⟨r, s, hrs⟩ := hne
      have hm := comm_mul_assoc_eq_zero D.char_two D.left_alt D.right_alt
        (assoc_self_left D.char_two D.left_alt x) hass r s
      rcases mul_eq_zero_D D hm with hc | ha
      · exact hc
      · exact (hrs ha).elim
    rw [hcomm0] at hcomm_eq
    obtain ⟨hα0, hβ0, _⟩ := hlin _ _ _
      (isNuc_add (tr_isNuc D hnon (x + y)) (tr_isNuc D hnon x))
      (isNuc_add (tr_isNuc D hnon (x + y)) (tr_isNuc D hnon y))
      (isNuc_add (isNuc_add (nrm_isNuc D hnon (x + y)) (nrm_isNuc D hnon x)) (nrm_isNuc D hnon y))
      hcomm_eq.symm
    have htx_eq : tr D hnon (x + y) = tr D hnon x := eq_of_add_eq_zero_c2 D.char_two hα0
    have hty_eq : tr D hnon (x + y) = tr D hnon y := eq_of_add_eq_zero_c2 D.char_two hβ0
    -- Show tr x = 0 (otherwise x' = (tr x)^-1 * x, y' = (tr y)^-1 * y gives F-field of deg 4 where x'y' isn't quadratic!)
    have htx0 : tr D hnon x = 0 := by
      by_contra htx_ne
      set tx := tr D hnon x
      have htx_nuc : IsNuc tx := tr_isNuc D hnon x
      have hty_eq_tx : tr D hnon y = tx := hty_eq.symm.trans htx_eq
      set x' := dinv D tx * x
      set y' := dinv D tx * y
      have hinv_nuc : IsNuc (dinv D tx) := isNuc_dinv D htx_nuc htx_ne
      have htx' : tr D hnon x' = 1 := by
        rw [tr_mul_nuc D hnon hinv_nuc, dinv_mul_D D htx_ne]
      have hty' : tr D hnon y' = 1 := by
        rw [tr_mul_nuc D hnon hinv_nuc, hty_eq_tx, dinv_mul_D D htx_ne]
      set nx := nrm D hnon x'
      set ny := nrm D hnon y'
      have hnx_nuc : IsNuc nx := nrm_isNuc D hnon x'
      have hny_nuc : IsNuc ny := nrm_isNuc D hnon y'
      have hx'sq : x' * x' = x' + nx := by
        have h := sq_eq_tr_add_nrm D hnon x'; rw [htx', one_mul] at h; exact h
      have hy'sq : y' * y' = y' + ny := by
        have h := sq_eq_tr_add_nrm D hnon y'; rw [hty', one_mul] at h; exact h
      have hx'_nnuc : ¬ IsNuc x' := by
        intro h; apply hx
        rw [← mul_dinv_cancel_left_D D htx_ne x]
        exact isNuc_mul D htx_nuc h
      have hy'_nnuc : ¬ IsNuc y' := by
        intro h; apply hy
        rw [← mul_dinv_cancel_left_D D htx_ne y]
        exact isNuc_mul D htx_nuc h
      have hnx_ne : nx ≠ 0 := by
        intro h0; rw [h0, add_zero] at hx'sq
        have h1 : x' * (x' + 1) = 0 := by
          rw [mul_add, mul_one, hx'sq, add_self_c2 D.char_two]
        rcases mul_eq_zero_D D h1 with h2 | h2
        · exact hx'_nnuc (by rw [h2]; exact isNuc_zero)
        · exact hx'_nnuc (by rw [eq_of_add_eq_zero_c2 D.char_two h2]; exact isNuc_one D)
      have hny_ne : ny ≠ 0 := by
        intro h0; rw [h0, add_zero] at hy'sq
        have h1 : y' * (y' + 1) = 0 := by
          rw [mul_add, mul_one, hy'sq, add_self_c2 D.char_two]
        rcases mul_eq_zero_D D h1 with h2 | h2
        · exact hy'_nnuc (by rw [h2]; exact isNuc_zero)
        · exact hy'_nnuc (by rw [eq_of_add_eq_zero_c2 D.char_two h2]; exact isNuc_one D)
      have hxy'_comm : x' * y' = y' * x' := by
        have hxy_comm : x * y = y * x := eq_of_add_eq_zero_c2 D.char_two hcomm0
        have hpull : ∀ u v : R, (dinv D tx * u) * (dinv D tx * v) =
            dinv D tx * (dinv D tx * (u * v)) := by
          intro u v
          calc (dinv D tx * u) * (dinv D tx * v)
              = dinv D tx * (u * (dinv D tx * v)) := isNuc_assoc_left D hinv_nuc _ _
            _ = dinv D tx * (u * dinv D tx * v) := by rw [isNuc_assoc_mid D hinv_nuc]
            _ = dinv D tx * (dinv D tx * u * v) := by rw [← isNuc_comm D hnon hinv_nuc u]
            _ = dinv D tx * (dinv D tx * (u * v)) := by rw [isNuc_assoc_left D hinv_nuc]
        rw [hpull x y, hpull y x, hxy_comm]
      have hxy'_ass : ∀ w : R, Assoc x' y' w = 0 := by
        intro w
        rw [assoc_mul_nuc_left D hinv_nuc, assoc_swap12 D.char_two D.left_alt,
            assoc_mul_nuc_left D hinv_nuc, assoc_swap12 D.char_two D.left_alt,
            hass w, mul_zero, mul_zero]
      have hxy'_sq : (x' * y') * (x' * y') = x' * y' + ny * x' + nx * y' + nx * ny := by
        have h1 : (x' * y') * (x' * y') = (x' * x') * (y' * y') := by
          have ha1 : x' * y' * (x' * y') = x' * (y' * (x' * y')) :=
            eq_of_add_eq_zero_c2 D.char_two (hxy'_ass (x' * y'))
          have ha2 : y' * (x' * y') = y' * x' * y' :=
            (flex_law D.char_two D.left_alt D.right_alt y' x').symm
          have ha3 : x' * (x' * y' * y') = x' * x' * (y' * y') := by
            rw [D.right_alt y' x', ← D.left_alt x' (y' * y')]
          rw [ha1, ha2, ← hxy'_comm, ha3]
        rw [h1, hx'sq, hy'sq, add_mul, mul_add, mul_add, isNuc_comm D hnon hny_nuc x']
        abel
      have hq := sq_eq_tr_add_nrm D hnon (x' * y')
      rw [hxy'_sq] at hq
      set txy := tr D hnon (x' * y')
      set nxy := nrm D hnon (x' * y')
      have htxy_nuc : IsNuc txy := tr_isNuc D hnon (x' * y')
      have hnxy_nuc : IsNuc nxy := nrm_isNuc D hnon (x' * y')
      have hrel : (txy + 1) * (x' * y') = ny * x' + nx * y' + (nx * ny + nxy) := by
        rw [add_mul, one_mul]
        apply eq_of_add_eq_zero_c2 D.char_two
        have h0 : x' * y' + ny * x' + nx * y' + nx * ny + (txy * (x' * y') + nxy) = 0 := by
          rw [hq, add_self_c2 D.char_two]
        calc txy * (x' * y') + x' * y' + (ny * x' + nx * y' + (nx * ny + nxy))
            = x' * y' + ny * x' + nx * y' + nx * ny + (txy * (x' * y') + nxy) := by abel
          _ = 0 := h0
      have hlin' : ∀ α β γ : R, IsNuc α → IsNuc β → IsNuc γ → α * x' + β * y' + γ = 0 →
          α = 0 ∧ β = 0 ∧ γ = 0 := by
        intro α β γ hα hβ hγ hs
        have hs' : (α * dinv D tx) * x + (β * dinv D tx) * y + γ = 0 := by
          rw [isNuc_assoc_left D hα, isNuc_assoc_left D hβ]; exact hs
        obtain ⟨h1, h2, h3⟩ := hlin _ _ _ (isNuc_mul D hα hinv_nuc) (isNuc_mul D hβ hinv_nuc) hγ hs'
        have hα0 : α = 0 := by
          rcases mul_eq_zero_D D h1 with h | h
          · exact h
          · exact (dinv_ne_zero_D D htx_ne h).elim
        have hβ0 : β = 0 := by
          rcases mul_eq_zero_D D h2 with h | h
          · exact h
          · exact (dinv_ne_zero_D D htx_ne h).elim
        exact ⟨hα0, hβ0, h3⟩
      by_cases ht1 : txy + 1 = 0
      · rw [ht1, zero_mul] at hrel
        obtain ⟨hny0, _, _⟩ := hlin' ny nx (nx * ny + nxy) hny_nuc hnx_nuc
          (isNuc_add (isNuc_mul D hnx_nuc hny_nuc) hnxy_nuc) hrel.symm
        exact hny_ne hny0
      · set invt := dinv D (txy + 1)
        have hinvt_nuc : IsNuc invt := isNuc_dinv D (isNuc_add htxy_nuc (isNuc_one D)) ht1
        set α := invt * ny
        set β := invt * nx
        set γ := invt * (nx * ny + nxy)
        have hα_nuc : IsNuc α := isNuc_mul D hinvt_nuc hny_nuc
        have hβ_nuc : IsNuc β := isNuc_mul D hinvt_nuc hnx_nuc
        have hγ_nuc : IsNuc γ := isNuc_mul D hinvt_nuc (isNuc_add (isNuc_mul D hnx_nuc hny_nuc) hnxy_nuc)
        have hxy'_lin : x' * y' = α * x' + β * y' + γ := by
          rw [← dinv_mul_cancel_left_D D ht1 (x' * y'), hrel, mul_add, mul_add,
              isNuc_assoc_left D hinvt_nuc, isNuc_assoc_left D hinvt_nuc]
        have hprod : (x' + β) * (y' + α) = γ + α * β := by
          rw [add_mul, mul_add, mul_add, hxy'_lin,
              ← isNuc_comm D hnon hα_nuc x', ← isNuc_comm D hnon hα_nuc β]
          calc α * x' + β * y' + γ + α * x' + (β * y' + α * β)
              = (α * x' + α * x') + (β * y' + β * y') + (γ + α * β) := by abel
            _ = γ + α * β := by
                rw [add_self_c2 D.char_two, add_self_c2 D.char_two, zero_add, zero_add]
        have hxb_ne : x' + β ≠ 0 := by
          intro h0; apply hx'_nnuc
          rw [eq_of_add_eq_zero_c2 D.char_two h0]; exact hβ_nuc
        have hxb_inv_mem : ∃ c₁ c₂ : R, IsNuc c₁ ∧ IsNuc c₂ ∧ dinv D (x' + β) = c₁ * x' + c₂ := by
          set d := nx + β + β * β
          have hd_nuc : IsNuc d := isNuc_add (isNuc_add hnx_nuc hβ_nuc) (isNuc_mul D hβ_nuc hβ_nuc)
          have hd_eq : (x' + β) * (x' + β + 1) = d := by
            rw [add_mul, mul_add, mul_add, mul_add, mul_add, mul_one, mul_one,
                hx'sq, isNuc_comm D hnon hβ_nuc x']
            calc x' + nx + x' * β + x' + (x' * β + β * β + β)
                = (x' + x') + (x' * β + x' * β) + (nx + β + β * β) := by abel
              _ = d := by rw [add_self_c2 D.char_two, add_self_c2 D.char_two, zero_add, zero_add]
          have hd_ne : d ≠ 0 := by
            intro h0; rw [h0] at hd_eq
            rcases mul_eq_zero_D D hd_eq with h1 | h1
            · exact hxb_ne h1
            · apply hx'_nnuc
              have : x' = β + 1 := eq_of_add_eq_zero_c2 D.char_two (by rw [← add_assoc]; exact h1)
              rw [this]; exact isNuc_add hβ_nuc (isNuc_one D)
          refine ⟨dinv D d, dinv D d * (β + 1), isNuc_dinv D hd_nuc hd_ne,
            isNuc_mul D (isNuc_dinv D hd_nuc hd_ne) (isNuc_add hβ_nuc (isNuc_one D)), ?_⟩
          apply mul_left_cancel_D D hxb_ne
          rw [mul_dinv_D D hxb_ne, ← mul_add, ← add_assoc,
              isNuc_comm D hnon (isNuc_dinv D hd_nuc hd_ne),
              ← isNuc_assoc_right D (isNuc_dinv D hd_nuc hd_ne), hd_eq, mul_dinv_D D hd_ne]
        obtain ⟨c₁, c₂, hc₁, hc₂, hinv_eq⟩ := hxb_inv_mem
        have hy'_eq : y' + α = (γ + α * β) * (c₁ * x' + c₂) := by
          rw [← hinv_eq, ← dinv_mul_cancel_left_D D hxb_ne (y' + α), hprod,
              isNuc_comm D hnon (isNuc_add hγ_nuc (isNuc_mul D hα_nuc hβ_nuc))]
        have h0' : ((γ + α * β) * c₁) * x' + 1 * y' + ((γ + α * β) * c₂ + α) = 0 := by
          rw [mul_add, ← isNuc_assoc_left D (isNuc_add hγ_nuc (isNuc_mul D hα_nuc hβ_nuc))] at hy'_eq
          rw [one_mul]
          have h0 : (y' + α) + ((γ + α * β) * c₁ * x' + (γ + α * β) * c₂) = 0 := by
            rw [hy'_eq, add_self_c2 D.char_two]
          calc (γ + α * β) * c₁ * x' + y' + ((γ + α * β) * c₂ + α)
              = (y' + α) + ((γ + α * β) * c₁ * x' + (γ + α * β) * c₂) := by abel
            _ = 0 := h0
        obtain ⟨_, h10, _⟩ := hlin' _ _ _
          (isNuc_mul D (isNuc_add hγ_nuc (isNuc_mul D hα_nuc hβ_nuc)) hc₁)
          (isNuc_one D)
          (isNuc_add (isNuc_mul D (isNuc_add hγ_nuc (isNuc_mul D hα_nuc hβ_nuc)) hc₂) hα_nuc) h0'
        exact D.one_ne_zero h10
    rw [htx_eq, htx0, hty_eq.symm.trans htx_eq, htx0, add_zero]

lemma exists_tr_ne_zero (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) :
    ∃ u : R, tr D hnon u ≠ 0 := by
  by_contra hall
  push_neg at hall
  have hsq_nuc : ∀ x : R, IsNuc (x * x) := by
    intro x
    rw [sq_eq_tr_add_nrm D hnon x, hall x, zero_mul, zero_add]
    exact nrm_isNuc D hnon x
  have hcomm_nuc : ∀ x y : R, IsNuc (Comm x y) := by
    intro x y
    have h1 : Comm x y = (x + y) * (x + y) + x * x + y * y := by
      simp only [mul_add, add_mul, Comm]
      calc x * y + y * x
          = (x * x + x * x) + (y * y + y * y) + (x * y + y * x) := by
              rw [add_self_c2 D.char_two, add_self_c2 D.char_two, zero_add, zero_add]
        _ = x * x + y * x + (x * y + y * y) + x * x + y * y := by abel
    rw [h1]
    exact isNuc_add (isNuc_add (hsq_nuc (x + y)) (hsq_nuc x)) (hsq_nuc y)
  have hcomm_zero : ∀ x y : R, Comm x y = 0 := by
    intro x y
    by_contra hne
    have hxn : IsNuc x := by
      have h1 : x = Comm x (x * y) * dinv D (Comm x y) := by
        rw [comm_mul_self_left D.char_two D.left_alt D.right_alt,
            mul_dinv_cancel_right_D D hne]
      rw [h1]
      exact isNuc_mul D (hcomm_nuc x (x * y)) (isNuc_dinv D (hcomm_nuc x y) hne)
    exact hne (by rw [Comm, isNuc_comm D hnon hxn y, add_self_c2 D.char_two])
  apply hnon
  intro x y z
  have h3 : Assoc x y z + Assoc y z x + Assoc z x y = 0 := by
    have c1 : x * y * z = z * (x * y) := eq_of_add_eq_zero_c2 D.char_two (hcomm_zero (x * y) z)
    have c2 : x * (y * z) = y * z * x := eq_of_add_eq_zero_c2 D.char_two (hcomm_zero x (y * z))
    have c3 : y * (z * x) = z * x * y := eq_of_add_eq_zero_c2 D.char_two (hcomm_zero y (z * x))
    simp only [Assoc]
    rw [c1, c2, c3]
    calc z * (x * y) + y * z * x + (y * z * x + z * x * y) + (z * x * y + z * (x * y))
        = (z * (x * y) + z * (x * y)) + (y * z * x + y * z * x) + (z * x * y + z * x * y) := by abel
      _ = 0 := by simp [add_self_c2 D.char_two]
  have h12 : Assoc y z x = Assoc x y z := (assoc_cyc1 D.char_two D.left_alt D.right_alt x y z).symm
  have h13 : Assoc z x y = Assoc x y z :=
    (assoc_cyc1 D.char_two D.left_alt D.right_alt y z x).symm.trans h12
  rw [h12, h13, add_self_c2 D.char_two, zero_add] at h3
  exact h3

/-! ### Part 4: Involution `bar`, Bilinear Form `B`, Cayley-Dickson Formulas, `Q ∋ a`, `R = Q ⊕ Q l` -/

noncomputable def bar (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x : R) : R :=
  x + tr D hnon x

noncomputable def B (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x y : R) : R :=
  nrm D hnon (x + y) + nrm D hnon x + nrm D hnon y

lemma bar_add (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x y : R) :
    bar D hnon (x + y) = bar D hnon x + bar D hnon y := by
  simp only [bar, tr_add D hnon]; abel

lemma bar_mul_nuc (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) {c : R} (hc : IsNuc c) (x : R) :
    bar D hnon (c * x) = c * bar D hnon x := by
  simp only [bar, tr_mul_nuc D hnon hc, mul_add]

lemma bar_of_isNuc (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) {c : R} (hc : IsNuc c) :
    bar D hnon c = c := by
  simp only [bar, tr_of_isNuc D hnon hc, add_zero]

lemma bar_bar (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x : R) :
    bar D hnon (bar D hnon x) = x := by
  simp only [bar, tr_add_nuc D hnon x (tr_isNuc D hnon x), add_cancel_twice_c2 D.char_two]

lemma mul_bar_self (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x : R) :
    x * bar D hnon x = nrm D hnon x := by
  simp only [bar, mul_add, ← isNuc_comm D hnon (tr_isNuc D hnon x) x]
  rw [sq_eq_tr_add_nrm D hnon x, add_comm (tr D hnon x * x), add_cancel_twice_c2 D.char_two]

lemma bar_mul_self (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x : R) :
    bar D hnon x * x = nrm D hnon x := by
  simp only [bar, add_mul, sq_eq_tr_add_nrm D hnon x, add_comm (tr D hnon x * x),
      add_cancel_twice_c2 D.char_two]

lemma nrm_eq_zero_iff (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x : R) :
    nrm D hnon x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h1 : x * bar D hnon x = 0 := by rw [mul_bar_self, h]
    rcases mul_eq_zero_D D h1 with hx | hbx
    · exact hx
    · have hxn : IsNuc x := by
        rw [eq_of_add_eq_zero_c2 D.char_two hbx]; exact tr_isNuc D hnon x
      rw [bar_of_isNuc D hnon hxn] at hbx
      exact hbx
  · rintro rfl; rw [nrm_of_isNuc D hnon isNuc_zero, mul_zero]

lemma B_isNuc (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x y : R) : IsNuc (B D hnon x y) :=
  isNuc_add (isNuc_add (nrm_isNuc D hnon (x + y)) (nrm_isNuc D hnon x)) (nrm_isNuc D hnon y)

lemma B_symm (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x y : R) : B D hnon x y = B D hnon y x := by
  simp only [B, add_comm x y]
  rw [add_assoc, add_comm (nrm D hnon x) (nrm D hnon y), ← add_assoc]

lemma B_self (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x : R) : B D hnon x x = 0 := by
  simp only [B, add_self_c2 D.char_two, nrm_of_isNuc D hnon isNuc_zero, mul_zero, zero_add]

lemma comm_eq_tr_add_B (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x y : R) :
    Comm x y = tr D hnon y * x + tr D hnon x * y + B D hnon x y := by
  have h1 : (x + y) * (x + y) = x * x + y * y + Comm x y := by
    simp only [mul_add, add_mul, Comm]; abel
  have h2 := sq_eq_tr_add_nrm D hnon (x + y)
  rw [h1, tr_add D hnon, add_mul, mul_add, mul_add,
      sq_eq_tr_add_nrm D hnon x, sq_eq_tr_add_nrm D hnon y] at h2
  apply eq_of_add_eq_zero_c2 D.char_two
  simp only [B]
  have h0 : tr D hnon x * x + nrm D hnon x + (tr D hnon y * y + nrm D hnon y) + Comm x y +
      (tr D hnon x * x + tr D hnon x * y + (tr D hnon y * x + tr D hnon y * y) + nrm D hnon (x + y)) = 0 := by
    rw [h2, add_self_c2 D.char_two]
  calc Comm x y + (tr D hnon y * x + tr D hnon x * y +
        (nrm D hnon (x + y) + nrm D hnon x + nrm D hnon y))
      = tr D hnon x * x + nrm D hnon x + (tr D hnon y * y + nrm D hnon y) + Comm x y +
        (tr D hnon x * x + tr D hnon x * y + (tr D hnon y * x + tr D hnon y * y) + nrm D hnon (x + y)) := by
          have hc1 := add_self_c2 D.char_two (tr D hnon x * x)
          have hc2 := add_self_c2 D.char_two (tr D hnon y * y)
          calc Comm x y + (tr D hnon y * x + tr D hnon x * y +
                (nrm D hnon (x + y) + nrm D hnon x + nrm D hnon y))
              = (tr D hnon x * x + tr D hnon x * x) + (tr D hnon y * y + tr D hnon y * y) +
                (Comm x y + (tr D hnon y * x + tr D hnon x * y +
                (nrm D hnon (x + y) + nrm D hnon x + nrm D hnon y))) := by
                  rw [hc1, hc2, zero_add, zero_add]
            _ = _ := by abel
    _ = 0 := h0

lemma mul_add_bar_mul_bar (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x y : R) :
    x * y + bar D hnon y * bar D hnon x = B D hnon x y + tr D hnon x * tr D hnon y := by
  have hc := comm_eq_tr_add_B D hnon x y
  simp only [bar, mul_add, add_mul, ← isNuc_comm D hnon (tr_isNuc D hnon x) y,
      isNuc_comm D hnon (tr_isNuc D hnon y) (tr D hnon x)]
  have h0 : x * y + y * x + (tr D hnon y * x + tr D hnon x * y + B D hnon x y) = 0 := by
    change Comm x y + _ = 0; rw [hc, add_self_c2 D.char_two]
  apply eq_of_add_eq_zero_c2 D.char_two
  calc x * y + (y * x + tr D hnon y * x + (tr D hnon x * y + tr D hnon x * tr D hnon y)) +
        (B D hnon x y + tr D hnon x * tr D hnon y)
      = (x * y + y * x + (tr D hnon y * x + tr D hnon x * y + B D hnon x y)) +
        (tr D hnon x * tr D hnon y + tr D hnon x * tr D hnon y) := by abel
    _ = 0 := by rw [h0, add_self_c2 D.char_two, add_zero]

lemma mul_mul_bar_bar (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x y : R) :
    (x * y) * (bar D hnon y * bar D hnon x) = nrm D hnon x * nrm D hnon y := by
  set tx := tr D hnon x
  set ty := tr D hnon y
  set nx := nrm D hnon x
  set ny := nrm D hnon y
  have htx : IsNuc tx := tr_isNuc D hnon x
  have hty : IsNuc ty := tr_isNuc D hnon y
  have hny : IsNuc ny := nrm_isNuc D hnon y
  have hbar : bar D hnon y * bar D hnon x = y * x + ty * x + tx * (y + ty) := by
    simp only [bar, mul_add, add_mul]
    change y * x + ty * x + (y * tx + ty * tx) = y * x + ty * x + (tx * y + tx * ty)
    rw [← isNuc_comm D hnon htx y, isNuc_comm D hnon hty tx]
  rw [hbar, mul_add, mul_add]
  have h1 : x * y * (y * x) = ty * (x * (y * x)) + ny * (x * x) := by
    rw [moufang_mid D.char_two D.left_alt D.right_alt x y y,
        sq_eq_tr_add_nrm D hnon y, add_mul, mul_add,
        isNuc_assoc_left D hty,
        ← isNuc_assoc_mid D hty, ← isNuc_comm D hnon hty x, isNuc_assoc_left D hty,
        ← isNuc_assoc_mid D hny, ← isNuc_comm D hnon hny x, isNuc_assoc_left D hny]
  have h2 : x * y * (ty * x) = ty * (x * (y * x)) := by
    rw [isNuc_comm D hnon hty x, ← isNuc_assoc_right D hty,
        flex_law D.char_two D.left_alt D.right_alt x y, isNuc_comm D hnon hty]
  have h3 : x * y * (tx * (y + ty)) = tx * ny * x := by
    rw [isNuc_comm D hnon htx (y + ty), ← isNuc_assoc_right D htx, mul_add,
        D.right_alt y x, isNuc_assoc_right D hty x y, ← isNuc_comm D hnon hty y,
        ← mul_add, sq_eq_tr_add_nrm D hnon y, add_comm (ty * y) ny,
        add_cancel_twice_c2 D.char_two, ← isNuc_comm D hnon hny x,
        ← isNuc_comm D hnon htx, isNuc_assoc_left D htx]
  rw [h1, h2, h3, add_comm (ty * (x * (y * x))) (ny * (x * x)), add_cancel_twice_c2 D.char_two,
      isNuc_comm D hnon htx ny, isNuc_assoc_left D hny, ← mul_add,
      sq_eq_tr_add_nrm D hnon x, add_comm (tx * x) nx, add_cancel_twice_c2 D.char_two,
      isNuc_comm D hnon hny nx]

lemma bar_mul_and_nrm_mul (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x y : R) :
    bar D hnon (x * y) = bar D hnon y * bar D hnon x ∧
    nrm D hnon (x * y) = nrm D hnon x * nrm D hnon y := by
  set s := B D hnon x y + tr D hnon x * tr D hnon y
  have hs_nuc : IsNuc s := isNuc_add (B_isNuc D hnon x y) (isNuc_mul D (tr_isNuc D hnon x) (tr_isNuc D hnon y))
  have hsum : x * y + bar D hnon y * bar D hnon x = s := mul_add_bar_mul_bar D hnon x y
  have hprod : (x * y) * (bar D hnon y * bar D hnon x) = nrm D hnon x * nrm D hnon y :=
    mul_mul_bar_bar D hnon x y
  by_cases hxy : IsNuc (x * y)
  · by_cases hx0 : x = 0
    · subst hx0
      rw [zero_mul, bar_of_isNuc D hnon isNuc_zero, mul_zero,
          nrm_of_isNuc D hnon isNuc_zero, mul_zero, zero_mul]
      exact ⟨rfl, rfl⟩
    · have hnx0 : nrm D hnon x ≠ 0 := mt (nrm_eq_zero_iff D hnon x).mp hx0
      set c := x * y
      have hy_eq : y = c * dinv D (nrm D hnon x) * bar D hnon x := by
        apply mul_left_cancel_D D hx0
        have hcd_nuc : IsNuc (c * dinv D (nrm D hnon x)) :=
          isNuc_mul D hxy (isNuc_dinv D (nrm_isNuc D hnon x) hnx0)
        have h1 : x * (c * dinv D (nrm D hnon x) * bar D hnon x) =
            c * dinv D (nrm D hnon x) * (x * bar D hnon x) := by
          rw [← isNuc_assoc_mid D hcd_nuc, ← isNuc_comm D hnon hcd_nuc x, isNuc_assoc_left D hcd_nuc]
        rw [h1, mul_bar_self D hnon x, dinv_mul_cancel_right_D D hnx0]
      have hby : bar D hnon y = c * dinv D (nrm D hnon x) * x := by
        rw [hy_eq, bar_mul_nuc D hnon (isNuc_mul D hxy (isNuc_dinv D (nrm_isNuc D hnon x) hnx0)),
            bar_bar D hnon]
      refine ⟨?_, ?_⟩
      · rw [bar_of_isNuc D hnon hxy, hby,
            isNuc_assoc_left D (isNuc_mul D hxy (isNuc_dinv D (nrm_isNuc D hnon x) hnx0)),
            mul_bar_self D hnon x, dinv_mul_cancel_right_D D hnx0]
      · rw [nrm_of_isNuc D hnon hxy, hy_eq,
            nrm_mul_nuc D hnon (isNuc_mul D hxy (isNuc_dinv D (nrm_isNuc D hnon x) hnx0))]
        have hnbx : nrm D hnon (bar D hnon x) = nrm D hnon x := by
          rw [← mul_bar_self D hnon (bar D hnon x), bar_bar D hnon, bar_mul_self D hnon x]
        rw [hnbx]
        set d := dinv D (nrm D hnon x)
        have hd_nuc : IsNuc d := isNuc_dinv D (nrm_isNuc D hnon x) hnx0
        have hnx_nuc : IsNuc (nrm D hnon x) := nrm_isNuc D hnon x
        have hcd_sq : (c * d) * (c * d) = c * c * (d * d) := mul_nuc_sq D hnon hxy d
        rw [hcd_sq]
        calc c * c = c * c * 1 := (mul_one _).symm
          _ = c * c * (d * nrm D hnon x) := by rw [dinv_mul_D D hnx0]
          _ = c * c * (d * 1 * nrm D hnon x) := by rw [mul_one]
          _ = c * c * (d * (d * nrm D hnon x) * nrm D hnon x) := by rw [dinv_mul_D D hnx0]
          _ = c * c * (d * d * nrm D hnon x * nrm D hnon x) := by
                rw [isNuc_assoc_left D hd_nuc d (nrm D hnon x)]
          _ = c * c * (d * d) * (nrm D hnon x * nrm D hnon x) := by
                rw [isNuc_assoc_left D (isNuc_mul D hd_nuc hd_nuc),
                    isNuc_assoc_left D (isNuc_mul D hxy hxy)]
          _ = c * c * (d * d) * nrm D hnon x * nrm D hnon x := by
                rw [isNuc_assoc_right D hnx_nuc]
          _ = nrm D hnon x * (c * c * (d * d) * nrm D hnon x) := by
                rw [isNuc_comm D hnon hnx_nuc]
  · have hq : (x * y) * (x * y) + s * (x * y) + nrm D hnon x * nrm D hnon y = 0 := by
      have hbar_eq : bar D hnon y * bar D hnon x = x * y + s := by
        calc bar D hnon y * bar D hnon x
            = x * y + (x * y + bar D hnon y * bar D hnon x) := (add_cancel_left_c2 D.char_two _ _).symm
          _ = x * y + s := by rw [hsum]
      rw [hbar_eq, mul_add, ← isNuc_comm D hnon hs_nuc (x * y)] at hprod
      rw [hprod, add_self_c2 D.char_two]
    obtain ⟨hs_eq, hn_eq⟩ := tr_nrm_unique D hnon hxy hs_nuc
      (isNuc_mul D (nrm_isNuc D hnon x) (nrm_isNuc D hnon y)) hq
    refine ⟨?_, hn_eq.symm⟩
    rw [bar, ← hs_eq, ← hsum, add_cancel_left_c2 D.char_two]

lemma bar_mul (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x y : R) :
    bar D hnon (x * y) = bar D hnon y * bar D hnon x := (bar_mul_and_nrm_mul D hnon x y).1

lemma nrm_mul (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x y : R) :
    nrm D hnon (x * y) = nrm D hnon x * nrm D hnon y := (bar_mul_and_nrm_mul D hnon x y).2

lemma tr_eq_add_bar (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x : R) :
    tr D hnon x = x + bar D hnon x := by
  simp only [bar, add_cancel_left_c2 D.char_two]

lemma tr_bar (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x : R) :
    tr D hnon (bar D hnon x) = tr D hnon x := by
  rw [bar, tr_add_nuc D hnon x (tr_isNuc D hnon x)]

lemma nrm_bar (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x : R) :
    nrm D hnon (bar D hnon x) = nrm D hnon x := by
  rw [← mul_bar_self D hnon (bar D hnon x), bar_bar D hnon, bar_mul_self D hnon x]

lemma tr_mul_comm (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x y : R) :
    tr D hnon (x * y) = tr D hnon (y * x) := by
  have h := mul_add_bar_mul_bar D hnon x y
  have h1 : x * y + bar D hnon (x * y) = tr D hnon (x * y) := (tr_eq_add_bar D hnon (x * y)).symm
  rw [bar_mul D hnon] at h1
  have hxy : tr D hnon (x * y) = B D hnon x y + tr D hnon x * tr D hnon y := h1.symm.trans h
  have h2 := mul_add_bar_mul_bar D hnon y x
  have h3 : y * x + bar D hnon (y * x) = tr D hnon (y * x) := (tr_eq_add_bar D hnon (y * x)).symm
  rw [bar_mul D hnon] at h3
  have hyx : tr D hnon (y * x) = B D hnon y x + tr D hnon y * tr D hnon x := h3.symm.trans h2
  rw [hxy, hyx, B_symm D hnon, isNuc_comm D hnon (tr_isNuc D hnon x) (tr D hnon y)]

lemma B_eq_tr_mul_bar (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x y : R) :
    B D hnon x y = tr D hnon (x * bar D hnon y) := by
  have h1 : nrm D hnon (x + y) = (x + y) * bar D hnon (x + y) := (mul_bar_self D hnon (x + y)).symm
  rw [bar_add D hnon, add_mul, mul_add, mul_add, mul_bar_self D hnon x, mul_bar_self D hnon y] at h1
  have h2 : B D hnon x y = x * bar D hnon y + y * bar D hnon x := by
    simp only [B, h1]
    calc nrm D hnon x + x * bar D hnon y + (y * bar D hnon x + nrm D hnon y) +
          nrm D hnon x + nrm D hnon y
        = (nrm D hnon x + nrm D hnon x) + (nrm D hnon y + nrm D hnon y) +
          (x * bar D hnon y + y * bar D hnon x) := by abel
      _ = x * bar D hnon y + y * bar D hnon x := by
            rw [add_self_c2 D.char_two, add_self_c2 D.char_two, zero_add, zero_add]
  rw [h2, tr_eq_add_bar D hnon (x * bar D hnon y), bar_mul D hnon, bar_bar D hnon]
  -- wait: bar (x * bar y) = bar (bar y) * bar x = y * bar x!

lemma B_add_left (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x₁ x₂ y : R) :
    B D hnon (x₁ + x₂) y = B D hnon x₁ y + B D hnon x₂ y := by
  rw [B_eq_tr_mul_bar D hnon, B_eq_tr_mul_bar D hnon, B_eq_tr_mul_bar D hnon,
      add_mul, tr_add D hnon]

lemma B_add_right (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x y₁ y₂ : R) :
    B D hnon x (y₁ + y₂) = B D hnon x y₁ + B D hnon x y₂ := by
  rw [B_symm D hnon, B_add_left D hnon, B_symm D hnon y₁ x, B_symm D hnon y₂ x]

lemma B_mul_nuc_left (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) {c : R} (hc : IsNuc c) (x y : R) :
    B D hnon (c * x) y = c * B D hnon x y := by
  rw [B_eq_tr_mul_bar D hnon, B_eq_tr_mul_bar D hnon, isNuc_assoc_left D hc, tr_mul_nuc D hnon hc]

lemma B_mul_nuc_right (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) {c : R} (hc : IsNuc c) (x y : R) :
    B D hnon x (c * y) = c * B D hnon x y := by
  rw [B_symm D hnon, B_mul_nuc_left D hnon hc, B_symm D hnon]

lemma B_one_left (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x : R) :
    B D hnon 1 x = tr D hnon x := by
  rw [B_eq_tr_mul_bar D hnon, one_mul, tr_bar D hnon]

lemma B_one_right (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x : R) :
    B D hnon x 1 = tr D hnon x := by
  rw [B_symm D hnon, B_one_left D hnon]

lemma tr_assoc_eq_zero (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x y z : R) :
    tr D hnon (Assoc x y z) = 0 := by
  have hbar : bar D hnon (Assoc x y z) = Assoc x y z := by
    simp only [Assoc, bar_add D hnon, bar_mul D hnon]
    have h1 : bar D hnon z * (bar D hnon y * bar D hnon x) +
        bar D hnon z * bar D hnon y * bar D hnon x =
        Assoc (bar D hnon z) (bar D hnon y) (bar D hnon x) := by
      simp only [Assoc, add_comm]
    rw [h1]
    simp only [bar, assoc_add_left, assoc_add_mid, assoc_add_right]
    have ht1 : ∀ a b, Assoc (tr D hnon z) a b = 0 := tr_isNuc D hnon z
    have ht2 : ∀ a b, Assoc a (tr D hnon y) b = 0 := fun a b => by
      rw [assoc_swap12 D.char_two D.left_alt]; exact tr_isNuc D hnon y a b
    have ht3 : ∀ a b, Assoc a b (tr D hnon x) = 0 := fun a b => by
      rw [assoc_swap13 D.char_two D.left_alt D.right_alt]; exact tr_isNuc D hnon x b a
    simp only [ht1, ht2, ht3, add_zero, zero_add]
    exact assoc_swap13 D.char_two D.left_alt D.right_alt z y x
  rw [tr_eq_add_bar D hnon, hbar, add_self_c2 D.char_two]

lemma tr_mul_assoc (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x y z : R) :
    tr D hnon (x * y * z) = tr D hnon (x * (y * z)) := by
  apply eq_of_add_eq_zero_c2 D.char_two
  rw [← tr_add D hnon]
  exact tr_assoc_eq_zero D hnon x y z

lemma B_adj_right (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x y z : R) :
    B D hnon (x * y) z = B D hnon x (z * bar D hnon y) := by
  rw [B_eq_tr_mul_bar D hnon, B_eq_tr_mul_bar D hnon, bar_mul D hnon, bar_bar D hnon,
      tr_mul_assoc D hnon]

lemma B_adj_left (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) (x y z : R) :
    B D hnon (x * y) z = B D hnon y (bar D hnon x * z) := by
  rw [B_eq_tr_mul_bar D hnon, B_eq_tr_mul_bar D hnon, bar_mul D hnon, bar_bar D hnon,
      tr_mul_comm D hnon (x * y), ← tr_mul_assoc D hnon, tr_mul_comm D hnon (bar D hnon z * x)]

lemma eq_zero_of_B_eq_zero (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) {x : R}
    (hx : ∀ y : R, B D hnon x y = 0) : x = 0 := by
  by_contra hx0
  obtain ⟨u, hu⟩ := exists_tr_ne_zero D hnon
  set y := bar D hnon (dinv D x * u)
  have h1 := hx y
  rw [B_eq_tr_mul_bar D hnon, bar_bar D hnon, mul_dinv_cancel_left_D D hx0 u] at h1
  exact hu h1

lemma dinv_eq_nrm_mul_bar (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) {a : R} (ha : a ≠ 0) :
    dinv D a = dinv D (nrm D hnon a) * bar D hnon a := by
  have hna0 : nrm D hnon a ≠ 0 := mt (nrm_eq_zero_iff D hnon a).mp ha
  apply mul_left_cancel_D D ha
  rw [mul_dinv_D D ha, ← isNuc_assoc_mid D (isNuc_dinv D (nrm_isNuc D hnon a) hna0),
      ← isNuc_comm D hnon (isNuc_dinv D (nrm_isNuc D hnon a) hna0) a,
      isNuc_assoc_left D (isNuc_dinv D (nrm_isNuc D hnon a) hna0),
      mul_bar_self D hnon a, dinv_mul_D D hna0]

lemma bar_dinv (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) {a : R} (ha : a ≠ 0) :
    bar D hnon (dinv D a) = dinv D (nrm D hnon a) * a := by
  have hna0 : nrm D hnon a ≠ 0 := mt (nrm_eq_zero_iff D hnon a).mp ha
  rw [dinv_eq_nrm_mul_bar D hnon ha,
      bar_mul_nuc D hnon (isNuc_dinv D (nrm_isNuc D hnon a) hna0), bar_bar D hnon]

/-! ### Cayley-Dickson multiplication identities for any subalgebra `Q` and `l ∈ Q^\perp` -/

lemma SubAlgQ.bar_mem {hnon : ¬ ∀ x y z : R, Assoc x y z = 0} (Q : SubAlgQ R)
    {p : R} (hp : p ∈ Q.carrier) : bar D hnon p ∈ Q.carrier :=
  Q.add_mem hp (Q.nuc_mem (tr_isNuc D hnon p))

lemma cd_tr_orth {hnon : ¬ ∀ x y z : R, Assoc x y z = 0} (Q : SubAlgQ R) {l : R}
    (hl : ∀ q ∈ Q.carrier, B D hnon q l = 0) : tr D hnon l = 0 := by
  rw [← B_one_left D hnon l]
  exact hl 1 Q.one_mem

lemma cd_bar_orth {hnon : ¬ ∀ x y z : R, Assoc x y z = 0} (Q : SubAlgQ R) {l : R}
    (hl : ∀ q ∈ Q.carrier, B D hnon q l = 0) : bar D hnon l = l := by
  simp only [bar, cd_tr_orth D Q hl, add_zero]

lemma cd_sq_orth {hnon : ¬ ∀ x y z : R, Assoc x y z = 0} (Q : SubAlgQ R) {l : R}
    (hl : ∀ q ∈ Q.carrier, B D hnon q l = 0) : l * l = nrm D hnon l := by
  rw [sq_eq_tr_add_nrm D hnon l, cd_tr_orth D Q hl, zero_mul, zero_add]

lemma cd_comm_orth {hnon : ¬ ∀ x y z : R, Assoc x y z = 0} (Q : SubAlgQ R) {l : R}
    (hl : ∀ q ∈ Q.carrier, B D hnon q l = 0) {q : R} (hq : q ∈ Q.carrier) :
    q * l = l * bar D hnon q := by
  have hc := comm_eq_tr_add_B D hnon q l
  rw [cd_tr_orth D Q hl, zero_mul, zero_add, hl q hq, add_zero] at hc
  have h1 : q * l = l * q + tr D hnon q * l := by
    apply eq_of_add_eq_zero_c2 D.char_two
    calc q * l + (l * q + tr D hnon q * l) = Comm q l + tr D hnon q * l := by
          simp only [Comm]; abel
      _ = 0 := by rw [hc, add_self_c2 D.char_two]
  rw [h1, bar, mul_add, isNuc_comm D hnon (tr_isNuc D hnon q) l]

lemma cd_mul_orth_mem {hnon : ¬ ∀ x y z : R, Assoc x y z = 0} (Q : SubAlgQ R) {l : R}
    (hl : ∀ q ∈ Q.carrier, B D hnon q l = 0) {p : R} (hp : p ∈ Q.carrier) :
    ∀ r ∈ Q.carrier, B D hnon r (p * l) = 0 := by
  intro r hr
  rw [B_symm D hnon, B_adj_left D hnon, B_symm D hnon]
  exact hl _ (Q.mul_mem (Q.bar_mem D hp) hr)

lemma cd_mul_right {hnon : ¬ ∀ x y z : R, Assoc x y z = 0} (Q : SubAlgQ R) {l : R}
    (hl : ∀ q ∈ Q.carrier, B D hnon q l = 0) {p q : R} (hp : p ∈ Q.carrier) (hq : q ∈ Q.carrier) :
    p * l * q = p * bar D hnon q * l := by
  have hlq : l * q = bar D hnon q * l := by
    have h := cd_comm_orth D Q hl (Q.bar_mem D (hnon := hnon) hq)
    rw [bar_bar D hnon] at h
    exact h.symm
  rw [mul_assoc_eq_add D.char_two p l q, hlq,
      assoc_swap23 D.char_two D.right_alt p l q]
  simp only [Assoc, bar, add_mul, mul_add]
  have ht : p * (tr D hnon q * l) = p * tr D hnon q * l :=
    (isNuc_assoc_mid D (tr_isNuc D hnon q) p l).symm
  calc p * (q * l) + p * (tr D hnon q * l) + (p * q * l + p * (q * l))
      = (p * (q * l) + p * (q * l)) + (p * q * l + p * (tr D hnon q * l)) := by abel
    _ = p * q * l + p * tr D hnon q * l := by rw [add_self_c2 D.char_two, zero_add, ht]

lemma cd_mul_left {hnon : ¬ ∀ x y z : R, Assoc x y z = 0} (Q : SubAlgQ R) {l : R}
    (hl : ∀ q ∈ Q.carrier, B D hnon q l = 0) {p q : R} (hp : p ∈ Q.carrier) (hq : q ∈ Q.carrier) :
    p * (q * l) = q * p * l := by
  have horth : ∀ r ∈ Q.carrier, B D hnon r (p * (q * l)) = 0 := by
    intro r hr
    rw [B_symm D hnon, B_adj_left D hnon, B_symm D hnon]
    exact cd_mul_orth_mem D Q hl hq _ (Q.mul_mem (Q.bar_mem D hp) hr)
  have hbar_eq : bar D hnon (p * (q * l)) = p * (q * l) := cd_bar_orth D Q horth
  rw [← hbar_eq, bar_mul D hnon, bar_mul D hnon, cd_bar_orth D Q hl,
      ← cd_comm_orth D Q hl hq, cd_mul_right D Q hl hq (Q.bar_mem D hp), bar_bar D hnon]

lemma cd_mul_both {hnon : ¬ ∀ x y z : R, Assoc x y z = 0} (Q : SubAlgQ R) {l : R}
    (hl : ∀ q ∈ Q.carrier, B D hnon q l = 0) {p q : R} (hp : p ∈ Q.carrier) (hq : q ∈ Q.carrier) :
    (p * l) * (q * l) = nrm D hnon l * (bar D hnon q * p) := by
  rw [cd_comm_orth D Q hl hp, moufang_mid D.char_two D.left_alt D.right_alt l (bar D hnon p) q,
      cd_comm_orth D Q hl (Q.mul_mem (Q.bar_mem D hp) hq),
      bar_mul D hnon, bar_bar D hnon, ← D.left_alt l (bar D hnon q * p), cd_sq_orth D Q hl]

lemma B_orth_mul_eq {hnon : ¬ ∀ x y z : R, Assoc x y z = 0} (Q : SubAlgQ R) {l : R}
    (hl : ∀ q ∈ Q.carrier, B D hnon q l = 0) {p q : R} (hp : p ∈ Q.carrier) (hq : q ∈ Q.carrier) :
    B D hnon (p * l) (q * l) = nrm D hnon l * B D hnon p q := by
  rw [B_eq_tr_mul_bar D hnon (p * l) (q * l),
      cd_bar_orth D Q (cd_mul_orth_mem D Q hl hq),
      cd_mul_both D Q hl hp hq, tr_mul_nuc D hnon (nrm_isNuc D hnon l),
      tr_mul_comm D hnon, B_eq_tr_mul_bar D hnon]

/-! Construct a quaternion subalgebra `Q ∋ a` and `l ∈ Q^\perp \ {0}` with `R = Q ⊕ Q * l` -/

lemma exists_quat_cd_decomp (hnon : ¬ ∀ x y z : R, Assoc x y z = 0) {a : R} (ha : ¬ IsNuc a) :
    ∃ (Q : SubAlgQ R) (l : R),
      a ∈ Q.carrier ∧
      (∀ p q r, p ∈ Q.carrier → q ∈ Q.carrier → r ∈ Q.carrier → p * q * r = p * (q * r)) ∧
      l ≠ 0 ∧
      (∀ q ∈ Q.carrier, B D hnon q l = 0) ∧
      (∀ x : R, ∃ q₁ q₂ : R, q₁ ∈ Q.carrier ∧ q₂ ∈ Q.carrier ∧ x = q₁ + q₂ * l) ∧
      (∀ q₁ q₂ : R, q₁ ∈ Q.carrier → q₂ ∈ Q.carrier → q₁ + q₂ * l = 0 → q₁ = 0 ∧ q₂ = 0) := by
  -- Step 1: Pick `u` with `tr u = 1`, and `j ∈ K^\perp \ {0}` such that `a ∈ K + K * j` where `K = F + F * u`!
  have hex_uj : ∃ u j : R, tr D hnon u = 1 ∧ B D hnon 1 j = 0 ∧ B D hnon u j = 0 ∧ j ≠ 0 ∧
      (∃ α β γ δ : R, IsNuc α ∧ IsNuc β ∧ IsNuc γ ∧ IsNuc δ ∧
        a = (α + β * u) + (γ + δ * u) * j) := by
    by_cases hta : tr D hnon a = 0
    · obtain ⟨u₀, hu₀⟩ := exists_tr_ne_zero D hnon
      set u := dinv D (tr D hnon u₀) * u₀
      have htu : tr D hnon u = 1 := by
        rw [tr_mul_nuc D hnon (isNuc_dinv D (tr_isNuc D hnon u₀) hu₀), dinv_mul_D D hu₀]
      set α := B D hnon a u
      have hα_nuc : IsNuc α := B_isNuc D hnon a u
      set j := a + α
      have hj_ne : j ≠ 0 := by
        intro h0; apply ha
        rw [eq_of_add_eq_zero_c2 D.char_two h0]; exact hα_nuc
      have hj1 : B D hnon 1 j = 0 := by
        rw [B_one_left D hnon, tr_add_nuc D hnon a hα_nuc, hta]
      have hju : B D hnon u j = 0 := by
        rw [B_add_right D hnon, B_symm D hnon u a,
            ← mul_one α, B_mul_nuc_right D hnon hα_nuc, B_one_right D hnon, htu, mul_one,
            add_self_c2 D.char_two]
      refine ⟨u, j, htu, hj1, hju, hj_ne, α, 0, 1, 0, hα_nuc, isNuc_zero, isNuc_one D, isNuc_zero, ?_⟩
      rw [zero_mul, add_zero, add_zero, one_mul]
      change a = α + (a + α)
      rw [add_comm a α, add_cancel_left_c2 D.char_two]
    · set u := dinv D (tr D hnon a) * a
      have htu : tr D hnon u = 1 := by
        rw [tr_mul_nuc D hnon (isNuc_dinv D (tr_isNuc D hnon a) hta), dinv_mul_D D hta]
      -- Find j ∉ K with B 1 j = 0, B u j = 0
      have hex_j : ∃ j : R, B D hnon 1 j = 0 ∧ B D hnon u j = 0 ∧ j ≠ 0 := by
        have hnotK : ∃ w : R, ¬ ∃ c₁ c₂ : R, IsNuc c₁ ∧ IsNuc c₂ ∧ w = c₁ + c₂ * u := by
          by_contra hall
          push_neg at hall
          apply hnon
          intro x y z
          obtain ⟨a₁, a₂, ha₁, ha₂, rfl⟩ := hall x
          obtain ⟨b₁, b₂, hb₁, hb₂, rfl⟩ := hall y
          obtain ⟨c₁, c₂, hc₁, hc₂, rfl⟩ := hall z
          have hz1 : ∀ p q, Assoc p a₁ q = 0 := fun p q => by
            rw [assoc_swap12 D.char_two D.left_alt]; exact ha₁ p q
          have hz2 : ∀ p q, Assoc p q a₁ = 0 := fun p q => by
            rw [assoc_swap13 D.char_two D.left_alt D.right_alt]; exact ha₁ q p
          have hz3 : ∀ p q, Assoc p b₁ q = 0 := fun p q => by
            rw [assoc_swap12 D.char_two D.left_alt]; exact hb₁ p q
          have hz4 : ∀ p q, Assoc p q b₁ = 0 := fun p q => by
            rw [assoc_swap13 D.char_two D.left_alt D.right_alt]; exact hb₁ q p
          have hz5 : ∀ p q, Assoc p c₁ q = 0 := fun p q => by
            rw [assoc_swap12 D.char_two D.left_alt]; exact hc₁ p q
          have hz6 : ∀ p q, Assoc p q c₁ = 0 := fun p q => by
            rw [assoc_swap13 D.char_two D.left_alt D.right_alt]; exact hc₁ q p
          simp only [assoc_add_left, assoc_add_mid, assoc_add_right,
              hz1, hz2, hz3, hz4, hz5, hz6, add_zero, zero_add]
          rw [ha₁, zero_add, assoc_mul_nuc_left D ha₂, assoc_swap12 D.char_two D.left_alt u (b₂ * u),
              assoc_mul_nuc_left D hb₂, assoc_self_left D.char_two D.left_alt, mul_zero, mul_zero]
        obtain ⟨w, hw⟩ := hnotK
        set p1 := B D hnon w u
        set p2 := B D hnon w 1
        set j := w + (p1 + p2 * u)
        refine ⟨j, ?_, ?_, ?_⟩
        · rw [B_add_right D hnon, B_add_right D hnon, B_one_left D hnon p1,
              tr_of_isNuc D hnon (B_isNuc D hnon w u), zero_add,
              B_mul_nuc_right D hnon (B_isNuc D hnon w 1), B_one_left D hnon u, htu, mul_one,
              B_symm D hnon 1 w, add_self_c2 D.char_two]
        · rw [B_add_right D hnon, B_add_right D hnon,
              ← mul_one p1, B_mul_nuc_right D hnon (B_isNuc D hnon w u), B_one_right D hnon u, htu, mul_one,
              B_mul_nuc_right D hnon (B_isNuc D hnon w 1), B_self D hnon u, mul_zero, add_zero,
              B_symm D hnon u w, add_self_c2 D.char_two]
        · intro h0; apply hw
          exact ⟨p1, p2, B_isNuc D hnon w u, B_isNuc D hnon w 1, eq_of_add_eq_zero_c2 D.char_two h0⟩
      obtain ⟨j, hj1, hju, hj_ne⟩ := hex_j
      refine ⟨u, j, htu, hj1, hju, hj_ne, 0, tr D hnon a, 0, 0, isNuc_zero, tr_isNuc D hnon a,
        isNuc_zero, isNuc_zero, ?_⟩
      rw [zero_add, zero_mul, add_zero, zero_mul, add_zero,
          mul_dinv_cancel_left_D D hta a]
  obtain ⟨u, j, htu, hj1, hju, hj_ne, a1, a2, a3, a4, ha1, ha2, ha3, ha4, ha_eq⟩ := hex_uj
  -- Build K = F + F * u as a SubAlgQ
  let K : SubAlgQ R := {
    carrier := {p | ∃ c₁ c₂ : R, IsNuc c₁ ∧ IsNuc c₂ ∧ p = c₁ + c₂ * u}
    one_mem := ⟨1, 0, isNuc_one D, isNuc_zero, by rw [zero_mul, add_zero]⟩
    add_mem := by
      rintro _ _ ⟨c₁, c₂, hc₁, hc₂, rfl⟩ ⟨d₁, d₂, hd₁, hd₂, rfl⟩
      refine ⟨c₁ + d₁, c₂ + d₂, isNuc_add hc₁ hd₁, isNuc_add hc₂ hd₂, ?_⟩
      rw [add_mul]; abel
    mul_mem := by
      rintro _ _ ⟨c₁, c₂, hc₁, hc₂, rfl⟩ ⟨d₁, d₂, hd₁, hd₂, rfl⟩
      have hu2 : u * u = u + nrm D hnon u := by
        have h := sq_eq_tr_add_nrm D hnon u; rw [htu, one_mul] at h; exact h
      refine ⟨c₁ * d₁ + c₂ * d₂ * nrm D hnon u, c₁ * d₂ + c₂ * d₁ + c₂ * d₂,
        isNuc_add (isNuc_mul D hc₁ hd₁) (isNuc_mul D (isNuc_mul D hc₂ hd₂) (nrm_isNuc D hnon u)),
        isNuc_add (isNuc_add (isNuc_mul D hc₁ hd₂) (isNuc_mul D hc₂ hd₁)) (isNuc_mul D hc₂ hd₂), ?_⟩
      have ht1 : c₁ * (d₂ * u) = c₁ * d₂ * u := (isNuc_assoc_left D hc₁ d₂ u).symm
      have ht2 : c₂ * u * d₁ = c₂ * d₁ * u := by
        rw [isNuc_assoc_right D hd₁, ← isNuc_comm D hnon hd₁ u, ← isNuc_assoc_left D hc₂]
      have hcd : (c₂ * u) * (d₂ * u) = c₂ * d₂ * (u * u) := by
        calc (c₂ * u) * (d₂ * u) = c₂ * (u * (d₂ * u)) := isNuc_assoc_left D hc₂ _ _
          _ = c₂ * (u * d₂ * u) := by rw [isNuc_assoc_mid D hd₂]
          _ = c₂ * (d₂ * u * u) := by rw [← isNuc_comm D hnon hd₂ u]
          _ = c₂ * (d₂ * (u * u)) := by rw [isNuc_assoc_left D hd₂]
          _ = c₂ * d₂ * (u * u) := (isNuc_assoc_left D hc₂ _ _).symm
      rw [add_mul, mul_add, mul_add, ht1, ht2, hcd, hu2, mul_add, add_mul, add_mul]
      abel
    nuc_mul_mem := by
      rintro c _ hc ⟨c₁, c₂, hc₁, hc₂, rfl⟩
      refine ⟨c * c₁, c * c₂, isNuc_mul D hc hc₁, isNuc_mul D hc hc₂, ?_⟩
      rw [mul_add, isNuc_assoc_left D hc]
  }
  have hK_comm : ∀ p q, p ∈ K.carrier → q ∈ K.carrier → p * q = q * p := by
    rintro _ _ ⟨c₁, c₂, hc₁, hc₂, rfl⟩ ⟨d₁, d₂, hd₁, hd₂, rfl⟩
    rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add]
    have h1 : c₁ * d₁ = d₁ * c₁ := isNuc_comm D hnon hc₁ d₁
    have h2 : c₁ * (d₂ * u) = d₂ * u * c₁ := isNuc_comm D hnon hc₁ (d₂ * u)
    have h3 : c₂ * u * d₁ = d₁ * (c₂ * u) := (isNuc_comm D hnon hd₁ (c₂ * u)).symm
    have h4 : (c₂ * u) * (d₂ * u) = (d₂ * u) * (c₂ * u) := by
      have ha : ∀ p₁ p₂, IsNuc p₁ → IsNuc p₂ → (p₁ * u) * (p₂ * u) = p₁ * p₂ * (u * u) := by
        intro p₁ p₂ hp₁ hp₂
        calc (p₁ * u) * (p₂ * u) = p₁ * (u * (p₂ * u)) := isNuc_assoc_left D hp₁ _ _
          _ = p₁ * (u * p₂ * u) := by rw [isNuc_assoc_mid D hp₂]
          _ = p₁ * (p₂ * u * u) := by rw [isNuc_comm D hnon hp₂ u]
          _ = p₁ * (p₂ * (u * u)) := by rw [isNuc_assoc_left D hp₂]
          _ = p₁ * p₂ * (u * u) := (isNuc_assoc_left D hp₁ _ _).symm
      rw [ha c₂ d₂ hc₂ hd₂, ha d₂ c₂ hd₂ hc₂, isNuc_comm D hnon hc₂ d₂]
    rw [h1, h2, h3, h4]; abel
  have hK_assoc : ∀ p q r, p ∈ K.carrier → q ∈ K.carrier → r ∈ K.carrier → p * q * r = p * (q * r) := by
    rintro _ _ _ ⟨c₁, c₂, hc₁, hc₂, rfl⟩ ⟨d₁, d₂, hd₁, hd₂, rfl⟩ ⟨e₁, e₂, he₁, he₂, rfl⟩
    apply eq_of_add_eq_zero_c2 D.char_two
    change Assoc _ _ _ = 0
    have hz1 : ∀ p q, Assoc p c₁ q = 0 := fun p q => by rw [assoc_swap12 D.char_two D.left_alt]; exact hc₁ p q
    have hz2 : ∀ p q, Assoc p d₁ q = 0 := fun p q => by rw [assoc_swap12 D.char_two D.left_alt]; exact hd₁ p q
    have hz3 : ∀ p q, Assoc p q e₁ = 0 := fun p q => by rw [assoc_swap13 D.char_two D.left_alt D.right_alt]; exact he₁ q p
    simp only [assoc_add_left, assoc_add_mid, assoc_add_right, hc₁, hz2, hz3,
        assoc_mul_nuc_left D hc₂, assoc_swap12 D.char_two D.left_alt _ (d₂ * u),
        assoc_mul_nuc_left D hd₂, assoc_swap13 D.char_two D.left_alt D.right_alt _ _ (e₂ * u),
        assoc_mul_nuc_left D he₂, assoc_self_left D.char_two D.left_alt,
        assoc_self_right D.char_two D.right_alt, mul_zero, add_zero, zero_add]
  have hj_orth : ∀ q ∈ K.carrier, B D hnon q j = 0 := by
    rintro _ ⟨c₁, c₂, hc₁, hc₂, rfl⟩
    rw [B_add_left D hnon, ← mul_one c₁, B_mul_nuc_left D hnon hc₁, hj1, mul_zero, zero_add,
        B_mul_nuc_left D hnon hc₂, hju, mul_zero]
  -- Projection onto K:
  have hprojK : ∀ x : R, ∃ k : R, k ∈ K.carrier ∧ ∀ q ∈ K.carrier, B D hnon q (x + k) = 0 := by
    intro x
    set p1 := B D hnon x u
    set p2 := B D hnon x 1
    refine ⟨p1 + p2 * u, ⟨p1, p2, B_isNuc D hnon x u, B_isNuc D hnon x 1, rfl⟩, ?_⟩
    rintro _ ⟨c₁, c₂, hc₁, hc₂, rfl⟩
    rw [B_add_left D hnon, ← mul_one c₁, B_mul_nuc_left D hnon hc₁, B_mul_nuc_left D hnon hc₂]
    have h1 : B D hnon 1 (x + (p1 + p2 * u)) = 0 := by
      rw [B_add_right D hnon, B_add_right D hnon, B_one_left D hnon p1,
          tr_of_isNuc D hnon (B_isNuc D hnon x u), zero_add,
          B_mul_nuc_right D hnon (B_isNuc D hnon x 1), B_one_left D hnon u, htu, mul_one,
          B_symm D hnon 1 x, add_self_c2 D.char_two]
    have h2 : B D hnon u (x + (p1 + p2 * u)) = 0 := by
      rw [B_add_right D hnon, B_add_right D hnon, ← mul_one p1,
          B_mul_nuc_right D hnon (B_isNuc D hnon x u), B_one_right D hnon u, htu, mul_one,
          B_mul_nuc_right D hnon (B_isNuc D hnon x 1), B_self D hnon u, mul_zero, add_zero,
          B_symm D hnon u x, add_self_c2 D.char_two]
    rw [h1, h2, mul_zero, mul_zero, add_zero]
  have hK_nondeg : ∀ k ∈ K.carrier, (∀ q ∈ K.carrier, B D hnon q k = 0) → k = 0 := by
    rintro _ ⟨c₁, c₂, hc₁, hc₂, rfl⟩ hk
    have h1 := hk 1 K.one_mem
    rw [B_one_left D hnon, tr_add D hnon, tr_of_isNuc D hnon hc₁, zero_add,
        tr_mul_nuc D hnon hc₂, htu, mul_one] at h1
    subst h1
    rw [zero_mul, add_zero] at hk ⊢
    have h2 := hk u ⟨0, 1, isNuc_zero, isNuc_one D, by rw [zero_add, one_mul]⟩
    rw [← mul_one c₁, B_mul_nuc_right D hnon hc₁, B_one_right D hnon u, htu, mul_one] at h2
    exact h2
  -- Build Q = K + K * j as a SubAlgQ!
  set β := nrm D hnon j
  have hβ_nuc : IsNuc β := nrm_isNuc D hnon j
  have hβ_ne : β ≠ 0 := mt (nrm_eq_zero_iff D hnon j).mp hj_ne
  let Q : SubAlgQ R := {
    carrier := {x | ∃ p₁ p₂ : R, p₁ ∈ K.carrier ∧ p₂ ∈ K.carrier ∧ x = p₁ + p₂ * j}
    one_mem := ⟨1, 0, K.one_mem, K.zero_mem, by rw [zero_mul, add_zero]⟩
    add_mem := by
      rintro _ _ ⟨p₁, p₂, hp₁, hp₂, rfl⟩ ⟨q₁, q₂, hq₁, hq₂, rfl⟩
      refine ⟨p₁ + q₁, p₂ + q₂, K.add_mem hp₁ hq₁, K.add_mem hp₂ hq₂, ?_⟩
      rw [add_mul]; abel
    mul_mem := by
      rintro _ _ ⟨p₁, p₂, hp₁, hp₂, rfl⟩ ⟨q₁, q₂, hq₁, hq₂, rfl⟩
      refine ⟨p₁ * q₁ + β * (bar D hnon q₂ * p₂), q₂ * p₁ + p₂ * bar D hnon q₁,
        K.add_mem (K.mul_mem hp₁ hq₁) (K.nuc_mul_mem hβ_nuc (K.mul_mem (K.bar_mem D hq₂) hp₂)),
        K.add_mem (K.mul_mem hq₂ hp₁) (K.mul_mem hp₂ (K.bar_mem D hq₁)), ?_⟩
      rw [add_mul, mul_add, mul_add, cd_mul_left D K hj_orth hp₁ hq₂,
          cd_mul_right D K hj_orth hp₂ hq₁, cd_mul_both D K hj_orth hp₂ hq₂, add_mul]
      abel
    nuc_mul_mem := by
      rintro c _ hc ⟨p₁, p₂, hp₁, hp₂, rfl⟩
      refine ⟨c * p₁, c * p₂, K.nuc_mul_mem hc hp₁, K.nuc_mul_mem hc hp₂, ?_⟩
      rw [mul_add, isNuc_assoc_left D hc]
  }
  have ha_Q : a ∈ Q.carrier :=
    ⟨a1 + a2 * u, a3 + a4 * u, ⟨a1, a2, ha1, ha2, rfl⟩, ⟨a3, a4, ha3, ha4, rfl⟩, ha_eq⟩
  -- Prove Q is associative!
  have hQ_assoc : ∀ x y z, x ∈ Q.carrier → y ∈ Q.carrier → z ∈ Q.carrier → x * y * z = x * (y * z) := by
    rintro _ _ _ ⟨p₁, p₂, hp₁, hp₂, rfl⟩ ⟨q₁, q₂, hq₁, hq₂, rfl⟩ ⟨r₁, r₂, hr₁, hr₂, rfl⟩
    have hmul : ∀ {x₁ x₂ y₁ y₂}, x₁ ∈ K.carrier → x₂ ∈ K.carrier → y₁ ∈ K.carrier → y₂ ∈ K.carrier →
        (x₁ + x₂ * j) * (y₁ + y₂ * j) =
        (x₁ * y₁ + β * (bar D hnon y₂ * x₂)) + (y₂ * x₁ + x₂ * bar D hnon y₁) * j := by
      intro x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂
      rw [add_mul, mul_add, mul_add, cd_mul_left D K hj_orth hx₁ hy₂,
          cd_mul_right D K hj_orth hx₂ hy₁, cd_mul_both D K hj_orth hx₂ hy₂, add_mul]; abel
    have hxy1 : p₁ * q₁ + β * (bar D hnon q₂ * p₂) ∈ K.carrier :=
      K.add_mem (K.mul_mem hp₁ hq₁) (K.nuc_mul_mem hβ_nuc (K.mul_mem (K.bar_mem D hq₂) hp₂))
    have hxy2 : q₂ * p₁ + p₂ * bar D hnon q₁ ∈ K.carrier :=
      K.add_mem (K.mul_mem hq₂ hp₁) (K.mul_mem hp₂ (K.bar_mem D hq₁))
    have hyz1 : q₁ * r₁ + β * (bar D hnon r₂ * q₂) ∈ K.carrier :=
      K.add_mem (K.mul_mem hq₁ hr₁) (K.nuc_mul_mem hβ_nuc (K.mul_mem (K.bar_mem D hr₂) hq₂))
    have hyz2 : r₂ * q₁ + q₂ * bar D hnon r₁ ∈ K.carrier :=
      K.add_mem (K.mul_mem hr₂ hq₁) (K.mul_mem hq₂ (K.bar_mem D hr₁))
    rw [hmul hp₁ hp₂ hq₁ hq₂, hmul hxy1 hxy2 hr₁ hr₂,
        hmul hq₁ hq₂ hr₁ hr₂, hmul hp₁ hp₂ hyz1 hyz2]
    -- Compare K-components and K*j-components using associativity + commutativity of K and bar!
    have hK1 : (p₁ * q₁ + β * (bar D hnon q₂ * p₂)) * r₁ +
        β * (bar D hnon r₂ * (q₂ * p₁ + p₂ * bar D hnon q₁)) =
        p₁ * (q₁ * r₁ + β * (bar D hnon r₂ * q₂)) +
        β * (bar D hnon (r₂ * q₁ + q₂ * bar D hnon r₁) * p₂) := by
      rw [add_mul, mul_add, mul_add, mul_add, bar_add D hnon, bar_mul D hnon, bar_mul D hnon,
          bar_bar D hnon, add_mul, mul_add]
      have t1 : p₁ * q₁ * r₁ = p₁ * (q₁ * r₁) := hK_assoc _ _ _ hp₁ hq₁ hr₁
      have t2 : β * (bar D hnon q₂ * p₂) * r₁ = β * (r₁ * bar D hnon q₂ * p₂) := by
        rw [isNuc_assoc_left D hβ_nuc, hK_comm _ _ (K.mul_mem (K.bar_mem D hq₂) hp₂) hr₁,
            ← hK_assoc _ _ _ hr₁ (K.bar_mem D hq₂) hp₂]
      have t3 : β * (bar D hnon r₂ * (q₂ * p₁)) = p₁ * (β * (bar D hnon r₂ * q₂)) := by
        rw [← isNuc_assoc_mid D hβ_nuc, ← isNuc_comm D hnon hβ_nuc p₁, isNuc_assoc_left D hβ_nuc,
            hK_comm _ _ hp₁ (K.mul_mem (K.bar_mem D hr₂) hq₂),
            hK_assoc _ _ _ (K.bar_mem D hr₂) hq₂ hp₁]
      have t4 : β * (bar D hnon r₂ * (p₂ * bar D hnon q₁)) = β * (bar D hnon q₁ * bar D hnon r₂ * p₂) := by
        rw [hK_comm _ _ hp₂ (K.bar_mem D hq₁), ← hK_assoc _ _ _ (K.bar_mem D hr₂) (K.bar_mem D hq₁) hp₂,
            hK_comm _ _ (K.bar_mem D hr₂) (K.bar_mem D hq₁)]
      rw [t1, t2, t3, t4]; abel
    have hK2 : r₂ * (p₁ * q₁ + β * (bar D hnon q₂ * p₂)) +
        (q₂ * p₁ + p₂ * bar D hnon q₁) * bar D hnon r₁ =
        (r₂ * q₁ + q₂ * bar D hnon r₁) * p₁ +
        p₂ * bar D hnon (q₁ * r₁ + β * (bar D hnon r₂ * q₂)) := by
      rw [mul_add, add_mul, add_mul, bar_add D hnon, bar_mul D hnon,
          bar_mul_nuc D hnon hβ_nuc, bar_mul D hnon, bar_bar D hnon, mul_add]
      have t1 : r₂ * (p₁ * q₁) = r₂ * q₁ * p₁ := by
        rw [hK_comm _ _ hp₁ hq₁, ← hK_assoc _ _ _ hr₂ hq₁ hp₁]
      have t2 : r₂ * (β * (bar D hnon q₂ * p₂)) = p₂ * (β * (bar D hnon q₂ * r₂)) := by
        rw [← isNuc_assoc_mid D hβ_nuc, ← isNuc_comm D hnon hβ_nuc r₂, isNuc_assoc_left D hβ_nuc,
            ← isNuc_assoc_mid D hβ_nuc, ← isNuc_comm D hnon hβ_nuc p₂, isNuc_assoc_left D hβ_nuc,
            hK_comm _ _ hr₂ (K.mul_mem (K.bar_mem D hq₂) hp₂),
            hK_assoc _ _ _ (K.bar_mem D hq₂) hp₂ hr₂, hK_comm _ _ hp₂ hr₂,
            ← hK_assoc _ _ _ (K.bar_mem D hq₂) hr₂ hp₂, hK_comm _ _ (K.mul_mem (K.bar_mem D hq₂) hr₂) hp₂]
      have t3 : q₂ * p₁ * bar D hnon r₁ = q₂ * bar D hnon r₁ * p₁ := by
        rw [hK_assoc _ _ _ hq₂ hp₁ (K.bar_mem D hr₁), hK_comm _ _ hp₁ (K.bar_mem D hr₁),
            ← hK_assoc _ _ _ hq₂ (K.bar_mem D hr₁) hp₁]
      have t4 : p₂ * bar D hnon q₁ * bar D hnon r₁ = p₂ * (bar D hnon r₁ * bar D hnon q₁) := by
        rw [hK_assoc _ _ _ hp₂ (K.bar_mem D hq₁) (K.bar_mem D hr₁),
            hK_comm _ _ (K.bar_mem D hq₁) (K.bar_mem D hr₁)]
      rw [t1, t2, t3, t4]; abel
    rw [hK1, hK2]
  -- Projection onto Q and non-degeneracy of B on Q:
  have hprojQ : ∀ x : R, ∃ q : R, q ∈ Q.carrier ∧ ∀ r ∈ Q.carrier, B D hnon r (x + q) = 0 := by
    intro x
    obtain ⟨k₁, hk₁, hk₁_orth⟩ := hprojK x
    obtain ⟨k₂', hk₂', hk₂'_orth⟩ := hprojK (x * j)
    set k₂ := dinv D β * k₂'
    have hk₂ : k₂ ∈ K.carrier := K.nuc_mul_mem (isNuc_dinv D hβ_nuc hβ_ne) hk₂'
    refine ⟨k₁ + k₂ * j, ⟨k₁, k₂, hk₁, hk₂, rfl⟩, ?_⟩
    rintro _ ⟨r₁, r₂, hr₁, hr₂, rfl⟩
    rw [B_add_left D hnon, B_add_right D hnon, B_add_right D hnon]
    have h1 : B D hnon r₁ (x + k₁) = 0 := hk₁_orth r₁ hr₁
    have h2 : B D hnon r₁ (k₂ * j) = 0 := cd_mul_orth_mem D K hj_orth hk₂ r₁ hr₁
    have h3 : B D hnon (r₂ * j) k₁ = 0 := by
      rw [B_symm D hnon]; exact cd_mul_orth_mem D K hj_orth hr₂ k₁ hk₁
    have h4 : B D hnon (r₂ * j) x + B D hnon (r₂ * j) (k₂ * j) = 0 := by
      have ha : B D hnon (r₂ * j) x = B D hnon r₂ (x * j) := by
        rw [B_adj_right D hnon, cd_bar_orth D K hj_orth]
      have hb : B D hnon (r₂ * j) (k₂ * j) = B D hnon r₂ k₂' := by
        rw [B_orth_mul_eq D K hj_orth hr₂ hk₂, B_mul_nuc_right D hnon (isNuc_dinv D hβ_nuc hβ_ne),
            ← isNuc_assoc_left D hβ_nuc, mul_dinv_D D hβ_ne, one_mul]
      rw [ha, hb, ← B_add_right D hnon]
      exact hk₂'_orth r₂ hr₂
    calc B D hnon r₁ x + (B D hnon r₁ k₁ + B D hnon r₁ (k₂ * j)) +
          B D hnon (r₂ * j) (x + (k₁ + k₂ * j))
        = B D hnon r₁ (x + k₁) + B D hnon r₁ (k₂ * j) +
          (B D hnon (r₂ * j) k₁ + (B D hnon (r₂ * j) x + B D hnon (r₂ * j) (k₂ * j))) := by
            rw [B_add_right D hnon r₁ x k₁, B_add_right D hnon (r₂ * j), B_add_right D hnon (r₂ * j)]
            abel
      _ = 0 := by simp only [h1, h2, h3, h4, add_zero, zero_add]
  have hQ_nondeg : ∀ q ∈ Q.carrier, (∀ r ∈ Q.carrier, B D hnon r q = 0) → q = 0 := by
    rintro _ ⟨p₁, p₂, hp₁, hp₂, rfl⟩ hq
    have hp1 : p₁ = 0 := by
      apply hK_nondeg p₁ hp₁
      intro r hr
      have h := hq r ⟨r, 0, hr, K.zero_mem, by rw [zero_mul, add_zero]⟩
      rw [B_add_right D hnon, cd_mul_orth_mem D K hj_orth hp₂ r hr, add_zero] at h
      exact h
    subst hp1; rw [zero_add] at hq ⊢
    have hp2 : p₂ = 0 := by
      apply hK_nondeg p₂ hp₂
      intro r hr
      have h := hq (r * j) ⟨0, r, K.zero_mem, hr, by rw [zero_add]⟩
      rw [B_orth_mul_eq D K hj_orth hr hp₂] at h
      rcases mul_eq_zero_D D h with hβ0 | h0
      · exact (hβ_ne hβ0).elim
      · exact h0
    rw [hp2, zero_mul]
  -- Pick `l ∈ Q^\perp \ {0}` (exists because Q is associative and R is not!)
  have hex_l : ∃ l : R, l ≠ 0 ∧ ∀ q ∈ Q.carrier, B D hnon q l = 0 := by
    by_contra hall
    push_neg at hall
    have hRQ : ∀ x : R, x ∈ Q.carrier := by
      intro x
      obtain ⟨q, hq, hq_orth⟩ := hprojQ x
      by_cases hx : x + q = 0
      · rw [eq_of_add_eq_zero_c2 D.char_two hx]; exact hq
      · obtain ⟨r, hr, hne⟩ := hall (x + q) hx
        exact (hne (hq_orth r hr)).elim
    exact hnon fun x y z => by
      change x * y * z + x * (y * z) = 0
      rw [hQ_assoc x y z (hRQ x) (hRQ y) (hRQ z), add_self_c2 D.char_two]
  obtain ⟨l, hl_ne, hl_orth⟩ := hex_l
  -- Prove (Q + Q * l)^\perp = {0} via the 6-line [u, j] * (l * w) = 0 proof!
  have hQl_orth_zero : ∀ w : R,
      (∀ q ∈ Q.carrier, B D hnon q w = 0) →
      (∀ q ∈ Q.carrier, B D hnon (q * l) w = 0) → w = 0 := by
    intro w hwQ hwQl
    have hcomm_Ql : ∀ q ∈ Q.carrier, q * l * w = w * (q * l) := by
      intro q hq
      have hc := comm_eq_tr_add_B D hnon (q * l) w
      rw [cd_tr_orth D Q hwQ, cd_tr_orth D Q (cd_mul_orth_mem D Q hl_orth hq),
          zero_mul, zero_mul, add_zero, hwQl q hq, add_zero] at hc
      exact eq_of_add_eq_zero_c2 D.char_two hc
    have hlw_orth : ∀ q ∈ Q.carrier, B D hnon q (l * w) = 0 := by
      intro q hq
      rw [B_symm D hnon, B_adj_left D hnon, B_symm D hnon, cd_bar_orth D Q hl_orth]
      have hlq : l * q = bar D hnon q * l := by
        have h := cd_comm_orth D Q hl_orth (Q.bar_mem D (hnon := hnon) hq)
        rw [bar_bar D hnon] at h; exact h.symm
      rw [hlq]
      exact hwQl (bar D hnon q) (Q.bar_mem D hq)
    have hstep : ∀ {w' : R},
        (∀ q ∈ Q.carrier, B D hnon q w' = 0) →
        (∀ q ∈ Q.carrier, B D hnon (q * l) w' = 0) →
        ∀ p ∈ Q.carrier, p * (l * w') = bar D hnon p * w' * l := by
      intro w' hw'Q hw'Ql p hp
      have hc_pw' : w' * p = bar D hnon p * w' := by
        have h := cd_comm_orth D Q hw'Q (Q.bar_mem D (hnon := hnon) hp)
        rw [bar_bar D hnon] at h; exact h.symm
      have hc_plw' : p * l * w' = w' * (p * l) := by
        have hc := comm_eq_tr_add_B D hnon (p * l) w'
        rw [cd_tr_orth D Q hw'Q, cd_tr_orth D Q (cd_mul_orth_mem D Q hl_orth hp),
            zero_mul, zero_mul, add_zero, hw'Ql p hp, add_zero] at hc
        exact eq_of_add_eq_zero_c2 D.char_two hc
      have h1 : w' * (p * l) = bar D hnon p * w' * l + Assoc w' p l := by
        have ha := mul_assoc_eq_add D.char_two w' p l
        rw [hc_pw'] at ha
        calc w' * (p * l) = (w' * (p * l) + Assoc w' p l) + Assoc w' p l :=
              (add_cancel_twice_c2 D.char_two _ _).symm
          _ = bar D hnon p * w' * l + Assoc w' p l := by rw [← ha]
      rw [← hc_plw', assoc_cyc1 D.char_two D.left_alt D.right_alt w' p l] at h1
      simp only [Assoc] at h1
      have h2 : p * (l * w') + bar D hnon p * w' * l = 0 := by
        have h0 := congrArg (· + p * l * w') h1
        rw [add_self_c2 D.char_two] at h0
        calc p * (l * w') + bar D hnon p * w' * l
            = bar D hnon p * w' * l + (p * l * w' + p * (l * w')) + p * l * w' := by
                have hc := add_self_c2 D.char_two (p * l * w')
                calc p * (l * w') + bar D hnon p * w' * l
                    = (p * l * w' + p * l * w') + (p * (l * w') + bar D hnon p * w' * l) := by
                        rw [hc, zero_add]
                  _ = _ := by abel
          _ = 0 := h0.symm
      exact eq_of_add_eq_zero_c2 D.char_two h2
    have hcomm_prod : ∀ p q, p ∈ Q.carrier → q ∈ Q.carrier → Comm p q * (l * w) = 0 := by
      intro p q hp hq
      have h1 : (p * q) * (l * w) = bar D hnon q * bar D hnon p * w * l := by
        rw [hstep hwQ hwQl (p * q) (Q.mul_mem hp hq), bar_mul D hnon]
      have hqw_Q : ∀ r ∈ Q.carrier, B D hnon r (bar D hnon q * w) = 0 := by
        intro r hr
        rw [B_symm D hnon, B_adj_left D hnon, bar_bar D hnon, B_symm D hnon]
        exact hwQ _ (Q.mul_mem hq hr)
      have hqw_Ql : ∀ r ∈ Q.carrier, B D hnon (r * l) (bar D hnon q * w) = 0 := by
        intro r hr
        rw [B_symm D hnon, B_adj_left D hnon, bar_bar D hnon, B_symm D hnon,
            cd_mul_left D Q hl_orth hq hr]
        exact hwQl _ (Q.mul_mem hr hq)
      have hqw_comm_l : l * (bar D hnon q * w) = bar D hnon q * w * l := by
        have hc := comm_eq_tr_add_B D hnon l (bar D hnon q * w)
        rw [cd_tr_orth D Q hl_orth, cd_tr_orth D Q hqw_Q, zero_mul, zero_mul, add_zero] at hc
        have hbl : B D hnon l (bar D hnon q * w) = 0 := by
          have h := hqw_Ql 1 Q.one_mem; rw [one_mul] at h; exact h
        rw [hbl, add_zero] at hc
        exact eq_of_add_eq_zero_c2 D.char_two hc
      have h2 : (q * p) * (l * w) = bar D hnon q * bar D hnon p * w * l := by
        rw [← cd_mul_left D Q hlw_orth hp hq, hstep hwQ hwQl q hq,
            ← hqw_comm_l, hstep hqw_Q hqw_Ql p hp,
            cd_mul_left D Q hwQ (Q.bar_mem D hp) (Q.bar_mem D hq)]
      rw [Comm, add_mul, h1, h2, add_self_c2 D.char_two]
    have huQ : u ∈ Q.carrier := ⟨u, 0, ⟨0, 1, isNuc_zero, isNuc_one D, by rw [zero_add, one_mul]⟩,
      K.zero_mem, by rw [zero_mul, add_zero]⟩
    have hjQ : j ∈ Q.carrier := ⟨0, 1, K.zero_mem, K.one_mem, by rw [zero_add, one_mul]⟩
    have huj_ne : Comm u j ≠ 0 := by
      have hc := comm_eq_tr_add_B D hnon u j
      rw [htu, one_mul, cd_tr_orth D K hj_orth, zero_mul, zero_add, hju, add_zero] at hc
      rw [hc]; exact hj_ne
    have h0 := hcomm_prod u j huQ hjQ
    rcases mul_eq_zero_D D h0 with h1 | h2
    · exact (huj_ne h1).elim
    · rcases mul_eq_zero_D D h2 with h3 | h4
      · exact (hl_ne h3).elim
      · exact h4
  -- Now prove R = Q ⊕ Q * l via explicit projection onto Q and Q * l!
  set γ := nrm D hnon l
  have hγ_nuc : IsNuc γ := nrm_isNuc D hnon l
  have hγ_ne : γ ≠ 0 := mt (nrm_eq_zero_iff D hnon l).mp hl_ne
  refine ⟨Q, l, ha_Q, hQ_assoc, hl_ne, hl_orth, ?_, ?_⟩
  · intro x
    obtain ⟨q₁, hq₁, hq₁_orth⟩ := hprojQ x
    obtain ⟨q₂', hq₂', hq₂'_orth⟩ := hprojQ (x * l)
    set q₂ := dinv D γ * q₂'
    have hq₂ : q₂ ∈ Q.carrier := Q.nuc_mul_mem (isNuc_dinv D hγ_nuc hγ_ne) hq₂'
    refine ⟨q₁, q₂, hq₁, hq₂, ?_⟩
    apply eq_of_add_eq_zero_c2 D.char_two
    apply hQl_orth_zero (x + (q₁ + q₂ * l))
    · intro r hr
      rw [B_add_right D hnon, B_add_right D hnon, cd_mul_orth_mem D Q hl_orth hq₂ r hr,
          add_zero, ← B_add_right D hnon]
      exact hq₁_orth r hr
    · intro r hr
      rw [B_add_right D hnon, B_add_right D hnon]
      have h1 : B D hnon (r * l) q₁ = 0 := by
        rw [B_symm D hnon]; exact cd_mul_orth_mem D Q hl_orth hr q₁ hq₁
      have h2 : B D hnon (r * l) x = B D hnon r (x * l) := by
        rw [B_adj_right D hnon, cd_bar_orth D Q hl_orth]
      have h3 : B D hnon (r * l) (q₂ * l) = B D hnon r q₂' := by
        rw [B_orth_mul_eq D Q hl_orth hr hq₂, B_mul_nuc_right D hnon (isNuc_dinv D hγ_nuc hγ_ne),
            ← isNuc_assoc_left D hγ_nuc, mul_dinv_D D hγ_ne, one_mul]
      rw [h1, zero_add, h2, h3, ← B_add_right D hnon]
      exact hq₂'_orth r hr
  · intro q₁ q₂ hq₁ hq₂ hsum
    have hq1_zero : q₁ = 0 := by
      apply hQ_nondeg q₁ hq₁
      intro r hr
      have h0 : B D hnon r (q₁ + q₂ * l) = 0 := by rw [hsum, B_eq_tr_mul_bar D hnon, bar_of_isNuc D hnon isNuc_zero, mul_zero, tr_of_isNuc D hnon isNuc_zero]
      rw [B_add_right D hnon, cd_mul_orth_mem D Q hl_orth hq₂ r hr, add_zero] at h0
      exact h0
    subst hq1_zero
    rw [zero_add] at hsum
    rcases mul_eq_zero_D D hsum with h2 | hl0
    · exact ⟨rfl, h2⟩
    · exact (hl_ne hl0).elim

/-! ### Part 5: Constructing `φ : R ≃+ R` with `φ(x * y) = φ(x) * (a * φ(y))` and Middle Moufang isotopy -/

lemma exists_twisted_aut {a : R} (ha : a ≠ 0) :
    ∃ φ : R ≃+ R, ∀ x y : R, φ (x * y) = φ x * (a * φ y) := by
  by_cases ha_nuc : IsNuc a
  · -- Case 1: `a ∈ N(R)`: `φ(x) = a⁻¹ * x` works directly!
    have hinv_nuc : IsNuc (dinv D a) := isNuc_dinv D ha_nuc ha
    refine ⟨{
      toFun := fun x => dinv D a * x
      invFun := fun x => a * x
      left_inv := fun x => mul_dinv_cancel_left_D D ha x
      right_inv := fun x => dinv_mul_cancel_left_D D ha x
      map_add' := fun x y => mul_add (dinv D a) x y
    }, ?_⟩
    intro x y
    change dinv D a * (x * y) = dinv D a * x * (a * (dinv D a * y))
    rw [mul_dinv_cancel_left_D D ha y, isNuc_assoc_left D hinv_nuc x y]
  · -- Case 2: `a ∉ N(R)` ⇒ `R` is non-associative!
    have hnon : ¬ ∀ x y z : R, Assoc x y z = 0 := fun hall => ha_nuc (fun x y => hall a x y)
    obtain ⟨Q, l, ha_Q, hQ_assoc, hl_ne, hl_orth, hdecomp, huniq⟩ := exists_quat_cd_decomp D hnon ha_nuc
    set γ := nrm D hnon l
    have hγ_nuc : IsNuc γ := nrm_isNuc D hnon l
    have ha_inv_Q : dinv D a ∈ Q.carrier := by
      have hna0 : nrm D hnon a ≠ 0 := mt (nrm_eq_zero_iff D hnon a).mp ha
      rw [dinv_eq_nrm_mul_bar D hnon ha]
      exact Q.nuc_mul_mem (isNuc_dinv D (nrm_isNuc D hnon a) hna0) (Q.bar_mem D ha_Q)
    -- Define φ(q₁ + q₂ * l) = (a⁻¹ * q₁) + (a⁻¹ * q₂) * l and ψ(r₁ + r₂ * l) = (a * r₁) + (a * r₂) * l
    let proj1 : R → R := fun x => Classical.choose (hdecomp x)
    let proj2 : R → R := fun x => Classical.choose (Classical.choose_spec (hdecomp x))
    have hproj1_mem : ∀ x, proj1 x ∈ Q.carrier := fun x =>
      (Classical.choose_spec (Classical.choose_spec (hdecomp x))).1
    have hproj2_mem : ∀ x, proj2 x ∈ Q.carrier := fun x =>
      (Classical.choose_spec (Classical.choose_spec (hdecomp x))).2.1
    have hproj_eq : ∀ x, x = proj1 x + proj2 x * l := fun x =>
      (Classical.choose_spec (Classical.choose_spec (hdecomp x))).2.2
    have hproj_uniq : ∀ {x q₁ q₂}, q₁ ∈ Q.carrier → q₂ ∈ Q.carrier → x = q₁ + q₂ * l →
        proj1 x = q₁ ∧ proj2 x = q₂ := by
      intro x q₁ q₂ hq₁ hq₂ hx
      have hsum : (proj1 x + q₁) + (proj2 x + q₂) * l = 0 := by
        rw [add_mul]
        have h0 : proj1 x + proj2 x * l + (q₁ + q₂ * l) = 0 := by
          rw [← hproj_eq x, ← hx, add_self_c2 D.char_two]
        calc proj1 x + q₁ + (proj2 x * l + q₂ * l)
            = proj1 x + proj2 x * l + (q₁ + q₂ * l) := by abel
          _ = 0 := h0
      obtain ⟨h1, h2⟩ := huniq _ _ (Q.add_mem (hproj1_mem x) hq₁) (Q.add_mem (hproj2_mem x) hq₂) hsum
      exact ⟨eq_of_add_eq_zero_c2 D.char_two h1, eq_of_add_eq_zero_c2 D.char_two h2⟩
    let φfun : R → R := fun x => dinv D a * proj1 x + (dinv D a * proj2 x) * l
    let ψfun : R → R := fun x => a * proj1 x + (a * proj2 x) * l
    have hφ_eval : ∀ {q₁ q₂}, q₁ ∈ Q.carrier → q₂ ∈ Q.carrier →
        φfun (q₁ + q₂ * l) = dinv D a * q₁ + (dinv D a * q₂) * l := by
      intro q₁ q₂ hq₁ hq₂
      obtain ⟨h1, h2⟩ := hproj_uniq hq₁ hq₂ rfl
      simp only [φfun, h1, h2]
    have hψ_eval : ∀ {q₁ q₂}, q₁ ∈ Q.carrier → q₂ ∈ Q.carrier →
        ψfun (q₁ + q₂ * l) = a * q₁ + (a * q₂) * l := by
      intro q₁ q₂ hq₁ hq₂
      obtain ⟨h1, h2⟩ := hproj_uniq hq₁ hq₂ rfl
      simp only [ψfun, h1, h2]
    refine ⟨{
      toFun := φfun
      invFun := ψfun
      left_inv := fun x => by
        have hx := hproj_eq x
        conv_lhs => rw [hx, hφ_eval (hproj1_mem x) (hproj2_mem x),
          hψ_eval (Q.mul_mem ha_inv_Q (hproj1_mem x)) (Q.mul_mem ha_inv_Q (hproj2_mem x)),
          mul_dinv_cancel_left_D D ha, mul_dinv_cancel_left_D D ha]
        exact hx.symm
      right_inv := fun x => by
        have hx := hproj_eq x
        conv_lhs => rw [hx, hψ_eval (hproj1_mem x) (hproj2_mem x),
          hφ_eval (Q.mul_mem ha_Q (hproj1_mem x)) (Q.mul_mem ha_Q (hproj2_mem x)),
          dinv_mul_cancel_left_D D ha, dinv_mul_cancel_left_D D ha]
        exact hx.symm
      map_add' := fun x y => by
        have hx := hproj_eq x
        have hy := hproj_eq y
        have hxy : x + y = (proj1 x + proj1 y) + (proj2 x + proj2 y) * l := by
          rw [add_mul]
          calc x + y = (proj1 x + proj2 x * l) + (proj1 y + proj2 y * l) := by
                conv_lhs => rw [hx, hy]
            _ = proj1 x + proj1 y + (proj2 x * l + proj2 y * l) := by abel
        rw [hxy, hφ_eval (Q.add_mem (hproj1_mem x) (hproj1_mem y))
          (Q.add_mem (hproj2_mem x) (hproj2_mem y))]
        simp only [φfun, mul_add, add_mul]; abel
    }, ?_⟩
    intro x y
    change φfun (x * y) = φfun x * (a * φfun y)
    set p₁ := proj1 x; set p₂ := proj2 x
    set q₁ := proj1 y; set q₂ := proj2 y
    have hp₁ : p₁ ∈ Q.carrier := hproj1_mem x
    have hp₂ : p₂ ∈ Q.carrier := hproj2_mem x
    have hq₁ : q₁ ∈ Q.carrier := hproj1_mem y
    have hq₂ : q₂ ∈ Q.carrier := hproj2_mem y
    have hx : x = p₁ + p₂ * l := hproj_eq x
    have hy : y = q₁ + q₂ * l := hproj_eq y
    have hmul_cd : ∀ {u₁ u₂ v₁ v₂}, u₁ ∈ Q.carrier → u₂ ∈ Q.carrier → v₁ ∈ Q.carrier → v₂ ∈ Q.carrier →
        (u₁ + u₂ * l) * (v₁ + v₂ * l) =
        (u₁ * v₁ + γ * (bar D hnon v₂ * u₂)) + (v₂ * u₁ + u₂ * bar D hnon v₁) * l := by
      intro u₁ u₂ v₁ v₂ hu₁ hu₂ hv₁ hv₂
      rw [add_mul, mul_add, mul_add, cd_mul_left D Q hl_orth hu₁ hv₂,
          cd_mul_right D Q hl_orth hu₂ hv₁, cd_mul_both D Q hl_orth hu₂ hv₂, add_mul]; abel
    have hxy_mul : x * y = (p₁ * q₁ + γ * (bar D hnon q₂ * p₂)) + (q₂ * p₁ + p₂ * bar D hnon q₁) * l := by
      conv_lhs => rw [hx, hy]
      exact hmul_cd hp₁ hp₂ hq₁ hq₂
    rw [hxy_mul,
        hφ_eval (Q.add_mem (Q.mul_mem hp₁ hq₁) (Q.nuc_mul_mem hγ_nuc (Q.mul_mem (Q.bar_mem D hq₂) hp₂)))
          (Q.add_mem (Q.mul_mem hq₂ hp₁) (Q.mul_mem hp₂ (Q.bar_mem D hq₁)))]
    have hφx : φfun x = dinv D a * p₁ + (dinv D a * p₂) * l := by
      conv_lhs => rw [hx]; exact hφ_eval hp₁ hp₂
    have hφy : φfun y = dinv D a * q₁ + (dinv D a * q₂) * l := by
      conv_lhs => rw [hy]; exact hφ_eval hq₁ hq₂
    have haφy : a * φfun y = q₁ + (dinv D a * q₂ * a) * l := by
      rw [hφy, mul_add, mul_dinv_cancel_left_D D ha q₁,
          cd_mul_left D Q hl_orth ha_Q (Q.mul_mem ha_inv_Q hq₂)]
    rw [hφx, haφy,
        hmul_cd (Q.mul_mem ha_inv_Q hp₁) (Q.mul_mem ha_inv_Q hp₂) hq₁
          (Q.mul_mem (Q.mul_mem ha_inv_Q hq₂) ha_Q)]
    -- Check both Q-component and Q*l-component!
    have hcomp1 : dinv D a * (p₁ * q₁ + γ * (bar D hnon q₂ * p₂)) =
        dinv D a * p₁ * q₁ + γ * (bar D hnon (dinv D a * q₂ * a) * (dinv D a * p₂)) := by
      rw [mul_add, hQ_assoc _ _ _ ha_inv_Q hp₁ hq₁,
          ← isNuc_assoc_mid D hγ_nuc, ← isNuc_comm D hnon hγ_nuc (dinv D a), isNuc_assoc_left D hγ_nuc]
      congr 2
      have hna0 : nrm D hnon a ≠ 0 := mt (nrm_eq_zero_iff D hnon a).mp ha
      have hbar_conj : bar D hnon (dinv D a * q₂ * a) = dinv D a * bar D hnon q₂ * a := by
        rw [bar_mul D hnon, bar_mul D hnon, bar_dinv D hnon ha]
        have hba : bar D hnon a = nrm D hnon a * dinv D a := by
          rw [dinv_eq_nrm_mul_bar D hnon ha, ← isNuc_assoc_left D (nrm_isNuc D hnon a),
              mul_dinv_D D hna0, one_mul]
        rw [hba, isNuc_assoc_left D (nrm_isNuc D hnon a),
            ← isNuc_assoc_mid D (isNuc_dinv D (nrm_isNuc D hnon a) hna0),
            ← isNuc_comm D hnon (isNuc_dinv D (nrm_isNuc D hnon a) hna0) (bar D hnon q₂),
            isNuc_assoc_left D (isNuc_dinv D (nrm_isNuc D hnon a) hna0),
            ← isNuc_assoc_mid D (isNuc_dinv D (nrm_isNuc D hnon a) hna0),
            ← isNuc_comm D hnon (isNuc_dinv D (nrm_isNuc D hnon a) hna0) (dinv D a),
            isNuc_assoc_left D (isNuc_dinv D (nrm_isNuc D hnon a) hna0),
            mul_dinv_cancel_left_D D hna0,
            ← hQ_assoc _ _ _ ha_inv_Q (Q.bar_mem D hq₂) ha_Q]
      rw [hbar_conj, hQ_assoc _ _ _ (Q.mul_mem ha_inv_Q (Q.bar_mem D hq₂)) ha_Q (Q.mul_mem ha_inv_Q hp₂),
          mul_dinv_cancel_left_D D ha p₂, hQ_assoc _ _ _ ha_inv_Q (Q.bar_mem D hq₂) hp₂]
    have hcomp2 : dinv D a * (q₂ * p₁ + p₂ * bar D hnon q₁) =
        dinv D a * q₂ * a * (dinv D a * p₁) + dinv D a * p₂ * bar D hnon q₁ := by
      rw [mul_add, hQ_assoc _ _ _ (Q.mul_mem ha_inv_Q hq₂) ha_Q (Q.mul_mem ha_inv_Q hp₁),
          mul_dinv_cancel_left_D D ha p₁, hQ_assoc _ _ _ ha_inv_Q hq₂ hp₁,
          hQ_assoc _ _ _ ha_inv_Q hp₂ (Q.bar_mem D hq₁)]
    rw [hcomp1, hcomp2]

/-! ### Part 6: Middle Moufang isotopy reduction to `R ≃+* R'` -/

theorem schafer_char2 {R' : Type u} [NonAssocRing R']
    (D' : AltDivC2 R')
    (f g h : R ≃+ R')
    (hiso : ∀ x y : R, f x * g y = h (x * y)) :
    Nonempty (R ≃+* R') := by
  -- Step 1: Set c = g⁻¹(1') ≠ 0; replace (f, g, h) by (f₁ x = f (c * x), g₁ y = g (y * c), h₁ z = h (c * z * c))
  set c := g.symm 1
  have hc : c ≠ 0 := by
    intro h0
    have h1 : g c = 1 := g.apply_symm_apply 1
    rw [h0, map_zero] at h1
    exact D'.one_ne_zero h1.symm
  let f₁ : R ≃+ R' := {
    toFun := fun x => f (c * x)
    invFun := fun y => dinv D c * f.symm y
    left_inv := fun x => by simp [dinv_mul_cancel_left_D D hc]
    right_inv := fun y => by simp [mul_dinv_cancel_left_D D hc]
    map_add' := fun x y => by simp [mul_add]
  }
  let g₁ : R ≃+ R' := {
    toFun := fun x => g (x * c)
    invFun := fun y => g.symm y * dinv D c
    left_inv := fun x => by simp [mul_dinv_cancel_right_D D hc]
    right_inv := fun y => by simp [dinv_mul_cancel_right_D D hc]
    map_add' := fun x y => by simp [add_mul]
  }
  let h₁ : R ≃+ R' := {
    toFun := fun x => h (c * x * c)
    invFun := fun y => dinv D c * (h.symm y * dinv D c)
    left_inv := fun x => by simp [mul_dinv_cancel_right_D D hc, dinv_mul_cancel_left_D D hc]
    right_inv := fun y => by simp [mul_dinv_cancel_left_D D hc, dinv_mul_cancel_right_D D hc]
    map_add' := fun x y => by simp [mul_add, add_mul]
  }
  have hiso₁ : ∀ x y : R, f₁ x * g₁ y = h₁ (x * y) := by
    intro x y
    change f (c * x) * g (y * c) = h (c * (x * y) * c)
    rw [hiso (c * x) (y * c), moufang_mid D.char_two D.left_alt D.right_alt c x y,
        flex_law D.char_two D.left_alt D.right_alt c (x * y)]
  have hg₁1 : g₁ 1 = 1 := by
    change g (1 * c) = 1
    rw [one_mul]
    exact g.apply_symm_apply 1
  have hf₁_eq_h₁ : ∀ x : R, f₁ x = h₁ x := by
    intro x
    have := hiso₁ x 1
    rw [hg₁1, mul_one, mul_one] at this
    exact this
  set d := h₁.symm 1
  have hd : d ≠ 0 := by
    intro h0
    have h1 : h₁ d = 1 := h₁.apply_symm_apply 1
    rw [h0, map_zero] at h1
    exact D'.one_ne_zero h1.symm
  have hg₁_eq : ∀ y : R, g₁ y = h₁ (d * y) := by
    intro y
    have := hiso₁ d y
    rw [hf₁_eq_h₁ d, h₁.apply_symm_apply 1, one_mul] at this
    exact this
  set a := dinv D d
  have ha : a ≠ 0 := dinv_ne_zero_D D hd
  have hmul_h₁ : ∀ u v : R, h₁ u * h₁ v = h₁ (u * (a * v)) := by
    intro u v
    have hgv : g₁ (a * v) = h₁ v := by
      rw [hg₁_eq (a * v), mul_dinv_cancel_left_D D hd v]
    rw [← hf₁_eq_h₁ u, ← hgv, hiso₁ u (a * v)]
  obtain ⟨φ, hφ⟩ := exists_twisted_aut D ha
  refine ⟨{
    toFun := fun x => h₁ (φ x)
    invFun := fun y => φ.symm (h₁.symm y)
    left_inv := fun x => by simp
    right_inv := fun y => by simp
    map_add' := fun x y => by simp
    map_mul' := fun x y => by
      rw [hφ x y, hmul_h₁ (φ x) (φ y)]
  }⟩

end WithDiv

end AltDivChar2

end Mo508118Proof

theorem OMA.solution : type_of% @OMA.S_mo_508118.main := by
  intro R R' _ _ h1 hl hr hdiv h1' hl' hr' hdiv' h2 f g h hiso
  have h2' : (2 : R') = 0 := by
    have hadd : (2 : R') * h 1 = 0 := by
      rw [two_mul, ← map_add, ← two_mul, h2, zero_mul, map_zero]
    have hh1 : h 1 ≠ 0 := by
      intro h0
      have h10 : (1 : R) = 0 := h.injective (by rw [h0, map_zero])
      exact h1 h10
    have D'tmp : ∀ a b : R', a ≠ 0 → (∃! x : R', a * x = b) ∧ ∃! y : R', y * a = b := hdiv'
    obtain ⟨_, ⟨_, _, huniq⟩⟩ := D'tmp (h 1) 0 hh1
    exact (huniq 2 hadd).trans (huniq 0 (zero_mul _)).symm
  exact Mo508118Proof.schafer_char2
    ⟨h1, hl, hr, hdiv, h2⟩ ⟨h1', hl', hr', hdiv', h2'⟩ f g h hiso
