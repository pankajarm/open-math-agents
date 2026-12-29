import OMAStatements.S_oeis_a270008_c2
import Mathlib

/-!
Proof outline. Rule 5 turns a cell ON exactly when it is OFF and has at most one ON neighbor.
From one ON cell, stage 1 is ON everywhere except at the origin, stage 2 is OFF everywhere, and
from then on the plane is ON everywhere at odd stages and OFF everywhere at even stages. Each
transition is checked on the whole plane. So the square [-n, n]^2 holds (2n+1)^2 ON cells for
odd n > 1 and none for even n > 1, the partial sums satisfy a(n+1) = a(n) + count(n+1), and the
two cubic closed forms follow by induction from n = 1.
-/

namespace OMA.P_oeis_a270008_c2
open OMA.S_oeis_a270008_c2 PowerSeries

/-- The rectangle |x| ≤ a, |y| ≤ b. -/
def R (a b x y : ℤ) : Prop := (-a ≤ x ∧ x ≤ a) ∧ (-b ≤ y ∧ y ≤ b)

/-- The 3 by 3 block at the origin together with the cross with arms of length k. -/
def Ev (k x y : ℤ) : Prop := R 1 1 x y ∨ R k 0 x y ∨ R 0 k x y
/-- The two strips of width 3 and half-length k together with the four tips at distance k+1. -/
def Od (k x y : ℤ) : Prop := R 1 k x y ∨ R k 1 x y ∨ R (k + 1) 0 x y ∨ R 0 (k + 1) x y
/-- The origin. -/
def E0 (x y : ℤ) : Prop := x = 0 ∧ y = 0
/-- The cross with arms of length 2. -/
def E4 (x y : ℤ) : Prop := R 2 0 x y ∨ R 0 2 x y
/-- The four neighbors of the origin. -/
def Nbrs (x y : ℤ) : Prop := (R 1 0 x y ∨ R 0 1 x y) ∧ ¬ (x = 0 ∧ y = 0)

lemma val (b : Bool) (p : Prop) (h : b = true ↔ p) :
    (p → b.toNat = 1) ∧ (¬p → b.toNat = 0) := by
  cases b
  · exact ⟨fun hp => by simpa using h.2 hp, fun _ => rfl⟩
  · exact ⟨fun _ => rfl, fun hp => absurd (h.1 rfl) hp⟩

lemma zonesC (x : ℤ) : x ≤ -5 ∨ x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨
    x = 3 ∨ x = 4 ∨ 5 ≤ x := by omega

lemma zonesE (k x : ℤ) : x ≤ -k-2 ∨ x = -k-1 ∨ x = -k ∨ (-k+1 ≤ x ∧ x ≤ -3) ∨ x = -2 ∨ x = -1 ∨
    x = 0 ∨ x = 1 ∨ x = 2 ∨ (3 ≤ x ∧ x ≤ k-1) ∨ x = k ∨ x = k+1 ∨ k+2 ≤ x := by omega

lemma zonesO (k x : ℤ) : x ≤ -k-3 ∨ x = -k-2 ∨ x = -k-1 ∨ x = -k ∨ (-k+1 ≤ x ∧ x ≤ -3) ∨ x = -2 ∨
    x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ (3 ≤ x ∧ x ≤ k-1) ∨ x = k ∨ x = k+1 ∨ x = k+2 ∨ k+3 ≤ x := by
  omega

lemma bit5 (c n1 n2 n3 n4 : Bool) :
    Nat.testBit 5 (c.toNat + 2 * (n1.toNat + n2.toNat + n3.toNat + n4.toNat)) = true ↔
      (c.toNat = 0 ∧ ((n1.toNat + n2.toNat + n3.toNat + n4.toNat) = 0 ∨ (n1.toNat + n2.toNat + n3.toNat + n4.toNat) = 1)) := by
  cases c <;> cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> decide

set_option maxHeartbeats 8000000 in
lemma X0 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ E0 x y)
    (x y : ℤ) :
    Nat.testBit 5 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ E0 x y := by
  rw [bit5]
  have h0 := val _ _ (hs x y)
  have h1 := val _ _ (hs (x-1) y)
  have h2 := val _ _ (hs (x+1) y)
  have h3 := val _ _ (hs x (y-1))
  have h4 := val _ _ (hs x (y+1))
  generalize (s x y).toNat = c0 at *
  generalize (s (x-1) y).toNat = c1 at *
  generalize (s (x+1) y).toNat = c2 at *
  generalize (s x (y-1)).toNat = c3 at *
  generalize (s x (y+1)).toNat = c4 at *
  clear hs
  rcases zonesC x with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx <;>
  rcases zonesC y with hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy <;>
  (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold E0; omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold E0; omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold E0; omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold E0; omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold E0; omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold E0; omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold E0; omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold E0; omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold E0; omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold E0; omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : ¬ E0 x y := by unfold E0; omega) | (have g : ¬(¬ E0 x y) := by unfold E0; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 8000000 in
lemma X1 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ ¬ E0 x y)
    (x y : ℤ) :
    Nat.testBit 5 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ False := by
  rw [bit5]
  have h0 := val _ _ (hs x y)
  have h1 := val _ _ (hs (x-1) y)
  have h2 := val _ _ (hs (x+1) y)
  have h3 := val _ _ (hs x (y-1))
  have h4 := val _ _ (hs x (y+1))
  generalize (s x y).toNat = c0 at *
  generalize (s (x-1) y).toNat = c1 at *
  generalize (s (x+1) y).toNat = c2 at *
  generalize (s x (y-1)).toNat = c3 at *
  generalize (s x (y+1)).toNat = c4 at *
  clear hs
  rcases zonesC x with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx <;>
  rcases zonesC y with hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy <;>
  (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold E0; omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold E0; omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold E0; omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold E0; omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold E0; omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold E0; omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold E0; omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold E0; omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold E0; omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold E0; omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : False := by first | trivial | exact not_false) | (have g : ¬(False) := by first | trivial | exact not_false))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 8000000 in
lemma X2 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ False)
    (x y : ℤ) :
    Nat.testBit 5 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ True := by
  rw [bit5]
  have h0 := val _ _ (hs x y)
  have h1 := val _ _ (hs (x-1) y)
  have h2 := val _ _ (hs (x+1) y)
  have h3 := val _ _ (hs x (y-1))
  have h4 := val _ _ (hs x (y+1))
  generalize (s x y).toNat = c0 at *
  generalize (s (x-1) y).toNat = c1 at *
  generalize (s (x+1) y).toNat = c2 at *
  generalize (s x (y-1)).toNat = c3 at *
  generalize (s x (y+1)).toNat = c4 at *
  clear hs
  rcases zonesC x with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx <;>
  rcases zonesC y with hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy <;>
  (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; first | trivial | exact not_false)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; first | trivial | exact not_false)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; first | trivial | exact not_false)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; first | trivial | exact not_false)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; first | trivial | exact not_false)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; first | trivial | exact not_false)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; first | trivial | exact not_false)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; first | trivial | exact not_false)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; first | trivial | exact not_false)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; first | trivial | exact not_false)))
    clear h0 h1 h2 h3 h4
    (first | (have g : True := by first | trivial | exact not_false) | (have g : ¬(True) := by first | trivial | exact not_false))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 8000000 in
lemma X3 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ True)
    (x y : ℤ) :
    Nat.testBit 5 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ False := by
  rw [bit5]
  have h0 := val _ _ (hs x y)
  have h1 := val _ _ (hs (x-1) y)
  have h2 := val _ _ (hs (x+1) y)
  have h3 := val _ _ (hs x (y-1))
  have h4 := val _ _ (hs x (y+1))
  generalize (s x y).toNat = c0 at *
  generalize (s (x-1) y).toNat = c1 at *
  generalize (s (x+1) y).toNat = c2 at *
  generalize (s x (y-1)).toNat = c3 at *
  generalize (s x (y+1)).toNat = c4 at *
  clear hs
  rcases zonesC x with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx <;>
  rcases zonesC y with hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy <;>
  (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; first | trivial | exact not_false)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; first | trivial | exact not_false)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; first | trivial | exact not_false)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; first | trivial | exact not_false)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; first | trivial | exact not_false)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; first | trivial | exact not_false)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; first | trivial | exact not_false)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; first | trivial | exact not_false)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; first | trivial | exact not_false)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; first | trivial | exact not_false)))
    clear h0 h1 h2 h3 h4
    (first | (have g : False := by first | trivial | exact not_false) | (have g : ¬(False) := by first | trivial | exact not_false))
    subst e0 e1 e2 e3 e4
    simp [g])

lemma step_eq (t : ℕ) (x y : ℤ) : state 5 (t + 1) x y =
    Nat.testBit 5 ((state 5 t x y).toNat + 2 * ((state 5 t (x-1) y).toNat +
      (state 5 t (x+1) y).toNat + (state 5 t x (y-1)).toNat + (state 5 t x (y+1)).toNat)) := rfl

lemma st0 (x y : ℤ) : state 5 0 x y = true ↔ E0 x y := by simp [state, E0]
lemma st1 (x y : ℤ) : state 5 1 x y = true ↔ ¬ E0 x y := by rw [step_eq]; exact X0 _ st0 x y
lemma st2 (x y : ℤ) : state 5 2 x y = true ↔ False := by rw [step_eq]; exact X1 _ st1 x y

lemma stages (k : ℕ) (hk : 1 ≤ k) :
    (∀ x y : ℤ, state 5 (2 * k) x y = true ↔ False) ∧
    (∀ x y : ℤ, state 5 (2 * k + 1) x y = true ↔ True) := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨st2, fun x y => ?_⟩
    rw [step_eq]
    exact X2 _ st2 x y
  | succ k hk ih =>
    have hE : ∀ x y : ℤ, state 5 (2 * (k + 1)) x y = true ↔ False := by
      intro x y
      show state 5 (2 * k + 1 + 1) x y = true ↔ False
      rw [step_eq]
      exact X3 _ ih.2 x y
    refine ⟨hE, fun x y => ?_⟩
    rw [step_eq]
    exact X2 _ hE x y

/-- Indicator of the rectangle |x| ≤ a, |y| ≤ b. -/
def I (a b x y : ℤ) : ℤ := if (-a ≤ x ∧ x ≤ a) ∧ (-b ≤ y ∧ y ≤ b) then 1 else 0
/-- Indicator of the interval |x| ≤ a. -/
def J (a x : ℤ) : ℤ := if -a ≤ x ∧ x ≤ a then 1 else 0

lemma I_eq (a b x y : ℤ) : I a b x y = J a x * J b y := by
  unfold I J
  by_cases h1 : -a ≤ x ∧ x ≤ a <;> by_cases h2 : -b ≤ y ∧ y ≤ b <;> simp [h1, h2]

lemma J_sum (t a : ℕ) (h : a ≤ t) :
    ∑ i ∈ Finset.range (2 * t + 1), J (a : ℤ) ((i : ℤ) - t) = 2 * (a : ℤ) + 1 := by
  unfold J
  rw [Finset.sum_boole]
  have e : (Finset.range (2 * t + 1)).filter (fun i : ℕ => -(a : ℤ) ≤ (i : ℤ) - t ∧ (i : ℤ) - t ≤ a)
      = Finset.Icc (t - a) (t + a) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [e, Nat.card_Icc]
  have : t + a + 1 - (t - a) = 2 * a + 1 := by omega
  rw [this]
  push_cast
  ring

lemma rect_sum (t a b : ℕ) (ha : a ≤ t) (hb : b ≤ t) :
    ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
      I (a : ℤ) (b : ℤ) ((i : ℤ) - t) ((j : ℤ) - t) = (2 * (a : ℤ) + 1) * (2 * (b : ℤ) + 1) := by
  simp only [I_eq]
  rw [← Finset.sum_mul_sum, J_sum t a ha, J_sum t b hb]

lemma toNat_ite (b : Bool) (p : Prop) [Decidable p] (h : b = true ↔ p) :
    ((b.toNat : ℕ) : ℤ) = if p then 1 else 0 := by
  by_cases hp : p
  · have := h.2 hp
    simp [this, hp]
  · have : b = false := by
      cases b
      · rfl
      · exact absurd (h.1 rfl) hp
    simp [this, hp]

instance (x y : ℤ) : Decidable (E0 x y) := by unfold E0; infer_instance

/-- The number of ON cells of stage n in the square [-n, n]^2. -/
def cnt (n : ℕ) : ℤ := countOn 5 n

lemma c0 : cnt 0 = 1 := by simp [cnt, countOn, state]

lemma c1 : cnt 1 = 8 := by
  unfold cnt countOn
  have key : ∀ x y : ℤ, ((state 5 1 x y).toNat : ℤ) = 1 - I 0 0 x y := by
    intro x y
    rw [toNat_ite _ _ (st1 x y)]
    unfold I E0
    split_ifs <;> omega
  simp only [key, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have r1 := rect_sum 1 0 0 (by omega) (by omega)
  simp only [Nat.cast_zero] at r1
  norm_num at r1 ⊢
  linarith

lemma cnt_off (n : ℕ) (h : ∀ x y : ℤ, state 5 n x y = true ↔ False) : cnt n = 0 := by
  unfold cnt countOn
  have key : ∀ x y : ℤ, ((state 5 n x y).toNat : ℤ) = 0 := by
    intro x y
    rw [toNat_ite _ _ (h x y), if_neg not_false]
  simp only [key, Finset.sum_const_zero]

lemma cnt_on (n : ℕ) (h : ∀ x y : ℤ, state 5 n x y = true ↔ True) :
    cnt n = (2 * (n : ℤ) + 1) ^ 2 := by
  unfold cnt countOn
  have key : ∀ x y : ℤ, ((state 5 n x y).toNat : ℤ) = 1 := by
    intro x y
    rw [toNat_ite _ _ (h x y), if_pos trivial]
  simp only [key, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

lemma cntE (n : ℕ) (hn : 1 < n) (h : n % 2 = 0) : cnt n = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
  exact cnt_off (2 * k) (stages k (by omega)).1

lemma cntO (n : ℕ) (hn : 1 < n) (h : n % 2 = 1) : cnt n = (2 * (n : ℤ) + 1) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  exact cnt_on (2 * k + 1) (stages k (by omega)).2

lemma a_succ (n : ℕ) : a (n + 1) = a n + cnt (n + 1) := by
  unfold a
  rw [Finset.sum_range_succ _ (n + 1)]
  rfl

lemma s0 : a 0 = 1 := by
  unfold a
  rw [Finset.sum_range_one]
  exact c0
lemma s1 : a 1 = 9 := by rw [a_succ 0, s0, c1]; norm_num

lemma clS : ∀ n : ℕ, 1 ≤ n →
    (n % 2 = 0 → 6 * a n = 4 * (n : ℤ) ^ 3 + 6 * (n : ℤ) ^ 2 - n) ∧
    (n % 2 = 1 → 6 * a n = 4 * (n : ℤ) ^ 3 + 18 * (n : ℤ) ^ 2 + 23 * n + 9) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨fun h => ?_, fun _ => ?_⟩
    · omega
    · rw [s1]; norm_num
  | succ n hn ih =>
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · refine ⟨fun h' => by omega, fun _ => ?_⟩
      have e := ih.1 h
      rw [a_succ, cntO (n + 1) (by omega) (by omega)]
      push_cast
      linear_combination e
    · refine ⟨fun _ => ?_, fun h' => by omega⟩
      have e := ih.2 h
      rw [a_succ, cntE (n + 1) (by omega) (by omega)]
      push_cast
      linear_combination e

lemma s2 : a 2 = 9 := by have h := (clS 2 (by norm_num)).1 (by norm_num); generalize a 2 = A at h ⊢; norm_num at h; linarith
lemma s3 : a 3 = 58 := by have h := (clS 3 (by norm_num)).2 (by norm_num); generalize a 3 = A at h ⊢; norm_num at h; linarith
lemma s4 : a 4 = 58 := by have h := (clS 4 (by norm_num)).1 (by norm_num); generalize a 4 = A at h ⊢; norm_num at h; linarith
lemma s5 : a 5 = 179 := by have h := (clS 5 (by norm_num)).2 (by norm_num); generalize a 5 = A at h ⊢; norm_num at h; linarith
lemma s6 : a 6 = 179 := by have h := (clS 6 (by norm_num)).1 (by norm_num); generalize a 6 = A at h ⊢; norm_num at h; linarith
lemma s7 : a 7 = 404 := by have h := (clS 7 (by norm_num)).2 (by norm_num); generalize a 7 = A at h ⊢; norm_num at h; linarith

lemma evenQ : ∀ n : ℕ, 0 < n → n % 2 = 0 →
    (a n : ℚ) = (4 * (n : ℚ) ^ 3 + 6 * (n : ℚ) ^ 2 - (n : ℚ)) / 6 := by
  intro n hn h
  have h1 := (clS n hn).1 h
  have h2 : (6 : ℚ) * ((a n : ℤ) : ℚ) = 4 * (n : ℚ) ^ 3 + 6 * (n : ℚ) ^ 2 - n := by exact_mod_cast h1
  rw [eq_div_iff (by norm_num)]
  linarith

lemma oddQ : ∀ n : ℕ, 0 < n → n % 2 = 1 →
    (a n : ℚ) = (4 * (n : ℚ) ^ 3 + 18 * (n : ℚ) ^ 2 + 23 * (n : ℚ) + 9) / 6 := by
  intro n hn h
  have h1 := (clS n hn).2 h
  have h2 : (6 : ℚ) * ((a n : ℤ) : ℚ) = 4 * (n : ℚ) ^ 3 + 18 * (n : ℚ) ^ 2 + 23 * n + 9 := by
    exact_mod_cast h1
  rw [eq_div_iff (by norm_num)]
  linarith

lemma ratF : ∀ n : ℕ, 0 < n → (a n : ℚ) = (9 - 9 * (-1) ^ n + (22 - 24 * (-1) ^ n) * (n : ℚ) - 12 * (-2 + (-1) ^ n)
      * (n : ℚ) ^ 2 + 8 * (n : ℚ) ^ 3) / 12 := by
  intro n hn
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have hp : (-1 : ℚ) ^ n = 1 := Even.neg_one_pow (Nat.even_iff.2 h)
    rw [evenQ n hn h, hp]
    ring
  · have hp : (-1 : ℚ) ^ n = -1 := Odd.neg_one_pow (Nat.odd_iff.2 h)
    rw [oddQ n hn h, hp]
    ring

lemma recAbs (f : ℕ → ℤ)
    (hf : ∀ n : ℕ, 1 ≤ n →
      (n % 2 = 0 → 6 * f n = 4 * (n : ℤ) ^ 3 + 6 * (n : ℤ) ^ 2 - n) ∧
      (n % 2 = 1 → 6 * f n = 4 * (n : ℤ) ^ 3 + 18 * (n : ℤ) ^ 2 + 23 * n + 9))
    (m : ℕ) (hm : 1 ≤ m) : f (m + 7) = f (m + 6) + 3 * f (m + 5) - 3 * f (m + 4)
    - 3 * f (m + 3) + 3 * f (m + 2) + f (m + 1) - f m := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have q0 : (m) % 2 = 0 := by omega
    have q1 : (m + 1) % 2 = 1 := by omega
    have q2 : (m + 2) % 2 = 0 := by omega
    have q3 : (m + 3) % 2 = 1 := by omega
    have q4 : (m + 4) % 2 = 0 := by omega
    have q5 : (m + 5) % 2 = 1 := by omega
    have q6 : (m + 6) % 2 = 0 := by omega
    have q7 : (m + 7) % 2 = 1 := by omega
    have h0 := (hf (m) hm).1 q0
    have h1 := (hf (m + 1) (le_trans hm (Nat.le_add_right m 1))).2 q1
    have h2 := (hf (m + 2) (le_trans hm (Nat.le_add_right m 2))).1 q2
    have h3 := (hf (m + 3) (le_trans hm (Nat.le_add_right m 3))).2 q3
    have h4 := (hf (m + 4) (le_trans hm (Nat.le_add_right m 4))).1 q4
    have h5 := (hf (m + 5) (le_trans hm (Nat.le_add_right m 5))).2 q5
    have h6 := (hf (m + 6) (le_trans hm (Nat.le_add_right m 6))).1 q6
    have h7 := (hf (m + 7) (le_trans hm (Nat.le_add_right m 7))).2 q7
    clear q0 q1 q2 q3 q4 q5 q6 q7 h hm hf
    push_cast at h0 h1 h2 h3 h4 h5 h6 h7
    linarith
  · have q0 : (m) % 2 = 1 := by omega
    have q1 : (m + 1) % 2 = 0 := by omega
    have q2 : (m + 2) % 2 = 1 := by omega
    have q3 : (m + 3) % 2 = 0 := by omega
    have q4 : (m + 4) % 2 = 1 := by omega
    have q5 : (m + 5) % 2 = 0 := by omega
    have q6 : (m + 6) % 2 = 1 := by omega
    have q7 : (m + 7) % 2 = 0 := by omega
    have h0 := (hf (m) hm).2 q0
    have h1 := (hf (m + 1) (le_trans hm (Nat.le_add_right m 1))).1 q1
    have h2 := (hf (m + 2) (le_trans hm (Nat.le_add_right m 2))).2 q2
    have h3 := (hf (m + 3) (le_trans hm (Nat.le_add_right m 3))).1 q3
    have h4 := (hf (m + 4) (le_trans hm (Nat.le_add_right m 4))).2 q4
    have h5 := (hf (m + 5) (le_trans hm (Nat.le_add_right m 5))).1 q5
    have h6 := (hf (m + 6) (le_trans hm (Nat.le_add_right m 6))).2 q6
    have h7 := (hf (m + 7) (le_trans hm (Nat.le_add_right m 7))).1 q7
    clear q0 q1 q2 q3 q4 q5 q6 q7 h hm hf
    push_cast at h0 h1 h2 h3 h4 h5 h6 h7
    linarith

lemma recM (m : ℕ) (hm : 1 ≤ m) : a (m + 7) = a (m + 6) + 3 * a (m + 5) - 3 * a (m + 4)
    - 3 * a (m + 3) + 3 * a (m + 2) + a (m + 1) - a m := recAbs a clS m hm

lemma recF : ∀ n : ℕ, 7 < n → a n = a (n - 1) + 3 * a (n - 2) - 3 * a (n - 3) - 3 * a (n - 4) + 3 * a (n - 5) + a (n
      - 6) - a (n - 7) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  exact recM m (by omega)

theorem main' :
    (∀ n : ℕ, 0 < n → (a n : ℚ) = (9 - 9 * (-1) ^ n + (22 - 24 * (-1) ^ n) * (n : ℚ) - 12 * (-2 + (-1) ^ n)
      * (n : ℚ) ^ 2 + 8 * (n : ℚ) ^ 3) / 12) ∧
    (∀ n : ℕ, 0 < n → n % 2 = 0 → (a n : ℚ) = (4 * (n : ℚ) ^ 3 + 6 * (n : ℚ) ^ 2 - (n : ℚ)) / 6) ∧
    (∀ n : ℕ, 0 < n → n % 2 = 1 → (a n : ℚ) = (4 * (n : ℚ) ^ 3 + 18 * (n : ℚ) ^ 2 + 23 * (n : ℚ) + 9) / 6) ∧
    (∀ n : ℕ, 7 < n → a n = a (n - 1) + 3 * a (n - 2) - 3 * a (n - 3) - 3 * a (n - 4) + 3 * a (n - 5) + a (n
      - 6) - a (n - 7)) ∧
    (PowerSeries.mk a * ((1 - X) ^ 4 * (1 + X) ^ 3) =
      1 + 8 * X - 3 * X ^ 2 + 25 * X ^ 3 + 3 * X ^ 4 - 2 * X ^ 5 - X ^ 6 + X ^ 7) := by
  refine ⟨ratF, evenQ, oddQ, recF, ?_⟩
  have hD : ((1 - X) ^ 4 * (1 + X) ^ 3 : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 0 - C (1 : ℤ) * X ^ 1 - C (3 : ℤ) * X ^ 2 + C (3 : ℤ) * X ^ 3 + C (3 : ℤ) * X ^ 4 - C (3 : ℤ) * X ^ 5 - C (1 : ℤ) * X ^ 6 + C (1 : ℤ) * X ^ 7 := by
    simp only [map_one, map_ofNat]; ring
  have hN : (1 + 8 * X - 3 * X ^ 2 + 25 * X ^ 3 + 3 * X ^ 4 - 2 * X ^ 5 - X ^ 6 + X ^ 7 : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 0 + C (8 : ℤ) * X ^ 1 - C (3 : ℤ) * X ^ 2 + C (25 : ℤ) * X ^ 3 + C (3 : ℤ) * X ^ 4 - C (2 : ℤ) * X ^ 5 - C (1 : ℤ) * X ^ 6 + C (1 : ℤ) * X ^ 7 := by
    simp only [map_one, map_ofNat]; ring
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℤ, ∀ n, z n = a n := ⟨_, fun _ => rfl⟩
  have hfun : a = z := funext fun n => (hz n).symm
  have w0 : z 0 = 1 := by rw [hz, s0]
  have w1 : z 1 = 9 := by rw [hz, s1]
  have w2 : z 2 = 9 := by rw [hz, s2]
  have w3 : z 3 = 58 := by rw [hz, s3]
  have w4 : z 4 = 58 := by rw [hz, s4]
  have w5 : z 5 = 179 := by rw [hz, s5]
  have w6 : z 6 = 179 := by rw [hz, s6]
  have w7 : z 7 = 404 := by rw [hz, s7]
  rw [hfun, hD, hN]
  simp only [mul_add, mul_sub]
  simp only [← mul_assoc, mul_comm (PowerSeries.mk _) (C _)]
  simp only [mul_assoc]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases Nat.lt_or_ge n 8 with hn | hn
  · interval_cases n <;> simp [w0, w1, w2, w3, w4, w5, w6, w7] <;> norm_num
  · have hr := recF n (by omega)
    rw [← hz n, ← hz (n - 1), ← hz (n - 2), ← hz (n - 3), ← hz (n - 4), ← hz (n - 5), ← hz (n - 6), ← hz (n - 7)] at hr
    have i1 : 1 ≤ n := by omega
    have i2 : 2 ≤ n := by omega
    have i3 : 3 ≤ n := by omega
    have i4 : 4 ≤ n := by omega
    have i5 : 5 ≤ n := by omega
    have i6 : 6 ≤ n := by omega
    have i7 : 7 ≤ n := by omega
    have j0 : n ≠ 0 := by omega
    have j1 : n - 1 ≠ 0 := by omega
    have j2 : n - 2 ≠ 0 := by omega
    have j3 : n - 3 ≠ 0 := by omega
    have j4 : n - 4 ≠ 0 := by omega
    have j5 : n - 5 ≠ 0 := by omega
    have j6 : n - 6 ≠ 0 := by omega
    have j7 : n - 7 ≠ 0 := by omega
    simp [i1, i2, i3, i4, i5, i6, i7, j0, j1, j2, j3, j4, j5, j6, j7]
    linarith

end OMA.P_oeis_a270008_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a270008_c2.main :=
  OMA.P_oeis_a270008_c2.main'
