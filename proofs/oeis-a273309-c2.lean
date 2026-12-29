import OMAStatements.S_oeis_a273309_c2
import Mathlib

/-!
Proof outline. The whole plane is described at every stage of Rule 641. Stage 1 is ON except at
the origin and its four neighbors. From stage 2 on the pattern has period 2: at an odd stage the
OFF cells are exactly the 3 by 3 block at the origin, and at an even stage they are that block
without the origin. Each transition is checked by cutting both coordinates into zones in which
all five cells involved are determined. So the square [-n, n]^2 holds (2n+1)^2 - 9 ON cells for
odd n > 1 and (2n+1)^2 - 8 for even n > 1, and the formulas follow.
-/

namespace OMA.P_oeis_a273309_c2
open OMA.S_oeis_a273309_c2 PowerSeries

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

lemma bit641 (c n1 n2 n3 n4 : Bool) :
    Nat.testBit 641 (c.toNat + 2 * (n1.toNat + n2.toNat + n3.toNat + n4.toNat)) = true ↔
      ((c.toNat = 0 ∧ (n1.toNat + n2.toNat + n3.toNat + n4.toNat) = 0) ∨ (c.toNat = 1 ∧ ((n1.toNat + n2.toNat + n3.toNat + n4.toNat) = 3 ∨ (n1.toNat + n2.toNat + n3.toNat + n4.toNat) = 4))) := by
  cases c <;> cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> decide

set_option maxHeartbeats 8000000 in
lemma W0 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ E0 x y)
    (x y : ℤ) :
    Nat.testBit 641 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ Od 0 x y := by
  rw [bit641]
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
    (first | (have g : ¬ Od 0 x y := by unfold Od R; omega) | (have g : ¬(¬ Od 0 x y) := by unfold Od R; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 8000000 in
lemma W1 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ ¬ Od 0 x y)
    (x y : ℤ) :
    Nat.testBit 641 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ R 1 1 x y ∨ E0 x y := by
  rw [bit641]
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
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold Od R; omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold Od R; omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold Od R; omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold Od R; omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold Od R; omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold Od R; omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold Od R; omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold Od R; omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold Od R; omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold Od R; omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : ¬ R 1 1 x y ∨ E0 x y := by unfold R E0; omega) | (have g : ¬(¬ R 1 1 x y ∨ E0 x y) := by unfold R E0; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 8000000 in
lemma W2 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ (¬ R 1 1 x y ∨ E0 x y))
    (x y : ℤ) :
    Nat.testBit 641 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ R 1 1 x y := by
  rw [bit641]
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
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold R E0; omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold R E0; omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold R E0; omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold R E0; omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold R E0; omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold R E0; omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold R E0; omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold R E0; omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold R E0; omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold R E0; omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : ¬ R 1 1 x y := by unfold R; omega) | (have g : ¬(¬ R 1 1 x y) := by unfold R; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 8000000 in
lemma W3 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ ¬ R 1 1 x y)
    (x y : ℤ) :
    Nat.testBit 641 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ R 1 1 x y ∨ E0 x y := by
  rw [bit641]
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
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold R; omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold R; omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold R; omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold R; omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold R; omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold R; omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold R; omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold R; omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold R; omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold R; omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : ¬ R 1 1 x y ∨ E0 x y := by unfold R E0; omega) | (have g : ¬(¬ R 1 1 x y ∨ E0 x y) := by unfold R E0; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

lemma step_eq (t : ℕ) (x y : ℤ) : state 641 (t + 1) x y =
    Nat.testBit 641 ((state 641 t x y).toNat + 2 * ((state 641 t (x-1) y).toNat +
      (state 641 t (x+1) y).toNat + (state 641 t x (y-1)).toNat + (state 641 t x (y+1)).toNat)) := rfl

lemma st0 (x y : ℤ) : state 641 0 x y = true ↔ E0 x y := by simp [state, E0]
lemma st1 (x y : ℤ) : state 641 1 x y = true ↔ ¬ Od 0 x y := by rw [step_eq]; exact W0 _ st0 x y
lemma st2 (x y : ℤ) : state 641 2 x y = true ↔ ¬ R 1 1 x y ∨ E0 x y := by
  rw [step_eq]; exact W1 _ st1 x y

lemma stages (k : ℕ) (hk : 1 ≤ k) :
    (∀ x y : ℤ, state 641 (2 * k) x y = true ↔ ¬ R 1 1 x y ∨ E0 x y) ∧
    (∀ x y : ℤ, state 641 (2 * k + 1) x y = true ↔ ¬ R 1 1 x y) := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨st2, fun x y => ?_⟩
    rw [step_eq]
    exact W2 _ st2 x y
  | succ k hk ih =>
    have hE : ∀ x y : ℤ, state 641 (2 * (k + 1)) x y = true ↔ ¬ R 1 1 x y ∨ E0 x y := by
      intro x y
      show state 641 (2 * k + 1 + 1) x y = true ↔ ¬ R 1 1 x y ∨ E0 x y
      rw [step_eq]
      exact W3 _ ih.2 x y
    refine ⟨hE, fun x y => ?_⟩
    rw [step_eq]
    exact W2 _ hE x y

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

instance (a b x y : ℤ) : Decidable (R a b x y) := by unfold R; infer_instance
instance (k x y : ℤ) : Decidable (Od k x y) := by unfold Od; infer_instance
instance (x y : ℤ) : Decidable (E0 x y) := by unfold E0; infer_instance

/-- The number of ON cells of stage n in the square [-n, n]^2. -/
def cnt (n : ℕ) : ℤ := countOn 641 n

lemma c0 : cnt 0 = 1 := by simp [cnt, countOn, state]

lemma c1 : cnt 1 = 4 := by
  unfold cnt countOn
  have key : ∀ x y : ℤ, ((state 641 1 x y).toNat : ℤ) = 1 - (I 1 0 x y + I 0 1 x y - I 0 0 x y) := by
    intro x y
    rw [toNat_ite _ _ (st1 x y)]
    unfold I Od R
    split_ifs <;> omega
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  have r1 := rect_sum 1 1 0 (by omega) (by omega)
  have r2 := rect_sum 1 0 1 (by omega) (by omega)
  have r3 := rect_sum 1 0 0 (by omega) (by omega)
  simp only [Nat.cast_one, Nat.cast_zero] at r1 r2 r3
  norm_num at r1 r2 r3 ⊢
  linarith

lemma cnt_odd (n : ℕ) (hn : 1 ≤ n) (h : ∀ x y : ℤ, state 641 n x y = true ↔ ¬ R 1 1 x y) :
    cnt n = (2 * (n : ℤ) + 1) ^ 2 - 9 := by
  unfold cnt countOn
  have key : ∀ x y : ℤ, ((state 641 n x y).toNat : ℤ) = 1 - I 1 1 x y := by
    intro x y
    rw [toNat_ite _ _ (h x y)]
    unfold I R
    split_ifs <;> omega
  simp only [key, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have r1 := rect_sum n 1 1 hn hn
  simp only [Nat.cast_one] at r1
  rw [r1]
  push_cast
  ring

lemma cnt_even (n : ℕ) (hn : 1 ≤ n)
    (h : ∀ x y : ℤ, state 641 n x y = true ↔ ¬ R 1 1 x y ∨ E0 x y) :
    cnt n = (2 * (n : ℤ) + 1) ^ 2 - 8 := by
  unfold cnt countOn
  have key : ∀ x y : ℤ, ((state 641 n x y).toNat : ℤ) = 1 - (I 1 1 x y - I 0 0 x y) := by
    intro x y
    rw [toNat_ite _ _ (h x y)]
    unfold I R E0
    split_ifs <;> omega
  simp only [key, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have r1 := rect_sum n 1 1 hn hn
  have r2 := rect_sum n 0 0 (by omega) (by omega)
  simp only [Nat.cast_one, Nat.cast_zero] at r1 r2
  rw [r1, r2]
  push_cast
  ring

lemma cntE (n : ℕ) (hn : 1 < n) (h : n % 2 = 0) : cnt n = 4 * (n : ℤ) ^ 2 + 4 * (n : ℤ) - 7 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
  rw [cnt_even (2 * k) (by omega) (stages k (by omega)).1]
  push_cast
  ring

lemma cntO (n : ℕ) (hn : 1 < n) (h : n % 2 = 1) : cnt n = 4 * (n : ℤ) ^ 2 + 4 * (n : ℤ) - 8 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  rw [cnt_odd (2 * k + 1) (by omega) (stages k (by omega)).2]
  push_cast
  ring

lemma c2 : cnt 2 = 17 := by have h := cntE 2 (by norm_num) (by norm_num); norm_num at h; exact h
lemma c3 : cnt 3 = 40 := by have h := cntO 3 (by norm_num) (by norm_num); norm_num at h; exact h
lemma c4 : cnt 4 = 73 := by have h := cntE 4 (by norm_num) (by norm_num); norm_num at h; exact h
lemma c5 : cnt 5 = 112 := by have h := cntO 5 (by norm_num) (by norm_num); norm_num at h; exact h
lemma c6 : cnt 6 = 161 := by have h := cntE 6 (by norm_num) (by norm_num); norm_num at h; exact h

lemma a_eq (n : ℕ) : a n = cnt n := rfl

lemma d0 : a 0 = 1 := c0
lemma d1 : a 1 = 4 := c1
lemma d2 : a 2 = 17 := c2
lemma d3 : a 3 = 40 := c3
lemma d4 : a 4 = 73 := c4
lemma d5 : a 5 = 112 := c5

lemma evenZ : ∀ n : ℕ, 1 < n → n % 2 = 0 → a n = 4 * (n : ℤ) ^ 2 + 4 * (n : ℤ) - 7 :=
  fun n hn h => cntE n hn h

lemma oddZ : ∀ n : ℕ, 1 < n → n % 2 = 1 → a n = 4 * (n : ℤ) ^ 2 + 4 * (n : ℤ) - 8 :=
  fun n hn h => cntO n hn h

lemma ratF : ∀ n : ℕ, 1 < n →
    (a n : ℚ) = (-15 + (-1) ^ n + 8 * (n : ℚ) + 8 * (n : ℚ) ^ 2) / 2 := by
  intro n hn
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have hp : (-1 : ℚ) ^ n = 1 := Even.neg_one_pow (Nat.even_iff.2 h)
    rw [evenZ n hn h, hp]
    push_cast
    ring
  · have hp : (-1 : ℚ) ^ n = -1 := Odd.neg_one_pow (Nat.odd_iff.2 h)
    rw [oddZ n hn h, hp]
    push_cast
    ring

lemma recF : ∀ n : ℕ, 5 < n → a n = 2 * a (n - 1) - 2 * a (n - 3) + a (n - 4) := by
  intro n hn
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have h0 := evenZ n (by omega) h
    have h1 := oddZ (n - 1) (by omega) (by omega)
    have h2 := evenZ (n - 2) (by omega) (by omega)
    have h3 := oddZ (n - 3) (by omega) (by omega)
    have h4 := evenZ (n - 4) (by omega) (by omega)
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at h1
    push_cast [Nat.cast_sub (show 2 ≤ n by omega)] at h2
    push_cast [Nat.cast_sub (show 3 ≤ n by omega)] at h3
    push_cast [Nat.cast_sub (show 4 ≤ n by omega)] at h4
    linarith
  · have h0 := oddZ n (by omega) h
    have h1 := evenZ (n - 1) (by omega) (by omega)
    have h2 := oddZ (n - 2) (by omega) (by omega)
    have h3 := evenZ (n - 3) (by omega) (by omega)
    have h4 := oddZ (n - 4) (by omega) (by omega)
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at h1
    push_cast [Nat.cast_sub (show 2 ≤ n by omega)] at h2
    push_cast [Nat.cast_sub (show 3 ≤ n by omega)] at h3
    push_cast [Nat.cast_sub (show 4 ≤ n by omega)] at h4
    linarith

theorem main' :
    (∀ n : ℕ, 1 < n → (a n : ℚ) = (-15 + (-1) ^ n + 8 * (n : ℚ) + 8 * (n : ℚ) ^ 2) / 2) ∧
    (∀ n : ℕ, 1 < n → n % 2 = 0 → a n = 4 * (n : ℤ) ^ 2 + 4 * (n : ℤ) - 7) ∧
    (∀ n : ℕ, 1 < n → n % 2 = 1 → a n = 4 * (n : ℤ) ^ 2 + 4 * (n : ℤ) - 8) ∧
    (∀ n : ℕ, 5 < n → a n = 2 * a (n - 1) - 2 * a (n - 3) + a (n - 4)) ∧
    (PowerSeries.mk a * ((1 - X) ^ 3 * (1 + X)) =
      1 + 2 * X + 9 * X ^ 2 + 8 * X ^ 3 - 4 * X ^ 5) := by
  refine ⟨ratF, evenZ, oddZ, recF, ?_⟩
  have hD : ((1 - X) ^ 3 * (1 + X) : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 0 - C (2 : ℤ) * X ^ 1 + C (2 : ℤ) * X ^ 3 - C (1 : ℤ) * X ^ 4 := by
    simp only [map_one, map_ofNat]; ring
  have hN : (1 + 2 * X + 9 * X ^ 2 + 8 * X ^ 3 - 4 * X ^ 5 : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 0 + C (2 : ℤ) * X ^ 1 + C (9 : ℤ) * X ^ 2 + C (8 : ℤ) * X ^ 3 - C (4 : ℤ) * X ^ 5 := by
    simp only [map_one, map_ofNat]; ring
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℤ, ∀ n, z n = a n := ⟨_, fun _ => rfl⟩
  have hfun : a = z := funext fun n => (hz n).symm
  have w0 : z 0 = 1 := by rw [hz, d0]
  have w1 : z 1 = 4 := by rw [hz, d1]
  have w2 : z 2 = 17 := by rw [hz, d2]
  have w3 : z 3 = 40 := by rw [hz, d3]
  have w4 : z 4 = 73 := by rw [hz, d4]
  have w5 : z 5 = 112 := by rw [hz, d5]
  rw [hfun, hD, hN]
  simp only [mul_add, mul_sub]
  simp only [← mul_assoc, mul_comm (PowerSeries.mk _) (C _)]
  simp only [mul_assoc]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases Nat.lt_or_ge n 6 with hn | hn
  · interval_cases n <;> simp [w0, w1, w2, w3, w4, w5] <;> norm_num
  · have hr := recF n (by omega)
    rw [← hz n, ← hz (n - 1), ← hz (n - 3), ← hz (n - 4)] at hr
    have i1 : 1 ≤ n := by omega
    have i3 : 3 ≤ n := by omega
    have i4 : 4 ≤ n := by omega
    have j0 : n ≠ 0 := by omega
    have j1 : n - 1 ≠ 0 := by omega
    have j2 : n - 2 ≠ 0 := by omega
    have j3 : n - 3 ≠ 0 := by omega
    have j5 : n - 5 ≠ 0 := by omega
    simp [i1, i3, i4, j0, j1, j2, j3, j5]
    linarith

end OMA.P_oeis_a273309_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a273309_c2.main :=
  OMA.P_oeis_a273309_c2.main'
