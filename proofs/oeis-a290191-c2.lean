import OMAStatements.S_oeis_a290191_c2
import Mathlib

/-!
Proof outline. The whole plane is described at every stage of Rule 673: at stage 0 only the
origin is ON; at every odd stage the OFF cells are the origin and its four neighbors (`Od 0`);
at every even stage from 2 on the OFF cells are the four neighbors of the origin (`Nbrs`). Each
transition is checked by cutting x and y into zones so that all five cells involved are
determined. So on the diagonal an odd stage has only the origin OFF and an even stage has every
cell ON (stage 0: the origin alone, which is the whole diagonal read by a(0)), and a(n) is a
geometric sum. The binary side is computed from the two digit recursions for 2q + 1 and 2q.
-/

namespace OMA.P_oeis_a290191_c2
open OMA.S_oeis_a290191_c2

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

lemma bit673 (c n1 n2 n3 n4 : Bool) :
    Nat.testBit 673 (c.toNat + 2 * (n1.toNat + n2.toNat + n3.toNat + n4.toNat)) = true ↔
      ((c.toNat = 0 ∧ (n1.toNat + n2.toNat + n3.toNat + n4.toNat) = 0) ∨ (c.toNat = 1 ∧ ((n1.toNat + n2.toNat + n3.toNat + n4.toNat) = 2 ∨ (n1.toNat + n2.toNat + n3.toNat + n4.toNat) = 3 ∨ (n1.toNat + n2.toNat + n3.toNat + n4.toNat) = 4))) := by
  cases c <;> cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> decide

set_option maxHeartbeats 8000000 in
lemma W0 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ E0 x y)
    (x y : ℤ) :
    Nat.testBit 673 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ Od 0 x y := by
  rw [bit673]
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
    Nat.testBit 673 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ Nbrs x y := by
  rw [bit673]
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
    (first | (have g : ¬ Nbrs x y := by unfold Nbrs R; omega) | (have g : ¬(¬ Nbrs x y) := by unfold Nbrs R; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 8000000 in
lemma W2 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ ¬ Nbrs x y)
    (x y : ℤ) :
    Nat.testBit 673 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ Od 0 x y := by
  rw [bit673]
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
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold Nbrs R; omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold Nbrs R; omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold Nbrs R; omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold Nbrs R; omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold Nbrs R; omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold Nbrs R; omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold Nbrs R; omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold Nbrs R; omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold Nbrs R; omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold Nbrs R; omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : ¬ Od 0 x y := by unfold Od R; omega) | (have g : ¬(¬ Od 0 x y) := by unfold Od R; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

lemma step_eq (t : ℕ) (x y : ℤ) : state (t + 1) x y =
    Nat.testBit 673 ((state t x y).toNat + 2 * ((state t (x-1) y).toNat +
      (state t (x+1) y).toNat + (state t x (y-1)).toNat + (state t x (y+1)).toNat)) := rfl

lemma st0 (x y : ℤ) : state 0 x y = true ↔ E0 x y := by simp [state, E0]
lemma st1 (x y : ℤ) : state 1 x y = true ↔ ¬ Od 0 x y := by
  rw [step_eq]; exact W0 _ st0 x y

/-- Every odd stage: the OFF cells are the origin and its four neighbors. -/
lemma stO (m : ℕ) : ∀ x y : ℤ, state (2 * m + 1) x y = true ↔ ¬ Od 0 x y := by
  induction m with
  | zero => exact st1
  | succ m ih =>
    have hE : ∀ x y : ℤ, state (2 * m + 2) x y = true ↔ ¬ Nbrs x y := fun x y => by
      rw [show 2 * m + 2 = (2 * m + 1) + 1 from rfl, step_eq]; exact W1 _ ih x y
    intro x y
    rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 from by ring, step_eq]; exact W2 _ hE x y

/-- Every even stage from 2 on: the OFF cells are the four neighbors of the origin. -/
lemma stE (m : ℕ) : ∀ x y : ℤ, state (2 * m + 2) x y = true ↔ ¬ Nbrs x y := fun x y => by
  rw [show 2 * m + 2 = (2 * m + 1) + 1 from rfl, step_eq]; exact W1 _ (stO m) x y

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


lemma dg0 (j : ℤ) : state 0 j j = true ↔ j = 0 := (st0 j j).trans (by unfold E0; omega)
lemma dgO (m : ℕ) (j : ℤ) : state (2 * m + 1) j j = true ↔ ¬ j = 0 :=
  (stO m j j).trans (by unfold Od R; omega)
lemma dgE (m : ℕ) (j : ℤ) : state (2 * m + 2) j j = true :=
  (stE m j j).2 (by unfold Nbrs R; omega)

-- Reading from the corner: reindex by the distance to the origin. -/
lemma refl_sum (g : ℤ → ℤ) (B : ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), g ((i : ℤ) - n) * B ^ (n - i) =
      ∑ m ∈ Finset.range (n + 1), g (-(m : ℤ)) * B ^ m := by
  rw [← Finset.sum_range_reflect (fun m => g (-(m : ℤ)) * B ^ m) (n + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have e : n + 1 - 1 - i = n - i := by omega
  show g ((i : ℤ) - n) * B ^ (n - i) = g (-((n + 1 - 1 - i : ℕ) : ℤ)) * B ^ (n + 1 - 1 - i)
  rw [e]
  congr 2
  push_cast [Nat.cast_sub hi']
  ring

lemma co_zero (B : ℤ) (n : ℕ) (h : ∀ j : ℤ, state n j j = true ↔ j = 0) :
    ∑ i ∈ Finset.range (n + 1), ((state n ((i : ℤ) - n) ((i : ℤ) - n)).toNat : ℤ) * B ^ (n - i)
      = 1 := by
  rw [refl_sum (fun j => ((state n j j).toNat : ℤ)) B n]
  have key : ∀ m : ℕ, ((state n (-(m : ℤ)) (-(m : ℤ))).toNat : ℤ) * B ^ m =
      if m = 0 then 1 else 0 := by
    intro m
    rw [toNat_ite _ _ (h _)]
    by_cases hm : m = 0
    · subst hm; simp
    · rw [if_neg (by omega), if_neg hm]; ring
  simp only [key]
  simp

lemma co_nz (B : ℤ) (n : ℕ) (h : ∀ j : ℤ, state n j j = true ↔ ¬ j = 0) :
    (∑ i ∈ Finset.range (n + 1), ((state n ((i : ℤ) - n) ((i : ℤ) - n)).toNat : ℤ) * B ^ (n - i))
      * (B - 1) = B ^ (n + 1) - B := by
  rw [refl_sum (fun j => ((state n j j).toNat : ℤ)) B n]
  have key : ∀ m : ℕ, ((state n (-(m : ℤ)) (-(m : ℤ))).toNat : ℤ) * B ^ m =
      if 1 ≤ m then B ^ m else 0 := by
    intro m
    rw [toNat_ite _ _ (h _)]
    by_cases hm : 1 ≤ m
    · rw [if_pos (by omega), if_pos hm]; ring
    · rw [if_neg (by omega), if_neg hm]; ring
  simp only [key]
  rw [← Finset.sum_filter]
  have e : (Finset.range (n + 1)).filter (fun m => 1 ≤ m) = Finset.Ico 1 (n + 1) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [e, geom_sum_Ico_mul B (by omega), pow_one]

lemma all_sum (B : ℤ) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), B ^ (n - i)) * (B - 1) = B ^ (n + 1) - 1 := by
  have h := Finset.sum_range_reflect (fun d => B ^ d) (n + 1)
  simp only [Nat.add_sub_cancel] at h
  rw [h, geom_sum_mul]

/-- Corner to origin: every cell of the diagonal ON. -/
lemma co_all (B : ℤ) (n : ℕ) (h : ∀ j : ℤ, state n j j = true) :
    (∑ i ∈ Finset.range (n + 1), ((state n ((i : ℤ) - n) ((i : ℤ) - n)).toNat : ℤ) * B ^ (n - i))
      * (B - 1) = B ^ (n + 1) - 1 := by
  simp only [h, Bool.toNat_true, Nat.cast_one, one_mul]
  exact all_sum B n

lemma aZ (n : ℕ) : (a n : ℤ) =
    ∑ i ∈ Finset.range (n + 1),
      ((state n ((i : ℤ) - n) ((i : ℤ) - n)).toNat : ℤ) * (10 : ℤ) ^ (n - i) := by
  unfold a
  push_cast
  rfl

lemma zO (m : ℕ) : (a (2 * m + 1) : ℤ) * 9 = 10 ^ (2 * m + 2) - 10 := by
  rw [aZ]
  have h := co_nz 10 (2 * m + 1) (dgO m)
  linarith
lemma zE (m : ℕ) : (a (2 * m + 2) : ℤ) * 9 = 10 ^ (2 * m + 3) - 1 := by
  rw [aZ]
  have h := co_all 10 (2 * m + 2) (dgE m)
  linarith
lemma z0 : (a 0 : ℤ) = 1 := by rw [aZ]; exact co_zero 10 0 dg0
lemma aE (k : ℕ) : (a (2 * k) : ℤ) * 9 = 10 ^ (2 * k + 1) - 1 := by
  cases k with
  | zero => rw [z0]; norm_num
  | succ j =>
    have h := zE j
    rw [show 2 * (j + 1) = 2 * j + 2 from by ring]
    linarith

/-! The binary side. -/

lemma tb_odd (q : ℕ) : toBinaryDecimal (2 * q + 1) = 10 * toBinaryDecimal q + 1 := by
  unfold toBinaryDecimal
  have e1 : (2 * q + 1) % 2 = 1 := by omega
  have e2 : (2 * q + 1) / 2 = q := by omega
  rw [Nat.digits_def' (by norm_num) (by omega), Nat.ofDigits_cons, e1, e2]
  ring

lemma tb_even (q : ℕ) (hq : 0 < q) : toBinaryDecimal (2 * q) = 10 * toBinaryDecimal q := by
  unfold toBinaryDecimal
  have e1 : (2 * q) % 2 = 0 := by omega
  have e2 : (2 * q) / 2 = q := by omega
  rw [Nat.digits_def' (by norm_num) (by omega), Nat.ofDigits_cons, e1, e2]
  ring

lemma tb_ones (k : ℕ) : 9 * toBinaryDecimal (2 ^ k - 1) + 1 = 10 ^ k := by
  induction k with
  | zero => simp [toBinaryDecimal]
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have e : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by rw [pow_succ]; omega
    rw [e, tb_odd, pow_succ]
    omega

theorem main' : ∀ n : ℕ, ∃ m : ℕ,
    (m : ℚ) = (2 : ℚ) ^ ((n : ℤ) + 1) - 1 - ((n % 2 : ℕ) : ℚ) ∧
    a n = toBinaryDecimal m := by
  intro n
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h1 : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_two_pow
    have e0 : (2 * k) % 2 = 0 := by omega
    have ez : ((2 * k : ℕ) : ℤ) + 1 = ((2 * k + 1 : ℕ) : ℤ) := by push_cast; ring
    refine ⟨2 ^ (2 * k + 1) - 1, ?_, ?_⟩
    · rw [ez, zpow_natCast, e0]
      push_cast [Nat.cast_sub h1]
      ring
    · have ht := tb_ones (2 * k + 1)
      have ha := aE k
      generalize toBinaryDecimal (2 ^ (2 * k + 1) - 1) = T at ht ⊢
      have ht' : 9 * (T : ℤ) + 1 = 10 ^ (2 * k + 1) := by exact_mod_cast ht
      have : (a (2 * k) : ℤ) = (T : ℤ) := by linarith
      exact_mod_cast this
  · have h1 : 2 ≤ 2 ^ (2 * k + 2) := by
      have : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_two_pow
      rw [pow_succ]; omega
    have e0 : (2 * k + 1) % 2 = 1 := by omega
    have ez : ((2 * k + 1 : ℕ) : ℤ) + 1 = ((2 * k + 2 : ℕ) : ℤ) := by push_cast; ring
    refine ⟨2 ^ (2 * k + 2) - 2, ?_, ?_⟩
    · rw [ez, zpow_natCast, e0]
      push_cast [Nat.cast_sub h1]
      ring
    · have e : 2 ^ (2 * k + 2) - 2 = 2 * (2 ^ (2 * k + 1) - 1) := by rw [pow_succ]; omega
      have hq : 0 < 2 ^ (2 * k + 1) - 1 := by
        have : 1 ≤ 2 ^ (2 * k) := Nat.one_le_two_pow
        rw [pow_succ]; omega
      rw [e, tb_even _ hq]
      have ht := tb_ones (2 * k + 1)
      have ha := zO k
      generalize toBinaryDecimal (2 ^ (2 * k + 1) - 1) = T at ht ⊢
      have ht' : 9 * (T : ℤ) + 1 = 10 ^ (2 * k + 1) := by exact_mod_cast ht
      have hp : (10 : ℤ) ^ (2 * k + 2) = 10 * 10 ^ (2 * k + 1) := by ring
      have : (a (2 * k + 1) : ℤ) = ((10 * T : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this

end OMA.P_oeis_a290191_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a290191_c2.main :=
  OMA.P_oeis_a290191_c2.main'
