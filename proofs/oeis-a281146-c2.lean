import OMAStatements.S_oeis_a281146_c2
import Mathlib

/-!
Proof outline. The whole plane is described at every stage of Rule 515: from stage 2 on, the OFF
cells of stage n are exactly the cells with |x| + |y| ≤ n that are at odd distance |x| + |y| from
the origin or at distance n - 1 or n (`Q n`); stages 0 and 1 are listed separately. The diamond
is written with the four linear inequalities in x + y and x - y, and the transition is checked
by cutting x + y and x - y into zones relative to n and splitting on the parity, so that all
five cells involved are determined. On the x-axis the ON cells of stage n ≥ 2 among 0, ..., n
are the even j ≤ n - 2, and the digit sum is a geometric sum in 100.
-/

namespace OMA.P_oeis_a281146_c2
open OMA.S_oeis_a281146_c2 PowerSeries

/-- The diamond |x| + |y| ≤ t, written with four linear inequalities. -/
def D (t x y : ℤ) : Prop := x + y ≤ t ∧ x - y ≤ t ∧ y - x ≤ t ∧ -x - y ≤ t
/-- The cells of the diamond of radius t that are at odd distance from the origin or on its
two outer layers (distance t - 1 or t). -/
def Q (t x y : ℤ) : Prop := D t x y ∧ ((x + y) % 2 = 1 ∨ ¬ D (t - 2) x y)
/-- The origin. -/
def E0 (x y : ℤ) : Prop := x = 0 ∧ y = 0

lemma val (b : Bool) (p : Prop) (h : b = true ↔ p) :
    (p → b.toNat = 1) ∧ (¬p → b.toNat = 0) := by
  cases b
  · exact ⟨fun hp => by simpa using h.2 hp, fun _ => rfl⟩
  · exact ⟨fun _ => rfl, fun hp => absurd (h.1 rfl) hp⟩

lemma zonesC (x : ℤ) : x ≤ -5 ∨ x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨
    x = 3 ∨ x = 4 ∨ 5 ≤ x := by omega

lemma zonesQ (t u : ℤ) : u ≤ -t-2 ∨ u = -t-1 ∨ u = -t ∨ u = -t+1 ∨ u = -t+2 ∨
    (-t+3 ≤ u ∧ u ≤ t-3) ∨ u = t-2 ∨ u = t-1 ∨ u = t ∨ u = t+1 ∨ t+2 ≤ u := by omega

lemma parity (u : ℤ) : u % 2 = 0 ∨ u % 2 = 1 := by omega

lemma bit515 (c n1 n2 n3 n4 : Bool) :
    Nat.testBit 515 (c.toNat + 2 * (n1.toNat + n2.toNat + n3.toNat + n4.toNat)) = true ↔
      ((n1.toNat + n2.toNat + n3.toNat + n4.toNat) = 0 ∨ (c.toNat = 1 ∧ (n1.toNat + n2.toNat + n3.toNat + n4.toNat) = 4)) := by
  cases c <;> cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> decide

set_option maxHeartbeats 8000000 in
lemma W0 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ E0 x y)
    (x y : ℤ) :
    Nat.testBit 515 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ (Q 1 x y ∧ ¬ E0 x y) := by
  rw [bit515]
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
    (first | (have g : ¬ (Q 1 x y ∧ ¬ E0 x y) := by unfold Q D E0; omega) | (have g : ¬(¬ (Q 1 x y ∧ ¬ E0 x y)) := by unfold Q D E0; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 8000000 in
lemma W1 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ ¬ (Q 1 x y ∧ ¬ E0 x y))
    (x y : ℤ) :
    Nat.testBit 515 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ Q 2 x y := by
  rw [bit515]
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
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold Q D E0; omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold Q D E0; omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold Q D E0; omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold Q D E0; omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold Q D E0; omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold Q D E0; omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold Q D E0; omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold Q D E0; omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold Q D E0; omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold Q D E0; omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : ¬ Q 2 x y := by unfold Q D; omega) | (have g : ¬(¬ Q 2 x y) := by unfold Q D; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 16000000 in
lemma W (t : ℤ) (ht : 2 ≤ t) (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ ¬ Q t x y)
    (x y : ℤ) :
    Nat.testBit 515 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ Q (t + 1) x y := by
  rw [bit515]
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
  rcases zonesQ t (x + y) with hu | hu | hu | hu | hu | hu | hu | hu | hu | hu | hu <;>
  rcases zonesQ t (x - y) with hv | hv | hv | hv | hv | hv | hv | hv | hv | hv | hv <;>
  rcases parity (x + y) with hp | hp <;>
  first | omega | (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold Q D; omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold Q D; omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold Q D; omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold Q D; omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold Q D; omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold Q D; omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold Q D; omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold Q D; omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold Q D; omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold Q D; omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : Q (t + 1) x y := by unfold Q D; omega) | (have g : ¬ Q (t + 1) x y := by unfold Q D; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

lemma step_eq (t : ℕ) (x y : ℤ) : state (t + 1) x y =
    Nat.testBit 515 ((state t x y).toNat + 2 * ((state t (x-1) y).toNat +
      (state t (x+1) y).toNat + (state t x (y-1)).toNat + (state t x (y+1)).toNat)) := rfl

lemma st0 (x y : ℤ) : state 0 x y = true ↔ E0 x y := by simp [state, E0]
lemma st1 (x y : ℤ) : state 1 x y = true ↔ ¬ (Q 1 x y ∧ ¬ E0 x y) := by
  rw [step_eq]; exact W0 _ st0 x y
lemma st2 (x y : ℤ) : state 2 x y = true ↔ ¬ Q 2 x y := by rw [step_eq]; exact W1 _ st1 x y

/-- From stage 2 on the OFF cells are the cells of the diamond of radius n that are at odd
distance from the origin or at distance n - 1 or n. -/
lemma st_ge (n : ℕ) (hn : 2 ≤ n) : ∀ x y : ℤ, state n x y = true ↔ ¬ Q (n : ℤ) x y := by
  induction n, hn using Nat.le_induction with
  | base => intro x y; exact_mod_cast st2 x y
  | succ n hn ih =>
    intro x y
    rw [step_eq]
    have := W n (by exact_mod_cast hn) _ ih x y
    push_cast
    exact this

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

/-! The x-axis of each stage. -/

lemma ax0 (j : ℤ) : state 0 j 0 = true ↔ j = 0 := (st0 j 0).trans (by unfold E0; omega)
lemma ax1 (j : ℤ) : state 1 j 0 = true ↔ ¬ (j = 1 ∨ j = -1) :=
  (st1 j 0).trans (by unfold Q D E0; omega)
lemma axG (n : ℕ) (hn : 2 ≤ n) (j : ℕ) :
    state n (j : ℤ) 0 = true ↔ (n < j ∨ (j % 2 = 0 ∧ j + 2 ≤ n)) :=
  (st_ge n hn j 0).trans (by unfold Q D; omega)

/-- A sum over the even indices below n. -/
lemma even_sum (f : ℕ → ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range n, (if j % 2 = 0 then f j else 0) =
      ∑ i ∈ Finset.range ((n + 1) / 2), f (2 * i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have e1 : (2 * k + 1) / 2 = k := by omega
      have e2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      rw [e1, e2, Finset.sum_range_succ]
      simp
    · have e1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have e2 : (2 * k + 1 + 1 + 1) / 2 = k + 1 := by omega
      have e3 : ¬ (2 * k + 1) % 2 = 0 := by omega
      rw [e1, e2, if_neg e3, add_zero]

/-- The x-axis digits of a stage whose ON cells on the axis are the even j ≤ n - 2. -/
lemma ax_sum (B : ℤ) (n : ℕ) (_hn : 2 ≤ n)
    (h : ∀ j : ℕ, state n (j : ℤ) 0 = true ↔ (n < j ∨ (j % 2 = 0 ∧ j + 2 ≤ n))) :
    ∑ j ∈ Finset.range (n + 1), ((state n (j : ℤ) 0).toNat : ℤ) * B ^ (n - j) =
      ∑ i ∈ Finset.range (n / 2), B ^ (n - 2 * i) := by
  have key : ∀ j ∈ Finset.range (n + 1), ((state n (j : ℤ) 0).toNat : ℤ) * B ^ (n - j) =
      if j % 2 = 0 then (if j + 2 ≤ n then B ^ (n - j) else 0) else 0 := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    rw [toNat_ite _ _ (h j)]
    by_cases h1 : j % 2 = 0
    · by_cases h2 : j + 2 ≤ n
      · rw [if_pos (Or.inr ⟨h1, h2⟩), if_pos h1, if_pos h2]; ring
      · rw [if_neg (by omega), if_pos h1, if_neg h2]; ring
    · rw [if_neg (by omega), if_neg h1]; ring
  rw [Finset.sum_congr rfl key, even_sum]
  have e : (n + 1 + 1) / 2 = n / 2 + 1 := by omega
  rw [e, Finset.sum_range_succ]
  have hl : ¬ (2 * (n / 2) + 2 ≤ n) := by omega
  rw [if_neg hl, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  rw [if_pos (by omega)]

lemma geo2 (B : ℤ) (m r : ℕ) :
    (∑ i ∈ Finset.range m, B ^ (2 * m + r - 2 * i)) * (B ^ 2 - 1) =
      B ^ (r + 2) * (B ^ (2 * m) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have e : ∀ i ∈ Finset.range m, B ^ (2 * (m + 1) + r - 2 * (i + 1)) = B ^ (2 * m + r - 2 * i) := by
      intro i hi
      congr 1
      omega
    rw [Finset.sum_congr rfl e, add_mul, ih]
    have e0 : 2 * (m + 1) + r - 2 * 0 = 2 * m + r + 2 := by omega
    rw [e0]
    ring

lemma aZ (n : ℕ) : a n =
    ∑ j ∈ Finset.range (n + 1), ((state n (j : ℤ) 0).toNat : ℤ) * (10 : ℤ) ^ (n - j) := rfl

lemma zE (m : ℕ) (hm : 1 ≤ m) : a (2 * m) * (10 ^ 2 - 1) = 10 ^ 2 * (10 ^ (2 * m) - 1) := by
  rw [aZ, ax_sum 10 (2 * m) (by omega) (axG (2 * m) (by omega))]
  have e : 2 * m / 2 = m := by omega
  rw [e]
  exact geo2 10 m 0
lemma zO (m : ℕ) (hm : 1 ≤ m) : a (2 * m + 1) * (10 ^ 2 - 1) = 10 ^ 3 * (10 ^ (2 * m) - 1) := by
  rw [aZ, ax_sum 10 (2 * m + 1) (by omega) (axG (2 * m + 1) (by omega))]
  have e : (2 * m + 1) / 2 = m := by omega
  rw [e]
  exact geo2 10 m 1

lemma v0 : a 0 = 1 := by
  rw [aZ]
  simp [fun j : ℤ => toNat_ite _ _ (ax0 j)]
lemma v1 : a 1 = 10 := by
  rw [aZ]
  simp [Finset.sum_range_succ, fun j : ℤ => toNat_ite _ _ (ax1 j)]
lemma v2 : a 2 = 100 := by
  have h := zE 1 (by norm_num)
  rw [show 2 * 1 = 2 from rfl] at h
  generalize a 2 = A at h ⊢
  norm_num at h
  omega
lemma v3 : a 3 = 1000 := by
  have h := zO 1 (by norm_num)
  rw [show 2 * 1 + 1 = 3 from rfl] at h
  generalize a 3 = A at h ⊢
  norm_num at h
  omega
lemma v4 : a 4 = 10100 := by
  have h := zE 2 (by norm_num)
  rw [show 2 * 2 = 4 from rfl] at h
  generalize a 4 = A at h ⊢
  norm_num at h
  omega

lemma evenF : ∀ n : ℕ, 1 < n → n % 2 = 0 → (a n : ℚ) = 100 * (10 ^ n - 1) / 99 := by
  intro n hn h2
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have h := zE m (by omega)
  have hq : ((a (2 * m) : ℤ) : ℚ) * (10 ^ 2 - 1) = 10 ^ 2 * (10 ^ (2 * m) - 1) := by
    exact_mod_cast h
  rw [eq_div_iff (by norm_num)]
  linarith

lemma oddF : ∀ n : ℕ, 1 < n → n % 2 = 1 → (a n : ℚ) = 100 * (10 ^ n - 10) / 99 := by
  intro n hn h2
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  have h := zO m (by omega)
  have hq : ((a (2 * m + 1) : ℤ) : ℚ) * (10 ^ 2 - 1) = 10 ^ 3 * (10 ^ (2 * m) - 1) := by
    exact_mod_cast h
  rw [eq_div_iff (by norm_num), pow_succ]
  linarith

lemma recF : ∀ n : ℕ, 4 < n → a n = 10 * a (n - 1) + a (n - 2) - 10 * a (n - 3) := by
  intro n hn
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * (j + 3) := ⟨n / 2 - 3, by omega⟩
    have e1 : 2 * (j + 3) - 1 = 2 * (j + 2) + 1 := by omega
    have e2 : 2 * (j + 3) - 2 = 2 * (j + 2) := by omega
    have e3 : 2 * (j + 3) - 3 = 2 * (j + 1) + 1 := by omega
    rw [e1, e2, e3]
    have h0 := zE (j + 3) (by omega)
    have h1 := zO (j + 2) (by omega)
    have h2 := zE (j + 2) (by omega)
    have h3 := zO (j + 1) (by omega)
    generalize a (2 * (j + 3)) = A0 at h0 ⊢
    generalize a (2 * (j + 2) + 1) = A1 at h1 ⊢
    generalize a (2 * (j + 2)) = A2 at h2 ⊢
    generalize a (2 * (j + 1) + 1) = A3 at h3 ⊢
    ring_nf at h0 h1 h2 h3
    linarith
  · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * (j + 2) + 1 := ⟨n / 2 - 2, by omega⟩
    have e1 : 2 * (j + 2) + 1 - 1 = 2 * (j + 2) := by omega
    have e2 : 2 * (j + 2) + 1 - 2 = 2 * (j + 1) + 1 := by omega
    have e3 : 2 * (j + 2) + 1 - 3 = 2 * (j + 1) := by omega
    rw [e1, e2, e3]
    have h0 := zO (j + 2) (by omega)
    have h1 := zE (j + 2) (by omega)
    have h2 := zO (j + 1) (by omega)
    have h3 := zE (j + 1) (by omega)
    generalize a (2 * (j + 2) + 1) = A0 at h0 ⊢
    generalize a (2 * (j + 2)) = A1 at h1 ⊢
    generalize a (2 * (j + 1) + 1) = A2 at h2 ⊢
    generalize a (2 * (j + 1)) = A3 at h3 ⊢
    ring_nf at h0 h1 h2 h3
    linarith

theorem main' :
    (∀ n : ℕ, 1 < n → n % 2 = 0 → (a n : ℚ) = 100 * (10 ^ n - 1) / 99) ∧
    (∀ n : ℕ, 1 < n → n % 2 = 1 → (a n : ℚ) = 100 * (10 ^ n - 10) / 99) ∧
    (∀ n : ℕ, 4 < n → a n = 10 * a (n - 1) + a (n - 2) - 10 * a (n - 3)) ∧
    (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X)) =
      (1 - X ^ 2 + 100 * X ^ 4 : PowerSeries ℤ)) := by
  refine ⟨evenF, oddF, recF, ?_⟩
  have hD : (((1 - X) * (1 + X) * (1 - 10 * X)) : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 0 - C (10 : ℤ) * X ^ 1 - C (1 : ℤ) * X ^ 2 + C (10 : ℤ) * X ^ 3 := by
    simp only [map_one, map_ofNat]; ring
  have hN : (1 - X ^ 2 + 100 * X ^ 4 : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 0 - C (1 : ℤ) * X ^ 2 + C (100 : ℤ) * X ^ 4 := by
    simp only [map_one, map_ofNat]; ring
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℤ, ∀ n, z n = a n := ⟨_, fun _ => rfl⟩
  have hfun : a = z := funext fun n => (hz n).symm
  have w0 : z 0 = 1 := (hz 0).trans v0
  have w1 : z 1 = 10 := (hz 1).trans v1
  have w2 : z 2 = 100 := (hz 2).trans v2
  have w3 : z 3 = 1000 := (hz 3).trans v3
  have w4 : z 4 = 10100 := (hz 4).trans v4
  rw [hfun, hD, hN]
  simp only [mul_add, mul_sub]
  simp only [← mul_assoc, mul_comm (PowerSeries.mk _) (C _)]
  simp only [mul_assoc]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases Nat.lt_or_ge n 5 with hn | hn
  · interval_cases n <;> simp [w0, w1, w2, w3, w4]
  · have hr := recF n (by omega)
    rw [← hz n, ← hz (n - 1), ← hz (n - 2), ← hz (n - 3)] at hr
    have i1 : 1 ≤ n := by omega
    have i2 : 2 ≤ n := by omega
    have i3 : 3 ≤ n := by omega
    have j0 : n ≠ 0 := by omega
    have j2 : n - 2 ≠ 0 := by omega
    have j4 : n - 4 ≠ 0 := by omega
    simp [i1, i2, i3, j0, j2, j4]
    linarith

end OMA.P_oeis_a281146_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a281146_c2.main :=
  OMA.P_oeis_a281146_c2.main'
