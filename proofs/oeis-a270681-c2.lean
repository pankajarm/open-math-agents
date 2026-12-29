import OMAStatements.S_oeis_a270681_c2
import Mathlib

/-!
Proof outline. The whole plane is described at every stage of Rule 190: the ON cells of stage n
are exactly the cells with |x| + |y| ≤ n that are at odd distance |x| + |y| from the origin or at
distance n - 1 or n (`Q n`). The diamond is written with the four linear inequalities in x + y
and x - y, and the transition is checked by cutting x + y and x - y into zones relative to n and
splitting on the parity, so that all five cells involved are determined. The cells are then
counted: the diamond of radius k has 2k^2 + 2k + 1 cells (row by row), of which 4m^2 are at odd
distance when k = 2m, and the ON cells of a stage are the odd ones together with one layer.
The identities are proved over the integers and then cast.
-/

namespace OMA.P_oeis_a270681_c2
open OMA.S_oeis_a270681_c2 PowerSeries

/-- The diamond |x| + |y| ≤ t, written with four linear inequalities. -/
def D (t x y : ℤ) : Prop := x + y ≤ t ∧ x - y ≤ t ∧ y - x ≤ t ∧ -x - y ≤ t
/-- The cells of the diamond of radius t that are at odd distance from the origin or on its
two outer layers (distance t - 1 or t). -/
def Q (t x y : ℤ) : Prop := D t x y ∧ ((x + y) % 2 = 1 ∨ ¬ D (t - 2) x y)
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

lemma bit190 (c n1 n2 n3 n4 : Bool) :
    Nat.testBit 190 (c.toNat + 2 * (n1.toNat + n2.toNat + n3.toNat + n4.toNat)) = true ↔
      ((c.toNat = 1 ∧ (n1.toNat + n2.toNat + n3.toNat + n4.toNat) ≤ 3) ∨ (c.toNat = 0 ∧ ((n1.toNat + n2.toNat + n3.toNat + n4.toNat) = 1 ∨ (n1.toNat + n2.toNat + n3.toNat + n4.toNat) = 2))) := by
  cases c <;> cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> decide

set_option maxHeartbeats 8000000 in
lemma W0 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ Q 0 x y)
    (x y : ℤ) :
    Nat.testBit 190 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ Q 1 x y := by
  rw [bit190]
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
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold Q D; omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold Q D; omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold Q D; omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold Q D; omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold Q D; omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold Q D; omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold Q D; omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold Q D; omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold Q D; omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold Q D; omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : Q 1 x y := by unfold Q D; omega) | (have g : ¬(Q 1 x y) := by unfold Q D; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 8000000 in
lemma W1 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ Q 1 x y)
    (x y : ℤ) :
    Nat.testBit 190 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ Q 2 x y := by
  rw [bit190]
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
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold Q D; omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold Q D; omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold Q D; omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold Q D; omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold Q D; omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold Q D; omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold Q D; omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold Q D; omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold Q D; omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold Q D; omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : Q 2 x y := by unfold Q D; omega) | (have g : ¬(Q 2 x y) := by unfold Q D; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 16000000 in
lemma W (t : ℤ) (ht : 2 ≤ t) (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ Q t x y)
    (x y : ℤ) :
    Nat.testBit 190 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ Q (t + 1) x y := by
  rw [bit190]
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

lemma step_eq (t : ℕ) (x y : ℤ) : cell 190 (t + 1) x y =
    Nat.testBit 190 ((cell 190 t x y).toNat + 2 * ((cell 190 t (x-1) y).toNat +
      (cell 190 t (x+1) y).toNat + (cell 190 t x (y-1)).toNat + (cell 190 t x (y+1)).toNat)) := by
  show Nat.testBit 190 _ = Nat.testBit 190 _
  congr 1
  omega

lemma st0 (x y : ℤ) : cell 190 0 x y = true ↔ Q 0 x y := by
  simp only [cell, decide_eq_true_eq]
  unfold Q D
  omega
lemma st1 (x y : ℤ) : cell 190 1 x y = true ↔ Q 1 x y := by rw [step_eq]; exact W0 _ st0 x y
lemma st2 (x y : ℤ) : cell 190 2 x y = true ↔ Q 2 x y := by rw [step_eq]; exact W1 _ st1 x y

lemma st_ge (n : ℕ) (hn : 2 ≤ n) : ∀ x y : ℤ, cell 190 n x y = true ↔ Q (n : ℤ) x y := by
  induction n, hn using Nat.le_induction with
  | base => intro x y; exact_mod_cast st2 x y
  | succ n hn ih =>
    intro x y
    rw [step_eq]
    have := W n (by exact_mod_cast hn) _ ih x y
    push_cast
    exact this

/-- At every stage the ON cells are the cells of the diamond of radius n that are at odd
distance from the origin or at distance n - 1 or n. -/
lemma st (n : ℕ) : ∀ x y : ℤ, cell 190 n x y = true ↔ Q (n : ℤ) x y := by
  intro x y
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · exact_mod_cast st0 x y
    · exact_mod_cast st1 x y
  · exact st_ge n h x y

/-! Counting the cells of a diamond inside the square [-N, N]^2. -/

instance (k x y : ℤ) : Decidable (D k x y) := by unfold D; infer_instance
instance (k x y : ℤ) : Decidable (Q k x y) := by unfold Q; infer_instance

/-- Indicator of the interval |x| ≤ a. -/
def J (a x : ℤ) : ℤ := if -a ≤ x ∧ x ≤ a then 1 else 0
/-- Indicator of the diamond |x| + |y| ≤ k. -/
def Di (k x y : ℤ) : ℤ := if D k x y then 1 else 0
/-- Indicator of the cells of the diamond |x| + |y| ≤ k at odd distance from the origin. -/
def Oi (k x y : ℤ) : ℤ := if D k x y ∧ (x + y) % 2 = 1 then 1 else 0
/-- The number of y with (x, y) in the diamond of radius k. -/
def g (k x : ℤ) : ℤ :=
  if 0 ≤ x then (if 0 ≤ k - x then 2 * (k - x) + 1 else 0)
  else (if 0 ≤ k + x then 2 * (k + x) + 1 else 0)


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

lemma J_sumZ (N : ℕ) (c : ℤ) (hc : c ≤ N) :
    ∑ j ∈ Finset.range (2 * N + 1), J c ((j : ℤ) - N) = if 0 ≤ c then 2 * c + 1 else 0 := by
  by_cases h0 : 0 ≤ c
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rw [if_pos h0]
    exact J_sum N a (by exact_mod_cast hc)
  · rw [if_neg h0]
    refine Finset.sum_eq_zero fun j _ => ?_
    unfold J
    rw [if_neg (by omega)]

lemma row_sum (N : ℕ) (k : ℤ) (hk : k ≤ N) (x : ℤ) :
    ∑ j ∈ Finset.range (2 * N + 1), Di k x ((j : ℤ) - N) = g k x := by
  by_cases hx : 0 ≤ x
  · have e : ∀ y : ℤ, Di k x y = J (k - x) y := by
      intro y; unfold Di D J; split_ifs <;> omega
    simp only [e]
    rw [J_sumZ N (k - x) (by omega)]
    unfold g
    rw [if_pos hx]
  · have e : ∀ y : ℤ, Di k x y = J (k + x) y := by
      intro y; unfold Di D J; split_ifs <;> omega
    simp only [e]
    rw [J_sumZ N (k + x) (by omega)]
    unfold g
    rw [if_neg hx]

lemma g_zero (x : ℤ) : g 0 x = J 0 x := by unfold g J; split_ifs <;> omega
lemma g_succ (k x : ℤ) (hk : 0 ≤ k) : g (k + 1) x = g k x + J k x + J (k + 1) x := by
  unfold g J; split_ifs <;> omega

lemma g_sum (N k : ℕ) (hk : k ≤ N) :
    ∑ i ∈ Finset.range (2 * N + 1), g (k : ℤ) ((i : ℤ) - N) = 2 * (k : ℤ) ^ 2 + 2 * k + 1 := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, g_zero]
    have := J_sum N 0 (by omega)
    simpa using this
  | succ k ih =>
    have e : ∀ x : ℤ, g ((k + 1 : ℕ) : ℤ) x = g k x + J k x + J ((k + 1 : ℕ) : ℤ) x := by
      intro x
      push_cast
      exact g_succ k x (by omega)
    simp only [e, Finset.sum_add_distrib]
    rw [ih (by omega), J_sum N k (by omega), J_sum N (k + 1) hk]
    push_cast
    ring

/-- The diamond of radius k ≤ N has 2k^2 + 2k + 1 cells. -/
lemma diam_sum (N k : ℕ) (hk : k ≤ N) :
    ∑ i ∈ Finset.range (2 * N + 1), ∑ j ∈ Finset.range (2 * N + 1),
      Di (k : ℤ) ((i : ℤ) - N) ((j : ℤ) - N) = 2 * (k : ℤ) ^ 2 + 2 * k + 1 := by
  simp only [row_sum N (k : ℤ) (by exact_mod_cast hk)]
  exact g_sum N k hk

/-- The diamond of radius 2m ≤ N has 4m^2 cells at odd distance from the origin. -/
lemma odd_sum (N m : ℕ) (hm : 2 * m ≤ N) :
    ∑ i ∈ Finset.range (2 * N + 1), ∑ j ∈ Finset.range (2 * N + 1),
      Oi ((2 * m : ℕ) : ℤ) ((i : ℤ) - N) ((j : ℤ) - N) = 4 * (m : ℤ) ^ 2 := by
  induction m with
  | zero =>
    have e : ∀ x y : ℤ, Oi 0 x y = 0 := by
      intro x y; unfold Oi D; split_ifs <;> omega
    simp [e]
  | succ m ih =>
    have e : ∀ x y : ℤ, Oi ((2 * (m + 1) : ℕ) : ℤ) x y =
        Oi ((2 * m : ℕ) : ℤ) x y + Di ((2 * m + 1 : ℕ) : ℤ) x y - Di ((2 * m : ℕ) : ℤ) x y := by
      intro x y; unfold Oi Di D; push_cast; split_ifs <;> omega
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [ih (by omega), diam_sum N (2 * m + 1) (by omega), diam_sum N (2 * m) (by omega)]
    push_cast
    ring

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


/-- The number of ON cells of stage n in the square [-n, n]^2, as a double sum over ℤ. -/
def cnt (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (2 * n + 1), ∑ j ∈ Finset.range (2 * n + 1),
    ((cell 190 n ((i : ℤ) - n) ((j : ℤ) - n)).toNat : ℤ)

lemma oc_eq (n : ℕ) : ((onCount 190 n : ℕ) : ℤ) = cnt n := by
  unfold onCount cnt
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  cases cell 190 n ((i : ℤ) - n) ((j : ℤ) - n) <;> simp

lemma c0 : cnt 0 = 1 := by simp [cnt, cell]

lemma c1 : cnt 1 = 5 := by
  unfold cnt
  have key : ∀ x y : ℤ, ((cell 190 1 x y).toNat : ℤ) = Di ((1 : ℕ) : ℤ) x y := by
    intro x y
    rw [toNat_ite _ _ (st 1 x y)]
    unfold Di Q D
    push_cast
    split_ifs <;> omega
  simp only [key]
  rw [diam_sum 1 1 (by omega)]
  norm_num

/-- Stage 2m + 2: the cells at odd distance up to 2m + 2 and the layer at distance 2m + 2. -/
lemma cntE (m : ℕ) : cnt (2 * m + 2) = 4 * ((m : ℤ) + 1) ^ 2 + 8 * ((m : ℤ) + 1) := by
  unfold cnt
  have key : ∀ x y : ℤ, ((cell 190 (2 * m + 2) x y).toNat : ℤ) =
      Oi ((2 * (m + 1) : ℕ) : ℤ) x y + Di ((2 * m + 2 : ℕ) : ℤ) x y
        - Di ((2 * m + 1 : ℕ) : ℤ) x y := by
    intro x y
    rw [toNat_ite _ _ (st (2 * m + 2) x y)]
    unfold Oi Di Q D
    push_cast
    split_ifs <;> omega
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [odd_sum (2 * m + 2) (m + 1) (by omega), diam_sum (2 * m + 2) (2 * m + 2) (by omega),
    diam_sum (2 * m + 2) (2 * m + 1) (by omega)]
  push_cast
  ring

/-- Stage 2m + 3: the cells at odd distance up to 2m + 3 and the layer at distance 2m + 2. -/
lemma cntO (m : ℕ) : cnt (2 * m + 3) = 4 * ((m : ℤ) + 1) ^ 2 + 16 * ((m : ℤ) + 1) + 4 := by
  unfold cnt
  have key : ∀ x y : ℤ, ((cell 190 (2 * m + 3) x y).toNat : ℤ) =
      Oi ((2 * (m + 1) : ℕ) : ℤ) x y + Di ((2 * m + 3 : ℕ) : ℤ) x y
        - Di ((2 * m + 1 : ℕ) : ℤ) x y := by
    intro x y
    rw [toNat_ite _ _ (st (2 * m + 3) x y)]
    unfold Oi Di Q D
    push_cast
    split_ifs <;> omega
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [odd_sum (2 * m + 3) (m + 1) (by omega), diam_sum (2 * m + 3) (2 * m + 3) (by omega),
    diam_sum (2 * m + 3) (2 * m + 1) (by omega)]
  push_cast
  ring

lemma a_eq (n : ℕ) : a n = cnt n := oc_eq n

lemma clE (m : ℕ) : a (2 * m + 2) = ((2 * m + 2 : ℕ) : ℤ) ^ 2 + 4 * ((2 * m + 2 : ℕ) : ℤ) := by
  rw [a_eq, cntE]; push_cast; ring
lemma clO (m : ℕ) : a (2 * m + 3) = ((2 * m + 3 : ℕ) : ℤ) ^ 2 + 6 * ((2 * m + 3 : ℕ) : ℤ) - 3 := by
  rw [a_eq, cntO]; push_cast; ring
lemma evenZ (n : ℕ) (hn : 1 < n) (h : n % 2 = 0) : a n = (n : ℤ) ^ 2 + 4 * (n : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 2 := ⟨n / 2 - 1, by omega⟩
  exact clE m
lemma oddZ (n : ℕ) (hn : 1 < n) (h : n % 2 = 1) : a n = (n : ℤ) ^ 2 + 6 * (n : ℤ) - 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 3 := ⟨n / 2 - 1, by omega⟩
  exact clO m

lemma v0 : a 0 = 1 := by rw [a_eq, c0]
lemma v1 : a 1 = 5 := by rw [a_eq, c1]
lemma v2 : a 2 = 12 := by have h := evenZ 2 (by norm_num) (by norm_num); norm_num at h; exact h
lemma v3 : a 3 = 24 := by have h := oddZ 3 (by norm_num) (by norm_num); norm_num at h; exact h
lemma v4 : a 4 = 32 := by have h := evenZ 4 (by norm_num) (by norm_num); norm_num at h; exact h
lemma v5 : a 5 = 52 := by have h := oddZ 5 (by norm_num) (by norm_num); norm_num at h; exact h
lemma v6 : a 6 = 60 := by have h := evenZ 6 (by norm_num) (by norm_num); norm_num at h; exact h

lemma evenF : ∀ n : ℕ, 1 < n → Even n → (a n : ℚ) = n ^ 2 + 4 * n := by
  intro n hn h
  have h1 := evenZ n hn (Nat.even_iff.1 h)
  exact_mod_cast h1

lemma oddF : ∀ n : ℕ, 1 < n → Odd n → (a n : ℚ) = n ^ 2 + 6 * n - 3 := by
  intro n hn h
  have h1 := oddZ n hn (Nat.odd_iff.1 h)
  have hq : ((a n : ℤ) : ℚ) = (n : ℚ) ^ 2 + 6 * (n : ℚ) - 3 := by exact_mod_cast h1
  exact hq

lemma ratF : ∀ n : ℕ, 1 < n →
    (a n : ℚ) = 3 / 2 * (-1 + (-1) ^ n) - (-5 + (-1) ^ n) * n + n ^ 2 := by
  intro n hn
  rcases Nat.even_or_odd n with h | h
  · have hp : (-1 : ℚ) ^ n = 1 := h.neg_one_pow
    rw [evenF n hn h, hp]
    ring
  · have hp : (-1 : ℚ) ^ n = -1 := h.neg_one_pow
    rw [oddF n hn h, hp]
    ring

lemma recZ : ∀ n : ℕ, 6 < n →
    a n = a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3) - a (n - 4) + a (n - 5) := by
  intro n hn
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have h0 := evenZ n (by omega) h
    have h1 := oddZ (n - 1) (by omega) (by omega)
    have h2 := evenZ (n - 2) (by omega) (by omega)
    have h3 := oddZ (n - 3) (by omega) (by omega)
    have h4 := evenZ (n - 4) (by omega) (by omega)
    have h5 := oddZ (n - 5) (by omega) (by omega)
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at h1
    push_cast [Nat.cast_sub (show 2 ≤ n by omega)] at h2
    push_cast [Nat.cast_sub (show 3 ≤ n by omega)] at h3
    push_cast [Nat.cast_sub (show 4 ≤ n by omega)] at h4
    push_cast [Nat.cast_sub (show 5 ≤ n by omega)] at h5
    linarith
  · have h0 := oddZ n (by omega) h
    have h1 := evenZ (n - 1) (by omega) (by omega)
    have h2 := oddZ (n - 2) (by omega) (by omega)
    have h3 := evenZ (n - 3) (by omega) (by omega)
    have h4 := oddZ (n - 4) (by omega) (by omega)
    have h5 := evenZ (n - 5) (by omega) (by omega)
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at h1
    push_cast [Nat.cast_sub (show 2 ≤ n by omega)] at h2
    push_cast [Nat.cast_sub (show 3 ≤ n by omega)] at h3
    push_cast [Nat.cast_sub (show 4 ≤ n by omega)] at h4
    push_cast [Nat.cast_sub (show 5 ≤ n by omega)] at h5
    linarith

lemma recF : ∀ n : ℕ, 6 < n →
    (a n : ℚ) = a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3) - a (n - 4) + a (n - 5) := by
  intro n hn
  exact_mod_cast recZ n hn

theorem main' :
    (∀ n : ℕ, 1 < n → (a n : ℚ) = 3 / 2 * (-1 + (-1) ^ n) - (-5 + (-1) ^ n) * n + n ^ 2) ∧
    (∀ n : ℕ, 1 < n → Even n → (a n : ℚ) = n ^ 2 + 4 * n) ∧
    (∀ n : ℕ, 1 < n → Odd n → (a n : ℚ) = n ^ 2 + 6 * n - 3) ∧
    (∀ n : ℕ, 6 < n → (a n : ℚ) = a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3) - a (n - 4) + a (n - 5)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X)^3 * (1 + X)^2 : PowerSeries ℚ) = 1 + 4 * X + 5 * X ^ 2 + 4 * X ^ 3 - 5 * X ^ 4 - X ^ 6) := by
  refine ⟨ratF, evenF, oddF, recF, ?_⟩
  have hD : ((1 - X)^3 * (1 + X)^2 : PowerSeries ℚ)
      = C (1 : ℚ) * X ^ 0 - C (1 : ℚ) * X ^ 1 - C (2 : ℚ) * X ^ 2 + C (2 : ℚ) * X ^ 3 + C (1 : ℚ) * X ^ 4 - C (1 : ℚ) * X ^ 5 := by
    simp only [map_one, map_ofNat]; ring
  have hN : (1 + 4 * X + 5 * X ^ 2 + 4 * X ^ 3 - 5 * X ^ 4 - X ^ 6 : PowerSeries ℚ)
      = C (1 : ℚ) * X ^ 0 + C (4 : ℚ) * X ^ 1 + C (5 : ℚ) * X ^ 2 + C (4 : ℚ) * X ^ 3 - C (5 : ℚ) * X ^ 4 - C (1 : ℚ) * X ^ 6 := by
    simp only [map_one, map_ofNat]; ring
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℚ, ∀ n, z n = (a n : ℚ) := ⟨_, fun _ => rfl⟩
  have hfun : (fun n => (a n : ℚ)) = z := funext fun n => (hz n).symm
  have w0 : z 0 = 1 := by rw [hz, v0]; norm_num
  have w1 : z 1 = 5 := by rw [hz, v1]; norm_num
  have w2 : z 2 = 12 := by rw [hz, v2]; norm_num
  have w3 : z 3 = 24 := by rw [hz, v3]; norm_num
  have w4 : z 4 = 32 := by rw [hz, v4]; norm_num
  have w5 : z 5 = 52 := by rw [hz, v5]; norm_num
  have w6 : z 6 = 60 := by rw [hz, v6]; norm_num
  rw [hfun, hD, hN]
  simp only [mul_add, mul_sub]
  simp only [← mul_assoc, mul_comm (PowerSeries.mk _) (C _)]
  simp only [mul_assoc]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases Nat.lt_or_ge n 7 with hn | hn
  · interval_cases n <;> simp [w0, w1, w2, w3, w4, w5, w6] <;> norm_num
  · have hr := recF n (by omega)
    rw [← hz n, ← hz (n - 1), ← hz (n - 2), ← hz (n - 3), ← hz (n - 4), ← hz (n - 5)] at hr
    have i1 : 1 ≤ n := by omega
    have i2 : 2 ≤ n := by omega
    have i3 : 3 ≤ n := by omega
    have i4 : 4 ≤ n := by omega
    have i5 : 5 ≤ n := by omega
    have j0 : n ≠ 0 := by omega
    have j1 : n - 1 ≠ 0 := by omega
    have j2 : n - 2 ≠ 0 := by omega
    have j3 : n - 3 ≠ 0 := by omega
    have j4 : n - 4 ≠ 0 := by omega
    have j6 : n - 6 ≠ 0 := by omega
    simp [i1, i2, i3, i4, i5, j0, j1, j2, j3, j4, j6]
    linarith

end OMA.P_oeis_a270681_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a270681_c2.main :=
  OMA.P_oeis_a270681_c2.main'
