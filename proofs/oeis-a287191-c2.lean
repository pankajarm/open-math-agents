import OMAStatements.S_oeis_a287191_c2
import Mathlib

/-!
Proof outline. The whole plane is described at every stage of Rule 253: stages 0 to 2 are
listed separately, and from stage 3 on the pattern has period 2: at odd stages the OFF cells
are the origin and its four neighbours (`Od 0`), and at even stages the ON cells are the 3 by 3
block at the origin together with the four cells at distance 2 on the axes (`Ev 2`).
Each transition is checked by cutting both coordinates into zones on which all cells involved
are determined. On the diagonal this leaves the cells nearest the origin, and the digit sums are
geometric sums.
-/

namespace OMA.P_oeis_a287191_c2
open OMA.S_oeis_a287191_c2 PowerSeries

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

lemma bit253 (c n1 n2 n3 n4 : Bool) :
    Nat.testBit 253 (c.toNat + 2 * (n1.toNat + n2.toNat + n3.toNat + n4.toNat)) = true ↔
      (¬ (n1.toNat + n2.toNat + n3.toNat + n4.toNat) = 4 ∧ ¬ (c.toNat = 1 ∧ (n1.toNat + n2.toNat + n3.toNat + n4.toNat) = 0)) := by
  cases c <;> cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> decide

set_option maxHeartbeats 8000000 in
lemma V0 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ E0 x y)
    (x y : ℤ) :
    Nat.testBit 253 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ E0 x y := by
  rw [bit253]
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
lemma V1 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ ¬ E0 x y)
    (x y : ℤ) :
    Nat.testBit 253 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ Nbrs x y := by
  rw [bit253]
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
    (first | (have g : Nbrs x y := by unfold Nbrs R; omega) | (have g : ¬(Nbrs x y) := by unfold Nbrs R; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 8000000 in
lemma V2 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ Nbrs x y)
    (x y : ℤ) :
    Nat.testBit 253 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ Od 0 x y := by
  rw [bit253]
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

set_option maxHeartbeats 8000000 in
lemma V3 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ ¬ Od 0 x y)
    (x y : ℤ) :
    Nat.testBit 253 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ Ev 2 x y := by
  rw [bit253]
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
    (first | (have g : Ev 2 x y := by unfold Ev R; omega) | (have g : ¬(Ev 2 x y) := by unfold Ev R; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 8000000 in
lemma V4 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ Ev 2 x y)
    (x y : ℤ) :
    Nat.testBit 253 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ Od 0 x y := by
  rw [bit253]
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
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold Ev R; omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold Ev R; omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold Ev R; omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold Ev R; omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold Ev R; omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold Ev R; omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold Ev R; omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold Ev R; omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold Ev R; omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold Ev R; omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : ¬ Od 0 x y := by unfold Od R; omega) | (have g : ¬(¬ Od 0 x y) := by unfold Od R; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

lemma step_eq (t : ℕ) (x y : ℤ) : state 253 (t + 1) x y =
    Nat.testBit 253 ((state 253 t x y).toNat + 2 * ((state 253 t (x-1) y).toNat +
      (state 253 t (x+1) y).toNat + (state 253 t x (y-1)).toNat + (state 253 t x (y+1)).toNat)) := rfl

lemma st0 (x y : ℤ) : state 253 0 x y = true ↔ E0 x y := by simp [state, E0]
lemma st1 (x y : ℤ) : state 253 1 x y = true ↔ ¬ E0 x y := by rw [step_eq]; exact V0 _ st0 x y
lemma st2 (x y : ℤ) : state 253 2 x y = true ↔ Nbrs x y := by rw [step_eq]; exact V1 _ st1 x y
lemma st3 (x y : ℤ) : state 253 3 x y = true ↔ ¬ Od 0 x y := by rw [step_eq]; exact V2 _ st2 x y

/-- From stage 3 on the pattern has period 2. -/
lemma st_odd (k : ℕ) (hk : 1 ≤ k) :
    ∀ x y : ℤ, state 253 (2 * k + 1) x y = true ↔ ¬ Od 0 x y := by
  induction k, hk using Nat.le_induction with
  | base => intro x y; exact st3 x y
  | succ k hk ih =>
    intro x y
    have hev : ∀ x y : ℤ, state 253 (2 * k + 2) x y = true ↔ Ev 2 x y := fun x y => by
      rw [step_eq]; exact V3 _ ih x y
    have e : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by ring
    rw [e, step_eq]
    exact V4 _ hev x y

lemma st_even (k : ℕ) (hk : 1 ≤ k) : ∀ x y : ℤ, state 253 (2 * k + 2) x y = true ↔ Ev 2 x y := by
  intro x y
  rw [step_eq]; exact V3 _ (st_odd k hk) x y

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

/-! The diagonal of each stage. -/

lemma dg0 (j : ℤ) : state 253 0 j j = true ↔ j = 0 := (st0 j j).trans (by unfold E0; omega)
lemma dg1 (j : ℤ) : state 253 1 j j = true ↔ ¬ j = 0 := (st1 j j).trans (by unfold E0; omega)
lemma dg2 (j : ℤ) : state 253 2 j j = false := by
  have h := st2 j j
  have h' : ¬ Nbrs j j := by unfold Nbrs R; omega
  cases hb : state 253 2 j j
  · rfl
  · exact absurd (h.1 hb) h'
lemma dg_odd (k : ℕ) (hk : 1 ≤ k) (j : ℤ) : state 253 (2 * k + 1) j j = true ↔ ¬ j = 0 :=
  (st_odd k hk j j).trans (by unfold Od R; omega)
lemma dg_even (k : ℕ) (hk : 1 ≤ k) (j : ℤ) :
    state 253 (2 * k + 2) j j = true ↔ (-1 ≤ j ∧ j ≤ 1) :=
  (st_even k hk j j).trans (by unfold Ev R; omega)

/-- Reading from the corner: reindex by the distance to the origin. -/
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

lemma co_low (B : ℤ) (n : ℕ) (hn : 1 ≤ n)
    (h : ∀ j : ℤ, state 253 n j j = true ↔ (-1 ≤ j ∧ j ≤ 1)) :
    ∑ i ∈ Finset.range (n + 1), ((state 253 n ((i : ℤ) - n) ((i : ℤ) - n)).toNat : ℤ) * B ^ (n - i)
      = B + 1 := by
  rw [refl_sum (fun j => ((state 253 n j j).toNat : ℤ)) B n]
  have key : ∀ m : ℕ, ((state 253 n (-(m : ℤ)) (-(m : ℤ))).toNat : ℤ) * B ^ m =
      if m ≤ 1 then B ^ m else 0 := by
    intro m
    rw [toNat_ite _ _ (h _)]
    by_cases hm : m ≤ 1
    · rw [if_pos (by omega), if_pos hm]; ring
    · rw [if_neg (by omega), if_neg hm]; ring
  simp only [key]
  rw [← Finset.sum_filter]
  have e : (Finset.range (n + 1)).filter (fun m => m ≤ 1) = Finset.range 2 := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [e]
  simp [Finset.sum_range_succ]
  ring

lemma co_high (B : ℤ) (n : ℕ) (hn : 1 ≤ n)
    (h : ∀ j : ℤ, state 253 n j j = true ↔ ¬ (-1 ≤ j ∧ j ≤ 1)) :
    (∑ i ∈ Finset.range (n + 1), ((state 253 n ((i : ℤ) - n) ((i : ℤ) - n)).toNat : ℤ) * B ^ (n - i))
      * (B - 1) = B ^ (n + 1) - B ^ 2 := by
  rw [refl_sum (fun j => ((state 253 n j j).toNat : ℤ)) B n]
  have key : ∀ m : ℕ, ((state 253 n (-(m : ℤ)) (-(m : ℤ))).toNat : ℤ) * B ^ m =
      if 2 ≤ m then B ^ m else 0 := by
    intro m
    rw [toNat_ite _ _ (h _)]
    by_cases hm : 2 ≤ m
    · rw [if_pos (by omega), if_pos hm]; ring
    · rw [if_neg (by omega), if_neg hm]; ring
  simp only [key]
  rw [← Finset.sum_filter]
  have e : (Finset.range (n + 1)).filter (fun m => 2 ≤ m) = Finset.Ico 2 (n + 1) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [e, geom_sum_Ico_mul B (by omega)]

lemma co_zero (B : ℤ) (n : ℕ) (h : ∀ j : ℤ, state 253 n j j = true ↔ j = 0) :
    ∑ i ∈ Finset.range (n + 1), ((state 253 n ((i : ℤ) - n) ((i : ℤ) - n)).toNat : ℤ) * B ^ (n - i)
      = 1 := by
  rw [refl_sum (fun j => ((state 253 n j j).toNat : ℤ)) B n]
  have key : ∀ m : ℕ, ((state 253 n (-(m : ℤ)) (-(m : ℤ))).toNat : ℤ) * B ^ m =
      if m = 0 then 1 else 0 := by
    intro m
    rw [toNat_ite _ _ (h _)]
    by_cases hm : m = 0
    · subst hm; simp
    · rw [if_neg (by omega), if_neg hm]; ring
  simp only [key]
  simp

lemma oc_low (B : ℤ) (n : ℕ) (hn : 1 ≤ n)
    (h : ∀ j : ℤ, state 253 n j j = true ↔ (-1 ≤ j ∧ j ≤ 1)) :
    ∑ i ∈ Finset.range (n + 1), ((state 253 n (i : ℤ) (i : ℤ)).toNat : ℤ) * B ^ (n - i)
      = B ^ n + B ^ (n - 1) := by
  have key : ∀ m : ℕ, ((state 253 n (m : ℤ) (m : ℤ)).toNat : ℤ) * B ^ (n - m) =
      if m ≤ 1 then B ^ (n - m) else 0 := by
    intro m
    rw [toNat_ite _ _ (h _)]
    by_cases hm : m ≤ 1
    · rw [if_pos (by omega), if_pos hm]; ring
    · rw [if_neg (by omega), if_neg hm]; ring
  simp only [key]
  rw [← Finset.sum_filter]
  have e : (Finset.range (n + 1)).filter (fun m => m ≤ 1) = Finset.range 2 := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [e]
  simp [Finset.sum_range_succ]

lemma oc_high (B : ℤ) (n : ℕ) (hn : 1 ≤ n)
    (h : ∀ j : ℤ, state 253 n j j = true ↔ ¬ (-1 ≤ j ∧ j ≤ 1)) :
    (∑ i ∈ Finset.range (n + 1), ((state 253 n (i : ℤ) (i : ℤ)).toNat : ℤ) * B ^ (n - i))
      * (B - 1) = B ^ (n - 1) - 1 := by
  have key : ∀ m : ℕ, ((state 253 n (m : ℤ) (m : ℤ)).toNat : ℤ) * B ^ (n - m) =
      if 2 ≤ m then B ^ (n - m) else 0 := by
    intro m
    rw [toNat_ite _ _ (h _)]
    by_cases hm : 2 ≤ m
    · rw [if_pos (by omega), if_pos hm]; ring
    · rw [if_neg (by omega), if_neg hm]; ring
  simp only [key]
  rw [← Finset.sum_filter]
  have e : (Finset.range (n + 1)).filter (fun m => 2 ≤ m) = Finset.Ico 2 (n + 1) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [e, Finset.sum_Ico_eq_sum_range]
  have e2 : n + 1 - 2 = n - 1 := by omega
  rw [e2]
  have e3 : ∀ i ∈ Finset.range (n - 1), B ^ (n - (2 + i)) = B ^ (n - 1 - 1 - i) := by
    intro i hi
    have := Finset.mem_range.1 hi
    congr 1
    omega
  rw [Finset.sum_congr rfl e3]
  rw [Finset.sum_range_reflect (fun m => B ^ m) (n - 1), geom_sum_mul]

lemma oc_zero (B : ℤ) (n : ℕ) (h : ∀ j : ℤ, state 253 n j j = true ↔ j = 0) :
    ∑ i ∈ Finset.range (n + 1), ((state 253 n (i : ℤ) (i : ℤ)).toNat : ℤ) * B ^ (n - i)
      = B ^ n := by
  have key : ∀ m : ℕ, ((state 253 n (m : ℤ) (m : ℤ)).toNat : ℤ) * B ^ (n - m) =
      if m = 0 then B ^ n else 0 := by
    intro m
    rw [toNat_ite _ _ (h _)]
    by_cases hm : m = 0
    · subst hm; simp
    · rw [if_neg (by omega), if_neg hm]; ring
  simp only [key]
  simp

lemma co_nz (B : ℤ) (n : ℕ) (h : ∀ j : ℤ, state 253 n j j = true ↔ ¬ j = 0) :
    (∑ i ∈ Finset.range (n + 1), ((state 253 n ((i : ℤ) - n) ((i : ℤ) - n)).toNat : ℤ) * B ^ (n - i))
      * (B - 1) = B ^ (n + 1) - B := by
  rw [refl_sum (fun j => ((state 253 n j j).toNat : ℤ)) B n]
  have key : ∀ m : ℕ, ((state 253 n (-(m : ℤ)) (-(m : ℤ))).toNat : ℤ) * B ^ m =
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

lemma oc_nz (B : ℤ) (n : ℕ) (h : ∀ j : ℤ, state 253 n j j = true ↔ ¬ j = 0) :
    (∑ i ∈ Finset.range (n + 1), ((state 253 n (i : ℤ) (i : ℤ)).toNat : ℤ) * B ^ (n - i))
      * (B - 1) = B ^ n - 1 := by
  have key : ∀ m : ℕ, ((state 253 n (m : ℤ) (m : ℤ)).toNat : ℤ) * B ^ (n - m) =
      if 1 ≤ m then B ^ (n - m) else 0 := by
    intro m
    rw [toNat_ite _ _ (h _)]
    by_cases hm : 1 ≤ m
    · rw [if_pos (by omega), if_pos hm]; ring
    · rw [if_neg (by omega), if_neg hm]; ring
  simp only [key]
  rw [← Finset.sum_filter]
  have e : (Finset.range (n + 1)).filter (fun m => 1 ≤ m) = Finset.Ico 1 (n + 1) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [e, Finset.sum_Ico_eq_sum_range]
  have e2 : n + 1 - 1 = n := by omega
  rw [e2]
  have e3 : ∀ i ∈ Finset.range n, B ^ (n - (1 + i)) = B ^ (n - 1 - i) := by
    intro i hi
    congr 1
    omega
  rw [Finset.sum_congr rfl e3]
  rw [Finset.sum_range_reflect (fun m => B ^ m) n, geom_sum_mul]

lemma aZ (n : ℕ) : a n =
    ∑ i ∈ Finset.range (n + 1), ((state 253 n (i : ℤ) (i : ℤ)).toNat : ℤ) * (10 : ℤ) ^ (n - i) := rfl

lemma v2 : a 2 = 0 := by
  rw [aZ]
  exact Finset.sum_eq_zero fun i _ => by rw [dg2]; simp

lemma zE (k : ℕ) (hk : 1 ≤ k) : a (2 * k + 2) = 10 ^ (2 * k + 2) + 10 ^ (2 * k + 1) := by
  rw [aZ]
  have h := oc_low 10 (2 * k + 2) (by omega) (dg_even k hk)
  have e : 2 * k + 2 - 1 = 2 * k + 1 := by omega
  rw [e] at h
  exact h
lemma zO (k : ℕ) (hk : 1 ≤ k) : a (2 * k + 1) * (10 - 1) = 10 ^ (2 * k + 1) - 1 := by
  rw [aZ]; exact oc_nz 10 (2 * k + 1) (dg_odd k hk)
lemma v0 : a 0 = 1 := by rw [aZ]; exact (oc_zero 10 0 dg0).trans (by norm_num)
lemma v1 : a 1 = 1 := by
  have h : a 1 * (10 - 1) = 10 ^ 1 - 1 := by rw [aZ]; exact oc_nz 10 1 dg1
  generalize a 1 = A at h ⊢
  norm_num at h
  omega
lemma v4 : a 4 = 11000 := by
  have h := zE 1 (by norm_num)
  rw [show 2 * 1 + 2 = 4 from rfl] at h
  generalize a 4 = A at h ⊢
  try norm_num at h
  omega
lemma v6 : a 6 = 1100000 := by
  have h := zE 2 (by norm_num)
  rw [show 2 * 2 + 2 = 6 from rfl] at h
  generalize a 6 = A at h ⊢
  try norm_num at h
  omega
lemma v3 : a 3 = 111 := by
  have h := zO 1 (by norm_num)
  rw [show 2 * 1 + 1 = 3 from rfl] at h
  generalize a 3 = A at h ⊢
  norm_num at h
  omega
lemma v5 : a 5 = 11111 := by
  have h := zO 2 (by norm_num)
  rw [show 2 * 2 + 1 = 5 from rfl] at h
  generalize a 5 = A at h ⊢
  norm_num at h
  omega

lemma recF : ∀ n : ℕ, 6 < n → a n = 101 * a (n - 2) - 100 * a (n - 4) := by
  intro n hn
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * (j + 3) + 2 := ⟨n / 2 - 4, by omega⟩
    have e1 : 2 * (j + 3) + 2 - 2 = 2 * (j + 2) + 2 := by omega
    have e2 : 2 * (j + 3) + 2 - 4 = 2 * (j + 1) + 2 := by omega
    rw [e1, e2, zE _ (by omega), zE _ (by omega), zE _ (by omega)]
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * (j + 3) + 1 := ⟨n / 2 - 3, by omega⟩
    have e1 : 2 * (j + 3) + 1 - 2 = 2 * (j + 2) + 1 := by omega
    have e2 : 2 * (j + 3) + 1 - 4 = 2 * (j + 1) + 1 := by omega
    rw [e1, e2]
    have h1 := zO (j + 3) (by omega)
    have h2 := zO (j + 2) (by omega)
    have h3 := zO (j + 1) (by omega)
    generalize a (2 * (j + 3) + 1) = A1 at h1 ⊢
    generalize a (2 * (j + 2) + 1) = A2 at h2 ⊢
    generalize a (2 * (j + 1) + 1) = A3 at h3 ⊢
    ring_nf at h1 h2 h3
    linarith

lemma closedF : ∀ n : ℕ, 2 < n →
      (a n : ℚ) = 1 / 180 * (-10 + 89 * (-10) ^ n + 10 * (-1) ^ n + 109 * 10 ^ n) := by
  intro n hn
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 2 := ⟨n / 2 - 1, by omega⟩
    have h := zE k (by omega)
    have hq : (a (2 * k + 2) : ℚ) = 10 ^ (2 * k + 2) + 10 ^ (2 * k + 1) := by exact_mod_cast h
    have e1 : (-10 : ℚ) ^ (2 * k + 2) = 10 ^ (2 * k + 2) := Even.neg_pow ⟨k + 1, by ring⟩ 10
    have e2 : (-1 : ℚ) ^ (2 * k + 2) = 1 := Even.neg_one_pow ⟨k + 1, by ring⟩
    rw [hq, e1, e2]
    ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    have h := zO k (by omega)
    have hq : (a (2 * k + 1) : ℚ) * (10 - 1) = 10 ^ (2 * k + 1) - 1 := by exact_mod_cast h
    have e1 : (-10 : ℚ) ^ (2 * k + 1) = -10 ^ (2 * k + 1) := Odd.neg_pow ⟨k, rfl⟩ 10
    have e2 : (-1 : ℚ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
    rw [e1, e2]
    linarith

theorem main' :
    (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X)) =
      1 + X - 101 * X ^ 2 + 10 * X ^ 3 + 11100 * X ^ 4 - 11000 * X ^ 6) ∧
    (∀ n : ℕ, 2 < n → (a n : ℚ) = 1 / 180 * (-10 + 89 * (-10) ^ n + 10 * (-1) ^ n + 109 * 10 ^ n)) ∧
    (∀ n : ℕ, 6 < n → a n = 101 * a (n - 2) - 100 * a (n - 4)) := by
  refine ⟨?_, closedF, recF⟩
  have hD : (((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X)) : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 0 - C (101 : ℤ) * X ^ 2 + C (100 : ℤ) * X ^ 4 := by
    simp only [map_one, map_ofNat]; ring
  have hN : (1 + X - 101 * X ^ 2 + 10 * X ^ 3 + 11100 * X ^ 4 - 11000 * X ^ 6 : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 0 + C (1 : ℤ) * X ^ 1 - C (101 : ℤ) * X ^ 2 + C (10 : ℤ) * X ^ 3 + C (11100 : ℤ) * X ^ 4 - C (11000 : ℤ) * X ^ 6 := by
    simp only [map_one, map_ofNat]; ring
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℤ, ∀ n, z n = a n := ⟨_, fun _ => rfl⟩
  have hfun : a = z := funext fun n => (hz n).symm
  have w0 : z 0 = 1 := (hz 0).trans v0
  have w1 : z 1 = 1 := (hz 1).trans v1
  have w2 : z 2 = 0 := (hz 2).trans v2
  have w3 : z 3 = 111 := (hz 3).trans v3
  have w4 : z 4 = 11000 := (hz 4).trans v4
  have w5 : z 5 = 11111 := (hz 5).trans v5
  have w6 : z 6 = 1100000 := (hz 6).trans v6
  rw [hfun, hD, hN]
  simp only [mul_add, mul_sub]
  simp only [← mul_assoc, mul_comm (PowerSeries.mk _) (C _)]
  simp only [mul_assoc]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases Nat.lt_or_ge n 7 with hn | hn
  · interval_cases n <;> simp [w0, w1, w2, w3, w4, w5, w6]
  · have hr := recF n (by omega)
    rw [← hz n, ← hz (n - 2), ← hz (n - 4)] at hr
    have i2 : 2 ≤ n := by omega
    have i4 : 4 ≤ n := by omega
    have j0 : n ≠ 0 := by omega
    have j1 : n - 1 ≠ 0 := by omega
    have j2 : n - 2 ≠ 0 := by omega
    have j3 : n - 3 ≠ 0 := by omega
    have j4 : n - 4 ≠ 0 := by omega
    have j6 : n - 6 ≠ 0 := by omega
    simp [i2, i4, j0, j1, j2, j3, j4, j6]
    linarith

end OMA.P_oeis_a287191_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a287191_c2.main :=
  OMA.P_oeis_a287191_c2.main'
