import OMAStatements.S_oeis_a290193_c2
import Mathlib

/-!
Proof outline. The whole plane is described at every stage of Rule 705. Stage 1 is ON except at
the origin and its four neighbors, stage 2 is ON except at the four cells (±1, ±1), and from
stage 3 on the pattern has period 2: at odd stages the OFF cells are the 3 by 3 block at the
origin without the origin, and at even stages they are the whole 3 by 3 block. Each transition is
checked by cutting both coordinates into zones in which all five cells involved are determined.
On the diagonal from the origin this leaves only the cell (1,1) OFF at odd stages and the cells
(0,0) and (1,1) OFF at even stages, so 9 a(n) is 91 * 10^(n-1) - 1 for odd n ≥ 3 and
10^(n-1) - 1 for even n ≥ 4. The binary representations of 2^k - 1 and 3 * 2^k - 1, read in base
10, satisfy the same identities, by induction on k.
-/

namespace OMA.P_oeis_a290193_c2
open OMA.S_oeis_a290193_c2 PowerSeries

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

lemma bit705 (c n1 n2 n3 n4 : Bool) :
    Nat.testBit 705 (c.toNat + 2 * (n1.toNat + n2.toNat + n3.toNat + n4.toNat)) = true ↔
      ((c.toNat = 0 ∧ ((n1.toNat + n2.toNat + n3.toNat + n4.toNat) = 0 ∨ (n1.toNat + n2.toNat + n3.toNat + n4.toNat) = 3)) ∨ (c.toNat = 1 ∧ ((n1.toNat + n2.toNat + n3.toNat + n4.toNat) = 3 ∨ (n1.toNat + n2.toNat + n3.toNat + n4.toNat) = 4))) := by
  cases c <;> cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> decide

set_option maxHeartbeats 8000000 in
lemma Z0 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ E0 x y)
    (x y : ℤ) :
    Nat.testBit 705 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ Od 0 x y := by
  rw [bit705]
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
lemma Z1 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ ¬ Od 0 x y)
    (x y : ℤ) :
    Nat.testBit 705 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ R 1 1 x y ∨ Od 0 x y := by
  rw [bit705]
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
    (first | (have g : ¬ R 1 1 x y ∨ Od 0 x y := by unfold Od R; omega) | (have g : ¬(¬ R 1 1 x y ∨ Od 0 x y) := by unfold Od R; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 8000000 in
lemma Z2 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ (¬ R 1 1 x y ∨ Od 0 x y))
    (x y : ℤ) :
    Nat.testBit 705 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ R 1 1 x y ∨ E0 x y := by
  rw [bit705]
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
lemma Z3 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ (¬ R 1 1 x y ∨ E0 x y))
    (x y : ℤ) :
    Nat.testBit 705 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ R 1 1 x y := by
  rw [bit705]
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
lemma Z4 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ ¬ R 1 1 x y)
    (x y : ℤ) :
    Nat.testBit 705 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ R 1 1 x y ∨ E0 x y := by
  rw [bit705]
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

lemma step_eq (t : ℕ) (x y : ℤ) : state (t + 1) x y =
    Nat.testBit 705 ((state t x y).toNat + 2 * ((state t (x-1) y).toNat +
      (state t (x+1) y).toNat + (state t x (y-1)).toNat + (state t x (y+1)).toNat)) := rfl

lemma st0 (x y : ℤ) : state 0 x y = true ↔ E0 x y := by simp [state, E0]
lemma st1 (x y : ℤ) : state 1 x y = true ↔ ¬ Od 0 x y := by rw [step_eq]; exact Z0 _ st0 x y
lemma st2 (x y : ℤ) : state 2 x y = true ↔ ¬ R 1 1 x y ∨ Od 0 x y := by
  rw [step_eq]; exact Z1 _ st1 x y
lemma st3 (x y : ℤ) : state 3 x y = true ↔ ¬ R 1 1 x y ∨ E0 x y := by
  rw [step_eq]; exact Z2 _ st2 x y

/-- From stage 3 on the pattern has period 2. -/
lemma stages (k : ℕ) :
    (∀ x y : ℤ, state (2 * k + 3) x y = true ↔ ¬ R 1 1 x y ∨ E0 x y) ∧
    (∀ x y : ℤ, state (2 * k + 4) x y = true ↔ ¬ R 1 1 x y) := by
  induction k with
  | zero =>
    refine ⟨st3, fun x y => ?_⟩
    show state (3 + 1) x y = true ↔ ¬ R 1 1 x y
    rw [step_eq]
    exact Z3 _ st3 x y
  | succ k ih =>
    have hO : ∀ x y : ℤ, state (2 * (k + 1) + 3) x y = true ↔ ¬ R 1 1 x y ∨ E0 x y := by
      intro x y
      show state (2 * k + 4 + 1) x y = true ↔ ¬ R 1 1 x y ∨ E0 x y
      rw [step_eq]
      exact Z4 _ ih.2 x y
    refine ⟨hO, fun x y => ?_⟩
    show state (2 * (k + 1) + 3 + 1) x y = true ↔ ¬ R 1 1 x y
    rw [step_eq]
    exact Z3 _ hO x y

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

lemma dg0 (j : ℤ) : state 0 j j = true ↔ j = 0 := (st0 j j).trans (by unfold E0; omega)
lemma dg1 (j : ℤ) : state 1 j j = true ↔ ¬ j = 0 := (st1 j j).trans (by unfold Od R; omega)
lemma dg2 (j : ℤ) : state 2 j j = true ↔ ¬ (j = 1 ∨ j = -1) :=
  (st2 j j).trans (by unfold Od R; omega)
lemma dgO (k : ℕ) (j : ℤ) : state (2 * k + 3) j j = true ↔ ¬ (j = 1 ∨ j = -1) :=
  ((stages k).1 j j).trans (by unfold R E0; omega)
lemma dgE (k : ℕ) (j : ℤ) : state (2 * k + 4) j j = true ↔ ¬ (-1 ≤ j ∧ j ≤ 1) :=
  ((stages k).2 j j).trans (by unfold R; omega)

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
    (h : ∀ j : ℤ, state n j j = true ↔ (-1 ≤ j ∧ j ≤ 1)) :
    ∑ i ∈ Finset.range (n + 1), ((state n ((i : ℤ) - n) ((i : ℤ) - n)).toNat : ℤ) * B ^ (n - i)
      = B + 1 := by
  rw [refl_sum (fun j => ((state n j j).toNat : ℤ)) B n]
  have key : ∀ m : ℕ, ((state n (-(m : ℤ)) (-(m : ℤ))).toNat : ℤ) * B ^ m =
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
    (h : ∀ j : ℤ, state n j j = true ↔ ¬ (-1 ≤ j ∧ j ≤ 1)) :
    (∑ i ∈ Finset.range (n + 1), ((state n ((i : ℤ) - n) ((i : ℤ) - n)).toNat : ℤ) * B ^ (n - i))
      * (B - 1) = B ^ (n + 1) - B ^ 2 := by
  rw [refl_sum (fun j => ((state n j j).toNat : ℤ)) B n]
  have key : ∀ m : ℕ, ((state n (-(m : ℤ)) (-(m : ℤ))).toNat : ℤ) * B ^ m =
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

lemma oc_low (B : ℤ) (n : ℕ) (hn : 1 ≤ n)
    (h : ∀ j : ℤ, state n j j = true ↔ (-1 ≤ j ∧ j ≤ 1)) :
    ∑ i ∈ Finset.range (n + 1), ((state n (i : ℤ) (i : ℤ)).toNat : ℤ) * B ^ (n - i)
      = B ^ n + B ^ (n - 1) := by
  have key : ∀ m : ℕ, ((state n (m : ℤ) (m : ℤ)).toNat : ℤ) * B ^ (n - m) =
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
    (h : ∀ j : ℤ, state n j j = true ↔ ¬ (-1 ≤ j ∧ j ≤ 1)) :
    (∑ i ∈ Finset.range (n + 1), ((state n (i : ℤ) (i : ℤ)).toNat : ℤ) * B ^ (n - i))
      * (B - 1) = B ^ (n - 1) - 1 := by
  have key : ∀ m : ℕ, ((state n (m : ℤ) (m : ℤ)).toNat : ℤ) * B ^ (n - m) =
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

lemma oc_zero (B : ℤ) (n : ℕ) (h : ∀ j : ℤ, state n j j = true ↔ j = 0) :
    ∑ i ∈ Finset.range (n + 1), ((state n (i : ℤ) (i : ℤ)).toNat : ℤ) * B ^ (n - i)
      = B ^ n := by
  have key : ∀ m : ℕ, ((state n (m : ℤ) (m : ℤ)).toNat : ℤ) * B ^ (n - m) =
      if m = 0 then B ^ n else 0 := by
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

lemma oc_nz (B : ℤ) (n : ℕ) (h : ∀ j : ℤ, state n j j = true ↔ ¬ j = 0) :
    (∑ i ∈ Finset.range (n + 1), ((state n (i : ℤ) (i : ℤ)).toNat : ℤ) * B ^ (n - i))
      * (B - 1) = B ^ n - 1 := by
  have key : ∀ m : ℕ, ((state n (m : ℤ) (m : ℤ)).toNat : ℤ) * B ^ (n - m) =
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

lemma all_sum (B : ℤ) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), B ^ (n - i)) * (B - 1) = B ^ (n + 1) - 1 := by
  have h := Finset.sum_range_reflect (fun d => B ^ d) (n + 1)
  simp only [Nat.add_sub_cancel] at h
  rw [h, geom_sum_mul]


/-- Origin to corner: every cell of the diagonal ON except (1,1) (and (-1,-1), which is not read). -/
lemma oc_hole (B : ℤ) (n : ℕ) (hn : 1 ≤ n)
    (h : ∀ j : ℤ, state n j j = true ↔ ¬ (j = 1 ∨ j = -1)) :
    (∑ i ∈ Finset.range (n + 1), ((state n (i : ℤ) (i : ℤ)).toNat : ℤ) * B ^ (n - i))
      * (B - 1) = B ^ (n + 1) - 1 - (B - 1) * B ^ (n - 1) := by
  have key : ∀ m : ℕ, ((state n (m : ℤ) (m : ℤ)).toNat : ℤ) * B ^ (n - m) =
      B ^ (n - m) - (if m = 1 then B ^ (n - 1) else 0) := by
    intro m
    rw [toNat_ite _ _ (h _)]
    by_cases hm : m = 1
    · subst hm
      rw [if_neg (by omega), if_pos rfl]
      ring
    · rw [if_pos (by omega), if_neg hm]
      ring
  simp only [key]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' (Finset.range (n + 1)) 1 (fun _ => B ^ (n - 1)),
    if_pos (Finset.mem_range.2 (by omega)), sub_mul, all_sum]
  ring

lemma aZ (n : ℕ) : (a n : ℤ) =
    ∑ i ∈ Finset.range (n + 1), ((state n (i : ℤ) (i : ℤ)).toNat : ℤ) * (10 : ℤ) ^ (n - i) := by
  unfold a
  push_cast
  rfl

lemma zO (k : ℕ) : (a (2 * k + 3) : ℤ) * 9 = 91 * 10 ^ (2 * k + 2) - 1 := by
  have h : (a (2 * k + 3) : ℤ) * (10 - 1) = 10 ^ (2 * k + 3 + 1) - 1 - (10 - 1) * 10 ^ (2 * k + 3 - 1) := by
    rw [aZ]; exact oc_hole 10 (2 * k + 3) (by omega) (dgO k)
  rw [show 2 * k + 3 - 1 = 2 * k + 2 from rfl, show 2 * k + 3 + 1 = 2 * k + 2 + 2 from rfl,
    pow_add] at h
  linarith
lemma zE (k : ℕ) : (a (2 * k + 4) : ℤ) * 9 = 10 ^ (2 * k + 3) - 1 := by
  have h : (a (2 * k + 4) : ℤ) * (10 - 1) = 10 ^ (2 * k + 4 - 1) - 1 := by
    rw [aZ]; exact oc_high 10 (2 * k + 4) (by omega) (dgE k)
  rw [show 2 * k + 4 - 1 = 2 * k + 3 from rfl] at h
  linarith

lemma v0 : (a 0 : ℤ) = 1 := by rw [aZ]; exact (oc_zero 10 0 dg0).trans (by norm_num)
lemma v1 : (a 1 : ℤ) = 1 := by
  have h := (show (a 1 : ℤ) * (10 - 1) = 10 ^ 1 - 1 by rw [aZ]; exact oc_nz 10 1 dg1)
  generalize (a 1 : ℤ) = A at h ⊢
  norm_num at h
  omega
lemma v2 : (a 2 : ℤ) = 101 := by
  have h := (show (a 2 : ℤ) * (10 - 1) = 10 ^ (2 + 1) - 1 - (10 - 1) * 10 ^ (2 - 1) by rw [aZ]; exact oc_hole 10 2 (by norm_num) dg2)
  generalize (a 2 : ℤ) = A at h ⊢
  norm_num at h
  omega
lemma v3 : (a 3 : ℤ) = 1011 := by
  have h := zO 0
  generalize (a 3 : ℤ) = A at h ⊢
  norm_num at h
  omega
lemma v4 : (a 4 : ℤ) = 111 := by
  have h := zE 0
  generalize (a 4 : ℤ) = A at h ⊢
  norm_num at h
  omega
lemma v5 : (a 5 : ℤ) = 101111 := by
  have h := zO 1
  generalize (a 5 : ℤ) = A at h ⊢
  norm_num at h
  omega

/-! Binary representations read in base 10. -/

lemma tb_odd (y : ℕ) : toBinaryDecimal (2 * y + 1) = 1 + 10 * toBinaryDecimal y := by
  unfold toBinaryDecimal
  have h : Nat.digits 2 (2 * y + 1) = 1 :: Nat.digits 2 y := by
    have := Nat.digits_add 2 (by norm_num) 1 y (by norm_num) (Or.inl (by norm_num))
    rw [Nat.add_comm] at this
    exact this
  rw [h, Nat.ofDigits_cons]

lemma tb_even (y : ℕ) (hy : 0 < y) : toBinaryDecimal (2 * y) = 10 * toBinaryDecimal y := by
  unfold toBinaryDecimal
  have h : Nat.digits 2 (2 * y) = 0 :: Nat.digits 2 y := by
    have := Nat.digits_add 2 (by norm_num) 0 y (by norm_num) (Or.inr (by omega))
    rw [Nat.zero_add] at this
    exact this
  rw [h, Nat.ofDigits_cons]
  exact Nat.zero_add _

lemma tb_zero : toBinaryDecimal 0 = 0 := by simp [toBinaryDecimal]

lemma tbU (k : ℕ) : 9 * toBinaryDecimal (2 ^ k - 1) + 1 = 10 ^ k := by
  induction k with
  | zero => simp [tb_zero]
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have e : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by rw [pow_succ]; omega
    rw [e, tb_odd, pow_succ]
    omega

lemma tbV (k : ℕ) : 9 * toBinaryDecimal (3 * 2 ^ k - 1) + 1 = 91 * 10 ^ k := by
  induction k with
  | zero =>
    have e : 3 * 2 ^ 0 - 1 = 2 * (2 * 0 + 1) := by norm_num
    rw [e, tb_even _ (by norm_num), tb_odd, tb_zero]
    norm_num
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have e : 3 * 2 ^ (k + 1) - 1 = 2 * (3 * 2 ^ k - 1) + 1 := by rw [pow_succ]; omega
    rw [e, tb_odd, pow_succ]
    omega

lemma evenF : ∀ n : ℕ, 3 < n → n % 2 = 0 → a n = toBinaryDecimal (2 ^ (n - 1) - 1) := by
  intro n hn h2
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 4 := ⟨n / 2 - 2, by omega⟩
  show a (2 * k + 4) = toBinaryDecimal (2 ^ (2 * k + 3) - 1)
  have h := zE k
  have hu := tbU (2 * k + 3)
  have hz : ((9 * toBinaryDecimal (2 ^ (2 * k + 3) - 1) + 1 : ℕ) : ℤ) = 10 ^ (2 * k + 3) := by
    rw [hu]; push_cast; rfl
  push_cast at hz
  have : (a (2 * k + 4) : ℤ) = (toBinaryDecimal (2 ^ (2 * k + 3) - 1) : ℤ) := by linarith
  exact_mod_cast this

lemma oddF : ∀ n : ℕ, 3 < n → n % 2 = 1 → a n = toBinaryDecimal (3 * 2 ^ (n - 1) - 1) := by
  intro n hn h2
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 3 := ⟨n / 2 - 1, by omega⟩
  show a (2 * k + 3) = toBinaryDecimal (3 * 2 ^ (2 * k + 2) - 1)
  have h := zO k
  have hu := tbV (2 * k + 2)
  have hz : ((9 * toBinaryDecimal (3 * 2 ^ (2 * k + 2) - 1) + 1 : ℕ) : ℤ) = 91 * 10 ^ (2 * k + 2) := by
    rw [hu]; push_cast; rfl
  push_cast at hz
  have : (a (2 * k + 3) : ℤ) = (toBinaryDecimal (3 * 2 ^ (2 * k + 2) - 1) : ℤ) := by linarith
  exact_mod_cast this

lemma recF : ∀ n : ℕ, 5 < n → (a n : ℤ) = a (n - 1) + 100 * a (n - 2) - 100 * a (n - 3) := by
  intro n hn
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * (j + 1) + 4 := ⟨n / 2 - 3, by omega⟩
    have e1 : 2 * (j + 1) + 4 - 1 = 2 * (j + 1) + 3 := by omega
    have e2 : 2 * (j + 1) + 4 - 2 = 2 * j + 4 := by omega
    have e3 : 2 * (j + 1) + 4 - 3 = 2 * j + 3 := by omega
    rw [e1, e2, e3]
    have h0 := zE (j + 1)
    have h1 := zO (j + 1)
    have h2 := zE j
    have h3 := zO j
    generalize (a (2 * (j + 1) + 4) : ℤ) = A0 at h0 ⊢
    generalize (a (2 * (j + 1) + 3) : ℤ) = A1 at h1 ⊢
    generalize (a (2 * j + 4) : ℤ) = A2 at h2 ⊢
    generalize (a (2 * j + 3) : ℤ) = A3 at h3 ⊢
    ring_nf at h0 h1 h2 h3
    linarith
  · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * (j + 2) + 3 := ⟨n / 2 - 3, by omega⟩
    have e1 : 2 * (j + 2) + 3 - 1 = 2 * (j + 1) + 4 := by omega
    have e2 : 2 * (j + 2) + 3 - 2 = 2 * (j + 1) + 3 := by omega
    have e3 : 2 * (j + 2) + 3 - 3 = 2 * j + 4 := by omega
    rw [e1, e2, e3]
    have h0 := zO (j + 2)
    have h1 := zE (j + 1)
    have h2 := zO (j + 1)
    have h3 := zE j
    generalize (a (2 * (j + 2) + 3) : ℤ) = A0 at h0 ⊢
    generalize (a (2 * (j + 1) + 4) : ℤ) = A1 at h1 ⊢
    generalize (a (2 * (j + 1) + 3) : ℤ) = A2 at h2 ⊢
    generalize (a (2 * j + 4) : ℤ) = A3 at h3 ⊢
    ring_nf at h0 h1 h2 h3
    linarith

theorem main' :
    (∀ n : ℕ, 3 < n → n % 2 = 0 → a n = toBinaryDecimal (2 ^ (n - 1) - 1)) ∧
    (∀ n : ℕ, 3 < n → n % 2 = 1 → a n = toBinaryDecimal (3 * 2 ^ (n - 1) - 1)) ∧
    (∀ n : ℕ, 5 < n → (a n : ℤ) = a (n - 1) + 100 * a (n - 2) - 100 * a (n - 3)) ∧
    PowerSeries.mk (fun n => (a n : ℤ)) * ((X - 1) * (10 * X - 1) * (10 * X + 1)) =
      10000 * X ^ 5 - 10900 * X ^ 4 + 910 * X ^ 3 + 1 := by
  refine ⟨evenF, oddF, recF, ?_⟩
  have hD : ((X - 1) * (10 * X - 1) * (10 * X + 1) : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 0 - C (1 : ℤ) * X ^ 1 - C (100 : ℤ) * X ^ 2 + C (100 : ℤ) * X ^ 3 := by
    simp only [map_one, map_ofNat]; ring
  have hN : (10000 * X ^ 5 - 10900 * X ^ 4 + 910 * X ^ 3 + 1 : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 0 + C (910 : ℤ) * X ^ 3 - C (10900 : ℤ) * X ^ 4 + C (10000 : ℤ) * X ^ 5 := by
    simp only [map_one, map_ofNat]; ring
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℤ, ∀ n, z n = (a n : ℤ) := ⟨_, fun _ => rfl⟩
  have hfun : (fun n => (a n : ℤ)) = z := funext fun n => (hz n).symm
  have w0 : z 0 = 1 := (hz 0).trans v0
  have w1 : z 1 = 1 := (hz 1).trans v1
  have w2 : z 2 = 101 := (hz 2).trans v2
  have w3 : z 3 = 1011 := (hz 3).trans v3
  have w4 : z 4 = 111 := (hz 4).trans v4
  have w5 : z 5 = 101111 := (hz 5).trans v5
  rw [hfun, hD, hN]
  simp only [mul_add, mul_sub]
  simp only [← mul_assoc, mul_comm (PowerSeries.mk _) (C _)]
  simp only [mul_assoc]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases Nat.lt_or_ge n 6 with hn | hn
  · interval_cases n <;> simp [w0, w1, w2, w3, w4, w5] <;> norm_num
  · have hr := recF n (by omega)
    rw [← hz n, ← hz (n - 1), ← hz (n - 2), ← hz (n - 3)] at hr
    have i1 : 1 ≤ n := by omega
    have i2 : 2 ≤ n := by omega
    have i3 : 3 ≤ n := by omega
    have j0 : n ≠ 0 := by omega
    have j3 : n - 3 ≠ 0 := by omega
    have j4 : n - 4 ≠ 0 := by omega
    have j5 : n - 5 ≠ 0 := by omega
    simp [i1, i2, i3, j0, j3, j4, j5]
    linarith

end OMA.P_oeis_a290193_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a290193_c2.main :=
  OMA.P_oeis_a290193_c2.main'
