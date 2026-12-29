import OMAStatements.S_oeis_a271006_c2
import Mathlib

/-!
Proof outline. The whole plane is described at every stage of Rule 245: at stage 2k+2 (k ≥ 1)
the ON cells are the two strips of width 3 and half-length k together with the four tips at
distance k+1 (`Od k`), and at stage 2k+1 (k ≥ 3) the OFF cells are the 3 by 3 block at the
origin together with the cross with arms of length k (`Ev k`); stages 0 to 5 are listed
separately. Each transition is checked by cutting both coordinates into zones on which all
cells involved are determined. The counts follow by writing the indicators as sums of
rectangle indicators.
-/

namespace OMA.P_oeis_a271006_c2
open OMA.S_oeis_a271006_c2 PowerSeries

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

lemma bit245 (c n1 n2 n3 n4 : Bool) :
    Nat.testBit 245 (c.toNat + 2 * (n1.toNat + n2.toNat + n3.toNat + n4.toNat)) = true ↔
      ((c.toNat = 0 ∧ ¬ (n1.toNat + n2.toNat + n3.toNat + n4.toNat) = 4) ∨ (c.toNat = 1 ∧ ((n1.toNat + n2.toNat + n3.toNat + n4.toNat) = 2 ∨ (n1.toNat + n2.toNat + n3.toNat + n4.toNat) = 3))) := by
  cases c <;> cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> decide

set_option maxHeartbeats 8000000 in
lemma U0 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ E0 x y)
    (x y : ℤ) :
    Nat.testBit 245 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ E0 x y := by
  rw [bit245]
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
lemma U1 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ ¬ E0 x y)
    (x y : ℤ) :
    Nat.testBit 245 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ Nbrs x y := by
  rw [bit245]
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
lemma U2 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ Nbrs x y)
    (x y : ℤ) :
    Nat.testBit 245 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ Od 0 x y := by
  rw [bit245]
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
lemma U3 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ ¬ Od 0 x y)
    (x y : ℤ) :
    Nat.testBit 245 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ Od 1 x y := by
  rw [bit245]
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
    (first | (have g : Od 1 x y := by unfold Od R; omega) | (have g : ¬(Od 1 x y) := by unfold Od R; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 8000000 in
lemma U4 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ Od 1 x y)
    (x y : ℤ) :
    Nat.testBit 245 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ E4 x y := by
  rw [bit245]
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
    (first | (have g : ¬ E4 x y := by unfold E4 R; omega) | (have g : ¬(¬ E4 x y) := by unfold E4 R; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 8000000 in
lemma U5 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ ¬ E4 x y)
    (x y : ℤ) :
    Nat.testBit 245 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ Od 2 x y := by
  rw [bit245]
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
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold E4 R; omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold E4 R; omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold E4 R; omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold E4 R; omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold E4 R; omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold E4 R; omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold E4 R; omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold E4 R; omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold E4 R; omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold E4 R; omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : Od 2 x y := by unfold Od R; omega) | (have g : ¬(Od 2 x y) := by unfold Od R; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 8000000 in
lemma U6 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ Od 2 x y)
    (x y : ℤ) :
    Nat.testBit 245 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ Ev 3 x y := by
  rw [bit245]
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
    (first | (have g : ¬ Ev 3 x y := by unfold Ev R; omega) | (have g : ¬(¬ Ev 3 x y) := by unfold Ev R; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 8000000 in
lemma U7 (k : ℤ) (hk : 3 ≤ k) (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ ¬ Ev k x y)
    (x y : ℤ) :
    Nat.testBit 245 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ Od k x y := by
  rw [bit245]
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
  rcases zonesE k x with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx <;>
  rcases zonesE k y with hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy <;>
  (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold Ev R; omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold Ev R; omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold Ev R; omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold Ev R; omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold Ev R; omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold Ev R; omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold Ev R; omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold Ev R; omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold Ev R; omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold Ev R; omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : Od k x y := by unfold Od R; omega) | (have g : ¬(Od k x y) := by unfold Od R; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 8000000 in
lemma U8 (k : ℤ) (hk : 3 ≤ k) (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ Od k x y)
    (x y : ℤ) :
    Nat.testBit 245 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ Ev (k + 1) x y := by
  rw [bit245]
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
  rcases zonesO k x with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx <;>
  rcases zonesO k y with hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy <;>
  (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold Od R; omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold Od R; omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold Od R; omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold Od R; omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold Od R; omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold Od R; omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold Od R; omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold Od R; omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold Od R; omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold Od R; omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : ¬ Ev (k + 1) x y := by unfold Ev R; omega) | (have g : ¬(¬ Ev (k + 1) x y) := by unfold Ev R; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

lemma step_eq (t : ℕ) (x y : ℤ) : state (t + 1) x y =
    Nat.testBit 245 ((state t x y).toNat + 2 * ((state t (x-1) y).toNat +
      (state t (x+1) y).toNat + (state t x (y-1)).toNat + (state t x (y+1)).toNat)) := rfl

lemma st0 (x y : ℤ) : state 0 x y = true ↔ E0 x y := by simp [state, E0]
lemma st1 (x y : ℤ) : state 1 x y = true ↔ ¬ E0 x y := by rw [step_eq]; exact U0 _ st0 x y
lemma st2 (x y : ℤ) : state 2 x y = true ↔ Nbrs x y := by rw [step_eq]; exact U1 _ st1 x y
lemma st3 (x y : ℤ) : state 3 x y = true ↔ ¬ Od 0 x y := by rw [step_eq]; exact U2 _ st2 x y
lemma st4 (x y : ℤ) : state 4 x y = true ↔ Od 1 x y := by rw [step_eq]; exact U3 _ st3 x y
lemma st5 (x y : ℤ) : state 5 x y = true ↔ ¬ E4 x y := by rw [step_eq]; exact U4 _ st4 x y
lemma st6 (x y : ℤ) : state 6 x y = true ↔ Od 2 x y := by rw [step_eq]; exact U5 _ st5 x y
lemma st7 (x y : ℤ) : state 7 x y = true ↔ ¬ Ev 3 x y := by rw [step_eq]; exact U6 _ st6 x y

lemma st_odd (k : ℕ) (hk : 3 ≤ k) :
    ∀ x y : ℤ, state (2 * k + 1) x y = true ↔ ¬ Ev (k : ℤ) x y := by
  induction k, hk using Nat.le_induction with
  | base => intro x y; exact_mod_cast st7 x y
  | succ k hk ih =>
    intro x y
    have hev : ∀ x y : ℤ, state (2 * k + 2) x y = true ↔ Od (k : ℤ) x y := fun x y => by
      rw [step_eq]; exact U7 k (by exact_mod_cast hk) _ ih x y
    have e : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by ring
    rw [e, step_eq]
    have := U8 k (by exact_mod_cast hk) _ hev x y
    push_cast
    exact this

lemma st_even (k : ℕ) (hk : 1 ≤ k) : ∀ x y : ℤ, state (2 * k + 2) x y = true ↔ Od (k : ℤ) x y := by
  intro x y
  rcases Nat.lt_or_ge k 3 with h | h
  · interval_cases k
    · exact_mod_cast st4 x y
    · exact_mod_cast st6 x y
  · rw [step_eq]; exact U7 k (by exact_mod_cast h) _ (st_odd k h) x y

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
instance (k x y : ℤ) : Decidable (Ev k x y) := by unfold Ev; infer_instance
instance (k x y : ℤ) : Decidable (Od k x y) := by unfold Od; infer_instance
instance (x y : ℤ) : Decidable (E0 x y) := by unfold E0; infer_instance
instance (x y : ℤ) : Decidable (E4 x y) := by unfold E4; infer_instance
instance (x y : ℤ) : Decidable (Nbrs x y) := by unfold Nbrs; infer_instance

/-- The number of ON cells of stage n in the square [-n, n]^2, as a double sum. -/
def cnt (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (2 * n + 1), ∑ j ∈ Finset.range (2 * n + 1),
    ((state n ((i : ℤ) - n) ((j : ℤ) - n)).toNat : ℤ)

lemma card_eq_cnt (n : ℕ) :
    (((Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1)).filter fun p : ℕ × ℕ =>
      state n ((p.1 : ℤ) - n) ((p.2 : ℤ) - n)).card : ℤ) = cnt n := by
  unfold cnt
  rw [Finset.card_filter]
  push_cast
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  cases state n ((i : ℤ) - n) ((j : ℤ) - n) <;> simp

set_option maxHeartbeats 16000000 in
lemma cnt_even (k : ℕ) (hk : 1 ≤ k) : cnt (2 * k + 2) = 12 * (k : ℤ) + 1 := by
  unfold cnt
  have key : ∀ x y : ℤ, ((state (2 * k + 2) x y).toNat : ℤ) =
      I 1 k x y + I k 1 x y - I 1 1 x y + I (k + 1) 0 x y - I k 0 x y
        + I 0 (k + 1) x y - I 0 k x y := by
    intro x y
    rw [toNat_ite _ _ (st_even k hk x y)]
    unfold I Od R
    split_ifs <;> omega
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have r1 := rect_sum (2 * k + 2) 1 k (by omega) (by omega)
  have r2 := rect_sum (2 * k + 2) k 1 (by omega) (by omega)
  have r3 := rect_sum (2 * k + 2) 1 1 (by omega) (by omega)
  have r4 := rect_sum (2 * k + 2) (k + 1) 0 (by omega) (by omega)
  have r5 := rect_sum (2 * k + 2) k 0 (by omega) (by omega)
  have r6 := rect_sum (2 * k + 2) 0 (k + 1) (by omega) (by omega)
  have r7 := rect_sum (2 * k + 2) 0 k (by omega) (by omega)
  simp only [Nat.cast_one, Nat.cast_zero, Nat.cast_add (R := ℤ) k 1] at r1 r2 r3 r4 r5 r6 r7
  push_cast at r1 r2 r3 r4 r5 r6 r7 ⊢
  linarith

set_option maxHeartbeats 4000000 in
lemma cnt_odd (k : ℕ) (hk : 3 ≤ k) : cnt (2 * k + 1) = 16 * (k : ℤ) ^ 2 + 20 * k + 4 := by
  unfold cnt
  have key : ∀ x y : ℤ, ((state (2 * k + 1) x y).toNat : ℤ) =
      1 - (I 1 1 x y + I k 0 x y + I 0 k x y - I 1 0 x y - I 0 1 x y) := by
    intro x y
    rw [toNat_ite _ _ (st_odd k hk x y)]
    unfold I Ev R
    split_ifs <;> omega
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  have r1 := rect_sum (2 * k + 1) 1 1 (by omega) (by omega)
  have r2 := rect_sum (2 * k + 1) k 0 (by omega) (by omega)
  have r3 := rect_sum (2 * k + 1) 0 k (by omega) (by omega)
  have r4 := rect_sum (2 * k + 1) 1 0 (by omega) (by omega)
  have r5 := rect_sum (2 * k + 1) 0 1 (by omega) (by omega)
  simp only [Nat.cast_one, Nat.cast_zero] at r1 r2 r3 r4 r5
  push_cast at r1 r2 r3 r4 r5 ⊢
  nlinarith [r1, r2, r3, r4, r5]

lemma c0 : cnt 0 = 1 := by simp [cnt, state]

lemma c1 : cnt 1 = 8 := by
  unfold cnt
  have key : ∀ x y : ℤ, ((state 1 x y).toNat : ℤ) = 1 - I 0 0 x y := by
    intro x y
    rw [toNat_ite _ _ (st1 x y)]
    unfold I E0
    split_ifs <;> omega
  simp only [key, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have r1 := rect_sum 1 0 0 (by omega) (by omega)
  simp only [Nat.cast_one, Nat.cast_zero] at r1
  norm_num at r1 ⊢
  linarith

lemma c3 : cnt 3 = 44 := by
  unfold cnt
  have key : ∀ x y : ℤ, ((state 3 x y).toNat : ℤ) = 1 - (I 1 0 x y + I 0 1 x y - I 0 0 x y) := by
    intro x y
    rw [toNat_ite _ _ (st3 x y)]
    unfold I Od R
    split_ifs <;> omega
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  have r1 := rect_sum 3 1 0 (by omega) (by omega)
  have r2 := rect_sum 3 0 1 (by omega) (by omega)
  have r3 := rect_sum 3 0 0 (by omega) (by omega)
  simp only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] at r1 r2 r3
  norm_num at r1 r2 r3 ⊢
  linarith

lemma c5 : cnt 5 = 112 := by
  unfold cnt
  have key : ∀ x y : ℤ, ((state 5 x y).toNat : ℤ) = 1 - (I 2 0 x y + I 0 2 x y - I 0 0 x y) := by
    intro x y
    rw [toNat_ite _ _ (st5 x y)]
    unfold I E4 R
    split_ifs <;> omega
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  have r1 := rect_sum 5 2 0 (by omega) (by omega)
  have r2 := rect_sum 5 0 2 (by omega) (by omega)
  have r3 := rect_sum 5 0 0 (by omega) (by omega)
  simp only [Nat.cast_zero, Nat.cast_ofNat] at r1 r2 r3
  norm_num at r1 r2 r3 ⊢
  linarith

lemma c4 : cnt 4 = 13 := by have := cnt_even 1 (by norm_num); norm_num at this; exact this
lemma c6 : cnt 6 = 25 := by have := cnt_even 2 (by norm_num); norm_num at this; exact this
lemma c7 : cnt 7 = 208 := by have := cnt_odd 3 (by norm_num); norm_num at this; exact this
lemma c8 : cnt 8 = 37 := by have := cnt_even 3 (by norm_num); norm_num at this; exact this
lemma c9 : cnt 9 = 340 := by have := cnt_odd 4 (by norm_num); norm_num at this; exact this
lemma c10 : cnt 10 = 49 := by have := cnt_even 4 (by norm_num); norm_num at this; exact this
lemma c11 : cnt 11 = 504 := by have := cnt_odd 5 (by norm_num); norm_num at this; exact this

lemma cntE : ∀ n : ℕ, 3 < n → n % 2 = 0 → cnt n = 6 * (n : ℤ) - 11 := by
  intro n hn h2
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 2 := ⟨n / 2 - 1, by omega⟩
  rw [cnt_even k (by omega)]
  push_cast
  ring

lemma cntO : ∀ n : ℕ, 6 < n → n % 2 = 1 → cnt n = 4 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 2 := by
  intro n hn h2
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  rw [cnt_odd k (by omega)]
  push_cast
  ring

lemma c2 : cnt 2 = 4 := by
  unfold cnt
  have key : ∀ x y : ℤ, ((state 2 x y).toNat : ℤ) = I 1 0 x y + I 0 1 x y - 2 * I 0 0 x y := by
    intro x y
    rw [toNat_ite _ _ (st2 x y)]
    unfold I Nbrs R
    split_ifs <;> omega
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have r1 := rect_sum 2 1 0 (by omega) (by omega)
  have r2 := rect_sum 2 0 1 (by omega) (by omega)
  have r3 := rect_sum 2 0 0 (by omega) (by omega)
  simp only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] at r1 r2 r3
  norm_num at r1 r2 r3 ⊢
  linarith

lemma oc_eq (n : ℕ) : onCount n = cnt n := card_eq_cnt n
lemma a_succ (n : ℕ) : a (n + 1) = a n + cnt (n + 1) := by
  unfold a
  rw [Finset.sum_range_succ, oc_eq]
lemma v0 : a 0 = 1 := by
  unfold a
  simp [oc_eq, c0]
lemma v1 : a 1 = 9 := by rw [a_succ, v0, c1]; norm_num
lemma v2 : a 2 = 13 := by rw [a_succ, v1, c2]; norm_num
lemma v3 : a 3 = 57 := by rw [a_succ, v2, c3]; norm_num
lemma v4 : a 4 = 70 := by rw [a_succ, v3, c4]; norm_num
lemma v5 : a 5 = 182 := by rw [a_succ, v4, c5]; norm_num
lemma v6 : a 6 = 207 := by rw [a_succ, v5, c6]; norm_num
lemma v7 : a 7 = 415 := by rw [a_succ, v6, c7]; norm_num
lemma v8 : a 8 = 452 := by rw [a_succ, v7, c8]; norm_num
lemma v9 : a 9 = 792 := by rw [a_succ, v8, c9]; norm_num
lemma v10 : a 10 = 841 := by rw [a_succ, v9, c10]; norm_num
lemma v11 : a 11 = 1345 := by rw [a_succ, v10, c11]; norm_num

lemma closed (n : ℕ) (hn : 5 ≤ n) :
    (n % 2 = 0 → 6 * a n = 4 * (n : ℤ) ^ 3 + 12 * (n : ℤ) ^ 2 - 25 * (n : ℤ) + 96) ∧
    (n % 2 = 1 → 6 * a n = 4 * (n : ℤ) ^ 3 + 24 * (n : ℤ) ^ 2 - 25 * (n : ℤ) + 117) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨fun h => by omega, fun _ => by rw [v5]; norm_num⟩
  | succ n hn ih =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 := ih.2 (by omega)
      rw [a_succ, cntE (n + 1) (by omega) h]
      push_cast
      linear_combination h1
    · have h1 := ih.1 (by omega)
      rw [a_succ, cntO (n + 1) (by omega) h]
      push_cast
      linear_combination h1

lemma evenF : ∀ n : ℕ, 4 < n → n % 2 = 0 → (a n : ℚ) = (4 * (n : ℚ) ^ 3 + 12 * (n : ℚ) ^ 2 - 25 * (n : ℚ) + 96) / 6 := by
  intro n hn h
  have h1 := (closed n (by omega)).1 h
  have hq : (6 : ℚ) * (a n : ℚ) = 4 * (n : ℚ) ^ 3 + 12 * (n : ℚ) ^ 2 - 25 * (n : ℚ) + 96 := by
    exact_mod_cast h1
  rw [eq_div_iff (by norm_num)]
  linarith

lemma oddF : ∀ n : ℕ, 4 < n → n % 2 = 1 → (a n : ℚ) = (4 * (n : ℚ) ^ 3 + 24 * (n : ℚ) ^ 2 - 25 * (n : ℚ) + 117) / 6 := by
  intro n hn h
  have h1 := (closed n (by omega)).2 h
  have hq : (6 : ℚ) * (a n : ℚ) = 4 * (n : ℚ) ^ 3 + 24 * (n : ℚ) ^ 2 - 25 * (n : ℚ) + 117 := by
    exact_mod_cast h1
  rw [eq_div_iff (by norm_num)]
  linarith

lemma ratF : ∀ n : ℕ, 4 < n → (a n : ℚ) = 1 / 4 * (71 - 7 * (-1) ^ n) - 25 * (n : ℚ) / 6 - ((-3) + (-1) ^ n) * (n : ℚ) ^ 2 + 2 * (n : ℚ) ^ 3 / 3 := by
  intro n hn
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have hp : (-1 : ℚ) ^ n = 1 := Even.neg_one_pow (Nat.even_iff.2 h)
    rw [evenF n hn h, hp]
    ring
  · have hp : (-1 : ℚ) ^ n = -1 := Odd.neg_one_pow (Nat.odd_iff.2 h)
    rw [oddF n hn h, hp]
    ring

lemma recF : ∀ n : ℕ, 11 < n → a n = a (n - 1) + 3 * a (n - 2) - 3 * a (n - 3) - 3 * a (n - 4) + 3 * a (n - 5) + a (n - 6) - a (n - 7) := by
  intro n hn
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have h0 := (closed n (by omega)).1 h
    have h1 := (closed (n - 1) (by omega)).2 (by omega)
    have h2 := (closed (n - 2) (by omega)).1 (by omega)
    have h3 := (closed (n - 3) (by omega)).2 (by omega)
    have h4 := (closed (n - 4) (by omega)).1 (by omega)
    have h5 := (closed (n - 5) (by omega)).2 (by omega)
    have h6 := (closed (n - 6) (by omega)).1 (by omega)
    have h7 := (closed (n - 7) (by omega)).2 (by omega)
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at h1
    push_cast [Nat.cast_sub (show 2 ≤ n by omega)] at h2
    push_cast [Nat.cast_sub (show 3 ≤ n by omega)] at h3
    push_cast [Nat.cast_sub (show 4 ≤ n by omega)] at h4
    push_cast [Nat.cast_sub (show 5 ≤ n by omega)] at h5
    push_cast [Nat.cast_sub (show 6 ≤ n by omega)] at h6
    push_cast [Nat.cast_sub (show 7 ≤ n by omega)] at h7
    linarith
  · have h0 := (closed n (by omega)).2 h
    have h1 := (closed (n - 1) (by omega)).1 (by omega)
    have h2 := (closed (n - 2) (by omega)).2 (by omega)
    have h3 := (closed (n - 3) (by omega)).1 (by omega)
    have h4 := (closed (n - 4) (by omega)).2 (by omega)
    have h5 := (closed (n - 5) (by omega)).1 (by omega)
    have h6 := (closed (n - 6) (by omega)).2 (by omega)
    have h7 := (closed (n - 7) (by omega)).1 (by omega)
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at h1
    push_cast [Nat.cast_sub (show 2 ≤ n by omega)] at h2
    push_cast [Nat.cast_sub (show 3 ≤ n by omega)] at h3
    push_cast [Nat.cast_sub (show 4 ≤ n by omega)] at h4
    push_cast [Nat.cast_sub (show 5 ≤ n by omega)] at h5
    push_cast [Nat.cast_sub (show 6 ≤ n by omega)] at h6
    push_cast [Nat.cast_sub (show 7 ≤ n by omega)] at h7
    linarith

theorem main' :
    (∀ n : ℕ, 4 < n → (a n : ℚ) = 1 / 4 * (71 - 7 * (-1) ^ n) - 25 * (n : ℚ) / 6 - ((-3) + (-1) ^ n) * (n : ℚ) ^ 2 + 2 * (n : ℚ) ^ 3 / 3) ∧
    (∀ n : ℕ, 4 < n → n % 2 = 0 → (a n : ℚ) = (4 * (n : ℚ) ^ 3 + 12 * (n : ℚ) ^ 2 - 25 * (n : ℚ) + 96) / 6) ∧
    (∀ n : ℕ, 4 < n → n % 2 = 1 → (a n : ℚ) = (4 * (n : ℚ) ^ 3 + 24 * (n : ℚ) ^ 2 - 25 * (n : ℚ) + 117) / 6) ∧
    (∀ n : ℕ, 11 < n → a n = a (n - 1) + 3 * a (n - 2) - 3 * a (n - 3) - 3 * a (n - 4) + 3 * a (n - 5) + a (n - 6) - a (n - 7)) ∧
    (PowerSeries.mk a * ((1 - X) ^ 4 * (1 + X) ^ 3) =
      (1 + 8 * X + X ^ 2 + 20 * X ^ 3 + 4 * X ^ 4 + 4 * X ^ 5 - 3 * X ^ 6 - 4 * X ^ 7 - 3 * X ^ 8
       + 8 * X ^ 9 - 4 * X ^ 11 : PowerSeries ℤ)) := by
  refine ⟨ratF, evenF, oddF, recF, ?_⟩
  have hD : (((1 - X) ^ 4 * (1 + X) ^ 3) : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 0 - C (1 : ℤ) * X ^ 1 - C (3 : ℤ) * X ^ 2 + C (3 : ℤ) * X ^ 3 + C (3 : ℤ) * X ^ 4 - C (3 : ℤ) * X ^ 5 - C (1 : ℤ) * X ^ 6 + C (1 : ℤ) * X ^ 7 := by
    simp only [map_one, map_ofNat]; ring
  have hN : ((1 + 8 * X + X ^ 2 + 20 * X ^ 3 + 4 * X ^ 4 + 4 * X ^ 5 - 3 * X ^ 6 - 4 * X ^ 7 - 3 * X ^ 8
       + 8 * X ^ 9 - 4 * X ^ 11 : PowerSeries ℤ))
      = C (1 : ℤ) * X ^ 0 + C (8 : ℤ) * X ^ 1 + C (1 : ℤ) * X ^ 2 + C (20 : ℤ) * X ^ 3 + C (4 : ℤ) * X ^ 4 + C (4 : ℤ) * X ^ 5 - C (3 : ℤ) * X ^ 6 - C (4 : ℤ) * X ^ 7 - C (3 : ℤ) * X ^ 8 + C (8 : ℤ) * X ^ 9 - C (4 : ℤ) * X ^ 11 := by
    simp only [map_one, map_ofNat]; ring
  rw [hD, hN]
  simp only [mul_add, mul_sub]
  simp only [← mul_assoc, mul_comm (PowerSeries.mk _) (C _)]
  simp only [mul_assoc]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases Nat.lt_or_ge n 12 with hn | hn
  · interval_cases n <;> simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]
  · have hr := recF n (by omega)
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
    have j8 : n - 8 ≠ 0 := by omega
    have j9 : n - 9 ≠ 0 := by omega
    have j11 : n - 11 ≠ 0 := by omega
    simp [i1, i2, i3, i4, i5, i6, i7, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, j11]
    linarith

end OMA.P_oeis_a271006_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a271006_c2.main :=
  OMA.P_oeis_a271006_c2.main'
