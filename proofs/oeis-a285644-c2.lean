import OMAStatements.S_oeis_a285644_c2
import Mathlib

/-!
Proof outline. Rule 65 turns a cell ON exactly when it is OFF and has 0 or 3 ON neighbors.
The whole plane is described at every stage: at stage 2k (k ≥ 3) the ON cells are the cross
with arms of length k together with the 3 by 3 block at the origin (`Ev k`), and at stage 2k+1
the OFF cells are the two strips of width 3 and length 2k+1 together with the four tips
(`Od k`); stages 0, 2 and 4 are listed separately. Each transition is checked by cutting both
coordinates into zones on which all cells involved are determined. On the diagonal this leaves
the three cells nearest the origin, and the digit sums are geometric sums.
-/

namespace OMA.P_oeis_a285644_c2
open OMA.S_oeis_a285644_c2 PowerSeries

/-- The rectangle |x| ≤ a, |y| ≤ b. -/
def R (a b x y : ℤ) : Prop := (-a ≤ x ∧ x ≤ a) ∧ (-b ≤ y ∧ y ≤ b)

/-- ON cells at an even stage 2k, k ≥ 3. -/
def Ev (k x y : ℤ) : Prop := R 1 1 x y ∨ R k 0 x y ∨ R 0 k x y
/-- OFF cells at an odd stage 2k+1; also the ON cells of stage 2 for k = 0. -/
def Od (k x y : ℤ) : Prop := R 1 k x y ∨ R k 1 x y ∨ R (k + 1) 0 x y ∨ R 0 (k + 1) x y
/-- ON cells at stage 0. -/
def E0 (x y : ℤ) : Prop := x = 0 ∧ y = 0
/-- ON cells at stage 4. -/
def E4 (x y : ℤ) : Prop := R 2 0 x y ∨ R 0 2 x y

lemma bit65 (c n1 n2 n3 n4 : Bool) :
    Nat.testBit 65 (c.toNat + 2 * (n1.toNat + n2.toNat + n3.toNat + n4.toNat)) = true ↔
      (c.toNat = 0 ∧ (n1.toNat + n2.toNat + n3.toNat + n4.toNat = 0 ∨
        n1.toNat + n2.toNat + n3.toNat + n4.toNat = 3)) := by
  cases c <;> cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> decide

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

set_option maxHeartbeats 8000000 in
lemma T0 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ E0 x y)
    (x y : ℤ) :
    Nat.testBit 65 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ Od 0 x y := by
  rw [bit65]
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
lemma T1 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ ¬ Od 0 x y)
    (x y : ℤ) :
    Nat.testBit 65 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ Od 0 x y := by
  rw [bit65]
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
    (first | (have g : Od 0 x y := by unfold Od R; omega) | (have g : ¬(Od 0 x y) := by unfold Od R; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 8000000 in
lemma T2 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ Od 0 x y)
    (x y : ℤ) :
    Nat.testBit 65 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ Od 1 x y := by
  rw [bit65]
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
    (first | (have g : ¬ Od 1 x y := by unfold Od R; omega) | (have g : ¬(¬ Od 1 x y) := by unfold Od R; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 8000000 in
lemma T3 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ ¬ Od 1 x y)
    (x y : ℤ) :
    Nat.testBit 65 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ E4 x y := by
  rw [bit65]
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
    (first | (have g : E4 x y := by unfold E4 R; omega) | (have g : ¬(E4 x y) := by unfold E4 R; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 8000000 in
lemma T4 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ E4 x y)
    (x y : ℤ) :
    Nat.testBit 65 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ Od 2 x y := by
  rw [bit65]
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
    (first | (have g : ¬ Od 2 x y := by unfold Od R; omega) | (have g : ¬(¬ Od 2 x y) := by unfold Od R; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 8000000 in
lemma T5two (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ ¬ Od 2 x y)
    (x y : ℤ) :
    Nat.testBit 65 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ Ev 3 x y := by
  rw [bit65]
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
    (first | (have g : Ev 3 x y := by unfold Ev R; omega) | (have g : ¬(Ev 3 x y) := by unfold Ev R; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 8000000 in
lemma T5 (k : ℤ) (hk : 3 ≤ k) (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ ¬ Od k x y)
    (x y : ℤ) :
    Nat.testBit 65 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ Ev (k + 1) x y := by
  rw [bit65]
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
    (first | (have g : Ev (k + 1) x y := by unfold Ev R; omega) | (have g : ¬(Ev (k + 1) x y) := by unfold Ev R; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 8000000 in
lemma T6 (k : ℤ) (hk : 3 ≤ k) (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ Ev k x y)
    (x y : ℤ) :
    Nat.testBit 65 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ Od k x y := by
  rw [bit65]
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
    (first | (have g : ¬ Od k x y := by unfold Od R; omega) | (have g : ¬(¬ Od k x y) := by unfold Od R; omega))
    subst e0 e1 e2 e3 e4
    simp [g])


lemma step_eq (t : ℕ) (x y : ℤ) : state 65 (t + 1) x y =
    Nat.testBit 65 ((state 65 t x y).toNat + 2 * ((state 65 t (x-1) y).toNat +
      (state 65 t (x+1) y).toNat + (state 65 t x (y-1)).toNat + (state 65 t x (y+1)).toNat)) := rfl

lemma st0 (x y : ℤ) : state 65 0 x y = true ↔ E0 x y := by simp [state, E0]
lemma st1 (x y : ℤ) : state 65 1 x y = true ↔ ¬ Od 0 x y := by rw [step_eq]; exact T0 _ st0 x y
lemma st2 (x y : ℤ) : state 65 2 x y = true ↔ Od 0 x y := by rw [step_eq]; exact T1 _ st1 x y
lemma st3 (x y : ℤ) : state 65 3 x y = true ↔ ¬ Od 1 x y := by rw [step_eq]; exact T2 _ st2 x y
lemma st4 (x y : ℤ) : state 65 4 x y = true ↔ E4 x y := by rw [step_eq]; exact T3 _ st3 x y
lemma st5 (x y : ℤ) : state 65 5 x y = true ↔ ¬ Od 2 x y := by rw [step_eq]; exact T4 _ st4 x y
lemma st6 (x y : ℤ) : state 65 6 x y = true ↔ Ev 3 x y := by rw [step_eq]; exact T5two _ st5 x y

lemma st_even (k : ℕ) (hk : 3 ≤ k) : ∀ x y : ℤ, state 65 (2 * k) x y = true ↔ Ev (k : ℤ) x y := by
  induction k, hk using Nat.le_induction with
  | base => intro x y; exact_mod_cast st6 x y
  | succ k hk ih =>
    intro x y
    have hodd : ∀ x y : ℤ, state 65 (2 * k + 1) x y = true ↔ ¬ Od (k : ℤ) x y := fun x y => by
      rw [step_eq]; exact T6 k (by exact_mod_cast hk) _ ih x y
    have e : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    rw [e, step_eq]
    have := T5 k (by exact_mod_cast hk) _ hodd x y
    push_cast
    exact this

lemma st_odd (k : ℕ) : ∀ x y : ℤ, state 65 (2 * k + 1) x y = true ↔ ¬ Od (k : ℤ) x y := by
  intro x y
  rcases Nat.lt_or_ge k 3 with h | h
  · interval_cases k
    · exact_mod_cast st1 x y
    · exact_mod_cast st3 x y
    · exact_mod_cast st5 x y
  · rw [step_eq]; exact T6 k (by exact_mod_cast h) _ (st_even k h) x y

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

lemma dg0 (j : ℤ) : state 65 0 j j = true ↔ j = 0 := (st0 j j).trans (by unfold E0; omega)
lemma dg1 (j : ℤ) : state 65 1 j j = true ↔ ¬ j = 0 := (st1 j j).trans (by unfold Od R; omega)
lemma dg2 (j : ℤ) : state 65 2 j j = true ↔ j = 0 := (st2 j j).trans (by unfold Od R; omega)
lemma dg4 (j : ℤ) : state 65 4 j j = true ↔ j = 0 := (st4 j j).trans (by unfold E4 R; omega)
lemma dg_even (k : ℕ) (hk : 3 ≤ k) (j : ℤ) :
    state 65 (2 * k) j j = true ↔ (-1 ≤ j ∧ j ≤ 1) :=
  (st_even k hk j j).trans (by unfold Ev R; omega)
lemma dg_odd (k : ℕ) (hk : 1 ≤ k) (j : ℤ) :
    state 65 (2 * k + 1) j j = true ↔ ¬ (-1 ≤ j ∧ j ≤ 1) :=
  (st_odd k j j).trans (by unfold Od R; omega)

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
    (h : ∀ j : ℤ, state 65 n j j = true ↔ (-1 ≤ j ∧ j ≤ 1)) :
    ∑ i ∈ Finset.range (n + 1), ((state 65 n ((i : ℤ) - n) ((i : ℤ) - n)).toNat : ℤ) * B ^ (n - i)
      = B + 1 := by
  rw [refl_sum (fun j => ((state 65 n j j).toNat : ℤ)) B n]
  have key : ∀ m : ℕ, ((state 65 n (-(m : ℤ)) (-(m : ℤ))).toNat : ℤ) * B ^ m =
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
    (h : ∀ j : ℤ, state 65 n j j = true ↔ ¬ (-1 ≤ j ∧ j ≤ 1)) :
    (∑ i ∈ Finset.range (n + 1), ((state 65 n ((i : ℤ) - n) ((i : ℤ) - n)).toNat : ℤ) * B ^ (n - i))
      * (B - 1) = B ^ (n + 1) - B ^ 2 := by
  rw [refl_sum (fun j => ((state 65 n j j).toNat : ℤ)) B n]
  have key : ∀ m : ℕ, ((state 65 n (-(m : ℤ)) (-(m : ℤ))).toNat : ℤ) * B ^ m =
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

lemma co_zero (B : ℤ) (n : ℕ) (h : ∀ j : ℤ, state 65 n j j = true ↔ j = 0) :
    ∑ i ∈ Finset.range (n + 1), ((state 65 n ((i : ℤ) - n) ((i : ℤ) - n)).toNat : ℤ) * B ^ (n - i)
      = 1 := by
  rw [refl_sum (fun j => ((state 65 n j j).toNat : ℤ)) B n]
  have key : ∀ m : ℕ, ((state 65 n (-(m : ℤ)) (-(m : ℤ))).toNat : ℤ) * B ^ m =
      if m = 0 then 1 else 0 := by
    intro m
    rw [toNat_ite _ _ (h _)]
    by_cases hm : m = 0
    · subst hm; simp
    · rw [if_neg (by omega), if_neg hm]; ring
  simp only [key]
  simp

lemma co_one (B : ℤ) :
    ∑ i ∈ Finset.range (1 + 1), ((state 65 1 ((i : ℤ) - (1 : ℕ)) ((i : ℤ) - (1 : ℕ))).toNat : ℤ) * B ^ (1 - i)
      = B := by
  simp only [fun j : ℤ => toNat_ite _ _ (dg1 j)]
  simp [Finset.sum_range_succ]

lemma oc_low (B : ℤ) (n : ℕ) (hn : 1 ≤ n)
    (h : ∀ j : ℤ, state 65 n j j = true ↔ (-1 ≤ j ∧ j ≤ 1)) :
    ∑ i ∈ Finset.range (n + 1), ((state 65 n (i : ℤ) (i : ℤ)).toNat : ℤ) * B ^ (n - i)
      = B ^ n + B ^ (n - 1) := by
  have key : ∀ m : ℕ, ((state 65 n (m : ℤ) (m : ℤ)).toNat : ℤ) * B ^ (n - m) =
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
    (h : ∀ j : ℤ, state 65 n j j = true ↔ ¬ (-1 ≤ j ∧ j ≤ 1)) :
    (∑ i ∈ Finset.range (n + 1), ((state 65 n (i : ℤ) (i : ℤ)).toNat : ℤ) * B ^ (n - i))
      * (B - 1) = B ^ (n - 1) - 1 := by
  have key : ∀ m : ℕ, ((state 65 n (m : ℤ) (m : ℤ)).toNat : ℤ) * B ^ (n - m) =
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

lemma oc_zero (B : ℤ) (n : ℕ) (h : ∀ j : ℤ, state 65 n j j = true ↔ j = 0) :
    ∑ i ∈ Finset.range (n + 1), ((state 65 n (i : ℤ) (i : ℤ)).toNat : ℤ) * B ^ (n - i)
      = B ^ n := by
  have key : ∀ m : ℕ, ((state 65 n (m : ℤ) (m : ℤ)).toNat : ℤ) * B ^ (n - m) =
      if m = 0 then B ^ n else 0 := by
    intro m
    rw [toNat_ite _ _ (h _)]
    by_cases hm : m = 0
    · subst hm; simp
    · rw [if_neg (by omega), if_neg hm]; ring
  simp only [key]
  simp

lemma oc_one (B : ℤ) :
    ∑ i ∈ Finset.range (1 + 1), ((state 65 1 (i : ℤ) (i : ℤ)).toNat : ℤ) * B ^ (1 - i) = 1 := by
  simp only [fun j : ℤ => toNat_ite _ _ (dg1 j)]
  simp [Finset.sum_range_succ]


lemma a_even (k : ℕ) (hk : 2 ≤ k) : a (2 * (k + 1)) = 10 ^ (2 * k + 2) + 10 ^ (2 * k + 1) := by
  have h := oc_low 10 (2 * (k + 1)) (by omega) (dg_even (k + 1) (by omega))
  have e : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have e' : 2 * (k + 1) = 2 * k + 2 := by ring
  rw [e] at h
  rw [show a (2 * (k + 1)) = _ from h, e']
lemma a_odd (k : ℕ) (hk : 1 ≤ k) : a (2 * k + 1) * (10 - 1) = 10 ^ (2 * k) - 1 := by
  have h := oc_high 10 (2 * k + 1) (by omega) (dg_odd k hk)
  have e : 2 * k + 1 - 1 = 2 * k := by omega
  rw [e] at h
  exact h
lemma v0 : a 0 = 1 := (oc_zero 10 0 dg0).trans (by norm_num)
lemma v1 : a 1 = 1 := oc_one 10
lemma v2 : a 2 = 100 := (oc_zero 10 2 dg2).trans (by norm_num)
lemma v4 : a 4 = 10000 := (oc_zero 10 4 dg4).trans (by norm_num)
lemma v6 : a 6 = 1100000 := by have := a_even 2 (by norm_num); norm_num at this; exact this
lemma v8 : a 8 = 110000000 := by have := a_even 3 (by norm_num); norm_num at this; exact this

lemma v3 : a 3 = 11 := by have := a_odd 1 (by norm_num); norm_num at this; omega
lemma v5 : a 5 = 1111 := by have := a_odd 2 (by norm_num); norm_num at this; omega
lemma v7 : a 7 = 111111 := by have := a_odd 3 (by norm_num); norm_num at this; omega


lemma evenF : ∀ n : ℕ, 4 < n → n % 2 = 0 → a n = 11 * 10 ^ (n - 1) := by
  intro n hn h2
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * (k + 1) := ⟨n / 2 - 1, by omega⟩
  have e : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [a_even k (by omega), e]
  ring

lemma oddF : ∀ n : ℕ, 4 < n → n % 2 = 1 → (a n : ℚ) = (10 ^ n - 10) / 90 := by
  intro n hn h2
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  have h := a_odd k (by omega)
  have hq : (a (2 * k + 1) : ℚ) * (10 - 1) = 10 ^ (2 * k) - 1 := by exact_mod_cast h
  rw [pow_succ]
  field_simp
  linarith

lemma recF : ∀ n : ℕ, 8 < n → a n = 101 * a (n - 2) - 100 * a (n - 4) := by
  intro n hn
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * (j + 4 + 1) := ⟨n / 2 - 5, by omega⟩
    have e1 : 2 * (j + 4 + 1) - 2 = 2 * (j + 3 + 1) := by omega
    have e2 : 2 * (j + 4 + 1) - 4 = 2 * (j + 2 + 1) := by omega
    rw [e1, e2, a_even _ (by omega), a_even _ (by omega), a_even _ (by omega)]
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * (j + 4) + 1 := ⟨n / 2 - 4, by omega⟩
    have e1 : 2 * (j + 4) + 1 - 2 = 2 * (j + 3) + 1 := by omega
    have e2 : 2 * (j + 4) + 1 - 4 = 2 * (j + 2) + 1 := by omega
    rw [e1, e2]
    have h1 := a_odd (j + 4) (by omega)
    have h2 := a_odd (j + 3) (by omega)
    have h3 := a_odd (j + 2) (by omega)
    generalize a (2 * (j + 4) + 1) = A1 at h1 ⊢
    generalize a (2 * (j + 3) + 1) = A2 at h2 ⊢
    generalize a (2 * (j + 2) + 1) = A3 at h3 ⊢
    ring_nf at h1 h2 h3
    linarith

theorem main' :
    (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X)) =
      1 + X - X ^ 2 - 90 * X ^ 3 + 100 * X ^ 5 + 100000 * X ^ 6 - 100000 * X ^ 8) ∧
    (∀ n : ℕ, 4 < n → n % 2 = 0 → a n = 11 * 10 ^ (n - 1)) ∧
    (∀ n : ℕ, 4 < n → n % 2 = 1 → (a n : ℚ) = (10 ^ n - 10) / 90) ∧
    (∀ n : ℕ, 8 < n → a n = 101 * a (n - 2) - 100 * a (n - 4)) := by
  refine ⟨?_, evenF, oddF, recF⟩
  have hD : ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 0 - C (101 : ℤ) * X ^ 2 + C (100 : ℤ) * X ^ 4 := by
    simp only [map_one, map_ofNat]; ring
  have hN : (1 + X - X ^ 2 - 90 * X ^ 3 + 100 * X ^ 5 + 100000 * X ^ 6 - 100000 * X ^ 8 : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 0 + C (1 : ℤ) * X ^ 1 - C (1 : ℤ) * X ^ 2 - C (90 : ℤ) * X ^ 3 + C (100 : ℤ) * X ^ 5 + C (100000 : ℤ) * X ^ 6 - C (100000 : ℤ) * X ^ 8 := by
    simp only [map_one, map_ofNat]; ring
  rw [hD, hN, mul_add, mul_sub]
  simp only [← mul_assoc, mul_comm (PowerSeries.mk _) (C _)]
  simp only [mul_assoc]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n <;> simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]
  · have hr := recF n (by omega)
    have i2 : 2 ≤ n := by omega
    have i4 : 4 ≤ n := by omega
    have j0 : n ≠ 0 := by omega
    have j1 : n - 1 ≠ 0 := by omega
    have j2 : n - 2 ≠ 0 := by omega
    have j3 : n - 3 ≠ 0 := by omega
    have j5 : n - 5 ≠ 0 := by omega
    have j6 : n - 6 ≠ 0 := by omega
    have j8 : n - 8 ≠ 0 := by omega
    simp [i2, i4, j0, j1, j2, j3, j5, j6, j8]
    linarith

end OMA.P_oeis_a285644_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a285644_c2.main :=
  OMA.P_oeis_a285644_c2.main'
