import OMAStatements.S_oeis_a270085_c2
import Mathlib

/-!
Proof outline. The whole plane is described at every stage of Rule 65: the ON cells of an even
stage 2k (k ≥ 3) form a small cross-shaped union of rectangles (`Ev k`), and the OFF cells of an
odd stage 2k+1 form such a union (`Od k`); the first stages are listed separately. Each transition
is checked by cutting x and y into zones in which all five cells involved are determined. The
count in the square [-n, n]^2 is then 2n + 5 for even n > 4 and 4n^2 - 2n + 6 for odd n.
The partial sums then satisfy a(n+1) = a(n) + count(n+1), and the two cubic closed forms follow by induction from n = 4.
The identities are proved over the integers and then cast.
-/

namespace OMA.P_oeis_a270085_c2
open OMA.S_oeis_a270085_c2 PowerSeries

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


lemma step_eq (t : ℕ) (x y : ℤ) : cell 65 (t + 1) x y =
    Nat.testBit 65 ((cell 65 t x y).toNat + 2 * ((cell 65 t (x-1) y).toNat +
      (cell 65 t (x+1) y).toNat + (cell 65 t x (y-1)).toNat + (cell 65 t x (y+1)).toNat)) := by
  show Nat.testBit 65 _ = Nat.testBit 65 _
  congr 1
  omega

lemma st0 (x y : ℤ) : cell 65 0 x y = true ↔ E0 x y := by simp [cell, E0]
lemma st1 (x y : ℤ) : cell 65 1 x y = true ↔ ¬ Od 0 x y := by rw [step_eq]; exact T0 _ st0 x y
lemma st2 (x y : ℤ) : cell 65 2 x y = true ↔ Od 0 x y := by rw [step_eq]; exact T1 _ st1 x y
lemma st3 (x y : ℤ) : cell 65 3 x y = true ↔ ¬ Od 1 x y := by rw [step_eq]; exact T2 _ st2 x y
lemma st4 (x y : ℤ) : cell 65 4 x y = true ↔ E4 x y := by rw [step_eq]; exact T3 _ st3 x y
lemma st5 (x y : ℤ) : cell 65 5 x y = true ↔ ¬ Od 2 x y := by rw [step_eq]; exact T4 _ st4 x y
lemma st6 (x y : ℤ) : cell 65 6 x y = true ↔ Ev 3 x y := by rw [step_eq]; exact T5two _ st5 x y

lemma st_even (k : ℕ) (hk : 3 ≤ k) : ∀ x y : ℤ, cell 65 (2 * k) x y = true ↔ Ev (k : ℤ) x y := by
  induction k, hk using Nat.le_induction with
  | base => intro x y; exact_mod_cast st6 x y
  | succ k hk ih =>
    intro x y
    have hodd : ∀ x y : ℤ, cell 65 (2 * k + 1) x y = true ↔ ¬ Od (k : ℤ) x y := fun x y => by
      rw [step_eq]; exact T6 k (by exact_mod_cast hk) _ ih x y
    have e : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    rw [e, step_eq]
    have := T5 k (by exact_mod_cast hk) _ hodd x y
    push_cast
    exact this

lemma st_odd (k : ℕ) : ∀ x y : ℤ, cell 65 (2 * k + 1) x y = true ↔ ¬ Od (k : ℤ) x y := by
  intro x y
  rcases Nat.lt_or_ge k 3 with h | h
  · interval_cases k
    · exact_mod_cast st1 x y
    · exact_mod_cast st3 x y
    · exact_mod_cast st5 x y
  · rw [step_eq]; exact T6 k (by exact_mod_cast h) _ (st_even k h) x y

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

/-- The number of ON cells of stage n in the square [-n, n]^2, as a double sum over ℤ. -/
def cnt (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (2 * n + 1), ∑ j ∈ Finset.range (2 * n + 1),
    ((cell 65 n ((i : ℤ) - n) ((j : ℤ) - n)).toNat : ℤ)

lemma oc_eq (n : ℕ) : ((onCount 65 n : ℕ) : ℤ) = cnt n := by
  unfold onCount cnt
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  cases cell 65 n ((i : ℤ) - n) ((j : ℤ) - n) <;> simp

set_option maxHeartbeats 4000000 in
lemma c_even (k : ℕ) (hk : 3 ≤ k) : cnt (2 * k) = 4 * (k : ℤ) + 5 := by
  unfold cnt
  have key : ∀ x y : ℤ, ((cell 65 (2 * k) x y).toNat : ℤ) =
      I 1 1 x y + I k 0 x y + I 0 k x y - I 1 0 x y - I 0 1 x y := by
    intro x y
    rw [toNat_ite _ _ (st_even k hk x y)]
    unfold I Ev R
    split_ifs <;> omega
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have r1 := rect_sum (2 * k) 1 1 (by omega) (by omega)
  have r2 := rect_sum (2 * k) k 0 (by omega) (by omega)
  have r3 := rect_sum (2 * k) 0 k (by omega) (by omega)
  have r4 := rect_sum (2 * k) 1 0 (by omega) (by omega)
  have r5 := rect_sum (2 * k) 0 1 (by omega) (by omega)
  simp only [Nat.cast_one, Nat.cast_zero] at r1 r2 r3 r4 r5
  linarith

set_option maxHeartbeats 16000000 in
lemma c_odd (k : ℕ) (hk : 1 ≤ k) : cnt (2 * k + 1) = 16 * (k : ℤ) ^ 2 + 12 * k + 8 := by
  unfold cnt
  have key : ∀ x y : ℤ, ((cell 65 (2 * k + 1) x y).toNat : ℤ) =
      1 - (I 1 k x y + I k 1 x y - I 1 1 x y + I (k + 1) 0 x y - I k 0 x y
        + I 0 (k + 1) x y - I 0 k x y) := by
    intro x y
    rw [toNat_ite _ _ (st_odd k x y)]
    unfold I Od R
    split_ifs <;> omega
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  have r1 := rect_sum (2 * k + 1) 1 k (by omega) (by omega)
  have r2 := rect_sum (2 * k + 1) k 1 (by omega) (by omega)
  have r3 := rect_sum (2 * k + 1) 1 1 (by omega) (by omega)
  have r4 := rect_sum (2 * k + 1) (k + 1) 0 (by omega) (by omega)
  have r5 := rect_sum (2 * k + 1) k 0 (by omega) (by omega)
  have r6 := rect_sum (2 * k + 1) 0 (k + 1) (by omega) (by omega)
  have r7 := rect_sum (2 * k + 1) 0 k (by omega) (by omega)
  simp only [Nat.cast_one, Nat.cast_zero, Nat.cast_add (R := ℤ) k 1] at r1 r2 r3 r4 r5 r6 r7
  push_cast at r1 r2 r3 r4 r5 r6 r7 ⊢
  nlinarith [r1, r2, r3, r4, r5, r6, r7]

lemma v0 : cnt 0 = 1 := by simp [cnt, cell]

lemma v1 : cnt 1 = 4 := by
  unfold cnt
  have key : ∀ x y : ℤ, ((cell 65 1 x y).toNat : ℤ) = 1 - (I 1 0 x y + I 0 1 x y - I 0 0 x y) := by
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

lemma v2 : cnt 2 = 5 := by
  unfold cnt
  have key : ∀ x y : ℤ, ((cell 65 2 x y).toNat : ℤ) = I 1 0 x y + I 0 1 x y - I 0 0 x y := by
    intro x y
    rw [toNat_ite _ _ (st2 x y)]
    unfold I Od R
    split_ifs <;> omega
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have r1 := rect_sum 2 1 0 (by omega) (by omega)
  have r2 := rect_sum 2 0 1 (by omega) (by omega)
  have r3 := rect_sum 2 0 0 (by omega) (by omega)
  simp only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] at r1 r2 r3
  norm_num at r1 r2 r3 ⊢
  linarith

lemma v4 : cnt 4 = 9 := by
  unfold cnt
  have key : ∀ x y : ℤ, ((cell 65 4 x y).toNat : ℤ) = I 2 0 x y + I 0 2 x y - I 0 0 x y := by
    intro x y
    rw [toNat_ite _ _ (st4 x y)]
    unfold I E4 R
    split_ifs <;> omega
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have r1 := rect_sum 4 2 0 (by omega) (by omega)
  have r2 := rect_sum 4 0 2 (by omega) (by omega)
  have r3 := rect_sum 4 0 0 (by omega) (by omega)
  simp only [Nat.cast_zero, Nat.cast_ofNat] at r1 r2 r3
  norm_num at r1 r2 r3 ⊢
  linarith

lemma v3 : cnt 3 = 36 := by have := c_odd 1 (by norm_num); norm_num at this; exact this
lemma v5 : cnt 5 = 96 := by have := c_odd 2 (by norm_num); norm_num at this; exact this
lemma v6 : cnt 6 = 17 := by have := c_even 3 (by norm_num); norm_num at this; exact this
lemma v7 : cnt 7 = 188 := by have := c_odd 3 (by norm_num); norm_num at this; exact this
lemma v8 : cnt 8 = 21 := by have := c_even 4 (by norm_num); norm_num at this; exact this
lemma v9 : cnt 9 = 312 := by have := c_odd 4 (by norm_num); norm_num at this; exact this
lemma v10 : cnt 10 = 25 := by have := c_even 5 (by norm_num); norm_num at this; exact this

lemma evenF : ∀ n : ℕ, 4 < n → n % 2 = 0 → cnt n = 2 * (n : ℤ) + 5 := by
  intro n hn h2
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
  rw [c_even k (by omega)]
  push_cast
  ring

lemma oddF : ∀ n : ℕ, 4 < n → n % 2 = 1 → cnt n = 4 * (n : ℤ) ^ 2 - 2 * (n : ℤ) + 6 := by
  intro n hn h2
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  rw [c_odd k (by omega)]
  push_cast
  ring

lemma a_succ (n : ℕ) : a (n + 1) = a n + cnt (n + 1) := by
  unfold a
  rw [Finset.sum_range_succ _ (n + 1), oc_eq]

lemma s0 : a 0 = 1 := by
  unfold a
  rw [Finset.sum_range_one, oc_eq, v0]
lemma s1 : a 1 = 5 := by have h := a_succ 0; rw [s0, v1] at h; norm_num at h; exact h
lemma s2 : a 2 = 10 := by have h := a_succ 1; rw [s1, v2] at h; norm_num at h; exact h
lemma s3 : a 3 = 46 := by have h := a_succ 2; rw [s2, v3] at h; norm_num at h; exact h
lemma s4 : a 4 = 55 := by have h := a_succ 3; rw [s3, v4] at h; norm_num at h; exact h
lemma s5 : a 5 = 151 := by have h := a_succ 4; rw [s4, v5] at h; norm_num at h; exact h
lemma s6 : a 6 = 168 := by have h := a_succ 5; rw [s5, v6] at h; norm_num at h; exact h
lemma s7 : a 7 = 356 := by have h := a_succ 6; rw [s6, v7] at h; norm_num at h; exact h
lemma s8 : a 8 = 377 := by have h := a_succ 7; rw [s7, v8] at h; norm_num at h; exact h
lemma s9 : a 9 = 689 := by have h := a_succ 8; rw [s8, v9] at h; norm_num at h; exact h
lemma s10 : a 10 = 714 := by have h := a_succ 9; rw [s9, v10] at h; norm_num at h; exact h

lemma clS : ∀ n : ℕ, 4 ≤ n →
    (n % 2 = 0 → 6 * a n = 4 * (n : ℤ) ^ 3 + 35 * n - 66) ∧
    (n % 2 = 1 → 6 * a n = 4 * (n : ℤ) ^ 3 + 12 * (n : ℤ) ^ 2 + 35 * n - 69) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨fun _ => ?_, fun h => ?_⟩
    · rw [s4]; norm_num
    · omega
  | succ n hn ih =>
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · refine ⟨fun h' => by omega, fun _ => ?_⟩
      have e := ih.1 h
      rw [a_succ, oddF (n + 1) (by omega) (by omega)]
      push_cast
      linear_combination e
    · refine ⟨fun _ => ?_, fun h' => by omega⟩
      have e := ih.2 h
      rw [a_succ, evenF (n + 1) (by omega) (by omega)]
      push_cast
      linear_combination e

lemma evenQ : ∀ n : ℕ, 3 < n → Even n → (a n : ℚ) = (4 * n ^ 3 + 35 * n - 66) / 6 := by
  intro n hn h
  have h1 := (clS n hn).1 (Nat.even_iff.1 h)
  have h2 : (6 : ℚ) * ((a n : ℤ) : ℚ) = 4 * (n : ℚ) ^ 3 + 35 * n - 66 := by exact_mod_cast h1
  rw [eq_div_iff (by norm_num)]
  linarith

lemma oddQ : ∀ n : ℕ, 3 < n → Odd n → (a n : ℚ) = (4 * n ^ 3 + 12 * n ^ 2 + 35 * n - 69) / 6 := by
  intro n hn h
  have h1 := (clS n hn).2 (Nat.odd_iff.1 h)
  have h2 : (6 : ℚ) * ((a n : ℤ) : ℚ) = 4 * (n : ℚ) ^ 3 + 12 * (n : ℚ) ^ 2 + 35 * n - 69 := by
    exact_mod_cast h1
  rw [eq_div_iff (by norm_num)]
  linarith

lemma ratF : ∀ n : ℕ, 3 < n → (a n : ℚ) =
    1 / 4 * (-45 + (-1) ^ n) + (35 * n) / 6 - (-1 + (-1) ^ n) * n ^ 2 + (2 * n ^ 3) / 3 := by
  intro n hn
  rcases Nat.even_or_odd n with h | h
  · have hp : (-1 : ℚ) ^ n = 1 := h.neg_one_pow
    rw [evenQ n hn h, hp]
    ring
  · have hp : (-1 : ℚ) ^ n = -1 := h.neg_one_pow
    rw [oddQ n hn h, hp]
    ring

lemma recM (m : ℕ) (hm : 4 ≤ m) : a (m + 7) = a (m + 6) + 3 * a (m + 5) - 3 * a (m + 4)
    - 3 * a (m + 3) + 3 * a (m + 2) + a (m + 1) - a m := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have h0 := (clS (m) (by omega)).1 (by omega)
    have h1 := (clS (m + 1) (by omega)).2 (by omega)
    have h2 := (clS (m + 2) (by omega)).1 (by omega)
    have h3 := (clS (m + 3) (by omega)).2 (by omega)
    have h4 := (clS (m + 4) (by omega)).1 (by omega)
    have h5 := (clS (m + 5) (by omega)).2 (by omega)
    have h6 := (clS (m + 6) (by omega)).1 (by omega)
    have h7 := (clS (m + 7) (by omega)).2 (by omega)
    generalize a (m + 7) = A7 at h7 ⊢
    generalize a (m + 6) = A6 at h6 ⊢
    generalize a (m + 5) = A5 at h5 ⊢
    generalize a (m + 4) = A4 at h4 ⊢
    generalize a (m + 3) = A3 at h3 ⊢
    generalize a (m + 2) = A2 at h2 ⊢
    generalize a (m + 1) = A1 at h1 ⊢
    generalize a (m) = A0 at h0 ⊢
    push_cast at h0 h1 h2 h3 h4 h5 h6 h7
    linarith
  · have h0 := (clS (m) (by omega)).2 (by omega)
    have h1 := (clS (m + 1) (by omega)).1 (by omega)
    have h2 := (clS (m + 2) (by omega)).2 (by omega)
    have h3 := (clS (m + 3) (by omega)).1 (by omega)
    have h4 := (clS (m + 4) (by omega)).2 (by omega)
    have h5 := (clS (m + 5) (by omega)).1 (by omega)
    have h6 := (clS (m + 6) (by omega)).2 (by omega)
    have h7 := (clS (m + 7) (by omega)).1 (by omega)
    generalize a (m + 7) = A7 at h7 ⊢
    generalize a (m + 6) = A6 at h6 ⊢
    generalize a (m + 5) = A5 at h5 ⊢
    generalize a (m + 4) = A4 at h4 ⊢
    generalize a (m + 3) = A3 at h3 ⊢
    generalize a (m + 2) = A2 at h2 ⊢
    generalize a (m + 1) = A1 at h1 ⊢
    generalize a (m) = A0 at h0 ⊢
    push_cast at h0 h1 h2 h3 h4 h5 h6 h7
    linarith

lemma recZ : ∀ n : ℕ, 10 < n → a n = a (n - 1) + 3 * a (n - 2) - 3 * a (n - 3) - 3 * a (n - 4)
    + 3 * a (n - 5) + a (n - 6) - a (n - 7) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  exact recM m (by omega)

lemma recF : ∀ n : ℕ, 10 < n → (a n : ℚ) = a (n - 1) + 3 * a (n - 2) - 3 * a (n - 3)
    - 3 * a (n - 4) + 3 * a (n - 5) + a (n - 6) - a (n - 7) := by
  intro n hn
  exact_mod_cast recZ n hn

theorem main' :
    (∀ n : ℕ, 3 < n → (a n : ℚ) = 1 / 4 * (-45 + (-1) ^ n) + (35 * n) / 6 - (-1 + (-1) ^ n) * n ^ 2 + (2 * n ^ 3) / 3) ∧
    (∀ n : ℕ, 3 < n → Even n → (a n : ℚ) = (4 * n ^ 3 + 35 * n - 66) / 6) ∧
    (∀ n : ℕ, 3 < n → Odd n → (a n : ℚ) = (4 * n ^ 3 + 12 * n ^ 2 + 35 * n - 69) / 6) ∧
    (∀ n : ℕ, 10 < n → (a n : ℚ) = a (n - 1) + 3 * a (n - 2) - 3 * a (n - 3) - 3 * a (n - 4) + 3 * a (n - 5) + a (n - 6) - a (n - 7)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X)^4 * (1 + X)^3 : PowerSeries ℚ) = 1 + 4 * X + 2 * X ^ 2 + 24 * X ^ 3 - 3 * X ^ 4 + 4 * X ^ 6 + 4 * X ^ 7 - 8 * X ^ 8 + 4 * X ^ 10) := by
  refine ⟨ratF, evenQ, oddQ, recF, ?_⟩
  have hD : ((1 - X)^4 * (1 + X)^3 : PowerSeries ℚ)
      = C (1 : ℚ) * X ^ 0 - C (1 : ℚ) * X ^ 1 - C (3 : ℚ) * X ^ 2 + C (3 : ℚ) * X ^ 3 + C (3 : ℚ) * X ^ 4 - C (3 : ℚ) * X ^ 5 - C (1 : ℚ) * X ^ 6 + C (1 : ℚ) * X ^ 7 := by
    simp only [map_one, map_ofNat]; ring
  have hN : (1 + 4 * X + 2 * X ^ 2 + 24 * X ^ 3 - 3 * X ^ 4 + 4 * X ^ 6 + 4 * X ^ 7 - 8 * X ^ 8 + 4 * X ^ 10 : PowerSeries ℚ)
      = C (1 : ℚ) * X ^ 0 + C (4 : ℚ) * X ^ 1 + C (2 : ℚ) * X ^ 2 + C (24 : ℚ) * X ^ 3 - C (3 : ℚ) * X ^ 4 + C (4 : ℚ) * X ^ 6 + C (4 : ℚ) * X ^ 7 - C (8 : ℚ) * X ^ 8 + C (4 : ℚ) * X ^ 10 := by
    simp only [map_one, map_ofNat]; ring
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℚ, ∀ n, z n = (a n : ℚ) := ⟨_, fun _ => rfl⟩
  have hfun : (fun n => (a n : ℚ)) = z := funext fun n => (hz n).symm
  have w0 : z 0 = 1 := by rw [hz, s0]; norm_num
  have w1 : z 1 = 5 := by rw [hz, s1]; norm_num
  have w2 : z 2 = 10 := by rw [hz, s2]; norm_num
  have w3 : z 3 = 46 := by rw [hz, s3]; norm_num
  have w4 : z 4 = 55 := by rw [hz, s4]; norm_num
  have w5 : z 5 = 151 := by rw [hz, s5]; norm_num
  have w6 : z 6 = 168 := by rw [hz, s6]; norm_num
  have w7 : z 7 = 356 := by rw [hz, s7]; norm_num
  have w8 : z 8 = 377 := by rw [hz, s8]; norm_num
  have w9 : z 9 = 689 := by rw [hz, s9]; norm_num
  have w10 : z 10 = 714 := by rw [hz, s10]; norm_num
  rw [hfun, hD, hN]
  simp only [mul_add, mul_sub]
  simp only [← mul_assoc, mul_comm (PowerSeries.mk _) (C _)]
  simp only [mul_assoc]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases Nat.lt_or_ge n 11 with hn | hn
  · interval_cases n <;> simp [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10] <;> norm_num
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
    have j6 : n - 6 ≠ 0 := by omega
    have j7 : n - 7 ≠ 0 := by omega
    have j8 : n - 8 ≠ 0 := by omega
    have j10 : n - 10 ≠ 0 := by omega
    simp [i1, i2, i3, i4, i5, i6, i7, j0, j1, j2, j3, j4, j6, j7, j8, j10]
    linarith

end OMA.P_oeis_a270085_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a270085_c2.main :=
  OMA.P_oeis_a270085_c2.main'
