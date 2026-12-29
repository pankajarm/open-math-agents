import OMAStatements.S_oeis_a285835_c2
import Mathlib

/-!
Proof outline. The whole plane is described at every stage of Rule 107. Stages 0 to 7 are listed
cell by cell (`F0` to `F7`: the cells that differ from the background, which is OFF at even
stages and ON at odd stages). From stage 8 on the pattern is regular: the ON cells of stage 2m
are the cells of the square |x|, |y| ≤ m with x + y even, without the origin (`Pe m`), and the
OFF cells of stage 2m + 1 are the cells with x + y odd in the square of half-width m - 1 or on
the ring at distance m + 1, without the four neighbors of the origin (`Qo m`). Each transition
is checked by cutting x and y into zones (constants near the origin and near the boundary of
the square) and splitting on the parity of x + y, so that all five cells involved are
determined. On the diagonal every cell of an odd stage is ON and the ON cells of stage 2m are
those with 1 ≤ |j| ≤ m, so the digit sums are geometric sums.
-/

namespace OMA.P_oeis_a285835_c2
open OMA.S_oeis_a285835_c2 PowerSeries

/-- The cells (±a, ±b) and (±b, ±a). -/
def Orb (a b x y : ℤ) : Prop :=
  ((x = a ∨ x = -a) ∧ (y = b ∨ y = -b)) ∨ ((x = b ∨ x = -b) ∧ (y = a ∨ y = -a))
/-- The cells of stage 0 that differ from the background. -/
def F0 (x y : ℤ) : Prop := Orb 0 0 x y
/-- The cells of stage 1 that differ from the background. -/
def F1 (x y : ℤ) : Prop := Orb 1 0 x y
/-- The cells of stage 2 that differ from the background. -/
def F2 (x y : ℤ) : Prop := Orb 0 0 x y ∨ Orb 1 1 x y
/-- The cells of stage 3 that differ from the background. -/
def F3 (x y : ℤ) : Prop := Orb 2 1 x y
/-- The cells of stage 4 that differ from the background. -/
def F4 (x y : ℤ) : Prop := Orb 1 1 x y ∨ Orb 2 0 x y ∨ Orb 2 2 x y
/-- The cells of stage 5 that differ from the background. -/
def F5 (x y : ℤ) : Prop := Orb 3 0 x y ∨ Orb 3 2 x y
/-- The cells of stage 6 that differ from the background. -/
def F6 (x y : ℤ) : Prop := Orb 2 2 x y ∨ Orb 3 1 x y ∨ Orb 3 3 x y
/-- The cells of stage 7 that differ from the background. -/
def F7 (x y : ℤ) : Prop := Orb 2 1 x y ∨ Orb 3 0 x y ∨ Orb 4 1 x y ∨ Orb 4 3 x y
/-- The square |x|, |y| ≤ m. -/
def Sq (m x y : ℤ) : Prop := (-m ≤ x ∧ x ≤ m) ∧ (-m ≤ y ∧ y ≤ m)
/-- The ON cells of stage 2m: the cells of the square of half-width m with x + y even, without
the origin. -/
def Pe (m x y : ℤ) : Prop := Sq m x y ∧ (x + y) % 2 = 0 ∧ ¬ (x = 0 ∧ y = 0)
/-- The OFF cells of stage 2m + 1: the cells with x + y odd in the square of half-width m - 1 or
on the ring at distance m + 1, without the four neighbors of the origin. -/
def Qo (m x y : ℤ) : Prop := (x + y) % 2 = 1 ∧ (Sq (m - 1) x y ∨ (Sq (m + 1) x y ∧ ¬ Sq m x y)) ∧
  ¬ ((x = 0 ∧ (y = 1 ∨ y = -1)) ∨ (y = 0 ∧ (x = 1 ∨ x = -1)))

lemma val (b : Bool) (p : Prop) (h : b = true ↔ p) :
    (p → b.toNat = 1) ∧ (¬p → b.toNat = 0) := by
  cases b
  · exact ⟨fun hp => by simpa using h.2 hp, fun _ => rfl⟩
  · exact ⟨fun _ => rfl, fun hp => absurd (h.1 rfl) hp⟩

lemma zonesD (x : ℤ) : x ≤ -6 ∨ x = -5 ∨ x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨
    x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ 6 ≤ x := by omega

lemma zonesM (m x : ℤ) : x ≤ -m-3 ∨ x = -m-2 ∨ x = -m-1 ∨ x = -m ∨ x = -m+1 ∨
    (-m+2 ≤ x ∧ x ≤ -3) ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ (3 ≤ x ∧ x ≤ m-2) ∨
    x = m-1 ∨ x = m ∨ x = m+1 ∨ x = m+2 ∨ m+3 ≤ x := by omega

lemma parity (u : ℤ) : u % 2 = 0 ∨ u % 2 = 1 := by omega

lemma bit107 (c n1 n2 n3 n4 : Bool) :
    Nat.testBit 107 (c.toNat + 2 * (n1.toNat + n2.toNat + n3.toNat + n4.toNat)) = true ↔
      ((n1.toNat + n2.toNat + n3.toNat + n4.toNat) = 0 ∨
       (c.toNat = 1 ∧ ((n1.toNat + n2.toNat + n3.toNat + n4.toNat) = 1 ∨
         (n1.toNat + n2.toNat + n3.toNat + n4.toNat) = 2)) ∨
       (c.toNat = 0 ∧ (n1.toNat + n2.toNat + n3.toNat + n4.toNat) = 3)) := by
  cases c <;> cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> decide

set_option maxHeartbeats 16000000 in
lemma T0 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ F0 x y)
    (x y : ℤ) :
    Nat.testBit 107 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ F1 x y := by
  rw [bit107]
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
  rcases zonesD x with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx <;>
  rcases zonesD y with hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy <;>
  (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold F0 Orb; omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold F0 Orb; omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold F0 Orb; omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold F0 Orb; omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold F0 Orb; omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold F0 Orb; omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold F0 Orb; omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold F0 Orb; omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold F0 Orb; omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold F0 Orb; omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : ¬ F1 x y := by unfold F1 Orb; omega) | (have g : ¬(¬ F1 x y) := by unfold F1 Orb; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 16000000 in
lemma T1 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ ¬ F1 x y)
    (x y : ℤ) :
    Nat.testBit 107 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ F2 x y := by
  rw [bit107]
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
  rcases zonesD x with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx <;>
  rcases zonesD y with hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy <;>
  (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold F1 Orb; omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold F1 Orb; omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold F1 Orb; omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold F1 Orb; omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold F1 Orb; omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold F1 Orb; omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold F1 Orb; omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold F1 Orb; omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold F1 Orb; omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold F1 Orb; omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : F2 x y := by unfold F2 Orb; omega) | (have g : ¬(F2 x y) := by unfold F2 Orb; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 16000000 in
lemma T2 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ F2 x y)
    (x y : ℤ) :
    Nat.testBit 107 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ F3 x y := by
  rw [bit107]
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
  rcases zonesD x with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx <;>
  rcases zonesD y with hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy <;>
  (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold F2 Orb; omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold F2 Orb; omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold F2 Orb; omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold F2 Orb; omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold F2 Orb; omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold F2 Orb; omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold F2 Orb; omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold F2 Orb; omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold F2 Orb; omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold F2 Orb; omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : ¬ F3 x y := by unfold F3 Orb; omega) | (have g : ¬(¬ F3 x y) := by unfold F3 Orb; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 16000000 in
lemma T3 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ ¬ F3 x y)
    (x y : ℤ) :
    Nat.testBit 107 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ F4 x y := by
  rw [bit107]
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
  rcases zonesD x with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx <;>
  rcases zonesD y with hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy <;>
  (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold F3 Orb; omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold F3 Orb; omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold F3 Orb; omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold F3 Orb; omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold F3 Orb; omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold F3 Orb; omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold F3 Orb; omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold F3 Orb; omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold F3 Orb; omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold F3 Orb; omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : F4 x y := by unfold F4 Orb; omega) | (have g : ¬(F4 x y) := by unfold F4 Orb; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 16000000 in
lemma T4 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ F4 x y)
    (x y : ℤ) :
    Nat.testBit 107 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ F5 x y := by
  rw [bit107]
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
  rcases zonesD x with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx <;>
  rcases zonesD y with hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy <;>
  (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold F4 Orb; omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold F4 Orb; omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold F4 Orb; omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold F4 Orb; omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold F4 Orb; omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold F4 Orb; omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold F4 Orb; omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold F4 Orb; omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold F4 Orb; omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold F4 Orb; omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : ¬ F5 x y := by unfold F5 Orb; omega) | (have g : ¬(¬ F5 x y) := by unfold F5 Orb; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 16000000 in
lemma T5 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ ¬ F5 x y)
    (x y : ℤ) :
    Nat.testBit 107 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ F6 x y := by
  rw [bit107]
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
  rcases zonesD x with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx <;>
  rcases zonesD y with hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy <;>
  (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold F5 Orb; omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold F5 Orb; omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold F5 Orb; omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold F5 Orb; omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold F5 Orb; omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold F5 Orb; omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold F5 Orb; omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold F5 Orb; omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold F5 Orb; omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold F5 Orb; omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : F6 x y := by unfold F6 Orb; omega) | (have g : ¬(F6 x y) := by unfold F6 Orb; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 16000000 in
lemma T6 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ F6 x y)
    (x y : ℤ) :
    Nat.testBit 107 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ F7 x y := by
  rw [bit107]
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
  rcases zonesD x with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx <;>
  rcases zonesD y with hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy <;>
  (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold F6 Orb; omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold F6 Orb; omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold F6 Orb; omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold F6 Orb; omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold F6 Orb; omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold F6 Orb; omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold F6 Orb; omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold F6 Orb; omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold F6 Orb; omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold F6 Orb; omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : ¬ F7 x y := by unfold F7 Orb; omega) | (have g : ¬(¬ F7 x y) := by unfold F7 Orb; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 16000000 in
lemma T7 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ ¬ F7 x y)
    (x y : ℤ) :
    Nat.testBit 107 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ Pe 4 x y := by
  rw [bit107]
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
  rcases zonesD x with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx <;>
  rcases zonesD y with hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy <;>
  (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold F7 Orb; omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold F7 Orb; omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold F7 Orb; omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold F7 Orb; omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold F7 Orb; omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold F7 Orb; omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold F7 Orb; omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold F7 Orb; omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold F7 Orb; omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold F7 Orb; omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : Pe 4 x y := by unfold Pe Sq; omega) | (have g : ¬(Pe 4 x y) := by unfold Pe Sq; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 16000000 in
lemma GE (m : ℤ) (hm : 4 ≤ m) (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ Pe m x y)
    (x y : ℤ) :
    Nat.testBit 107 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ Qo m x y := by
  rw [bit107]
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
  rcases zonesM m x with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx <;>
  rcases zonesM m y with hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy <;>
  rcases parity (x + y) with hp | hp <;>
  (first | (exfalso; clear h0 h1 h2 h3 h4; omega) | (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold Pe Sq; omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold Pe Sq; omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold Pe Sq; omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold Pe Sq; omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold Pe Sq; omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold Pe Sq; omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold Pe Sq; omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold Pe Sq; omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold Pe Sq; omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold Pe Sq; omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : ¬ Qo m x y := by unfold Qo Sq; omega) | (have g : ¬(¬ Qo m x y) := by unfold Qo Sq; omega))
    subst e0 e1 e2 e3 e4
    simp [g]))

set_option maxHeartbeats 16000000 in
lemma GO (m : ℤ) (hm : 4 ≤ m) (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ ¬ Qo m x y)
    (x y : ℤ) :
    Nat.testBit 107 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ Pe (m + 1) x y := by
  rw [bit107]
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
  rcases zonesM m x with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx <;>
  rcases zonesM m y with hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy <;>
  rcases parity (x + y) with hp | hp <;>
  (first | (exfalso; clear h0 h1 h2 h3 h4; omega) | (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold Qo Sq; omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold Qo Sq; omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold Qo Sq; omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold Qo Sq; omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold Qo Sq; omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold Qo Sq; omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold Qo Sq; omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold Qo Sq; omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold Qo Sq; omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold Qo Sq; omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : Pe (m + 1) x y := by unfold Pe Sq; omega) | (have g : ¬(Pe (m + 1) x y) := by unfold Pe Sq; omega))
    subst e0 e1 e2 e3 e4
    simp [g]))

/-- Stage t of Rule 107, in the statement's indexing. -/
def state (t : ℕ) (x y : ℤ) : Bool := cell 107 t x y

lemma step_eq (t : ℕ) (x y : ℤ) : state (t + 1) x y =
    Nat.testBit 107 ((state t x y).toNat + 2 * ((state t (x-1) y).toNat +
      (state t (x+1) y).toNat + (state t x (y-1)).toNat + (state t x (y+1)).toNat)) := by
  have e : ∀ p q r u : ℕ, p + q + r + u = q + p + u + r := by intros; omega
  unfold state
  rw [cell]
  beta_reduce
  rw [e]

lemma st0 (x y : ℤ) : state 0 x y = true ↔ F0 x y := by simp [state, cell, F0, Orb]
lemma st1 (x y : ℤ) : state 1 x y = true ↔ ¬ F1 x y := by
  rw [step_eq]; exact T0 _ st0 x y
lemma st2 (x y : ℤ) : state 2 x y = true ↔ F2 x y := by
  rw [step_eq]; exact T1 _ st1 x y
lemma st3 (x y : ℤ) : state 3 x y = true ↔ ¬ F3 x y := by
  rw [step_eq]; exact T2 _ st2 x y
lemma st4 (x y : ℤ) : state 4 x y = true ↔ F4 x y := by
  rw [step_eq]; exact T3 _ st3 x y
lemma st5 (x y : ℤ) : state 5 x y = true ↔ ¬ F5 x y := by
  rw [step_eq]; exact T4 _ st4 x y
lemma st6 (x y : ℤ) : state 6 x y = true ↔ F6 x y := by
  rw [step_eq]; exact T5 _ st5 x y
lemma st7 (x y : ℤ) : state 7 x y = true ↔ ¬ F7 x y := by
  rw [step_eq]; exact T6 _ st6 x y
lemma st8 (x y : ℤ) : state 8 x y = true ↔ Pe 4 x y := by
  rw [step_eq]; exact T7 _ st7 x y

/-- From stage 8 on: the ON cells of stage 2m are those of `Pe m`. -/
lemma stE (m : ℕ) (hm : 4 ≤ m) : ∀ x y : ℤ, state (2 * m) x y = true ↔ Pe (m : ℤ) x y := by
  induction m, hm using Nat.le_induction with
  | base => intro x y; exact_mod_cast st8 x y
  | succ m hm ih =>
    have hO : ∀ x y : ℤ, state (2 * m + 1) x y = true ↔ ¬ Qo (m : ℤ) x y := by
      intro x y
      rw [step_eq]
      exact GE m (by exact_mod_cast hm) _ ih x y
    intro x y
    have e : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
    rw [e, step_eq]
    have := GO m (by exact_mod_cast hm) _ hO x y
    push_cast
    exact this

/-- From stage 9 on: the OFF cells of stage 2m + 1 are those of `Qo m`. -/
lemma stO (m : ℕ) (hm : 4 ≤ m) : ∀ x y : ℤ, state (2 * m + 1) x y = true ↔ ¬ Qo (m : ℤ) x y := by
  intro x y
  rw [step_eq]
  exact GE m (by exact_mod_cast hm) _ (stE m hm) x y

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

lemma dg0 (j : ℤ) : state 0 j j = true ↔ j = 0 := (st0 j j).trans (by unfold F0 Orb; omega)
lemma dg2 (j : ℤ) : state 2 j j = true ↔ (j = 0 ∨ j = 1 ∨ j = -1) :=
  (st2 j j).trans (by unfold F2 Orb; omega)
lemma dg4 (j : ℤ) : state 4 j j = true ↔ (j = 1 ∨ j = -1 ∨ j = 2 ∨ j = -2) :=
  (st4 j j).trans (by unfold F4 Orb; omega)
lemma dg6 (j : ℤ) : state 6 j j = true ↔ (j = 2 ∨ j = -2 ∨ j = 3 ∨ j = -3) :=
  (st6 j j).trans (by unfold F6 Orb; omega)
lemma dg1 (j : ℤ) : state 1 j j = true := (st1 j j).2 (by unfold F1 Orb; omega)
lemma dg3 (j : ℤ) : state 3 j j = true := (st3 j j).2 (by unfold F3 Orb; omega)
lemma dg5 (j : ℤ) : state 5 j j = true := (st5 j j).2 (by unfold F5 Orb; omega)
lemma dg7 (j : ℤ) : state 7 j j = true := (st7 j j).2 (by unfold F7 Orb; omega)
/-- Every cell of the diagonal of an odd stage is ON. -/
lemma dgO (m : ℕ) (j : ℤ) : state (2 * m + 1) j j = true := by
  rcases Nat.lt_or_ge m 4 with hm | hm
  · interval_cases m
    · exact dg1 j
    · exact dg3 j
    · exact dg5 j
    · exact dg7 j
  · exact (stO m hm j j).2 (by unfold Qo; omega)
/-- On the diagonal of stage 2m, m ≥ 4, the ON cells are those with 1 ≤ |j| ≤ m. -/
lemma dgE (m : ℕ) (hm : 4 ≤ m) (j : ℤ) :
    state (2 * m) j j = true ↔ (-(m : ℤ) ≤ j ∧ j ≤ m ∧ ¬ j = 0) :=
  (stE m hm j j).trans (by unfold Pe Sq; omega)


lemma oc_all (B : ℤ) (n : ℕ) (h : ∀ j : ℤ, state n j j = true) :
    (∑ i ∈ Finset.range (n + 1), ((state n (i : ℤ) (i : ℤ)).toNat : ℤ) * B ^ (n - i))
      * (B - 1) = B ^ (n + 1) - 1 := by
  simp only [h, Bool.toNat_true, Nat.cast_one, one_mul]
  have h2 := Finset.sum_range_reflect (fun d => B ^ d) (n + 1)
  simp only [Nat.add_sub_cancel] at h2
  rw [h2, geom_sum_mul]

lemma oc_band (B : ℤ) (n m : ℕ) (hm : m ≤ n)
    (h : ∀ j : ℤ, state n j j = true ↔ (-(m : ℤ) ≤ j ∧ j ≤ m ∧ ¬ j = 0)) :
    (∑ i ∈ Finset.range (n + 1), ((state n (i : ℤ) (i : ℤ)).toNat : ℤ) * B ^ (n - i))
      * (B - 1) = B ^ n - B ^ (n - m) := by
  have key : ∀ d : ℕ, ((state n (d : ℤ) (d : ℤ)).toNat : ℤ) * B ^ (n - d) =
      if 1 ≤ d ∧ d ≤ m then B ^ (n - d) else 0 := by
    intro d
    rw [toNat_ite _ _ (h _)]
    by_cases hd : 1 ≤ d ∧ d ≤ m
    · rw [if_pos (by omega), if_pos hd]; ring
    · rw [if_neg (by omega), if_neg hd]; ring
  simp only [key]
  rw [← Finset.sum_filter]
  have e : (Finset.range (n + 1)).filter (fun d => 1 ≤ d ∧ d ≤ m) = Finset.Ico 1 (m + 1) := by
    ext d; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [e, Finset.sum_Ico_eq_sum_range]
  have e2 : m + 1 - 1 = m := by omega
  rw [e2]
  have e3 : ∀ i ∈ Finset.range m, B ^ (n - (1 + i)) = B ^ (n - m) * B ^ (m - 1 - i) := by
    intro i hi
    have := Finset.mem_range.1 hi
    rw [← pow_add]
    congr 1
    omega
  rw [Finset.sum_congr rfl e3, ← Finset.mul_sum, Finset.sum_range_reflect (fun d => B ^ d) m,
    mul_assoc, geom_sum_mul, mul_sub, ← pow_add, mul_one]
  have e4 : n - m + m = n := by omega
  rw [e4]

lemma aZ (n : ℕ) : a n =
    ∑ i ∈ Finset.range (n + 1), ((state n (i : ℤ) (i : ℤ)).toNat : ℤ) * (2 : ℤ) ^ (n - i) := by
  unfold a
  refine Finset.sum_congr rfl fun k hk => ?_
  show (if cell 107 n k k = true then (2 : ℤ) ^ (n - k) else 0) = _
  unfold state
  cases cell 107 n (k : ℤ) (k : ℤ) <;> simp

lemma zE (m : ℕ) (hm : 4 ≤ m) : a (2 * m) = 2 ^ (2 * m) - 2 ^ m := by
  rw [aZ]
  have h := oc_band 2 (2 * m) m (by omega) (dgE m hm)
  have e : 2 * m - m = m := by omega
  rw [e] at h
  linarith
lemma zO (m : ℕ) : a (2 * m + 1) = 2 ^ (2 * m + 2) - 1 := by
  rw [aZ]
  have h := oc_all 2 (2 * m + 1) (dgO m)
  linarith
lemma v0 : a 0 = 1 := by
  rw [aZ]
  simp [fun j : ℤ => toNat_ite _ _ (dg0 j)]
lemma v2 : a 2 = 6 := by
  rw [aZ]
  simp [Finset.sum_range_succ, fun j : ℤ => toNat_ite _ _ (dg2 j)]
lemma v4 : a 4 = 12 := by
  rw [aZ]
  simp [Finset.sum_range_succ, fun j : ℤ => toNat_ite _ _ (dg4 j)]
lemma v6 : a 6 = 24 := by
  rw [aZ]
  simp [Finset.sum_range_succ, fun j : ℤ => toNat_ite _ _ (dg6 j)]
lemma v8 : a 8 = 240 := by
  have h := zE 4 (by norm_num)
  rw [show 2 * 4 = 8 from rfl] at h
  generalize a 8 = A at h ⊢
  norm_num at h
  omega
lemma v10 : a 10 = 992 := by
  have h := zE 5 (by norm_num)
  rw [show 2 * 5 = 10 from rfl] at h
  generalize a 10 = A at h ⊢
  norm_num at h
  omega
lemma v12 : a 12 = 4032 := by
  have h := zE 6 (by norm_num)
  rw [show 2 * 6 = 12 from rfl] at h
  generalize a 12 = A at h ⊢
  norm_num at h
  omega
lemma v1 : a 1 = 3 := by
  have h := zO 0
  rw [show 2 * 0 + 1 = 1 from rfl] at h
  generalize a 1 = A at h ⊢
  norm_num at h
  omega
lemma v3 : a 3 = 15 := by
  have h := zO 1
  rw [show 2 * 1 + 1 = 3 from rfl] at h
  generalize a 3 = A at h ⊢
  norm_num at h
  omega
lemma v5 : a 5 = 63 := by
  have h := zO 2
  rw [show 2 * 2 + 1 = 5 from rfl] at h
  generalize a 5 = A at h ⊢
  norm_num at h
  omega
lemma v7 : a 7 = 255 := by
  have h := zO 3
  rw [show 2 * 3 + 1 = 7 from rfl] at h
  generalize a 7 = A at h ⊢
  norm_num at h
  omega
lemma v9 : a 9 = 1023 := by
  have h := zO 4
  rw [show 2 * 4 + 1 = 9 from rfl] at h
  generalize a 9 = A at h ⊢
  norm_num at h
  omega
lemma v11 : a 11 = 4095 := by
  have h := zO 5
  rw [show 2 * 5 + 1 = 11 from rfl] at h
  generalize a 11 = A at h ⊢
  norm_num at h
  omega

lemma recZ : ∀ n : ℕ, 12 < n → a n = 7 * a (n - 2) - 14 * a (n - 4) + 8 * a (n - 6) := by
  intro n hn
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * (j + 7) := ⟨n / 2 - 7, by omega⟩
    have e2 : 2 * (j + 7) - 2 = 2 * (j + 6) := by omega
    have e4 : 2 * (j + 7) - 4 = 2 * (j + 5) := by omega
    have e6 : 2 * (j + 7) - 6 = 2 * (j + 4) := by omega
    rw [e2, e4, e6]
    have h0 := zE (j + 7) (by omega)
    have h1 := zE (j + 6) (by omega)
    have h2 := zE (j + 5) (by omega)
    have h3 := zE (j + 4) (by omega)
    generalize a (2 * (j + 7)) = A0 at h0 ⊢
    generalize a (2 * (j + 6)) = A1 at h1 ⊢
    generalize a (2 * (j + 5)) = A2 at h2 ⊢
    generalize a (2 * (j + 4)) = A3 at h3 ⊢
    ring_nf at h0 h1 h2 h3 ⊢
    linarith
  · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * (j + 6) + 1 := ⟨n / 2 - 6, by omega⟩
    have e2 : 2 * (j + 6) + 1 - 2 = 2 * (j + 5) + 1 := by omega
    have e4 : 2 * (j + 6) + 1 - 4 = 2 * (j + 4) + 1 := by omega
    have e6 : 2 * (j + 6) + 1 - 6 = 2 * (j + 3) + 1 := by omega
    rw [e2, e4, e6]
    have h0 := zO (j + 6)
    have h1 := zO (j + 5)
    have h2 := zO (j + 4)
    have h3 := zO (j + 3)
    generalize a (2 * (j + 6) + 1) = A0 at h0 ⊢
    generalize a (2 * (j + 5) + 1) = A1 at h1 ⊢
    generalize a (2 * (j + 4) + 1) = A2 at h2 ⊢
    generalize a (2 * (j + 3) + 1) = A3 at h3 ⊢
    ring_nf at h0 h1 h2 h3 ⊢
    linarith

lemma evenF : ∀ n : ℕ, 6 < n → Even n → (a n : ℚ) = 2 ^ n - 2 ^ (n / 2) := by
  intro n hn he
  obtain ⟨m, rfl⟩ := he
  have e : (m + m) / 2 = m := by omega
  have e1 : m + m = 2 * m := by ring
  rw [e, e1]
  exact_mod_cast zE m (by omega)

lemma oddF : ∀ n : ℕ, 6 < n → Odd n → (a n : ℚ) = 2 ^ (n + 1) - 1 := by
  intro n hn ho
  obtain ⟨m, rfl⟩ := ho
  exact_mod_cast zO m

theorem main' :
    (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2) : PowerSeries ℚ) = 1 + 3 * X - X ^ 2 - 6 * X ^ 3 - 16 * X ^ 4 + 16 * X ^ 6 + 192 * X ^ 8 - 448 * X ^ 10 + 256 * X ^ 12) ∧
    (∀ n : ℕ, 6 < n → Even n → (a n : ℚ) = 2 ^ n - 2 ^ (n / 2)) ∧
    (∀ n : ℕ, 6 < n → Odd n → (a n : ℚ) = 2 ^ (n + 1) - 1) ∧
    (∀ n : ℕ, 12 < n → (a n : ℚ) = 7 * a (n - 2) - 14 * a (n - 4) + 8 * a (n - 6)) := by
  refine ⟨?_, evenF, oddF, fun n hn => by exact_mod_cast recZ n hn⟩
  have hD : (((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2)) : PowerSeries ℚ)
      = C (1 : ℚ) * X ^ 0 - C (7 : ℚ) * X ^ 2 + C (14 : ℚ) * X ^ 4 - C (8 : ℚ) * X ^ 6 := by
    simp only [map_one, map_ofNat]; ring
  have hN : (1 + 3 * X - X ^ 2 - 6 * X ^ 3 - 16 * X ^ 4 + 16 * X ^ 6 + 192 * X ^ 8 - 448 * X ^ 10 + 256 * X ^ 12 : PowerSeries ℚ)
      = C (1 : ℚ) * X ^ 0 + C (3 : ℚ) * X ^ 1 - C (1 : ℚ) * X ^ 2 - C (6 : ℚ) * X ^ 3 - C (16 : ℚ) * X ^ 4 + C (16 : ℚ) * X ^ 6 + C (192 : ℚ) * X ^ 8 - C (448 : ℚ) * X ^ 10 + C (256 : ℚ) * X ^ 12 := by
    simp only [map_one, map_ofNat]; ring
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℚ, ∀ n, z n = (a n : ℚ) := ⟨_, fun _ => rfl⟩
  have hfun : (fun n => (a n : ℚ)) = z := funext fun n => (hz n).symm
  have w0 : z 0 = 1 := by rw [hz, v0]; norm_num
  have w1 : z 1 = 3 := by rw [hz, v1]; norm_num
  have w2 : z 2 = 6 := by rw [hz, v2]; norm_num
  have w3 : z 3 = 15 := by rw [hz, v3]; norm_num
  have w4 : z 4 = 12 := by rw [hz, v4]; norm_num
  have w5 : z 5 = 63 := by rw [hz, v5]; norm_num
  have w6 : z 6 = 24 := by rw [hz, v6]; norm_num
  have w7 : z 7 = 255 := by rw [hz, v7]; norm_num
  have w8 : z 8 = 240 := by rw [hz, v8]; norm_num
  have w9 : z 9 = 1023 := by rw [hz, v9]; norm_num
  have w10 : z 10 = 992 := by rw [hz, v10]; norm_num
  have w11 : z 11 = 4095 := by rw [hz, v11]; norm_num
  have w12 : z 12 = 4032 := by rw [hz, v12]; norm_num
  rw [hfun, hD, hN]
  simp only [mul_add, mul_sub]
  simp only [← mul_assoc, mul_comm (PowerSeries.mk _) (C _)]
  simp only [mul_assoc]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases Nat.lt_or_ge n 13 with hn | hn
  · interval_cases n <;> simp [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12] <;> norm_num
  · have hr : z n = 7 * z (n - 2) - 14 * z (n - 4) + 8 * z (n - 6) := by
      rw [hz n, hz (n - 2), hz (n - 4), hz (n - 6)]
      exact_mod_cast recZ n (by omega)
    have i2 : 2 ≤ n := by omega
    have i4 : 4 ≤ n := by omega
    have i6 : 6 ≤ n := by omega
    have j0 : n ≠ 0 := by omega
    have j1 : n - 1 ≠ 0 := by omega
    have j2 : n - 2 ≠ 0 := by omega
    have j3 : n - 3 ≠ 0 := by omega
    have j4 : n - 4 ≠ 0 := by omega
    have j6 : n - 6 ≠ 0 := by omega
    have j8 : n - 8 ≠ 0 := by omega
    have j10 : n - 10 ≠ 0 := by omega
    have j12 : n - 12 ≠ 0 := by omega
    simp [i2, i4, i6, j0, j1, j2, j3, j4, j6, j8, j10, j12]
    linarith

end OMA.P_oeis_a285835_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a285835_c2.main :=
  OMA.P_oeis_a285835_c2.main'
