import OMAStatements.S_oeis_a278664_c2
import Mathlib

/-!
Proof outline. The whole plane is described at every stage of Rule 62. Stage 0 is the origin and
stage 1 the origin with its four neighbors. From stage 2 on the ON cells of stage t are given by
`P t`, which is `P0 t`, ..., `P3 t` according to t mod 4, in terms of k = t - (|x| + |y|)
(`dd` is |x| + |y|): away from the axes a cell is ON when 0 ≤ k ≤ 2 (t even) or 0 ≤ k ≤ 1
(t odd), or when k is larger and of the parity of t; the origin is OFF; on the axes the
threshold and a few cells near the band deviate, depending on t mod 4. The transition is checked
for each t mod 4 and each position of x relative to -1, 0, 1 (`G00` to `G34`) by splitting on
the position of y and on the distance relative to t, so that all five cells involved are
determined. On the x-axis, for n ≥ 6
the row of stage n + 4 is the row of stage n moved outward by four cells, with the cells at
distance 2 and 4 ON and those at distance 0, 1, 3 OFF (`Pshift`, `low0` to `low3`), which gives
a(n + 4) in terms of a(n) (`stepA`) and from it the recurrence; the values a(0), ..., a(9) are
read off the listed rows.
-/

namespace OMA.P_oeis_a278664_c2
open OMA.S_oeis_a278664_c2 PowerSeries

/-- The distance |x| + |y| from the origin. -/
def dd (x y : ℤ) : ℤ := max x (-x) + max y (-y)

/-- The ON cells of a stage t ≥ 2 with t ≡ 0 (mod 4), in terms of t - (|x| + |y|): the first line
is for the cells off the axes, the second for the cells of the axes; the origin is OFF. -/
def P0 (t x y : ℤ) : Prop := ¬ (x = 0 ∧ y = 0) ∧
  ((¬ (x = 0 ∨ y = 0) ∧ ((4 ≤ (t - dd x y) ∧ (t - dd x y) % 2 = 0) ∨ (0 ≤ (t - dd x y) ∧ (t - dd x y) ≤ 2))) ∨
    ((x = 0 ∨ y = 0) ∧ ((6 ≤ (t - dd x y) ∧ (t - dd x y) % 2 = 0) ∨ (t - dd x y) = 0 ∨ (t - dd x y) = 1)))

/-- The ON cells of a stage t ≥ 2 with t ≡ 1 (mod 4), in terms of t - (|x| + |y|): the first line
is for the cells off the axes, the second for the cells of the axes; the origin is OFF. -/
def P1 (t x y : ℤ) : Prop := ¬ (x = 0 ∧ y = 0) ∧
  ((¬ (x = 0 ∨ y = 0) ∧ ((3 ≤ (t - dd x y) ∧ (t - dd x y) % 2 = 1) ∨ (0 ≤ (t - dd x y) ∧ (t - dd x y) ≤ 1))) ∨
    ((x = 0 ∨ y = 0) ∧ ((7 ≤ (t - dd x y) ∧ (t - dd x y) % 2 = 1) ∨ (t - dd x y) = 0 ∨ (t - dd x y) = 1 ∨ (t - dd x y) = 4)))

/-- The ON cells of a stage t ≥ 2 with t ≡ 2 (mod 4), in terms of t - (|x| + |y|): the first line
is for the cells off the axes, the second for the cells of the axes; the origin is OFF. -/
def P2 (t x y : ℤ) : Prop := ¬ (x = 0 ∧ y = 0) ∧
  ((¬ (x = 0 ∨ y = 0) ∧ ((4 ≤ (t - dd x y) ∧ (t - dd x y) % 2 = 0) ∨ (0 ≤ (t - dd x y) ∧ (t - dd x y) ≤ 2))) ∨
    ((x = 0 ∨ y = 0) ∧ ((4 ≤ (t - dd x y) ∧ (t - dd x y) % 2 = 0) ∨ (t - dd x y) = 0 ∨ (t - dd x y) = 1 ∨ (t - dd x y) = 5)))

/-- The ON cells of a stage t ≥ 2 with t ≡ 3 (mod 4), in terms of t - (|x| + |y|): the first line
is for the cells off the axes, the second for the cells of the axes; the origin is OFF. -/
def P3 (t x y : ℤ) : Prop := ¬ (x = 0 ∧ y = 0) ∧
  ((¬ (x = 0 ∨ y = 0) ∧ ((3 ≤ (t - dd x y) ∧ (t - dd x y) % 2 = 1) ∨ (0 ≤ (t - dd x y) ∧ (t - dd x y) ≤ 1))) ∨
    ((x = 0 ∨ y = 0) ∧ ((5 ≤ (t - dd x y) ∧ (t - dd x y) % 2 = 1) ∨ (t - dd x y) = 0 ∨ (t - dd x y) = 1)))

/-- The ON cells of stage t, for t ≥ 2. -/
def P (t x y : ℤ) : Prop :=
  (t % 4 = 0 ∧ P0 t x y) ∨ (t % 4 = 1 ∧ P1 t x y) ∨ (t % 4 = 2 ∧ P2 t x y) ∨ (t % 4 = 3 ∧ P3 t x y)

lemma Pr0 (t x y : ℤ) (hm : t % 4 = 0) : P t x y ↔ P0 t x y := by
  unfold P
  simp [hm]

lemma Pr1 (t x y : ℤ) (hm : t % 4 = 1) : P t x y ↔ P1 t x y := by
  unfold P
  simp [hm]

lemma Pr2 (t x y : ℤ) (hm : t % 4 = 2) : P t x y ↔ P2 t x y := by
  unfold P
  simp [hm]

lemma Pr3 (t x y : ℤ) (hm : t % 4 = 3) : P t x y ↔ P3 t x y := by
  unfold P
  simp [hm]

/-- The origin. -/
def E0 (x y : ℤ) : Prop := x = 0 ∧ y = 0
/-- The origin and its four neighbors. -/
def Pl (x y : ℤ) : Prop := dd x y ≤ 1

lemma val (b : Bool) (p : Prop) (h : b = true ↔ p) :
    (p → b.toNat = 1) ∧ (¬p → b.toNat = 0) := by
  cases b
  · exact ⟨fun hp => by simpa using h.2 hp, fun _ => rfl⟩
  · exact ⟨fun _ => rfl, fun hp => absurd (h.1 rfl) hp⟩

lemma zonesC (x : ℤ) : x ≤ -5 ∨ x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨
    x = 3 ∨ x = 4 ∨ 5 ≤ x := by omega

lemma zonesA (x : ℤ) : x ≤ -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ 2 ≤ x := by omega

lemma zonesS (t d : ℤ) : (d ≤ t - 8 ∧ d % 2 = 0) ∨ (d ≤ t - 8 ∧ d % 2 = 1) ∨ d = t - 7 ∨
    d = t - 6 ∨ d = t - 5 ∨ d = t - 4 ∨ d = t - 3 ∨ d = t - 2 ∨ d = t - 1 ∨ d = t ∨ d = t + 1 ∨
    t + 2 ≤ d := by omega

lemma mod4 (t : ℤ) : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega

lemma bit62 (c n1 n2 n3 n4 : Bool) :
    Nat.testBit 62 (c.toNat + 2 * (n1.toNat + n2.toNat + n3.toNat + n4.toNat)) = true ↔
      (1 ≤ c.toNat + 2 * (n1.toNat + n2.toNat + n3.toNat + n4.toNat) ∧
        c.toNat + 2 * (n1.toNat + n2.toNat + n3.toNat + n4.toNat) ≤ 5) := by
  cases c <;> cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> decide

set_option maxHeartbeats 64000000 in
lemma T0 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ E0 x y)
    (x y : ℤ) :
    Nat.testBit 62 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ Pl x y := by
  rw [bit62]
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
  rcases zonesC x with hz0 | hz0 | hz0 | hz0 | hz0 | hz0 | hz0 | hz0 | hz0 | hz0 | hz0 <;>
  rcases zonesC y with hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 <;>
  ((try simp (disch := omega) only [max_eq_left, max_eq_right] at hz1)
   first | (exfalso; clear h0 h1 h2 h3 h4; omega) | (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold E0; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold E0; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold E0; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold E0; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold E0; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold E0; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold E0; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold E0; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold E0; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold E0; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : Pl x y := by unfold Pl dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega) | (have g : ¬(Pl x y) := by unfold Pl dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega))
    subst e0 e1 e2 e3 e4
    simp [g]))

set_option maxHeartbeats 64000000 in
lemma T1 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ Pl x y)
    (x y : ℤ) :
    Nat.testBit 62 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ P2 2 x y := by
  rw [bit62]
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
  rcases zonesC x with hz0 | hz0 | hz0 | hz0 | hz0 | hz0 | hz0 | hz0 | hz0 | hz0 | hz0 <;>
  rcases zonesC y with hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 <;>
  ((try simp (disch := omega) only [max_eq_left, max_eq_right] at hz1)
   first | (exfalso; clear h0 h1 h2 h3 h4; omega) | (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold Pl dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold Pl dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold Pl dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold Pl dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold Pl dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold Pl dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold Pl dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold Pl dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold Pl dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold Pl dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : P2 2 x y := by unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega) | (have g : ¬(P2 2 x y) := by unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega))
    subst e0 e1 e2 e3 e4
    simp [g]))

set_option maxHeartbeats 64000000 in
lemma G00 (t : ℤ) (ht : 2 ≤ t) (hm : t % 4 = 0) (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ P0 t x y)
    (x y : ℤ) (hx : x ≤ -2) :
    Nat.testBit 62 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ P1 (t + 1) x y := by
  rw [bit62]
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
  rcases zonesA y with hz0 | hz0 | hz0 | hz0 | hz0 <;>
  rcases zonesS t (max x (-x) + max y (-y)) with hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 <;>
  ((try simp (disch := omega) only [max_eq_left, max_eq_right] at hz1)
   first | (exfalso; clear h0 h1 h2 h3 h4; omega) | (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : P1 (t + 1) x y := by unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega) | (have g : ¬(P1 (t + 1) x y) := by unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega))
    subst e0 e1 e2 e3 e4
    simp [g]))

set_option maxHeartbeats 64000000 in
lemma G01 (t : ℤ) (ht : 2 ≤ t) (hm : t % 4 = 0) (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ P0 t x y)
    (x y : ℤ) (hx : x = -1) :
    Nat.testBit 62 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ P1 (t + 1) x y := by
  rw [bit62]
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
  rcases zonesA y with hz0 | hz0 | hz0 | hz0 | hz0 <;>
  rcases zonesS t (max x (-x) + max y (-y)) with hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 <;>
  ((try simp (disch := omega) only [max_eq_left, max_eq_right] at hz1)
   first | (exfalso; clear h0 h1 h2 h3 h4; omega) | (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : P1 (t + 1) x y := by unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega) | (have g : ¬(P1 (t + 1) x y) := by unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega))
    subst e0 e1 e2 e3 e4
    simp [g]))

set_option maxHeartbeats 64000000 in
lemma G02 (t : ℤ) (ht : 2 ≤ t) (hm : t % 4 = 0) (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ P0 t x y)
    (x y : ℤ) (hx : x = 0) :
    Nat.testBit 62 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ P1 (t + 1) x y := by
  rw [bit62]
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
  rcases zonesA y with hz0 | hz0 | hz0 | hz0 | hz0 <;>
  rcases zonesS t (max x (-x) + max y (-y)) with hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 <;>
  ((try simp (disch := omega) only [max_eq_left, max_eq_right] at hz1)
   first | (exfalso; clear h0 h1 h2 h3 h4; omega) | (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : P1 (t + 1) x y := by unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega) | (have g : ¬(P1 (t + 1) x y) := by unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega))
    subst e0 e1 e2 e3 e4
    simp [g]))

set_option maxHeartbeats 64000000 in
lemma G03 (t : ℤ) (ht : 2 ≤ t) (hm : t % 4 = 0) (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ P0 t x y)
    (x y : ℤ) (hx : x = 1) :
    Nat.testBit 62 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ P1 (t + 1) x y := by
  rw [bit62]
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
  rcases zonesA y with hz0 | hz0 | hz0 | hz0 | hz0 <;>
  rcases zonesS t (max x (-x) + max y (-y)) with hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 <;>
  ((try simp (disch := omega) only [max_eq_left, max_eq_right] at hz1)
   first | (exfalso; clear h0 h1 h2 h3 h4; omega) | (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : P1 (t + 1) x y := by unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega) | (have g : ¬(P1 (t + 1) x y) := by unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega))
    subst e0 e1 e2 e3 e4
    simp [g]))

set_option maxHeartbeats 64000000 in
lemma G04 (t : ℤ) (ht : 2 ≤ t) (hm : t % 4 = 0) (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ P0 t x y)
    (x y : ℤ) (hx : 2 ≤ x) :
    Nat.testBit 62 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ P1 (t + 1) x y := by
  rw [bit62]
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
  rcases zonesA y with hz0 | hz0 | hz0 | hz0 | hz0 <;>
  rcases zonesS t (max x (-x) + max y (-y)) with hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 <;>
  ((try simp (disch := omega) only [max_eq_left, max_eq_right] at hz1)
   first | (exfalso; clear h0 h1 h2 h3 h4; omega) | (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : P1 (t + 1) x y := by unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega) | (have g : ¬(P1 (t + 1) x y) := by unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega))
    subst e0 e1 e2 e3 e4
    simp [g]))

lemma G0 (t : ℤ) (ht : 2 ≤ t) (hm : t % 4 = 0) (s : ℤ → ℤ → Bool)
    (hs : ∀ x y, s x y = true ↔ P0 t x y) (x y : ℤ) :
    Nat.testBit 62 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ P1 (t + 1) x y := by
  rcases zonesA x with hx | hx | hx | hx | hx
  · exact G00 t ht hm s hs x y hx
  · exact G01 t ht hm s hs x y hx
  · exact G02 t ht hm s hs x y hx
  · exact G03 t ht hm s hs x y hx
  · exact G04 t ht hm s hs x y hx

set_option maxHeartbeats 64000000 in
lemma G10 (t : ℤ) (ht : 2 ≤ t) (hm : t % 4 = 1) (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ P1 t x y)
    (x y : ℤ) (hx : x ≤ -2) :
    Nat.testBit 62 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ P2 (t + 1) x y := by
  rw [bit62]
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
  rcases zonesA y with hz0 | hz0 | hz0 | hz0 | hz0 <;>
  rcases zonesS t (max x (-x) + max y (-y)) with hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 <;>
  ((try simp (disch := omega) only [max_eq_left, max_eq_right] at hz1)
   first | (exfalso; clear h0 h1 h2 h3 h4; omega) | (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : P2 (t + 1) x y := by unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega) | (have g : ¬(P2 (t + 1) x y) := by unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega))
    subst e0 e1 e2 e3 e4
    simp [g]))

set_option maxHeartbeats 64000000 in
lemma G11 (t : ℤ) (ht : 2 ≤ t) (hm : t % 4 = 1) (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ P1 t x y)
    (x y : ℤ) (hx : x = -1) :
    Nat.testBit 62 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ P2 (t + 1) x y := by
  rw [bit62]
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
  rcases zonesA y with hz0 | hz0 | hz0 | hz0 | hz0 <;>
  rcases zonesS t (max x (-x) + max y (-y)) with hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 <;>
  ((try simp (disch := omega) only [max_eq_left, max_eq_right] at hz1)
   first | (exfalso; clear h0 h1 h2 h3 h4; omega) | (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : P2 (t + 1) x y := by unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega) | (have g : ¬(P2 (t + 1) x y) := by unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega))
    subst e0 e1 e2 e3 e4
    simp [g]))

set_option maxHeartbeats 64000000 in
lemma G12 (t : ℤ) (ht : 2 ≤ t) (hm : t % 4 = 1) (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ P1 t x y)
    (x y : ℤ) (hx : x = 0) :
    Nat.testBit 62 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ P2 (t + 1) x y := by
  rw [bit62]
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
  rcases zonesA y with hz0 | hz0 | hz0 | hz0 | hz0 <;>
  rcases zonesS t (max x (-x) + max y (-y)) with hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 <;>
  ((try simp (disch := omega) only [max_eq_left, max_eq_right] at hz1)
   first | (exfalso; clear h0 h1 h2 h3 h4; omega) | (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : P2 (t + 1) x y := by unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega) | (have g : ¬(P2 (t + 1) x y) := by unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega))
    subst e0 e1 e2 e3 e4
    simp [g]))

set_option maxHeartbeats 64000000 in
lemma G13 (t : ℤ) (ht : 2 ≤ t) (hm : t % 4 = 1) (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ P1 t x y)
    (x y : ℤ) (hx : x = 1) :
    Nat.testBit 62 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ P2 (t + 1) x y := by
  rw [bit62]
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
  rcases zonesA y with hz0 | hz0 | hz0 | hz0 | hz0 <;>
  rcases zonesS t (max x (-x) + max y (-y)) with hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 <;>
  ((try simp (disch := omega) only [max_eq_left, max_eq_right] at hz1)
   first | (exfalso; clear h0 h1 h2 h3 h4; omega) | (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : P2 (t + 1) x y := by unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega) | (have g : ¬(P2 (t + 1) x y) := by unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega))
    subst e0 e1 e2 e3 e4
    simp [g]))

set_option maxHeartbeats 64000000 in
lemma G14 (t : ℤ) (ht : 2 ≤ t) (hm : t % 4 = 1) (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ P1 t x y)
    (x y : ℤ) (hx : 2 ≤ x) :
    Nat.testBit 62 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ P2 (t + 1) x y := by
  rw [bit62]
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
  rcases zonesA y with hz0 | hz0 | hz0 | hz0 | hz0 <;>
  rcases zonesS t (max x (-x) + max y (-y)) with hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 <;>
  ((try simp (disch := omega) only [max_eq_left, max_eq_right] at hz1)
   first | (exfalso; clear h0 h1 h2 h3 h4; omega) | (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold P1 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : P2 (t + 1) x y := by unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega) | (have g : ¬(P2 (t + 1) x y) := by unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega))
    subst e0 e1 e2 e3 e4
    simp [g]))

lemma G1 (t : ℤ) (ht : 2 ≤ t) (hm : t % 4 = 1) (s : ℤ → ℤ → Bool)
    (hs : ∀ x y, s x y = true ↔ P1 t x y) (x y : ℤ) :
    Nat.testBit 62 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ P2 (t + 1) x y := by
  rcases zonesA x with hx | hx | hx | hx | hx
  · exact G10 t ht hm s hs x y hx
  · exact G11 t ht hm s hs x y hx
  · exact G12 t ht hm s hs x y hx
  · exact G13 t ht hm s hs x y hx
  · exact G14 t ht hm s hs x y hx

set_option maxHeartbeats 64000000 in
lemma G20 (t : ℤ) (ht : 2 ≤ t) (hm : t % 4 = 2) (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ P2 t x y)
    (x y : ℤ) (hx : x ≤ -2) :
    Nat.testBit 62 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ P3 (t + 1) x y := by
  rw [bit62]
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
  rcases zonesA y with hz0 | hz0 | hz0 | hz0 | hz0 <;>
  rcases zonesS t (max x (-x) + max y (-y)) with hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 <;>
  ((try simp (disch := omega) only [max_eq_left, max_eq_right] at hz1)
   first | (exfalso; clear h0 h1 h2 h3 h4; omega) | (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : P3 (t + 1) x y := by unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega) | (have g : ¬(P3 (t + 1) x y) := by unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega))
    subst e0 e1 e2 e3 e4
    simp [g]))

set_option maxHeartbeats 64000000 in
lemma G21 (t : ℤ) (ht : 2 ≤ t) (hm : t % 4 = 2) (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ P2 t x y)
    (x y : ℤ) (hx : x = -1) :
    Nat.testBit 62 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ P3 (t + 1) x y := by
  rw [bit62]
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
  rcases zonesA y with hz0 | hz0 | hz0 | hz0 | hz0 <;>
  rcases zonesS t (max x (-x) + max y (-y)) with hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 <;>
  ((try simp (disch := omega) only [max_eq_left, max_eq_right] at hz1)
   first | (exfalso; clear h0 h1 h2 h3 h4; omega) | (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : P3 (t + 1) x y := by unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega) | (have g : ¬(P3 (t + 1) x y) := by unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega))
    subst e0 e1 e2 e3 e4
    simp [g]))

set_option maxHeartbeats 64000000 in
lemma G22 (t : ℤ) (ht : 2 ≤ t) (hm : t % 4 = 2) (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ P2 t x y)
    (x y : ℤ) (hx : x = 0) :
    Nat.testBit 62 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ P3 (t + 1) x y := by
  rw [bit62]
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
  rcases zonesA y with hz0 | hz0 | hz0 | hz0 | hz0 <;>
  rcases zonesS t (max x (-x) + max y (-y)) with hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 <;>
  ((try simp (disch := omega) only [max_eq_left, max_eq_right] at hz1)
   first | (exfalso; clear h0 h1 h2 h3 h4; omega) | (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : P3 (t + 1) x y := by unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega) | (have g : ¬(P3 (t + 1) x y) := by unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega))
    subst e0 e1 e2 e3 e4
    simp [g]))

set_option maxHeartbeats 64000000 in
lemma G23 (t : ℤ) (ht : 2 ≤ t) (hm : t % 4 = 2) (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ P2 t x y)
    (x y : ℤ) (hx : x = 1) :
    Nat.testBit 62 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ P3 (t + 1) x y := by
  rw [bit62]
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
  rcases zonesA y with hz0 | hz0 | hz0 | hz0 | hz0 <;>
  rcases zonesS t (max x (-x) + max y (-y)) with hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 <;>
  ((try simp (disch := omega) only [max_eq_left, max_eq_right] at hz1)
   first | (exfalso; clear h0 h1 h2 h3 h4; omega) | (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : P3 (t + 1) x y := by unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega) | (have g : ¬(P3 (t + 1) x y) := by unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega))
    subst e0 e1 e2 e3 e4
    simp [g]))

set_option maxHeartbeats 64000000 in
lemma G24 (t : ℤ) (ht : 2 ≤ t) (hm : t % 4 = 2) (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ P2 t x y)
    (x y : ℤ) (hx : 2 ≤ x) :
    Nat.testBit 62 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ P3 (t + 1) x y := by
  rw [bit62]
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
  rcases zonesA y with hz0 | hz0 | hz0 | hz0 | hz0 <;>
  rcases zonesS t (max x (-x) + max y (-y)) with hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 <;>
  ((try simp (disch := omega) only [max_eq_left, max_eq_right] at hz1)
   first | (exfalso; clear h0 h1 h2 h3 h4; omega) | (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold P2 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : P3 (t + 1) x y := by unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega) | (have g : ¬(P3 (t + 1) x y) := by unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega))
    subst e0 e1 e2 e3 e4
    simp [g]))

lemma G2 (t : ℤ) (ht : 2 ≤ t) (hm : t % 4 = 2) (s : ℤ → ℤ → Bool)
    (hs : ∀ x y, s x y = true ↔ P2 t x y) (x y : ℤ) :
    Nat.testBit 62 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ P3 (t + 1) x y := by
  rcases zonesA x with hx | hx | hx | hx | hx
  · exact G20 t ht hm s hs x y hx
  · exact G21 t ht hm s hs x y hx
  · exact G22 t ht hm s hs x y hx
  · exact G23 t ht hm s hs x y hx
  · exact G24 t ht hm s hs x y hx

set_option maxHeartbeats 64000000 in
lemma G30 (t : ℤ) (ht : 2 ≤ t) (hm : t % 4 = 3) (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ P3 t x y)
    (x y : ℤ) (hx : x ≤ -2) :
    Nat.testBit 62 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ P0 (t + 1) x y := by
  rw [bit62]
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
  rcases zonesA y with hz0 | hz0 | hz0 | hz0 | hz0 <;>
  rcases zonesS t (max x (-x) + max y (-y)) with hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 <;>
  ((try simp (disch := omega) only [max_eq_left, max_eq_right] at hz1)
   first | (exfalso; clear h0 h1 h2 h3 h4; omega) | (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : P0 (t + 1) x y := by unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega) | (have g : ¬(P0 (t + 1) x y) := by unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega))
    subst e0 e1 e2 e3 e4
    simp [g]))

set_option maxHeartbeats 64000000 in
lemma G31 (t : ℤ) (ht : 2 ≤ t) (hm : t % 4 = 3) (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ P3 t x y)
    (x y : ℤ) (hx : x = -1) :
    Nat.testBit 62 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ P0 (t + 1) x y := by
  rw [bit62]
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
  rcases zonesA y with hz0 | hz0 | hz0 | hz0 | hz0 <;>
  rcases zonesS t (max x (-x) + max y (-y)) with hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 <;>
  ((try simp (disch := omega) only [max_eq_left, max_eq_right] at hz1)
   first | (exfalso; clear h0 h1 h2 h3 h4; omega) | (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : P0 (t + 1) x y := by unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega) | (have g : ¬(P0 (t + 1) x y) := by unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega))
    subst e0 e1 e2 e3 e4
    simp [g]))

set_option maxHeartbeats 64000000 in
lemma G32 (t : ℤ) (ht : 2 ≤ t) (hm : t % 4 = 3) (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ P3 t x y)
    (x y : ℤ) (hx : x = 0) :
    Nat.testBit 62 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ P0 (t + 1) x y := by
  rw [bit62]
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
  rcases zonesA y with hz0 | hz0 | hz0 | hz0 | hz0 <;>
  rcases zonesS t (max x (-x) + max y (-y)) with hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 <;>
  ((try simp (disch := omega) only [max_eq_left, max_eq_right] at hz1)
   first | (exfalso; clear h0 h1 h2 h3 h4; omega) | (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : P0 (t + 1) x y := by unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega) | (have g : ¬(P0 (t + 1) x y) := by unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega))
    subst e0 e1 e2 e3 e4
    simp [g]))

set_option maxHeartbeats 64000000 in
lemma G33 (t : ℤ) (ht : 2 ≤ t) (hm : t % 4 = 3) (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ P3 t x y)
    (x y : ℤ) (hx : x = 1) :
    Nat.testBit 62 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ P0 (t + 1) x y := by
  rw [bit62]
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
  rcases zonesA y with hz0 | hz0 | hz0 | hz0 | hz0 <;>
  rcases zonesS t (max x (-x) + max y (-y)) with hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 <;>
  ((try simp (disch := omega) only [max_eq_left, max_eq_right] at hz1)
   first | (exfalso; clear h0 h1 h2 h3 h4; omega) | (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : P0 (t + 1) x y := by unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega) | (have g : ¬(P0 (t + 1) x y) := by unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega))
    subst e0 e1 e2 e3 e4
    simp [g]))

set_option maxHeartbeats 64000000 in
lemma G34 (t : ℤ) (ht : 2 ≤ t) (hm : t % 4 = 3) (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ P3 t x y)
    (x y : ℤ) (hx : 2 ≤ x) :
    Nat.testBit 62 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ P0 (t + 1) x y := by
  rw [bit62]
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
  rcases zonesA y with hz0 | hz0 | hz0 | hz0 | hz0 <;>
  rcases zonesS t (max x (-x) + max y (-y)) with hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 | hz1 <;>
  ((try simp (disch := omega) only [max_eq_left, max_eq_right] at hz1)
   first | (exfalso; clear h0 h1 h2 h3 h4; omega) | (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold P3 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : P0 (t + 1) x y := by unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega) | (have g : ¬(P0 (t + 1) x y) := by unfold P0 dd; (try simp (disch := omega) only [max_eq_left, max_eq_right]); omega))
    subst e0 e1 e2 e3 e4
    simp [g]))

lemma G3 (t : ℤ) (ht : 2 ≤ t) (hm : t % 4 = 3) (s : ℤ → ℤ → Bool)
    (hs : ∀ x y, s x y = true ↔ P3 t x y) (x y : ℤ) :
    Nat.testBit 62 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ P0 (t + 1) x y := by
  rcases zonesA x with hx | hx | hx | hx | hx
  · exact G30 t ht hm s hs x y hx
  · exact G31 t ht hm s hs x y hx
  · exact G32 t ht hm s hs x y hx
  · exact G33 t ht hm s hs x y hx
  · exact G34 t ht hm s hs x y hx

/-- The transition from stage t to stage t + 1, for t ≥ 2. -/
lemma G (t : ℤ) (ht : 2 ≤ t) (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ P t x y)
    (x y : ℤ) :
    Nat.testBit 62 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ P (t + 1) x y := by
  rcases mod4 t with hm | hm | hm | hm
  · rw [Pr1 (t + 1) x y (by omega)]
    exact G0 t ht hm s (fun x y => (hs x y).trans (Pr0 t x y hm)) x y
  · rw [Pr2 (t + 1) x y (by omega)]
    exact G1 t ht hm s (fun x y => (hs x y).trans (Pr1 t x y hm)) x y
  · rw [Pr3 (t + 1) x y (by omega)]
    exact G2 t ht hm s (fun x y => (hs x y).trans (Pr2 t x y hm)) x y
  · rw [Pr0 (t + 1) x y (by omega)]
    exact G3 t ht hm s (fun x y => (hs x y).trans (Pr3 t x y hm)) x y

lemma step_eq (t : ℕ) (x y : ℤ) : state (t + 1) x y =
    Nat.testBit 62 ((state t x y).toNat + 2 * ((state t (x-1) y).toNat +
      (state t (x+1) y).toNat + (state t x (y-1)).toNat + (state t x (y+1)).toNat)) := by
  rw [state, ca, Nat.add_comm]

lemma st0 (x y : ℤ) : state 0 x y = true ↔ E0 x y := by simp [state, E0]
lemma st1 (x y : ℤ) : state 1 x y = true ↔ Pl x y := by
  rw [step_eq]; exact T0 _ st0 x y
lemma st2 (x y : ℤ) : state 2 x y = true ↔ P 2 x y := by
  rw [step_eq]; exact (T1 _ st1 x y).trans (Pr2 2 x y (by norm_num)).symm

/-- From stage 2 on the ON cells of stage n are those of `P n`. -/
lemma st_ge (n : ℕ) (hn : 2 ≤ n) : ∀ x y : ℤ, state n x y = true ↔ P (n : ℤ) x y := by
  induction n, hn using Nat.le_induction with
  | base => intro x y; exact_mod_cast st2 x y
  | succ n hn ih =>
    intro x y
    rw [step_eq]
    have := G n (by exact_mod_cast hn) _ ih x y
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


noncomputable instance (t x y : ℤ) : Decidable (P t x y) := Classical.propDecidable _

lemma Porig (t : ℤ) : ¬ P t 0 0 := by
  unfold P P0 P1 P2 P3
  simp

/-! The x-axis of each stage. -/

lemma row0 (j : ℤ) : state 0 j 0 = true ↔ j = 0 := (st0 j 0).trans (by unfold E0; omega)
lemma row1 (j : ℤ) : state 1 j 0 = true ↔ (j = 0 ∨ j = 1 ∨ j = -1) :=
  (st1 j 0).trans (by unfold Pl dd; omega)
lemma row2 (j : ℤ) : state 2 j 0 = true ↔ (j = 1 ∨ j = -1 ∨ j = 2 ∨ j = -2) :=
  (st_ge 2 (by norm_num) j 0).trans (by
    rw [Pr2 _ _ _ (by norm_num)]
    unfold P2 dd
    omega)
lemma row3 (j : ℤ) : state 3 j 0 = true ↔ (j = 2 ∨ j = -2 ∨ j = 3 ∨ j = -3) :=
  (st_ge 3 (by norm_num) j 0).trans (by
    rw [Pr3 _ _ _ (by norm_num)]
    unfold P3 dd
    omega)
lemma row4 (j : ℤ) : state 4 j 0 = true ↔ (j = 3 ∨ j = -3 ∨ j = 4 ∨ j = -4) :=
  (st_ge 4 (by norm_num) j 0).trans (by
    rw [Pr0 _ _ _ (by norm_num)]
    unfold P0 dd
    omega)
lemma row5 (j : ℤ) : state 5 j 0 = true ↔ (j = 1 ∨ j = -1 ∨ j = 4 ∨ j = -4 ∨ j = 5 ∨ j = -5) :=
  (st_ge 5 (by norm_num) j 0).trans (by
    rw [Pr1 _ _ _ (by norm_num)]
    unfold P1 dd
    omega)
lemma row6 (j : ℤ) : state 6 j 0 = true ↔ (j = 1 ∨ j = -1 ∨ j = 2 ∨ j = -2 ∨ j = 5 ∨ j = -5 ∨ j = 6 ∨ j = -6) :=
  (st_ge 6 (by norm_num) j 0).trans (by
    rw [Pr2 _ _ _ (by norm_num)]
    unfold P2 dd
    omega)
lemma row7 (j : ℤ) : state 7 j 0 = true ↔ (j = 2 ∨ j = -2 ∨ j = 6 ∨ j = -6 ∨ j = 7 ∨ j = -7) :=
  (st_ge 7 (by norm_num) j 0).trans (by
    rw [Pr3 _ _ _ (by norm_num)]
    unfold P3 dd
    omega)
lemma row8 (j : ℤ) : state 8 j 0 = true ↔ (j = 2 ∨ j = -2 ∨ j = 7 ∨ j = -7 ∨ j = 8 ∨ j = -8) :=
  (st_ge 8 (by norm_num) j 0).trans (by
    rw [Pr0 _ _ _ (by norm_num)]
    unfold P0 dd
    omega)
lemma row9 (j : ℤ) : state 9 j 0 = true ↔ (j = 2 ∨ j = -2 ∨ j = 5 ∨ j = -5 ∨ j = 8 ∨ j = -8 ∨ j = 9 ∨ j = -9) :=
  (st_ge 9 (by norm_num) j 0).trans (by
    rw [Pr1 _ _ _ (by norm_num)]
    unfold P1 dd
    omega)

lemma aZ (n : ℕ) : (a n : ℤ) =
    ∑ k ∈ Finset.range (n + 1), ((state n ((k : ℤ) - (n : ℤ)) 0).toNat : ℤ) * (10 : ℤ) ^ (n - k) := by
  unfold a
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  cases state n ((k : ℤ) - (n : ℤ)) 0 <;> simp

lemma v0 : (a 0 : ℤ) = 1 := by
  rw [aZ]
  simp [fun j : ℤ => toNat_ite _ _ (row0 j)]
lemma v1 : (a 1 : ℤ) = 11 := by
  rw [aZ]
  simp [Finset.sum_range_succ, fun j : ℤ => toNat_ite _ _ (row1 j)]
lemma v2 : (a 2 : ℤ) = 110 := by
  rw [aZ]
  simp [Finset.sum_range_succ, fun j : ℤ => toNat_ite _ _ (row2 j)]
lemma v3 : (a 3 : ℤ) = 1100 := by
  rw [aZ]
  simp [Finset.sum_range_succ, fun j : ℤ => toNat_ite _ _ (row3 j)]
lemma v4 : (a 4 : ℤ) = 11000 := by
  rw [aZ]
  simp [Finset.sum_range_succ, fun j : ℤ => toNat_ite _ _ (row4 j)]
lemma v5 : (a 5 : ℤ) = 110010 := by
  rw [aZ]
  simp [Finset.sum_range_succ, fun j : ℤ => toNat_ite _ _ (row5 j)]
lemma v6 : (a 6 : ℤ) = 1100110 := by
  rw [aZ]
  simp [Finset.sum_range_succ, fun j : ℤ => toNat_ite _ _ (row6 j)]
lemma v7 : (a 7 : ℤ) = 11000100 := by
  rw [aZ]
  simp [Finset.sum_range_succ, fun j : ℤ => toNat_ite _ _ (row7 j)]
lemma v8 : (a 8 : ℤ) = 110000100 := by
  rw [aZ]
  simp [Finset.sum_range_succ, fun j : ℤ => toNat_ite _ _ (row8 j)]
lemma v9 : (a 9 : ℤ) = 1100100100 := by
  rw [aZ]
  simp [Finset.sum_range_succ, fun j : ℤ => toNat_ite _ _ (row9 j)]

/-! Four stages later the axis is the same pattern moved outward by four cells, with one more
ON cell at distance 4 (and the cell at distance 2 ON, the others below 4 OFF). -/

lemma Pshift (n : ℕ) (hn : 6 ≤ n) (d : ℕ) :
    P ((n + 4 : ℕ) : ℤ) (-((d + 4 : ℕ) : ℤ)) 0 ↔ (P (n : ℤ) (-((d : ℕ) : ℤ)) 0 ∨ d = 0) := by
  rcases mod4 (n : ℤ) with hm | hm | hm | hm
  · rw [Pr0 _ _ _ (by omega), Pr0 _ _ _ hm]
    unfold P0 dd
    omega
  · rw [Pr1 _ _ _ (by omega), Pr1 _ _ _ hm]
    unfold P1 dd
    omega
  · rw [Pr2 _ _ _ (by omega), Pr2 _ _ _ hm]
    unfold P2 dd
    omega
  · rw [Pr3 _ _ _ (by omega), Pr3 _ _ _ hm]
    unfold P3 dd
    omega

lemma Plow (n : ℕ) (hn : 6 ≤ n) (k : ℕ) (hk : k < 4) :
    P ((n + 4 : ℕ) : ℤ) (-((k : ℕ) : ℤ)) 0 ↔ k = 2 := by
  rcases mod4 (n : ℤ) with hm | hm | hm | hm
  · rw [Pr0 _ _ _ (by omega)]
    unfold P0 dd
    omega
  · rw [Pr1 _ _ _ (by omega)]
    unfold P1 dd
    omega
  · rw [Pr2 _ _ _ (by omega)]
    unfold P2 dd
    omega
  · rw [Pr3 _ _ _ (by omega)]
    unfold P3 dd
    omega

lemma gshift (n : ℕ) (hn : 6 ≤ n) (d : ℕ) :
    ((state (n + 4) (-((d + 4 : ℕ) : ℤ)) 0).toNat : ℤ) =
      ((state n (-((d : ℕ) : ℤ)) 0).toNat : ℤ) + if d = 0 then 1 else 0 := by
  have hs := Pshift n hn d
  rw [toNat_ite _ _ (st_ge (n + 4) (by omega) (-((d + 4 : ℕ) : ℤ)) 0),
    toNat_ite _ _ (st_ge n (by omega) (-((d : ℕ) : ℤ)) 0)]
  by_cases hP : P (n : ℤ) (-((d : ℕ) : ℤ)) 0
  · have hd : d ≠ 0 := by
      rintro rfl
      exact Porig _ (by simpa using hP)
    rw [if_pos (hs.2 (Or.inl hP)), if_pos hP, if_neg hd]
    ring
  · by_cases hd : d = 0
    · rw [if_pos (hs.2 (Or.inr hd)), if_neg hP, if_pos hd]
      ring
    · rw [if_neg (fun h => (hs.1 h).elim hP hd), if_neg hP, if_neg hd]
      ring

lemma low0 (n : ℕ) (hn : 6 ≤ n) : ((state (n + 4) (-((0 : ℕ) : ℤ)) 0).toNat : ℤ) = 0 := by
  rw [toNat_ite _ _ (st_ge (n + 4) (by omega) _ _)]
  exact if_neg (fun h => absurd ((Plow n hn 0 (by norm_num)).1 h) (by norm_num))
lemma low1 (n : ℕ) (hn : 6 ≤ n) : ((state (n + 4) (-((1 : ℕ) : ℤ)) 0).toNat : ℤ) = 0 := by
  rw [toNat_ite _ _ (st_ge (n + 4) (by omega) _ _)]
  exact if_neg (fun h => absurd ((Plow n hn 1 (by norm_num)).1 h) (by norm_num))
lemma low2 (n : ℕ) (hn : 6 ≤ n) : ((state (n + 4) (-((2 : ℕ) : ℤ)) 0).toNat : ℤ) = 1 := by
  rw [toNat_ite _ _ (st_ge (n + 4) (by omega) _ _)]
  exact if_pos ((Plow n hn 2 (by norm_num)).2 rfl)
lemma low3 (n : ℕ) (hn : 6 ≤ n) : ((state (n + 4) (-((3 : ℕ) : ℤ)) 0).toNat : ℤ) = 0 := by
  rw [toNat_ite _ _ (st_ge (n + 4) (by omega) _ _)]
  exact if_neg (fun h => absurd ((Plow n hn 3 (by norm_num)).1 h) (by norm_num))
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

lemma aS (n : ℕ) : (a n : ℤ) =
    ∑ d ∈ Finset.range (n + 1), ((state n (-((d : ℕ) : ℤ)) 0).toNat : ℤ) * (10 : ℤ) ^ d := by
  rw [aZ]
  exact refl_sum (fun j => ((state n j 0).toNat : ℤ)) 10 n

lemma coStep (n : ℕ) (hn : 6 ≤ n) :
    (∑ d ∈ Finset.range (n + 4 + 1), ((state (n + 4) (-((d : ℕ) : ℤ)) 0).toNat : ℤ) * (10 : ℤ) ^ d) =
      10 ^ 4 * (∑ d ∈ Finset.range (n + 1), ((state n (-((d : ℕ) : ℤ)) 0).toNat : ℤ) * (10 : ℤ) ^ d)
        + 10 ^ 4 + 10 ^ 2 := by
  have e : n + 4 + 1 = 4 + (n + 1) := by ring
  rw [e, Finset.sum_range_add]
  have hlow : ∑ d ∈ Finset.range 4, ((state (n + 4) (-((d : ℕ) : ℤ)) 0).toNat : ℤ) * (10 : ℤ) ^ d
      = 10 ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      low0 n hn, low1 n hn, low2 n hn, low3 n hn]
    ring
  have hhigh : ∀ d ∈ Finset.range (n + 1),
      ((state (n + 4) (-((4 + d : ℕ) : ℤ)) 0).toNat : ℤ) * (10 : ℤ) ^ (4 + d) =
        10 ^ 4 * (((state n (-((d : ℕ) : ℤ)) 0).toNat : ℤ) * (10 : ℤ) ^ d)
          + (if d = 0 then (10 : ℤ) ^ 4 else 0) := by
    intro d _
    rw [add_comm 4 d, gshift n hn d]
    by_cases hd : d = 0
    · subst hd
      rw [if_pos rfl, if_pos rfl]
      ring
    · rw [if_neg hd, if_neg hd]
      ring
  have hz : ∑ d ∈ Finset.range (n + 1), (if d = 0 then (10 : ℤ) ^ 4 else 0) = 10 ^ 4 := by
    rw [Finset.sum_ite_eq' (Finset.range (n + 1)) 0 (fun _ => (10 : ℤ) ^ 4)]
    simp
  rw [hlow, Finset.sum_congr rfl hhigh, Finset.sum_add_distrib, ← Finset.mul_sum, hz]
  ring

lemma stepA (n : ℕ) (hn : 6 ≤ n) : (a (n + 4) : ℤ) = 10 ^ 4 * (a n : ℤ) + 10 ^ 4 + 10 ^ 2 := by
  rw [aS, aS]
  exact coStep n hn

lemma v10 : (a 10 : ℤ) = 11001110100 := by
  have h := stepA 6 (by norm_num)
  rw [show 6 + 4 = 10 from rfl, v6] at h
  rw [h]
  norm_num

lemma recZ : ∀ n : ℕ, 10 < n → (a n : ℤ) = (a (n - 1) : ℤ) + 10000 * (a (n - 4) : ℤ) - 10000 * (a (n - 5) : ℤ) := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 11 := ⟨n - 11, by omega⟩
  have e1 : j + 11 - 1 = j + 6 + 4 := by omega
  have e4 : j + 11 - 4 = j + 7 := by omega
  have e5 : j + 11 - 5 = j + 6 := by omega
  have e0 : j + 11 = j + 7 + 4 := by omega
  rw [e1, e4, e5, e0]
  have h1 := stepA (j + 7) (by omega)
  have h2 := stepA (j + 6) (by omega)
  linarith

theorem main' :
    (∀ n : ℕ, 10 < n → (a n : ℤ) = a (n - 1) + 10000 * a (n - 4) - 10000 * a (n - 5)) ∧
    mk (fun n => (a n : ℤ)) * ((1 - X) * (1 - 10 * X) * (1 + 10 * X) * (1 + 100 * X ^ 2)) =
      (1 + 10 * X + 99 * X ^ 2 + 990 * X ^ 3 - 100 * X ^ 4 - 990 * X ^ 5 + 100 * X ^ 6 - 10 * X ^ 7 + 10000 * X ^ 10 : PowerSeries ℤ) := by
  refine ⟨recZ, ?_⟩
  have hD : (((1 - X) * (1 - 10 * X) * (1 + 10 * X) * (1 + 100 * X ^ 2)) : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 0 - C (1 : ℤ) * X ^ 1 - C (10000 : ℤ) * X ^ 4 + C (10000 : ℤ) * X ^ 5 := by
    simp only [map_one, map_ofNat]; ring
  have hN : (1 + 10 * X + 99 * X ^ 2 + 990 * X ^ 3 - 100 * X ^ 4 - 990 * X ^ 5 + 100 * X ^ 6 - 10 * X ^ 7 + 10000 * X ^ 10 : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 0 + C (10 : ℤ) * X ^ 1 + C (99 : ℤ) * X ^ 2 + C (990 : ℤ) * X ^ 3 - C (100 : ℤ) * X ^ 4 - C (990 : ℤ) * X ^ 5 + C (100 : ℤ) * X ^ 6 - C (10 : ℤ) * X ^ 7 + C (10000 : ℤ) * X ^ 10 := by
    simp only [map_one, map_ofNat]; ring
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℤ, ∀ n, z n = (a n : ℤ) := ⟨_, fun _ => rfl⟩
  have hfun : (fun n => (a n : ℤ)) = z := funext fun n => (hz n).symm
  have w0 : z 0 = 1 := (hz 0).trans v0
  have w1 : z 1 = 11 := (hz 1).trans v1
  have w2 : z 2 = 110 := (hz 2).trans v2
  have w3 : z 3 = 1100 := (hz 3).trans v3
  have w4 : z 4 = 11000 := (hz 4).trans v4
  have w5 : z 5 = 110010 := (hz 5).trans v5
  have w6 : z 6 = 1100110 := (hz 6).trans v6
  have w7 : z 7 = 11000100 := (hz 7).trans v7
  have w8 : z 8 = 110000100 := (hz 8).trans v8
  have w9 : z 9 = 1100100100 := (hz 9).trans v9
  have w10 : z 10 = 11001110100 := (hz 10).trans v10
  rw [hfun, hD, hN]
  simp only [mul_add, mul_sub]
  simp only [← mul_assoc, mul_comm (PowerSeries.mk _) (C _)]
  simp only [mul_assoc]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases Nat.lt_or_ge n 11 with hn | hn
  · interval_cases n <;> simp [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10]
  · have hr := recZ n (by omega)
    rw [← hz n, ← hz (n - 1), ← hz (n - 4), ← hz (n - 5)] at hr
    have i1 : 1 ≤ n := by omega
    have i4 : 4 ≤ n := by omega
    have i5 : 5 ≤ n := by omega
    have j0 : n ≠ 0 := by omega
    have j1 : n - 1 ≠ 0 := by omega
    have j2 : n - 2 ≠ 0 := by omega
    have j3 : n - 3 ≠ 0 := by omega
    have j4 : n - 4 ≠ 0 := by omega
    have j5 : n - 5 ≠ 0 := by omega
    have j6 : n - 6 ≠ 0 := by omega
    have j7 : n - 7 ≠ 0 := by omega
    have j10 : n - 10 ≠ 0 := by omega
    simp [i1, i4, i5, j0, j1, j2, j3, j4, j5, j6, j7, j10]
    linarith

end OMA.P_oeis_a278664_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a278664_c2.main :=
  OMA.P_oeis_a278664_c2.main'
