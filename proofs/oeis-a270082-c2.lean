import OMAStatements.S_oeis_a270082_c2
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
determined. For the count, the
square is folded along both axes and the diagonal (every stage has these symmetries), which
gives count = (origin) + 4 * (positive x-axis) + 4 * (open first quadrant). On the axis, four
stages later the row is moved outward by four cells with two more ON cells (`Astep`). In the
open quadrant the cell depends only on k = n - x - y and on the parity of n, so the quadrant
count is a sum of partial sums (`UE`, `UO`) with closed forms, and four stages later it grows by
2n + 8 (n even) or 2n + 6 (n odd). So the count grows by 8n + 40 or 8n + 32 over four stages
(`NstepE`, `NstepO`), from which the recurrence follows; the first values are computed from the
same formulas.
-/

namespace OMA.P_oeis_a270082_c2
open OMA.S_oeis_a270082_c2 PowerSeries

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



/-! Counting the ON cells. -/

noncomputable instance (t x y : ℤ) : Decidable (P t x y) := Classical.propDecidable _

lemma Porig (t : ℤ) : ¬ P t 0 0 := by
  unfold P P0 P1 P2 P3
  simp

/-- The value of the cell (x, y) of stage t as an integer. -/
def w (t : ℕ) (x y : ℤ) : ℤ := ((state t x y).toNat : ℤ)

/-- The number of ON cells of stage n in the square |x|, |y| ≤ n, as a double sum. -/
def Nn (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (2 * n + 1), ∑ j ∈ Finset.range (2 * n + 1), w n ((i : ℤ) - n) ((j : ℤ) - n)

lemma card_sum (n : ℕ) :
    (((Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1)).filter fun p : ℕ × ℕ =>
      state n ((p.1 : ℤ) - n) ((p.2 : ℤ) - n)).card : ℤ) = Nn n := by
  unfold Nn
  rw [Finset.card_filter]
  push_cast
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold w
  cases state n ((i : ℤ) - n) ((j : ℤ) - n) <;> simp

/-! The three symmetries of every stage. -/

lemma symx (t : ℕ) : ∀ x y : ℤ, state t (-x) y = state t x y := by
  induction t with
  | zero => intro x y; simp [state]
  | succ t ih =>
    intro x y
    rw [step_eq, step_eq]
    have e1 : -x - 1 = -(x + 1) := by ring
    have e2 : -x + 1 = -(x - 1) := by ring
    rw [e1, e2, ih x y, ih (x + 1) y, ih (x - 1) y, ih x (y - 1), ih x (y + 1)]
    congr 1
    omega

lemma symy (t : ℕ) : ∀ x y : ℤ, state t x (-y) = state t x y := by
  induction t with
  | zero => intro x y; simp [state]
  | succ t ih =>
    intro x y
    rw [step_eq, step_eq]
    have e1 : -y - 1 = -(y + 1) := by ring
    have e2 : -y + 1 = -(y - 1) := by ring
    rw [e1, e2, ih x y, ih (x - 1) y, ih (x + 1) y, ih x (y + 1), ih x (y - 1)]
    congr 1
    omega

lemma swap (t : ℕ) : ∀ x y : ℤ, state t y x = state t x y := by
  induction t with
  | zero => intro x y; simp [state, and_comm]
  | succ t ih =>
    intro x y
    rw [step_eq, step_eq]
    rw [ih x y, ih x (y - 1), ih x (y + 1), ih (x - 1) y, ih (x + 1) y]
    congr 1
    omega

/-- A sum over -n, ..., n, folded at 0. -/
lemma fold (F : ℤ → ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n + 1), F ((i : ℤ) - n) =
      F 0 + ∑ m ∈ Finset.range n, (F ((m : ℤ) + 1) + F (-((m : ℤ) + 1))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ _ n]
    have h1 : ∀ i ∈ Finset.range (2 * n + 1),
        F (((i + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)) = F ((i : ℤ) - n) := by
      intro i _
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl h1, ih]
    have h2 : (((0 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)) = -((n : ℤ) + 1) := by push_cast; ring
    have h3 : (((2 * n + 1 + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)) = (n : ℤ) + 1 := by push_cast; ring
    rw [h2, h3]
    ring

/-- The ON cells of the positive x-axis, and of the open first quadrant. -/
def An (n : ℕ) : ℤ := ∑ m ∈ Finset.range n, w n ((m : ℤ) + 1) 0
def Dn (n : ℕ) : ℤ :=
  ∑ x ∈ Finset.range n, ∑ y ∈ Finset.range n, w n ((x : ℤ) + 1) ((y : ℤ) + 1)

lemma Nform (n : ℕ) : Nn n = w n 0 0 + 4 * An n + 4 * Dn n := by
  have wx : ∀ x y : ℤ, w n (-x) y = w n x y := fun x y => by unfold w; rw [symx]
  have wy : ∀ x y : ℤ, w n x (-y) = w n x y := fun x y => by unfold w; rw [symy]
  have ws : ∀ x y : ℤ, w n y x = w n x y := fun x y => by unfold w; rw [swap]
  have row : ∀ x : ℤ, ∑ j ∈ Finset.range (2 * n + 1), w n x ((j : ℤ) - n) =
      w n x 0 + 2 * ∑ m ∈ Finset.range n, w n x ((m : ℤ) + 1) := by
    intro x
    rw [fold (fun y => w n x y) n, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [wy]
    ring
  unfold Nn
  simp only [row]
  rw [fold (fun x => w n x 0 + 2 * ∑ m ∈ Finset.range n, w n x ((m : ℤ) + 1)) n]
  have col : ∀ m ∈ Finset.range n,
      (w n ((m : ℤ) + 1) 0 + 2 * ∑ k ∈ Finset.range n, w n ((m : ℤ) + 1) ((k : ℤ) + 1)) +
        (w n (-((m : ℤ) + 1)) 0 + 2 * ∑ k ∈ Finset.range n, w n (-((m : ℤ) + 1)) ((k : ℤ) + 1)) =
      2 * w n ((m : ℤ) + 1) 0 + 4 * ∑ k ∈ Finset.range n, w n ((m : ℤ) + 1) ((k : ℤ) + 1) := by
    intro m _
    simp only [wx]
    ring
  rw [Finset.sum_congr rfl col, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have ax : ∑ m ∈ Finset.range n, w n 0 ((m : ℤ) + 1) = An n := by
    unfold An
    exact Finset.sum_congr rfl fun m _ => ws _ _
  rw [ax]
  unfold An Dn
  ring

/-! The x-axis: four stages later the row is moved outward by four cells. -/

lemma Pshift (n : ℕ) (hn : 6 ≤ n) (d : ℕ) :
    P ((n + 4 : ℕ) : ℤ) (((d + 4 : ℕ) : ℤ)) 0 ↔ (P (n : ℤ) (((d : ℕ) : ℤ)) 0 ∨ d = 0) := by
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
    P ((n + 4 : ℕ) : ℤ) (((k : ℕ) : ℤ)) 0 ↔ k = 2 := by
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

lemma wP (n : ℕ) (hn : 2 ≤ n) (x y : ℤ) : w n x y = if P (n : ℤ) x y then 1 else 0 :=
  toNat_ite _ _ (st_ge n hn x y)

lemma gshift (n : ℕ) (hn : 6 ≤ n) (d : ℕ) :
    w (n + 4) ((d + 4 : ℕ) : ℤ) 0 = w n ((d : ℕ) : ℤ) 0 + if d = 0 then 1 else 0 := by
  have hs := Pshift n hn d
  rw [wP (n + 4) (by omega), wP n (by omega)]
  by_cases hP : P (n : ℤ) ((d : ℕ) : ℤ) 0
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

lemma wlow (n : ℕ) (hn : 6 ≤ n) (k : ℕ) (hk : k < 4) :
    w (n + 4) ((k : ℕ) : ℤ) 0 = if k = 2 then 1 else 0 := by
  rw [wP (n + 4) (by omega)]
  exact if_congr (Plow n hn k hk) rfl rfl

lemma w00 (n : ℕ) (hn : 2 ≤ n) : w n 0 0 = 0 := by
  rw [wP n hn]
  exact if_neg (Porig _)

lemma AnT (n : ℕ) (hn : 2 ≤ n) : An n = ∑ d ∈ Finset.range (n + 1), w n ((d : ℕ) : ℤ) 0 := by
  rw [Finset.sum_range_succ']
  have h0 : w n ((0 : ℕ) : ℤ) 0 = 0 := by
    have := w00 n hn
    simpa using this
  rw [h0, add_zero]
  unfold An
  refine Finset.sum_congr rfl fun m _ => ?_
  push_cast
  rfl

lemma Astep (n : ℕ) (hn : 6 ≤ n) : An (n + 4) = An n + 2 := by
  rw [AnT (n + 4) (by omega), AnT n (by omega)]
  have e : n + 4 + 1 = 4 + (n + 1) := by ring
  rw [e, Finset.sum_range_add]
  have hlow : ∑ d ∈ Finset.range 4, w (n + 4) ((d : ℕ) : ℤ) 0 = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      wlow n hn 0 (by norm_num), wlow n hn 1 (by norm_num), wlow n hn 2 (by norm_num),
      wlow n hn 3 (by norm_num)]
    norm_num
  have hhigh : ∀ d ∈ Finset.range (n + 1),
      w (n + 4) ((4 + d : ℕ) : ℤ) 0 = w n ((d : ℕ) : ℤ) 0 + (if d = 0 then 1 else 0) := by
    intro d _
    rw [add_comm 4 d, gshift n hn d]
  have hz : ∑ d ∈ Finset.range (n + 1), (if d = 0 then (1 : ℤ) else 0) = 1 := by
    rw [Finset.sum_ite_eq' (Finset.range (n + 1)) 0 (fun _ => (1 : ℤ))]
    simp
  rw [hlow, Finset.sum_congr rfl hhigh, Finset.sum_add_distrib, hz]
  ring

/-! The open first quadrant: there the cell (x, y) of stage n depends on n - x - y only. -/

/-- The pattern off the axes for even n and for odd n, as a function of k = n - (x + y). -/
def offE (k : ℤ) : ℤ := if (4 ≤ k ∧ k % 2 = 0) ∨ (0 ≤ k ∧ k ≤ 2) then 1 else 0
def offO (k : ℤ) : ℤ := if (3 ≤ k ∧ k % 2 = 1) ∨ (0 ≤ k ∧ k ≤ 1) then 1 else 0

lemma wE (n : ℕ) (hn : 2 ≤ n) (h2 : n % 2 = 0) (x y : ℕ) :
    w n ((x : ℤ) + 1) ((y : ℤ) + 1) = offE ((n : ℤ) - 2 - x - y) := by
  rw [wP n hn]
  unfold offE
  refine if_congr ?_ rfl rfl
  rcases mod4 (n : ℤ) with hm | hm | hm | hm
  · rw [Pr0 _ _ _ hm]; unfold P0 dd; omega
  · omega
  · rw [Pr2 _ _ _ hm]; unfold P2 dd; omega
  · omega

lemma wO (n : ℕ) (hn : 2 ≤ n) (h2 : n % 2 = 1) (x y : ℕ) :
    w n ((x : ℤ) + 1) ((y : ℤ) + 1) = offO ((n : ℤ) - 2 - x - y) := by
  rw [wP n hn]
  unfold offO
  refine if_congr ?_ rfl rfl
  rcases mod4 (n : ℤ) with hm | hm | hm | hm
  · omega
  · rw [Pr1 _ _ _ hm]; unfold P1 dd; omega
  · omega
  · rw [Pr3 _ _ _ hm]; unfold P3 dd; omega

/-- A row sum of a function that vanishes on the negative integers. -/
lemma rowsum (g : ℤ → ℤ) (hg : ∀ k : ℤ, k < 0 → g k = 0) (n c : ℕ) (hc : c ≤ n) :
    ∑ y ∈ Finset.range n, g ((c : ℤ) - 1 - y) = ∑ k ∈ Finset.range c, g (k : ℤ) := by
  rw [← Finset.sum_range_add_sum_Ico _ hc]
  have hz : ∑ y ∈ Finset.Ico c n, g ((c : ℤ) - 1 - y) = 0 := by
    refine Finset.sum_eq_zero fun y hy => hg _ ?_
    have := (Finset.mem_Ico.1 hy).1
    omega
  rw [hz, add_zero, ← Finset.sum_range_reflect (fun k => g (k : ℤ)) c]
  refine Finset.sum_congr rfl fun y hy => ?_
  have := Finset.mem_range.1 hy
  congr 1
  omega

/-- Partial sums of the two patterns. -/
def UE (c : ℕ) : ℤ := ∑ k ∈ Finset.range c, offE (k : ℤ)
def UO (c : ℕ) : ℤ := ∑ k ∈ Finset.range c, offO (k : ℤ)

lemma UEc (c : ℕ) : UE c = if c ≤ 3 then (c : ℤ) else ((c : ℤ) + 3) / 2 := by
  induction c with
  | zero => simp [UE]
  | succ c ih =>
    have hs : UE (c + 1) = UE c + offE (c : ℤ) := by unfold UE; rw [Finset.sum_range_succ]
    rw [hs, ih]
    unfold offE
    split_ifs <;> omega

lemma UOc (c : ℕ) : UO c = if c ≤ 2 then (c : ℤ) else (c : ℤ) / 2 + 1 := by
  induction c with
  | zero => simp [UO]
  | succ c ih =>
    have hs : UO (c + 1) = UO c + offO (c : ℤ) := by unfold UO; rw [Finset.sum_range_succ]
    rw [hs, ih]
    unfold offO
    split_ifs <;> omega

lemma DnE (n : ℕ) (hn : 2 ≤ n) (h2 : n % 2 = 0) : Dn n = ∑ c ∈ Finset.range n, UE c := by
  unfold Dn
  rw [← Finset.sum_range_reflect (fun c => UE c) n]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.mem_range.1 hx
  have h1 : ∀ y ∈ Finset.range n, w n ((x : ℤ) + 1) ((y : ℤ) + 1) =
      offE (((n - 1 - x : ℕ) : ℤ) - 1 - y) := by
    intro y _
    rw [wE n hn h2]
    congr 1
    omega
  rw [Finset.sum_congr rfl h1]
  exact rowsum offE (fun k hk => by unfold offE; exact if_neg (by omega)) n (n - 1 - x) (by omega)

lemma DnO (n : ℕ) (hn : 2 ≤ n) (h2 : n % 2 = 1) : Dn n = ∑ c ∈ Finset.range n, UO c := by
  unfold Dn
  rw [← Finset.sum_range_reflect (fun c => UO c) n]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.mem_range.1 hx
  have h1 : ∀ y ∈ Finset.range n, w n ((x : ℤ) + 1) ((y : ℤ) + 1) =
      offO (((n - 1 - x : ℕ) : ℤ) - 1 - y) := by
    intro y _
    rw [wO n hn h2]
    congr 1
    omega
  rw [Finset.sum_congr rfl h1]
  exact rowsum offO (fun k hk => by unfold offO; exact if_neg (by omega)) n (n - 1 - x) (by omega)

lemma DstepE (n : ℕ) (hn : 4 ≤ n) (h2 : n % 2 = 0) : Dn (n + 4) = Dn n + (2 * (n : ℤ) + 8) := by
  rw [DnE (n + 4) (by omega) (by omega), DnE n (by omega) h2, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, UEc n, UEc (n + 1),
    UEc (n + 2), UEc (n + 3), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]
  push_cast
  omega

lemma DstepO (n : ℕ) (hn : 4 ≤ n) (h2 : n % 2 = 1) : Dn (n + 4) = Dn n + (2 * (n : ℤ) + 6) := by
  rw [DnO (n + 4) (by omega) (by omega), DnO n (by omega) h2, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, UOc n, UOc (n + 1),
    UOc (n + 2), UOc (n + 3), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]
  push_cast
  omega

/-- Four stages later: the count grows by 8n + 40 (n even) or 8n + 32 (n odd). -/
lemma NstepE (n : ℕ) (hn : 6 ≤ n) (h2 : n % 2 = 0) : Nn (n + 4) = Nn n + (8 * (n : ℤ) + 40) := by
  rw [Nform, Nform, w00 (n + 4) (by omega), w00 n (by omega), Astep n hn,
    DstepE n (by omega) h2]
  ring

lemma NstepO (n : ℕ) (hn : 6 ≤ n) (h2 : n % 2 = 1) : Nn (n + 4) = Nn n + (8 * (n : ℤ) + 32) := by
  rw [Nform, Nform, w00 (n + 4) (by omega), w00 n (by omega), Astep n hn,
    DstepO n (by omega) h2]
  ring


/-! The first stages. -/

instance (x y : ℤ) : Decidable (Pl x y) := by unfold Pl; infer_instance

lemma w1 (x y : ℤ) : w 1 x y = if Pl x y then 1 else 0 := toNat_ite _ _ (st1 x y)

lemma N0 : Nn 0 = 1 := by
  unfold Nn w
  simp [state]

lemma N1 : Nn 1 = 5 := by
  rw [Nform]
  unfold An Dn
  simp [-Finset.sum_boole, w1, Pl, dd]

lemma row0 (j : ℤ) : state 0 j 0 = true ↔ j = 0 := (st0 j 0).trans (by unfold E0; omega)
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
lemma A2 : An 2 = 2 := by
  rw [AnT 2 (by norm_num)]
  unfold w
  simp [Finset.sum_range_succ, -Finset.sum_boole, fun j : ℤ => toNat_ite _ _ (row2 j)]
lemma D2 : Dn 2 = 1 := by
  rw [DnE 2 (by norm_num) (by norm_num)]
  simp [Finset.sum_range_succ, UEc]
lemma N2 : Nn 2 = 12 := by
  rw [Nform, w00 2 (by norm_num), A2, D2]
  norm_num
lemma A3 : An 3 = 2 := by
  rw [AnT 3 (by norm_num)]
  unfold w
  simp [Finset.sum_range_succ, -Finset.sum_boole, fun j : ℤ => toNat_ite _ _ (row3 j)]
lemma D3 : Dn 3 = 3 := by
  rw [DnO 3 (by norm_num) (by norm_num)]
  simp [Finset.sum_range_succ, UOc]
lemma N3 : Nn 3 = 20 := by
  rw [Nform, w00 3 (by norm_num), A3, D3]
  norm_num
lemma A4 : An 4 = 2 := by
  rw [AnT 4 (by norm_num)]
  unfold w
  simp [Finset.sum_range_succ, -Finset.sum_boole, fun j : ℤ => toNat_ite _ _ (row4 j)]
lemma D4 : Dn 4 = 6 := by
  rw [DnE 4 (by norm_num) (by norm_num)]
  simp [Finset.sum_range_succ, UEc]
lemma N4 : Nn 4 = 32 := by
  rw [Nform, w00 4 (by norm_num), A4, D4]
  norm_num
lemma A5 : An 5 = 3 := by
  rw [AnT 5 (by norm_num)]
  unfold w
  simp [Finset.sum_range_succ, -Finset.sum_boole, fun j : ℤ => toNat_ite _ _ (row5 j)]
lemma D5 : Dn 5 = 8 := by
  rw [DnO 5 (by norm_num) (by norm_num)]
  simp [Finset.sum_range_succ, UOc]
lemma N5 : Nn 5 = 44 := by
  rw [Nform, w00 5 (by norm_num), A5, D5]
  norm_num
lemma A6 : An 6 = 4 := by
  rw [AnT 6 (by norm_num)]
  unfold w
  simp [Finset.sum_range_succ, -Finset.sum_boole, fun j : ℤ => toNat_ite _ _ (row6 j)]
lemma D6 : Dn 6 = 13 := by
  rw [DnE 6 (by norm_num) (by norm_num)]
  simp [Finset.sum_range_succ, UEc]
lemma N6 : Nn 6 = 68 := by
  rw [Nform, w00 6 (by norm_num), A6, D6]
  norm_num
lemma A7 : An 7 = 3 := by
  rw [AnT 7 (by norm_num)]
  unfold w
  simp [Finset.sum_range_succ, -Finset.sum_boole, fun j : ℤ => toNat_ite _ _ (row7 j)]
lemma D7 : Dn 7 = 15 := by
  rw [DnO 7 (by norm_num) (by norm_num)]
  simp [Finset.sum_range_succ, UOc]
lemma N7 : Nn 7 = 72 := by
  rw [Nform, w00 7 (by norm_num), A7, D7]
  norm_num
lemma A8 : An 8 = 3 := by
  rw [AnT 8 (by norm_num)]
  unfold w
  simp [Finset.sum_range_succ, -Finset.sum_boole, fun j : ℤ => toNat_ite _ _ (row8 j)]
lemma D8 : Dn 8 = 22 := by
  rw [DnE 8 (by norm_num) (by norm_num)]
  simp [Finset.sum_range_succ, UEc]
lemma N8 : Nn 8 = 100 := by
  rw [Nform, w00 8 (by norm_num), A8, D8]
  norm_num
lemma A9 : An 9 = 4 := by
  rw [AnT 9 (by norm_num)]
  unfold w
  simp [Finset.sum_range_succ, -Finset.sum_boole, fun j : ℤ => toNat_ite _ _ (row9 j)]
lemma D9 : Dn 9 = 24 := by
  rw [DnO 9 (by norm_num) (by norm_num)]
  simp [Finset.sum_range_succ, UOc]
lemma N9 : Nn 9 = 112 := by
  rw [Nform, w00 9 (by norm_num), A9, D9]
  norm_num
lemma N10 : Nn 10 = 156 := by
  have h := NstepE 6 (by norm_num) (by norm_num)
  rw [show 6 + 4 = 10 from rfl, N6] at h
  rw [h]
  norm_num
lemma N11 : Nn 11 = 160 := by
  have h := NstepO 7 (by norm_num) (by norm_num)
  rw [show 7 + 4 = 11 from rfl, N7] at h
  rw [h]
  norm_num
lemma N12 : Nn 12 = 204 := by
  have h := NstepE 8 (by norm_num) (by norm_num)
  rw [show 8 + 4 = 12 from rfl, N8] at h
  rw [h]
  norm_num
lemma N13 : Nn 13 = 216 := by
  have h := NstepO 9 (by norm_num) (by norm_num)
  rw [show 9 + 4 = 13 from rfl, N9] at h
  rw [h]
  norm_num

/-- The identity behind both recurrences. -/
lemma core (j : ℕ) :
    Nn (j + 13) - Nn (j + 12) - Nn (j + 11) + Nn (j + 10) - Nn (j + 9) + Nn (j + 8) + Nn (j + 7)
      - Nn (j + 6) = 0 := by
  have e9 : j + 9 + 4 = j + 13 := by ring
  have e8 : j + 8 + 4 = j + 12 := by ring
  have e7 : j + 7 + 4 = j + 11 := by ring
  have e6 : j + 6 + 4 = j + 10 := by ring
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · have h9 := NstepO (j + 9) (by omega) (by omega)
    have h8 := NstepE (j + 8) (by omega) (by omega)
    have h7 := NstepO (j + 7) (by omega) (by omega)
    have h6 := NstepE (j + 6) (by omega) (by omega)
    rw [e9] at h9
    rw [e8] at h8
    rw [e7] at h7
    rw [e6] at h6
    push_cast at h9 h8 h7 h6
    linarith
  · have h9 := NstepE (j + 9) (by omega) (by omega)
    have h8 := NstepO (j + 8) (by omega) (by omega)
    have h7 := NstepE (j + 7) (by omega) (by omega)
    have h6 := NstepO (j + 6) (by omega) (by omega)
    rw [e9] at h9
    rw [e8] at h8
    rw [e7] at h7
    rw [e6] at h6
    push_cast at h9 h8 h7 h6
    linarith

lemma on_eq (n : ℕ) : (on n : ℤ) = Nn n := card_sum n
lemma a_eq (n : ℕ) : a n = Nn (n + 1) - Nn n := by
  unfold a
  rw [on_eq, on_eq]
lemma v0 : a 0 = 4 := by
  have h : a 0 = Nn 1 - Nn 0 := a_eq 0
  rw [h, N1, N0]
  norm_num
lemma v1 : a 1 = 7 := by
  have h : a 1 = Nn 2 - Nn 1 := a_eq 1
  rw [h, N2, N1]
  norm_num
lemma v2 : a 2 = 8 := by
  have h : a 2 = Nn 3 - Nn 2 := a_eq 2
  rw [h, N3, N2]
  norm_num
lemma v3 : a 3 = 12 := by
  have h : a 3 = Nn 4 - Nn 3 := a_eq 3
  rw [h, N4, N3]
  norm_num
lemma v4 : a 4 = 12 := by
  have h : a 4 = Nn 5 - Nn 4 := a_eq 4
  rw [h, N5, N4]
  norm_num
lemma v5 : a 5 = 24 := by
  have h : a 5 = Nn 6 - Nn 5 := a_eq 5
  rw [h, N6, N5]
  norm_num
lemma v6 : a 6 = 4 := by
  have h : a 6 = Nn 7 - Nn 6 := a_eq 6
  rw [h, N7, N6]
  norm_num
lemma v7 : a 7 = 28 := by
  have h : a 7 = Nn 8 - Nn 7 := a_eq 7
  rw [h, N8, N7]
  norm_num
lemma v8 : a 8 = 12 := by
  have h : a 8 = Nn 9 - Nn 8 := a_eq 8
  rw [h, N9, N8]
  norm_num
lemma v9 : a 9 = 44 := by
  have h : a 9 = Nn 10 - Nn 9 := a_eq 9
  rw [h, N10, N9]
  norm_num
lemma v10 : a 10 = 4 := by
  have h : a 10 = Nn 11 - Nn 10 := a_eq 10
  rw [h, N11, N10]
  norm_num
lemma v11 : a 11 = 44 := by
  have h : a 11 = Nn 12 - Nn 11 := a_eq 11
  rw [h, N12, N11]
  norm_num

lemma recZ : ∀ n : ℕ, 11 < n → (a n : ℤ) = a (n - 2) + a (n - 4) - a (n - 6) := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 12 := ⟨n - 12, by omega⟩
  have e2 : j + 12 - 2 = j + 10 := by omega
  have e4 : j + 12 - 4 = j + 8 := by omega
  have e6 : j + 12 - 6 = j + 6 := by omega
  rw [e2, e4, e6, a_eq, a_eq, a_eq, a_eq]
  have h := core j
  have f1 : j + 12 + 1 = j + 13 := rfl
  have f2 : j + 10 + 1 = j + 11 := rfl
  have f3 : j + 8 + 1 = j + 9 := rfl
  have f4 : j + 6 + 1 = j + 7 := rfl
  rw [f1, f2, f3, f4]
  linarith

theorem main' :
    (∀ n : ℕ, 11 < n → (a n : ℤ) = a (n - 2) + a (n - 4) - a (n - 6)) ∧
    mk (fun n => (a n : ℤ)) * ((1 - X) ^ 2 * (1 + X) ^ 2 * (1 + X ^ 2)) =
      (4 + 7 * X + 4 * X ^ 2 + 5 * X ^ 3 + 5 * X ^ 5 - 12 * X ^ 6 - X ^ 7 + 4 * X ^ 8 + 4 * X ^ 9 - 4 * X ^ 11 : PowerSeries ℤ) := by
  refine ⟨recZ, ?_⟩
  have hD : (((1 - X) ^ 2 * (1 + X) ^ 2 * (1 + X ^ 2)) : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 0 - C (1 : ℤ) * X ^ 2 - C (1 : ℤ) * X ^ 4 + C (1 : ℤ) * X ^ 6 := by
    simp only [map_one, map_ofNat]; ring
  have hN : (4 + 7 * X + 4 * X ^ 2 + 5 * X ^ 3 + 5 * X ^ 5 - 12 * X ^ 6 - X ^ 7 + 4 * X ^ 8 + 4 * X ^ 9 - 4 * X ^ 11 : PowerSeries ℤ)
      = C (4 : ℤ) * X ^ 0 + C (7 : ℤ) * X ^ 1 + C (4 : ℤ) * X ^ 2 + C (5 : ℤ) * X ^ 3 + C (5 : ℤ) * X ^ 5 - C (12 : ℤ) * X ^ 6 - C (1 : ℤ) * X ^ 7 + C (4 : ℤ) * X ^ 8 + C (4 : ℤ) * X ^ 9 - C (4 : ℤ) * X ^ 11 := by
    simp only [map_one, map_ofNat]; ring
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℤ, ∀ n, z n = (a n : ℤ) := ⟨_, fun _ => rfl⟩
  have hfun : (fun n => (a n : ℤ)) = z := funext fun n => (hz n).symm
  have w0 : z 0 = 4 := (hz 0).trans v0
  have w1 : z 1 = 7 := (hz 1).trans v1
  have w2 : z 2 = 8 := (hz 2).trans v2
  have w3 : z 3 = 12 := (hz 3).trans v3
  have w4 : z 4 = 12 := (hz 4).trans v4
  have w5 : z 5 = 24 := (hz 5).trans v5
  have w6 : z 6 = 4 := (hz 6).trans v6
  have w7 : z 7 = 28 := (hz 7).trans v7
  have w8 : z 8 = 12 := (hz 8).trans v8
  have w9 : z 9 = 44 := (hz 9).trans v9
  have w10 : z 10 = 4 := (hz 10).trans v10
  have w11 : z 11 = 44 := (hz 11).trans v11
  rw [hfun, hD, hN]
  simp only [mul_add, mul_sub]
  simp only [← mul_assoc, mul_comm (PowerSeries.mk _) (C _)]
  simp only [mul_assoc]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases Nat.lt_or_ge n 12 with hn | hn
  · interval_cases n <;> simp [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11]
  · have hr := recZ n (by omega)
    rw [← hz n, ← hz (n - 2), ← hz (n - 4), ← hz (n - 6)] at hr
    have i2 : 2 ≤ n := by omega
    have i4 : 4 ≤ n := by omega
    have i6 : 6 ≤ n := by omega
    have j0 : n ≠ 0 := by omega
    have j1 : n - 1 ≠ 0 := by omega
    have j2 : n - 2 ≠ 0 := by omega
    have j3 : n - 3 ≠ 0 := by omega
    have j5 : n - 5 ≠ 0 := by omega
    have j6 : n - 6 ≠ 0 := by omega
    have j7 : n - 7 ≠ 0 := by omega
    have j8 : n - 8 ≠ 0 := by omega
    have j9 : n - 9 ≠ 0 := by omega
    have j11 : n - 11 ≠ 0 := by omega
    simp [i2, i4, i6, j0, j1, j2, j3, j5, j6, j7, j8, j9, j11]
    linarith

end OMA.P_oeis_a270082_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a270082_c2.main :=
  OMA.P_oeis_a270082_c2.main'
