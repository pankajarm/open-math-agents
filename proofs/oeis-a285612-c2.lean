import OMAStatements.S_oeis_a285612_c2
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
determined. On the diagonal the ON
cells of stage n are those with 1 ≤ |j| ≤ n / 2, so a(n) is a geometric sum.
-/

namespace OMA.P_oeis_a285612_c2
open OMA.S_oeis_a285612_c2 PowerSeries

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
      (state t (x+1) y).toNat + (state t x (y-1)).toNat + (state t x (y+1)).toNat)) := rfl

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


/-! The diagonal of each stage. -/

lemma dg0 (j : ℤ) : state 0 j j = true ↔ j = 0 := (st0 j j).trans (by unfold E0; omega)
lemma dg1 (j : ℤ) : state 1 j j = true ↔ j = 0 := (st1 j j).trans (by unfold Pl dd; omega)
/-- From stage 2 on the ON cells of the diagonal are those with 1 ≤ |j| ≤ n / 2. -/
lemma dgG (n : ℕ) (hn : 2 ≤ n) (j : ℤ) :
    state n j j = true ↔ (-((n / 2 : ℕ) : ℤ) ≤ j ∧ j ≤ ((n / 2 : ℕ) : ℤ) ∧ ¬ j = 0) :=
  (st_ge n hn j j).trans (by
    rcases mod4 (n : ℤ) with hm | hm | hm | hm
    · rw [Pr0 _ _ _ hm]; unfold P0 dd; omega
    · rw [Pr1 _ _ _ hm]; unfold P1 dd; omega
    · rw [Pr2 _ _ _ hm]; unfold P2 dd; omega
    · rw [Pr3 _ _ _ hm]; unfold P3 dd; omega)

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

lemma co_band (B : ℤ) (n m : ℕ) (hm : m ≤ n)
    (h : ∀ j : ℤ, state n j j = true ↔ (-(m : ℤ) ≤ j ∧ j ≤ m ∧ ¬ j = 0)) :
    (∑ i ∈ Finset.range (n + 1), ((state n ((i : ℤ) - n) ((i : ℤ) - n)).toNat : ℤ) * B ^ (n - i))
      * (B - 1) = B ^ (m + 1) - B := by
  rw [refl_sum (fun j => ((state n j j).toNat : ℤ)) B n]
  have key : ∀ d : ℕ, ((state n (-(d : ℤ)) (-(d : ℤ))).toNat : ℤ) * B ^ d =
      if 1 ≤ d ∧ d ≤ m then B ^ d else 0 := by
    intro d
    rw [toNat_ite _ _ (h _)]
    by_cases hd : 1 ≤ d ∧ d ≤ m
    · rw [if_pos (by omega), if_pos hd]; ring
    · rw [if_neg (by omega), if_neg hd]; ring
  simp only [key]
  rw [← Finset.sum_filter]
  have e : (Finset.range (n + 1)).filter (fun d => 1 ≤ d ∧ d ≤ m) = Finset.Ico 1 (m + 1) := by
    ext d; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [e, geom_sum_Ico_mul B (by omega), pow_one]

lemma aZ (n : ℕ) : a n =
    ∑ i ∈ Finset.range (n + 1), ((state n ((i : ℤ) - n) ((i : ℤ) - n)).toNat : ℤ) * (10 : ℤ) ^ (n - i) := rfl

lemma zG (n : ℕ) (hn : 2 ≤ n) : a n * 9 = 10 ^ (n / 2 + 1) - 10 := by
  rw [aZ]
  have h := co_band 10 n (n / 2) (by omega) (dgG n hn)
  linarith
lemma zE (k : ℕ) (hk : 1 ≤ k) : a (2 * k) * 9 = 10 ^ (k + 1) - 10 := by
  have h := zG (2 * k) (by omega)
  have e : 2 * k / 2 = k := by omega
  rw [e] at h
  exact h
lemma zO (k : ℕ) (hk : 1 ≤ k) : a (2 * k + 1) * 9 = 10 ^ (k + 1) - 10 := by
  have h := zG (2 * k + 1) (by omega)
  have e : (2 * k + 1) / 2 = k := by omega
  rw [e] at h
  exact h
lemma v0 : a 0 = 1 := by rw [aZ]; exact co_zero 10 0 dg0
lemma v1 : a 1 = 1 := by rw [aZ]; exact co_zero 10 1 dg1
lemma v2 : a 2 = 10 := by
  have h := zE 1 (by norm_num)
  rw [show 2 * 1 = 2 from rfl] at h
  generalize a 2 = A at h ⊢
  norm_num at h
  omega
lemma v4 : a 4 = 110 := by
  have h := zE 2 (by norm_num)
  rw [show 2 * 2 = 4 from rfl] at h
  generalize a 4 = A at h ⊢
  norm_num at h
  omega
lemma v3 : a 3 = 10 := by
  have h := zO 1 (by norm_num)
  rw [show 2 * 1 + 1 = 3 from rfl] at h
  generalize a 3 = A at h ⊢
  norm_num at h
  omega

lemma recZ : ∀ n : ℕ, 4 < n → a n = a (n - 1) + 10 * a (n - 2) - 10 * a (n - 3) := by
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
    ring_nf at h0 h1 h2 h3 ⊢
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
    ring_nf at h0 h1 h2 h3 ⊢
    linarith

lemma evenF : ∀ n : ℕ, 1 < n → n % 2 = 0 → (a n : ℚ) = 10 * (10 ^ (n / 2) - 1) / 9 := by
  intro n hn h2
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
  have e : 2 * k / 2 = k := by omega
  rw [e]
  have h : ((a (2 * k) : ℤ) : ℚ) * 9 = 10 ^ (k + 1) - 10 := by exact_mod_cast zE k (by omega)
  rw [eq_div_iff (by norm_num)]
  rw [pow_succ] at h
  linarith

lemma oddF : ∀ n : ℕ, 1 < n → n % 2 = 1 → (a n : ℚ) = (10 ^ ((n + 1) / 2) - 10) / 9 := by
  intro n hn h2
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  have e : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [e]
  have h : ((a (2 * k + 1) : ℤ) : ℚ) * 9 = 10 ^ (k + 1) - 10 := by exact_mod_cast zO k (by omega)
  rw [eq_div_iff (by norm_num)]
  linarith

theorem main' :
    (PowerSeries.mk a * ((1 - X) * (1 - 10 * X ^ 2)) =
      (1 - X ^ 2 + 10 * X ^ 4 : PowerSeries ℤ)) ∧
    (∀ n : ℕ, 1 < n → n % 2 = 0 → (a n : ℚ) = 10 * (10 ^ (n / 2) - 1) / 9) ∧
    (∀ n : ℕ, 1 < n → n % 2 = 1 → (a n : ℚ) = (10 ^ ((n + 1) / 2) - 10) / 9) ∧
    (∀ n : ℕ, 4 < n → a n = a (n - 1) + 10 * a (n - 2) - 10 * a (n - 3)) := by
  refine ⟨?_, evenF, oddF, recZ⟩
  have hD : (((1 - X) * (1 - 10 * X ^ 2)) : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 0 - C (1 : ℤ) * X ^ 1 - C (10 : ℤ) * X ^ 2 + C (10 : ℤ) * X ^ 3 := by
    simp only [map_one, map_ofNat]; ring
  have hN : (1 - X ^ 2 + 10 * X ^ 4 : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 0 - C (1 : ℤ) * X ^ 2 + C (10 : ℤ) * X ^ 4 := by
    simp only [map_one, map_ofNat]; ring
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℤ, ∀ n, z n = a n := ⟨_, fun _ => rfl⟩
  have hfun : a = z := funext fun n => (hz n).symm
  have w0 : z 0 = 1 := (hz 0).trans v0
  have w1 : z 1 = 1 := (hz 1).trans v1
  have w2 : z 2 = 10 := (hz 2).trans v2
  have w3 : z 3 = 10 := (hz 3).trans v3
  have w4 : z 4 = 110 := (hz 4).trans v4
  rw [hfun, hD, hN]
  simp only [mul_add, mul_sub]
  simp only [← mul_assoc, mul_comm (PowerSeries.mk _) (C _)]
  simp only [mul_assoc]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases Nat.lt_or_ge n 5 with hn | hn
  · interval_cases n <;> simp [w0, w1, w2, w3, w4]
  · have hr := recZ n (by omega)
    rw [← hz n, ← hz (n - 1), ← hz (n - 2), ← hz (n - 3)] at hr
    have i1 : 1 ≤ n := by omega
    have i2 : 2 ≤ n := by omega
    have i3 : 3 ≤ n := by omega
    have j0 : n ≠ 0 := by omega
    have j2 : n - 2 ≠ 0 := by omega
    have j4 : n - 4 ≠ 0 := by omega
    simp [i1, i2, i3, j0, j2, j4]
    linarith

end OMA.P_oeis_a285612_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a285612_c2.main :=
  OMA.P_oeis_a285612_c2.main'
