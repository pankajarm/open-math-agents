import OMAStatements.S_oeis_a290528_c2
import Mathlib

/-!
Proof outline. The whole plane is described at every stage of Rule 833: from stage 3 on, the OFF
cells of stage n are exactly the cells with |x| + |y| ≤ n and x + y + n even (`P n`); stages 0 to
2 are listed separately. The diamond is written with the four linear inequalities in x + y and
x - y, and the transition is checked by cutting x + y and x - y into zones relative to n and
splitting on the parity, so that all five cells involved are determined. On the diagonal, the
cells of an odd stage are all ON and those of an even stage n are OFF exactly for |j| ≤ n/2, and
the digit sums are geometric sums. The identities are proved over the integers and then cast.
-/

namespace OMA.P_oeis_a290528_c2
open OMA.S_oeis_a290528_c2 PowerSeries

/-- The cells of the diamond |x| + |y| ≤ t on the sublattice x + y + t even. -/
def P (t x y : ℤ) : Prop :=
  (x + y ≤ t ∧ x - y ≤ t ∧ y - x ≤ t ∧ -x - y ≤ t) ∧ (x + y + t) % 2 = 0
/-- The origin. -/
def E0 (x y : ℤ) : Prop := x = 0 ∧ y = 0

lemma val (b : Bool) (p : Prop) (h : b = true ↔ p) :
    (p → b.toNat = 1) ∧ (¬p → b.toNat = 0) := by
  cases b
  · exact ⟨fun hp => by simpa using h.2 hp, fun _ => rfl⟩
  · exact ⟨fun _ => rfl, fun hp => absurd (h.1 rfl) hp⟩

lemma zonesC (x : ℤ) : x ≤ -5 ∨ x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨
    x = 3 ∨ x = 4 ∨ 5 ≤ x := by omega

lemma zonesT (t u : ℤ) : u ≤ -t-2 ∨ u = -t-1 ∨ u = -t ∨ (-t+1 ≤ u ∧ u ≤ t-1) ∨ u = t ∨
    u = t+1 ∨ t+2 ≤ u := by omega

lemma parity (u : ℤ) : u % 2 = 0 ∨ u % 2 = 1 := by omega

lemma bit833 (c n1 n2 n3 n4 : Bool) :
    Nat.testBit 833 (c.toNat + 2 * (n1.toNat + n2.toNat + n3.toNat + n4.toNat)) = true ↔
      ((c.toNat = 0 ∧ ((n1.toNat + n2.toNat + n3.toNat + n4.toNat) = 0 ∨
        (n1.toNat + n2.toNat + n3.toNat + n4.toNat) = 3)) ∨
        (n1.toNat + n2.toNat + n3.toNat + n4.toNat) = 4) := by
  cases c <;> cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> decide

set_option maxHeartbeats 8000000 in
lemma W0 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ E0 x y)
    (x y : ℤ) :
    Nat.testBit 833 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ (P 1 x y ∨ E0 x y) := by
  rw [bit833]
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
    (first | (have g : ¬ (P 1 x y ∨ E0 x y) := by unfold P E0; omega) | (have g : ¬(¬ (P 1 x y ∨ E0 x y)) := by unfold P E0; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 8000000 in
lemma W1 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ ¬ (P 1 x y ∨ E0 x y))
    (x y : ℤ) :
    Nat.testBit 833 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ (P 2 x y ∧ ¬ E0 x y) := by
  rw [bit833]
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
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold P E0; omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold P E0; omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold P E0; omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold P E0; omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold P E0; omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold P E0; omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold P E0; omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold P E0; omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold P E0; omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold P E0; omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : ¬ (P 2 x y ∧ ¬ E0 x y) := by unfold P E0; omega) | (have g : ¬(¬ (P 2 x y ∧ ¬ E0 x y)) := by unfold P E0; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 8000000 in
lemma W2 (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ ¬ (P 2 x y ∧ ¬ E0 x y))
    (x y : ℤ) :
    Nat.testBit 833 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ P 3 x y := by
  rw [bit833]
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
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold P E0; omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold P E0; omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold P E0; omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold P E0; omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold P E0; omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold P E0; omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold P E0; omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold P E0; omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold P E0; omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold P E0; omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : ¬ P 3 x y := by unfold P; omega) | (have g : ¬(¬ P 3 x y) := by unfold P; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

set_option maxHeartbeats 8000000 in
lemma W (t : ℤ) (ht : 3 ≤ t) (s : ℤ → ℤ → Bool) (hs : ∀ x y, s x y = true ↔ ¬ P t x y)
    (x y : ℤ) :
    Nat.testBit 833 ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat)) = true ↔ ¬ P (t + 1) x y := by
  rw [bit833]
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
  rcases zonesT t (x + y) with hu | hu | hu | hu | hu | hu | hu <;>
  rcases zonesT t (x - y) with hv | hv | hv | hv | hv | hv | hv <;>
  rcases parity (x + y + t) with hp | hp <;>
  (
    (first | (have e0 : c0 = 1 := h0.1 (by clear h0 h1 h2 h3 h4; unfold P; omega)) | (have e0 : c0 = 0 := h0.2 (by clear h0 h1 h2 h3 h4; unfold P; omega)))
    (first | (have e1 : c1 = 1 := h1.1 (by clear h0 h1 h2 h3 h4; unfold P; omega)) | (have e1 : c1 = 0 := h1.2 (by clear h0 h1 h2 h3 h4; unfold P; omega)))
    (first | (have e2 : c2 = 1 := h2.1 (by clear h0 h1 h2 h3 h4; unfold P; omega)) | (have e2 : c2 = 0 := h2.2 (by clear h0 h1 h2 h3 h4; unfold P; omega)))
    (first | (have e3 : c3 = 1 := h3.1 (by clear h0 h1 h2 h3 h4; unfold P; omega)) | (have e3 : c3 = 0 := h3.2 (by clear h0 h1 h2 h3 h4; unfold P; omega)))
    (first | (have e4 : c4 = 1 := h4.1 (by clear h0 h1 h2 h3 h4; unfold P; omega)) | (have e4 : c4 = 0 := h4.2 (by clear h0 h1 h2 h3 h4; unfold P; omega)))
    clear h0 h1 h2 h3 h4
    (first | (have g : ¬ P (t + 1) x y := by unfold P; omega) | (have g : ¬ ¬ P (t + 1) x y := by unfold P; omega))
    subst e0 e1 e2 e3 e4
    simp [g])

lemma step_eq (t : ℕ) (x y : ℤ) : cell 833 (t + 1) x y =
    Nat.testBit 833 ((cell 833 t x y).toNat + 2 * ((cell 833 t (x-1) y).toNat +
      (cell 833 t (x+1) y).toNat + (cell 833 t x (y-1)).toNat + (cell 833 t x (y+1)).toNat)) := by
  show Nat.testBit 833 _ = Nat.testBit 833 _
  congr 1
  omega

lemma st0 (x y : ℤ) : cell 833 0 x y = true ↔ E0 x y := by simp [cell, E0]
lemma st1 (x y : ℤ) : cell 833 1 x y = true ↔ ¬ (P 1 x y ∨ E0 x y) := by
  rw [step_eq]; exact W0 _ st0 x y
lemma st2 (x y : ℤ) : cell 833 2 x y = true ↔ ¬ (P 2 x y ∧ ¬ E0 x y) := by
  rw [step_eq]; exact W1 _ st1 x y
lemma st3 (x y : ℤ) : cell 833 3 x y = true ↔ ¬ P 3 x y := by rw [step_eq]; exact W2 _ st2 x y

/-- From stage 3 on the OFF cells are the cells of the diamond of radius n on the sublattice
x + y + n even. -/
lemma st_ge (n : ℕ) (hn : 3 ≤ n) : ∀ x y : ℤ, cell 833 n x y = true ↔ ¬ P (n : ℤ) x y := by
  induction n, hn using Nat.le_induction with
  | base => intro x y; exact_mod_cast st3 x y
  | succ n hn ih =>
    intro x y
    rw [step_eq]
    have := W n (by exact_mod_cast hn) _ ih x y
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
    (h : ∀ j : ℤ, cell 833 n j j = true ↔ (-1 ≤ j ∧ j ≤ 1)) :
    ∑ i ∈ Finset.range (n + 1), ((cell 833 n ((i : ℤ) - n) ((i : ℤ) - n)).toNat : ℤ) * B ^ (n - i)
      = B + 1 := by
  rw [refl_sum (fun j => ((cell 833 n j j).toNat : ℤ)) B n]
  have key : ∀ m : ℕ, ((cell 833 n (-(m : ℤ)) (-(m : ℤ))).toNat : ℤ) * B ^ m =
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
    (h : ∀ j : ℤ, cell 833 n j j = true ↔ ¬ (-1 ≤ j ∧ j ≤ 1)) :
    (∑ i ∈ Finset.range (n + 1), ((cell 833 n ((i : ℤ) - n) ((i : ℤ) - n)).toNat : ℤ) * B ^ (n - i))
      * (B - 1) = B ^ (n + 1) - B ^ 2 := by
  rw [refl_sum (fun j => ((cell 833 n j j).toNat : ℤ)) B n]
  have key : ∀ m : ℕ, ((cell 833 n (-(m : ℤ)) (-(m : ℤ))).toNat : ℤ) * B ^ m =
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

lemma co_zero (B : ℤ) (n : ℕ) (h : ∀ j : ℤ, cell 833 n j j = true ↔ j = 0) :
    ∑ i ∈ Finset.range (n + 1), ((cell 833 n ((i : ℤ) - n) ((i : ℤ) - n)).toNat : ℤ) * B ^ (n - i)
      = 1 := by
  rw [refl_sum (fun j => ((cell 833 n j j).toNat : ℤ)) B n]
  have key : ∀ m : ℕ, ((cell 833 n (-(m : ℤ)) (-(m : ℤ))).toNat : ℤ) * B ^ m =
      if m = 0 then 1 else 0 := by
    intro m
    rw [toNat_ite _ _ (h _)]
    by_cases hm : m = 0
    · subst hm; simp
    · rw [if_neg (by omega), if_neg hm]; ring
  simp only [key]
  simp

lemma oc_low (B : ℤ) (n : ℕ) (hn : 1 ≤ n)
    (h : ∀ j : ℤ, cell 833 n j j = true ↔ (-1 ≤ j ∧ j ≤ 1)) :
    ∑ i ∈ Finset.range (n + 1), ((cell 833 n (i : ℤ) (i : ℤ)).toNat : ℤ) * B ^ (n - i)
      = B ^ n + B ^ (n - 1) := by
  have key : ∀ m : ℕ, ((cell 833 n (m : ℤ) (m : ℤ)).toNat : ℤ) * B ^ (n - m) =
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
    (h : ∀ j : ℤ, cell 833 n j j = true ↔ ¬ (-1 ≤ j ∧ j ≤ 1)) :
    (∑ i ∈ Finset.range (n + 1), ((cell 833 n (i : ℤ) (i : ℤ)).toNat : ℤ) * B ^ (n - i))
      * (B - 1) = B ^ (n - 1) - 1 := by
  have key : ∀ m : ℕ, ((cell 833 n (m : ℤ) (m : ℤ)).toNat : ℤ) * B ^ (n - m) =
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

lemma oc_zero (B : ℤ) (n : ℕ) (h : ∀ j : ℤ, cell 833 n j j = true ↔ j = 0) :
    ∑ i ∈ Finset.range (n + 1), ((cell 833 n (i : ℤ) (i : ℤ)).toNat : ℤ) * B ^ (n - i)
      = B ^ n := by
  have key : ∀ m : ℕ, ((cell 833 n (m : ℤ) (m : ℤ)).toNat : ℤ) * B ^ (n - m) =
      if m = 0 then B ^ n else 0 := by
    intro m
    rw [toNat_ite _ _ (h _)]
    by_cases hm : m = 0
    · subst hm; simp
    · rw [if_neg (by omega), if_neg hm]; ring
  simp only [key]
  simp

lemma co_nz (B : ℤ) (n : ℕ) (h : ∀ j : ℤ, cell 833 n j j = true ↔ ¬ j = 0) :
    (∑ i ∈ Finset.range (n + 1), ((cell 833 n ((i : ℤ) - n) ((i : ℤ) - n)).toNat : ℤ) * B ^ (n - i))
      * (B - 1) = B ^ (n + 1) - B := by
  rw [refl_sum (fun j => ((cell 833 n j j).toNat : ℤ)) B n]
  have key : ∀ m : ℕ, ((cell 833 n (-(m : ℤ)) (-(m : ℤ))).toNat : ℤ) * B ^ m =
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

lemma oc_nz (B : ℤ) (n : ℕ) (h : ∀ j : ℤ, cell 833 n j j = true ↔ ¬ j = 0) :
    (∑ i ∈ Finset.range (n + 1), ((cell 833 n (i : ℤ) (i : ℤ)).toNat : ℤ) * B ^ (n - i))
      * (B - 1) = B ^ n - 1 := by
  have key : ∀ m : ℕ, ((cell 833 n (m : ℤ) (m : ℤ)).toNat : ℤ) * B ^ (n - m) =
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

/-- Corner to origin: the ON cells of the diagonal are those farther than m from the origin. -/
lemma co_out (B : ℤ) (n m : ℕ) (hm : m ≤ n)
    (h : ∀ j : ℤ, cell 833 n j j = true ↔ ¬ (-(m : ℤ) ≤ j ∧ j ≤ m)) :
    (∑ i ∈ Finset.range (n + 1), ((cell 833 n ((i : ℤ) - n) ((i : ℤ) - n)).toNat : ℤ) * B ^ (n - i))
      * (B - 1) = B ^ (n + 1) - B ^ (m + 1) := by
  rw [refl_sum (fun j => ((cell 833 n j j).toNat : ℤ)) B n]
  have key : ∀ d : ℕ, ((cell 833 n (-(d : ℤ)) (-(d : ℤ))).toNat : ℤ) * B ^ d =
      if m + 1 ≤ d then B ^ d else 0 := by
    intro d
    rw [toNat_ite _ _ (h _)]
    by_cases hd : m + 1 ≤ d
    · rw [if_pos (by omega), if_pos hd]; ring
    · rw [if_neg (by omega), if_neg hd]; ring
  simp only [key]
  rw [← Finset.sum_filter]
  have e : (Finset.range (n + 1)).filter (fun d => m + 1 ≤ d) = Finset.Ico (m + 1) (n + 1) := by
    ext d; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [e, geom_sum_Ico_mul B (by omega)]

/-- Origin to corner: the ON cells of the diagonal are those farther than m from the origin. -/
lemma oc_out (B : ℤ) (n m : ℕ) (hm : m ≤ n)
    (h : ∀ j : ℤ, cell 833 n j j = true ↔ ¬ (-(m : ℤ) ≤ j ∧ j ≤ m)) :
    (∑ i ∈ Finset.range (n + 1), ((cell 833 n (i : ℤ) (i : ℤ)).toNat : ℤ) * B ^ (n - i))
      * (B - 1) = B ^ (n - m) - 1 := by
  have key : ∀ d : ℕ, ((cell 833 n (d : ℤ) (d : ℤ)).toNat : ℤ) * B ^ (n - d) =
      if m + 1 ≤ d then B ^ (n - d) else 0 := by
    intro d
    rw [toNat_ite _ _ (h _)]
    by_cases hd : m + 1 ≤ d
    · rw [if_pos (by omega), if_pos hd]; ring
    · rw [if_neg (by omega), if_neg hd]; ring
  simp only [key]
  rw [← Finset.sum_filter]
  have e : (Finset.range (n + 1)).filter (fun d => m + 1 ≤ d) = Finset.Ico (m + 1) (n + 1) := by
    ext d; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [e, Finset.sum_Ico_eq_sum_range]
  have e2 : n + 1 - (m + 1) = n - m := by omega
  rw [e2]
  have e3 : ∀ i ∈ Finset.range (n - m), B ^ (n - (m + 1 + i)) = B ^ (n - m - 1 - i) := by
    intro i hi
    have := Finset.mem_range.1 hi
    congr 1
    omega
  rw [Finset.sum_congr rfl e3]
  rw [Finset.sum_range_reflect (fun d => B ^ d) (n - m), geom_sum_mul]

lemma all_sum (B : ℤ) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), B ^ (n - i)) * (B - 1) = B ^ (n + 1) - 1 := by
  have h := Finset.sum_range_reflect (fun d => B ^ d) (n + 1)
  simp only [Nat.add_sub_cancel] at h
  rw [h, geom_sum_mul]

/-- Corner to origin: every cell of the diagonal ON. -/
lemma co_all (B : ℤ) (n : ℕ) (h : ∀ j : ℤ, cell 833 n j j = true) :
    (∑ i ∈ Finset.range (n + 1), ((cell 833 n ((i : ℤ) - n) ((i : ℤ) - n)).toNat : ℤ) * B ^ (n - i))
      * (B - 1) = B ^ (n + 1) - 1 := by
  simp only [h, Bool.toNat_true, Nat.cast_one, one_mul]
  exact all_sum B n

/-- Origin to corner: every cell of the diagonal ON. -/
lemma oc_all (B : ℤ) (n : ℕ) (h : ∀ j : ℤ, cell 833 n j j = true) :
    (∑ i ∈ Finset.range (n + 1), ((cell 833 n (i : ℤ) (i : ℤ)).toNat : ℤ) * B ^ (n - i))
      * (B - 1) = B ^ (n + 1) - 1 := by
  simp only [h, Bool.toNat_true, Nat.cast_one, one_mul]
  exact all_sum B n

/-! The diagonal of each stage. -/

lemma dg0 (j : ℤ) : cell 833 0 j j = true ↔ j = 0 := (st0 j j).trans (by unfold E0; omega)
lemma dg1 (j : ℤ) : cell 833 1 j j = true ↔ ¬ j = 0 := (st1 j j).trans (by unfold P E0; omega)
lemma dg2 (j : ℤ) : cell 833 2 j j = true ↔ ¬ (j = 1 ∨ j = -1) :=
  (st2 j j).trans (by unfold P E0; omega)
lemma dgO (m : ℕ) (hm : 1 ≤ m) (j : ℤ) : cell 833 (2 * m + 1) j j = true :=
  (st_ge (2 * m + 1) (by omega) j j).2 (by unfold P; push_cast; omega)
lemma dgE (m : ℕ) (hm : 2 ≤ m) (j : ℤ) :
    cell 833 (2 * m) j j = true ↔ ¬ (-(m : ℤ) ≤ j ∧ j ≤ m) :=
  (st_ge (2 * m) (by omega) j j).trans (by unfold P; push_cast; omega)

lemma aZ (n : ℕ) : a n =
    ∑ i ∈ Finset.range (n + 1), ((cell 833 n (i : ℤ) (i : ℤ)).toNat : ℤ) * (2 : ℤ) ^ (n - i) := by
  unfold a
  refine Finset.sum_congr rfl fun k _ => ?_
  cases cell 833 n (k : ℤ) (k : ℤ) <;> simp

lemma zE (m : ℕ) (hm : 2 ≤ m) : a (2 * m) * (2 - 1) = 2 ^ m - 1 := by
  rw [aZ]
  have h := oc_out 2 (2 * m) m (by omega) (dgE m hm)
  have e : 2 * m - m = m := by omega
  rw [e] at h
  exact h
lemma zO (m : ℕ) (hm : 1 ≤ m) : a (2 * m + 1) * (2 - 1) = 2 ^ (2 * m + 1 + 1) - 1 := by
  rw [aZ]; exact oc_all 2 (2 * m + 1) (dgO m hm)
lemma v0 : a 0 = 1 := by rw [aZ]; exact (oc_zero 2 0 dg0).trans (by norm_num)
lemma v1 : a 1 = 1 := by
  have h : a 1 * (2 - 1) = 2 ^ 1 - 1 := by rw [aZ]; exact oc_nz 2 1 dg1
  generalize a 1 = A at h ⊢
  norm_num at h
  omega
lemma v2 : a 2 = 5 := by
  rw [aZ]
  simp [Finset.sum_range_succ, fun j : ℤ => toNat_ite _ _ (dg2 j)]
lemma v4 : a 4 = 3 := by
  have h := zE 2 (by norm_num)
  rw [show 2 * 2 = 4 from rfl] at h
  generalize a 4 = A at h ⊢
  norm_num at h
  omega
lemma v6 : a 6 = 7 := by
  have h := zE 3 (by norm_num)
  rw [show 2 * 3 = 6 from rfl] at h
  generalize a 6 = A at h ⊢
  norm_num at h
  omega
lemma v3 : a 3 = 15 := by
  have h := zO 1 (by norm_num)
  rw [show 2 * 1 + 1 = 3 from rfl] at h
  generalize a 3 = A at h ⊢
  norm_num at h
  omega
lemma v5 : a 5 = 63 := by
  have h := zO 2 (by norm_num)
  rw [show 2 * 2 + 1 = 5 from rfl] at h
  generalize a 5 = A at h ⊢
  norm_num at h
  omega
lemma v7 : a 7 = 255 := by
  have h := zO 3 (by norm_num)
  rw [show 2 * 3 + 1 = 7 from rfl] at h
  generalize a 7 = A at h ⊢
  norm_num at h
  omega

lemma recZ : ∀ n : ℕ, 7 < n →
    a n = a (n - 1) + 6 * a (n - 2) - 6 * a (n - 3) - 8 * a (n - 4) + 8 * a (n - 5) := by
  intro n hn
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * (j + 4) := ⟨n / 2 - 4, by omega⟩
    have e1 : 2 * (j + 4) - 1 = 2 * (j + 3) + 1 := by omega
    have e2 : 2 * (j + 4) - 2 = 2 * (j + 3) := by omega
    have e3 : 2 * (j + 4) - 3 = 2 * (j + 2) + 1 := by omega
    have e4 : 2 * (j + 4) - 4 = 2 * (j + 2) := by omega
    have e5 : 2 * (j + 4) - 5 = 2 * (j + 1) + 1 := by omega
    rw [e1, e2, e3, e4, e5]
    have h0 := zE (j + 4) (by omega)
    have h1 := zO (j + 3) (by omega)
    have h2 := zE (j + 3) (by omega)
    have h3 := zO (j + 2) (by omega)
    have h4 := zE (j + 2) (by omega)
    have h5 := zO (j + 1) (by omega)
    generalize a (2 * (j + 4)) = A0 at h0 ⊢
    generalize a (2 * (j + 3) + 1) = A1 at h1 ⊢
    generalize a (2 * (j + 3)) = A2 at h2 ⊢
    generalize a (2 * (j + 2) + 1) = A3 at h3 ⊢
    generalize a (2 * (j + 2)) = A4 at h4 ⊢
    generalize a (2 * (j + 1) + 1) = A5 at h5 ⊢
    ring_nf at h0 h1 h2 h3 h4 h5
    linarith
  · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * (j + 4) + 1 := ⟨n / 2 - 4, by omega⟩
    have e1 : 2 * (j + 4) + 1 - 1 = 2 * (j + 4) := by omega
    have e2 : 2 * (j + 4) + 1 - 2 = 2 * (j + 3) + 1 := by omega
    have e3 : 2 * (j + 4) + 1 - 3 = 2 * (j + 3) := by omega
    have e4 : 2 * (j + 4) + 1 - 4 = 2 * (j + 2) + 1 := by omega
    have e5 : 2 * (j + 4) + 1 - 5 = 2 * (j + 2) := by omega
    rw [e1, e2, e3, e4, e5]
    have h0 := zO (j + 4) (by omega)
    have h1 := zE (j + 4) (by omega)
    have h2 := zO (j + 3) (by omega)
    have h3 := zE (j + 3) (by omega)
    have h4 := zO (j + 2) (by omega)
    have h5 := zE (j + 2) (by omega)
    generalize a (2 * (j + 4) + 1) = A0 at h0 ⊢
    generalize a (2 * (j + 4)) = A1 at h1 ⊢
    generalize a (2 * (j + 3) + 1) = A2 at h2 ⊢
    generalize a (2 * (j + 3)) = A3 at h3 ⊢
    generalize a (2 * (j + 2) + 1) = A4 at h4 ⊢
    generalize a (2 * (j + 2)) = A5 at h5 ⊢
    ring_nf at h0 h1 h2 h3 h4 h5
    linarith

lemma recF : ∀ n : ℕ, 7 < n →
    (a n : ℚ) = a (n - 1) + 6 * a (n - 2) - 6 * a (n - 3) - 8 * a (n - 4) + 8 * a (n - 5) := by
  intro n hn
  exact_mod_cast recZ n hn

lemma evenF : ∀ n : ℕ, 2 < n → Even n → (a n : ℚ) = 2 ^ (n / 2) - 1 := by
  intro n hn h2
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by have := Nat.even_iff.1 h2; omega⟩
  have e : 2 * m / 2 = m := by omega
  rw [e]
  have h := zE m (by omega)
  have hq : ((a (2 * m) : ℤ) : ℚ) * (2 - 1) = 2 ^ m - 1 := by exact_mod_cast h
  linarith

lemma oddF : ∀ n : ℕ, 2 < n → Odd n → (a n : ℚ) = 2 ^ (n + 1) - 1 := by
  intro n hn h2
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by have := Nat.odd_iff.1 h2; omega⟩
  have h := zO m (by omega)
  have hq : ((a (2 * m + 1) : ℤ) : ℚ) * (2 - 1) = 2 ^ (2 * m + 1 + 1) - 1 := by exact_mod_cast h
  linarith

theorem main' :
    (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2) : PowerSeries ℚ) = 1 - 2 * X ^ 2 + 10 * X ^ 3 - 28 * X ^ 4 + 48 * X ^ 6 - 32 * X ^ 7) ∧
    (∀ n : ℕ, 2 < n → Even n → (a n : ℚ) = 2 ^ (n / 2) - 1) ∧
    (∀ n : ℕ, 2 < n → Odd n → (a n : ℚ) = 2 ^ (n + 1) - 1) ∧
    (∀ n : ℕ, 7 < n → (a n : ℚ) = a (n - 1) + 6 * a (n - 2) - 6 * a (n - 3) - 8 * a (n - 4) + 8 * a (n - 5)) := by
  refine ⟨?_, evenF, oddF, recF⟩
  have hD : ((1 - X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2) : PowerSeries ℚ)
      = C (1 : ℚ) * X ^ 0 - C (1 : ℚ) * X ^ 1 - C (6 : ℚ) * X ^ 2 + C (6 : ℚ) * X ^ 3 + C (8 : ℚ) * X ^ 4 - C (8 : ℚ) * X ^ 5 := by
    simp only [map_one, map_ofNat]; ring
  have hN : (1 - 2 * X ^ 2 + 10 * X ^ 3 - 28 * X ^ 4 + 48 * X ^ 6 - 32 * X ^ 7 : PowerSeries ℚ)
      = C (1 : ℚ) * X ^ 0 - C (2 : ℚ) * X ^ 2 + C (10 : ℚ) * X ^ 3 - C (28 : ℚ) * X ^ 4 + C (48 : ℚ) * X ^ 6 - C (32 : ℚ) * X ^ 7 := by
    simp only [map_one, map_ofNat]; ring
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℚ, ∀ n, z n = (a n : ℚ) := ⟨_, fun _ => rfl⟩
  have hfun : (fun n => (a n : ℚ)) = z := funext fun n => (hz n).symm
  have w0 : z 0 = 1 := by rw [hz, v0]; norm_num
  have w1 : z 1 = 1 := by rw [hz, v1]; norm_num
  have w2 : z 2 = 5 := by rw [hz, v2]; norm_num
  have w3 : z 3 = 15 := by rw [hz, v3]; norm_num
  have w4 : z 4 = 3 := by rw [hz, v4]; norm_num
  have w5 : z 5 = 63 := by rw [hz, v5]; norm_num
  have w6 : z 6 = 7 := by rw [hz, v6]; norm_num
  have w7 : z 7 = 255 := by rw [hz, v7]; norm_num
  rw [hfun, hD, hN]
  simp only [mul_add, mul_sub]
  simp only [← mul_assoc, mul_comm (PowerSeries.mk _) (C _)]
  simp only [mul_assoc]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases Nat.lt_or_ge n 8 with hn | hn
  · interval_cases n <;> simp [w0, w1, w2, w3, w4, w5, w6, w7] <;> norm_num
  · have hr := recF n (by omega)
    rw [← hz n, ← hz (n - 1), ← hz (n - 2), ← hz (n - 3), ← hz (n - 4), ← hz (n - 5)] at hr
    have i1 : 1 ≤ n := by omega
    have i2 : 2 ≤ n := by omega
    have i3 : 3 ≤ n := by omega
    have i4 : 4 ≤ n := by omega
    have i5 : 5 ≤ n := by omega
    have j0 : n ≠ 0 := by omega
    have j2 : n - 2 ≠ 0 := by omega
    have j3 : n - 3 ≠ 0 := by omega
    have j4 : n - 4 ≠ 0 := by omega
    have j6 : n - 6 ≠ 0 := by omega
    have j7 : n - 7 ≠ 0 := by omega
    simp [i1, i2, i3, i4, i5, j0, j2, j3, j4, j6, j7]
    linarith

end OMA.P_oeis_a290528_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a290528_c2.main :=
  OMA.P_oeis_a290528_c2.main'
