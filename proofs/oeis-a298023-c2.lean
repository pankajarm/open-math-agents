import OMAStatements.S_oeis_a298023_c2
import Mathlib

/-!
Proof outline. The ball of radius n is described in closed form for every n ≥ 4: in each band j
the squares, the up-triangles and the down-triangles of the ball are intervals of i whose ends
are linear in n and j, so each kind fills a hexagon (`P`). The balls of radius 0 to 3 are listed
(`Q0` to `Q3`), and `stepP` shows that the closed form of radius n + 1 is the closed form of
radius n together with its neighbors (adjacency is symmetric, `nb_symm`), which gives `mem_ball`
by induction. For the count the ball is cut into fibers over (kind, band) (`cardBall`, `fib`);
the bands above and below band 0 form six families whose lengths are 2n - 5k - c for
k = 0, 1, ... (`gSp` to `gDm`), plus the three bands 0. Three steps later each family has one
more band and every band is six longer, so the ball grows by 14n + 28 (`step3`). The recurrence
for n > 8 follows from `step3`, and the generating function from the recurrence and the first
nine values.
-/

namespace OMA.P_oeis_a298023_c2
open OMA.S_oeis_a298023_c2 PowerSeries

/-- The closed form of the ball of radius n, for n ≥ 4: in each band the faces of one kind form
an interval, and the three kinds fill three hexagons. -/
def P (n : ℕ) : Face → Prop
  | .square j i => 3 * j - 1 ≤ n ∧ 1 - 3 * j ≤ n ∧ 2 * j - 1 - n ≤ i ∧ 1 - 3 * j - n ≤ i ∧
      i ≤ n - 3 * j + 1 ∧ i ≤ n - 1 + 2 * j
  | .up j i => 3 * j ≤ n ∧ -3 * j ≤ n ∧ 2 * j - n ≤ i ∧ -3 * j - n ≤ i ∧ 2 - n ≤ i ∧
      i ≤ n - 3 * j ∧ i ≤ n + 2 * j ∧ i ≤ n - 2
  | .down j i => 3 * j + 1 ≤ n ∧ -3 * j - 1 ≤ n ∧ 2 * j - n ≤ i ∧ -3 * j - 1 - n ≤ i ∧ 2 - n ≤ i ∧
      i ≤ n - 3 * j - 1 ∧ i ≤ n + 2 * j ∧ i ≤ n - j - 3

/-- The balls of radius 0, 1, 2, 3, listed band by band. -/
def Q0 : Face → Prop
  | .square _ _ => False
  | .up j i => j = 0 ∧ i = 0
  | .down _ _ => False
def Q1 : Face → Prop
  | .square j i => j = 0 ∧ i = 0
  | .up j i => j = 0 ∧ i = 0
  | .down j i => j = 0 ∧ -1 ≤ i ∧ i ≤ 0
def Q2 : Face → Prop
  | .square j i => (j = 0 ∧ -1 ≤ i ∧ i ≤ 1) ∨ (j = 1 ∧ -1 ≤ i ∧ i ≤ 0)
  | .up j i => j = 0 ∧ -1 ≤ i ∧ i ≤ 1
  | .down j i => (j = -1 ∧ i = 0) ∨ (j = 0 ∧ -1 ≤ i ∧ i ≤ 0)
def Q3 : Face → Prop
  | .square j i => (j = 0 ∧ -2 ≤ i ∧ i ≤ 2) ∨ (j = 1 ∧ -2 ≤ i ∧ i ≤ 1)
  | .up j i => (j = -1 ∧ 0 ≤ i ∧ i ≤ 1) ∨ (j = 0 ∧ -1 ≤ i ∧ i ≤ 1) ∨ (j = 1 ∧ -1 ≤ i ∧ i ≤ 0)
  | .down j i => (j = -1 ∧ -1 ≤ i ∧ i ≤ 1) ∨ (j = 0 ∧ -2 ≤ i ∧ i ≤ 1)

/-- Adjacency is symmetric. -/
lemma nb_symm (f g : Face) : g ∈ neighbors f ↔ f ∈ neighbors g := by
  cases f <;> cases g <;>
    simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Face.square.injEq,
      Face.up.injEq, Face.down.injEq, reduceCtorEq, or_false, false_or, or_self] <;> omega

lemma mem_succ (n : ℕ) (f : Face) :
    f ∈ ball (n + 1) ↔ f ∈ ball n ∨ ∃ g ∈ neighbors f, g ∈ ball n := by
  show f ∈ ball n ∪ (ball n).biUnion neighbors ↔ _
  rw [Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro (h | ⟨g, hg, hf⟩)
    · exact Or.inl h
    · exact Or.inr ⟨g, (nb_symm g f).1 hf, hg⟩
  · rintro (h | ⟨g, hg, hf⟩)
    · exact Or.inl h
    · exact Or.inr ⟨g, hf, (nb_symm f g).1 hg⟩

lemma m0 (f : Face) : f ∈ ball 0 ↔ Q0 f := by
  show f ∈ ({Face.up 0 0} : Finset Face) ↔ _
  cases f <;> simp [Q0]

lemma m1 (f : Face) : f ∈ ball 1 ↔ Q1 f := by
  rw [mem_succ]
  cases f <;>
    simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
      exists_eq_left, m0, Q0, Q1, false_or, or_false] <;> omega

lemma m2 (f : Face) : f ∈ ball 2 ↔ Q2 f := by
  rw [mem_succ]
  cases f <;>
    simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
      exists_eq_left, m1, Q1, Q2] <;> omega

lemma m3 (f : Face) : f ∈ ball 3 ↔ Q3 f := by
  rw [mem_succ]
  cases f <;>
    simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
      exists_eq_left, m2, Q2, Q3] <;> omega

lemma m4 (f : Face) : f ∈ ball 4 ↔ P 4 f := by
  rw [mem_succ]
  cases f <;>
    simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
      exists_eq_left, m3, Q3, P] <;> omega

/-- The closed form is preserved by one step of growth. -/
lemma stepP (n : ℕ) (hn : 4 ≤ n) (f : Face) :
    P (n + 1) f ↔ P n f ∨ ∃ g ∈ neighbors f, P n g := by
  cases f with
  | square j i =>
    simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
      exists_eq_left, P]
    constructor
    · intro h
      rcases (by omega : j ≤ -1 ∨ j = 0 ∨ 1 ≤ j) with hj | hj | hj <;> omega
    · rintro (h | h | h | h | h) <;> omega
  | up j i =>
    simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
      exists_eq_left, P]
    constructor
    · intro h
      rcases (by omega : j ≤ -1 ∨ j = 0 ∨ 1 ≤ j) with hj | hj | hj <;> omega
    · rintro (h | h | h | h) <;> omega
  | down j i =>
    simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
      exists_eq_left, P]
    constructor
    · intro h
      rcases (by omega : j ≤ -1 ∨ j = 0 ∨ 1 ≤ j) with hj | hj | hj <;> omega
    · rintro (h | h | h | h) <;> omega

lemma mem_ball (n : ℕ) (hn : 4 ≤ n) (f : Face) : f ∈ ball n ↔ P n f := by
  induction n, hn using Nat.le_induction generalizing f with
  | base => exact m4 f
  | succ n hn ih =>
    rw [mem_succ, stepP n hn]
    simp only [ih]

/-! Counting: the ball is cut into its fibers over (kind, band). -/

def key : Face → ℕ × ℤ
  | .square j _ => (0, j)
  | .up j _ => (1, j)
  | .down j _ => (2, j)

/-- The number of faces of kind t in band j of the ball of radius n. -/
def G (n t : ℕ) (j : ℤ) : ℕ := ((ball n).filter fun f => key f = (t, j)).card

lemma keyS (f : Face) (j : ℤ) (h : key f = (0, j)) : ∃ i, f = Face.square j i := by
  cases f with
  | square j' i => exact ⟨i, by simp only [key, Prod.mk.injEq] at h; rw [h.2]⟩
  | up j' i => simp [key] at h
  | down j' i => simp [key] at h

lemma keyU (f : Face) (j : ℤ) (h : key f = (1, j)) : ∃ i, f = Face.up j i := by
  cases f with
  | square j' i => simp [key] at h
  | up j' i => exact ⟨i, by simp only [key, Prod.mk.injEq] at h; rw [h.2]⟩
  | down j' i => simp [key] at h

lemma keyD (f : Face) (j : ℤ) (h : key f = (2, j)) : ∃ i, f = Face.down j i := by
  cases f with
  | square j' i => simp [key] at h
  | up j' i => simp [key] at h
  | down j' i => exact ⟨i, by simp only [key, Prod.mk.injEq] at h; rw [h.2]⟩

/-- A fiber that is an interval of faces `C i`, lo ≤ i ≤ hi, present when c holds. -/
lemma fib (n : ℕ) (hn : 4 ≤ n) (C : ℤ → Face) (hC : Function.Injective C) (t : ℕ) (j : ℤ)
    (c : Prop) [Decidable c] (lo hi : ℤ) (hkey : ∀ i, key (C i) = (t, j))
    (hP : ∀ i, P n (C i) ↔ c ∧ lo ≤ i ∧ i ≤ hi)
    (hall : ∀ f, key f = (t, j) → ∃ i, f = C i) :
    G n t j = if c then (hi + 1 - lo).toNat else 0 := by
  have e : ((ball n).filter fun f => key f = (t, j)) =
      if c then (Finset.Icc lo hi).image C else ∅ := by
    ext f
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨i, rfl⟩ := hall f h2
      rw [mem_ball n hn, hP] at h1
      rw [if_pos h1.1]
      exact Finset.mem_image.2 ⟨i, Finset.mem_Icc.2 h1.2, rfl⟩
    · intro h
      by_cases hc : c
      · rw [if_pos hc] at h
        obtain ⟨i, hi', rfl⟩ := Finset.mem_image.1 h
        exact ⟨(mem_ball n hn _).2 ((hP i).2 ⟨hc, Finset.mem_Icc.1 hi'⟩), hkey i⟩
      · rw [if_neg hc] at h
        simp at h
  unfold G
  rw [e]
  by_cases hc : c
  · rw [if_pos hc, if_pos hc, Finset.card_image_of_injective _ hC, Int.card_Icc]
  · rw [if_neg hc, if_neg hc, Finset.card_empty]

lemma cardBall (n : ℕ) (hn : 4 ≤ n) :
    (ball n).card = ∑ p ∈ Finset.range 3 ×ˢ Finset.Icc (-(n : ℤ)) n, G n p.1 p.2 := by
  refine (Finset.card_eq_sum_card_fiberwise (f := key) ?_).trans
    (Finset.sum_congr rfl fun p _ => rfl)
  intro f hf
  rw [Finset.mem_coe, mem_ball n hn] at hf
  cases f with
  | square j i =>
    simp only [P] at hf
    exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_range.2 (show (0 : ℕ) < 3 by norm_num),
      Finset.mem_Icc.2 (show -(n : ℤ) ≤ j ∧ j ≤ n by omega)⟩)
  | up j i =>
    simp only [P] at hf
    exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_range.2 (show (1 : ℕ) < 3 by norm_num),
      Finset.mem_Icc.2 (show -(n : ℤ) ≤ j ∧ j ≤ n by omega)⟩)
  | down j i =>
    simp only [P] at hf
    exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_range.2 (show (2 : ℕ) < 3 by norm_num),
      Finset.mem_Icc.2 (show -(n : ℤ) ≤ j ∧ j ≤ n by omega)⟩)

/-- A sum over the bands -n, ..., n, split into band 0, the bands above and the bands below. -/
lemma sum_Icc_sym (g : ℤ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) n, g j =
      g 0 + ∑ k ∈ Finset.range n, g ((k : ℤ) + 1) + ∑ k ∈ Finset.range n, g (-((k : ℤ) + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert (-((n : ℤ) + 1)) (insert ((n : ℤ) + 1) (Finset.Icc (-(n : ℤ)) n)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    have h1 : -((n : ℤ) + 1) ∉ insert ((n : ℤ) + 1) (Finset.Icc (-(n : ℤ)) n) := by
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h2 : (n : ℤ) + 1 ∉ Finset.Icc (-(n : ℤ)) n := by
      simp only [Finset.mem_Icc]
      omega
    rw [e, Finset.sum_insert h1, Finset.sum_insert h2, ih, Finset.sum_range_succ,
      Finset.sum_range_succ]
    ring

/-- The sum of the lengths 2n - 5k - c of the first K bands of a family. -/
def T (K n : ℕ) (c : ℤ) : ℤ := ∑ k ∈ Finset.range K, (2 * (n : ℤ) - 5 * k - c)

lemma fam (n K : ℕ) (c : ℤ) (hK : K ≤ n) (g : ℕ → ℕ)
    (hg : ∀ k, (g k : ℤ) = if k < K then 2 * (n : ℤ) - 5 * k - c else 0) :
    ∑ k ∈ Finset.range n, (g k : ℤ) = T K n c := by
  simp only [hg]
  rw [← Finset.sum_filter]
  have e : (Finset.range n).filter (fun k => k < K) = Finset.range K := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [e]
  rfl

lemma sqInj (j : ℤ) : Function.Injective (Face.square j) := fun _ _ h => by injection h
lemma upInj (j : ℤ) : Function.Injective (Face.up j) := fun _ _ h => by injection h
lemma dnInj (j : ℤ) : Function.Injective (Face.down j) := fun _ _ h => by injection h

lemma gS0 (n : ℕ) (hn : 4 ≤ n) : (G n 0 0 : ℤ) = 2 * n - 1 := by
  rw [fib n hn (Face.square 0) (sqInj _) 0 0 True (1 - n) (n - 1) (fun i => rfl)
    (fun i => by simp only [P, true_and]; omega) (fun f h => keyS f _ h), if_pos trivial]
  omega

lemma gU0 (n : ℕ) (hn : 4 ≤ n) : (G n 1 0 : ℤ) = 2 * n - 3 := by
  rw [fib n hn (Face.up 0) (upInj _) 1 0 True (2 - n) (n - 2) (fun i => rfl)
    (fun i => by simp only [P, true_and]; omega) (fun f h => keyU f _ h), if_pos trivial]
  omega

lemma gD0 (n : ℕ) (hn : 4 ≤ n) : (G n 2 0 : ℤ) = 2 * n - 4 := by
  rw [fib n hn (Face.down 0) (dnInj _) 2 0 True (2 - n) (n - 3) (fun i => rfl)
    (fun i => by simp only [P, true_and]; omega) (fun f h => keyD f _ h), if_pos trivial]
  omega

lemma gSp (n : ℕ) (hn : 4 ≤ n) (k : ℕ) :
    (G n 0 ((k : ℤ) + 1) : ℤ) = if k < (n + 1) / 3 then 2 * (n : ℤ) - 5 * k - 2 else 0 := by
  rw [fib n hn (Face.square ((k : ℤ) + 1)) (sqInj _) 0 _ (3 * k + 2 ≤ n) (2 * k + 1 - n)
    (n - 3 * k - 2) (fun i => rfl) (fun i => by simp only [P]; omega) (fun f h => keyS f _ h)]
  split_ifs <;> omega

lemma gSm (n : ℕ) (hn : 4 ≤ n) (k : ℕ) :
    (G n 0 (-((k : ℤ) + 1)) : ℤ) = if k < (n - 1) / 3 then 2 * (n : ℤ) - 5 * k - 6 else 0 := by
  rw [fib n hn (Face.square (-((k : ℤ) + 1))) (sqInj _) 0 _ (3 * k + 4 ≤ n) (3 * k + 4 - n)
    (n - 2 * k - 3) (fun i => rfl) (fun i => by simp only [P]; omega) (fun f h => keyS f _ h)]
  split_ifs <;> omega

lemma gUp (n : ℕ) (hn : 4 ≤ n) (k : ℕ) :
    (G n 1 ((k : ℤ) + 1) : ℤ) = if k < n / 3 then 2 * (n : ℤ) - 5 * k - 4 else 0 := by
  rw [fib n hn (Face.up ((k : ℤ) + 1)) (upInj _) 1 _ (3 * k + 3 ≤ n) (2 * k + 2 - n)
    (n - 3 * k - 3) (fun i => rfl) (fun i => by simp only [P]; omega) (fun f h => keyU f _ h)]
  split_ifs <;> omega

lemma gUm (n : ℕ) (hn : 4 ≤ n) (k : ℕ) :
    (G n 1 (-((k : ℤ) + 1)) : ℤ) = if k < n / 3 then 2 * (n : ℤ) - 5 * k - 4 else 0 := by
  rw [fib n hn (Face.up (-((k : ℤ) + 1))) (upInj _) 1 _ (3 * k + 3 ≤ n) (3 * k + 3 - n)
    (n - 2 * k - 2) (fun i => rfl) (fun i => by simp only [P]; omega) (fun f h => keyU f _ h)]
  split_ifs <;> omega

lemma gDp (n : ℕ) (hn : 4 ≤ n) (k : ℕ) :
    (G n 2 ((k : ℤ) + 1) : ℤ) = if k < (n - 1) / 3 then 2 * (n : ℤ) - 5 * k - 5 else 0 := by
  rw [fib n hn (Face.down ((k : ℤ) + 1)) (dnInj _) 2 _ (3 * k + 4 ≤ n) (2 * k + 2 - n)
    (n - 3 * k - 4) (fun i => rfl) (fun i => by simp only [P]; omega) (fun f h => keyD f _ h)]
  split_ifs <;> omega

lemma gDm (n : ℕ) (hn : 4 ≤ n) (k : ℕ) :
    (G n 2 (-((k : ℤ) + 1)) : ℤ) = if k < (n + 1) / 3 then 2 * (n : ℤ) - 5 * k - 3 else 0 := by
  rw [fib n hn (Face.down (-((k : ℤ) + 1))) (dnInj _) 2 _ (3 * k + 2 ≤ n) (3 * k + 2 - n)
    (n - 2 * k - 2) (fun i => rfl) (fun i => by simp only [P]; omega) (fun f h => keyD f _ h)]
  split_ifs <;> omega

/-- The size of the ball of radius n ≥ 4 as a sum over the nine families of bands. -/
lemma aform (n : ℕ) (hn : 4 ≤ n) :
    a n = (2 * n - 1) + T ((n + 1) / 3) n 2 + T ((n - 1) / 3) n 6 +
      ((2 * n - 3) + T (n / 3) n 4 + T (n / 3) n 4) +
      ((2 * n - 4) + T ((n - 1) / 3) n 5 + T ((n + 1) / 3) n 3) := by
  have h := cardBall n hn
  rw [Finset.sum_product'] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sum_Icc_sym] at h
  unfold a
  rw [h]
  push_cast
  rw [gS0 n hn, gU0 n hn, gD0 n hn,
    fam n ((n + 1) / 3) 2 (by omega) _ (gSp n hn), fam n ((n - 1) / 3) 6 (by omega) _ (gSm n hn),
    fam n (n / 3) 4 (by omega) _ (gUp n hn), fam n (n / 3) 4 (by omega) _ (gUm n hn),
    fam n ((n - 1) / 3) 5 (by omega) _ (gDp n hn), fam n ((n + 1) / 3) 3 (by omega) _ (gDm n hn)]

lemma Tstep (K n : ℕ) (c : ℤ) : T (K + 1) (n + 3) c = T K n c + (2 * n + K + 6 - c) := by
  induction K with
  | zero =>
    unfold T
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    ring
  | succ K ih =>
    unfold T at ih ⊢
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    push_cast
    ring

/-- Three steps later the ball has 14n + 28 more faces. -/
lemma step3 (n : ℕ) (hn : 4 ≤ n) : a (n + 3) = a n + 14 * n + 28 := by
  rw [aform (n + 3) (by omega), aform n hn]
  have e0 : (n + 3 + 1) / 3 = (n + 1) / 3 + 1 := by omega
  have e1 : (n + 3 - 1) / 3 = (n - 1) / 3 + 1 := by omega
  have e2 : (n + 3) / 3 = n / 3 + 1 := by omega
  rw [e0, e1, e2, Tstep, Tstep, Tstep, Tstep, Tstep]
  have hK : (((n + 1) / 3 : ℕ) : ℤ) + (((n - 1) / 3 : ℕ) : ℤ) + ((n / 3 : ℕ) : ℤ) = n - 1 := by
    omega
  push_cast at hK ⊢
  linarith

lemma v0 : a 0 = 1 := by decide
lemma v1 : a 1 = 4 := by decide
lemma v2 : a 2 = 11 := by decide
lemma v3 : a 3 = 23 := by decide
lemma v4 : a 4 = 40 := by rw [aform 4 (by norm_num)]; decide
lemma v5 : a 5 = 63 := by rw [aform 5 (by norm_num)]; decide
lemma v6 : a 6 = 91 := by rw [aform 6 (by norm_num)]; decide
lemma v7 : a 7 = 124 := by rw [step3 4 (by norm_num), v4]; norm_num
lemma v8 : a 8 = 161 := by rw [step3 5 (by norm_num), v5]; norm_num

lemma recZ : ∀ n : ℕ, 8 < n → a n = 2*a (n-1) - a (n-2) + a (n-3) - 2*a (n-4) + a (n-5) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
  have e1 : m + 9 - 1 = m + 8 := by omega
  have e2 : m + 9 - 2 = m + 7 := by omega
  have e3 : m + 9 - 3 = m + 6 := by omega
  have e4 : m + 9 - 4 = m + 5 := by omega
  have e5 : m + 9 - 5 = m + 4 := by omega
  rw [e1, e2, e3, e4, e5]
  have h1 := step3 (m + 6) (by omega)
  have h2 := step3 (m + 5) (by omega)
  have h3 := step3 (m + 4) (by omega)
  rw [show m + 6 + 3 = m + 9 from rfl] at h1
  rw [show m + 5 + 3 = m + 8 from rfl] at h2
  rw [show m + 4 + 3 = m + 7 from rfl] at h3
  push_cast at h1 h2 h3
  linarith

theorem main' : conjecture := by
  show PowerSeries.mk a * ((1 - X) ^ 3 * (1 + X + X ^ 2)) =
      (1 + 2 * X + 4 * X ^ 2 + 4 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 - 2 * X ^ 8 : PowerSeries ℤ) ∧
    ∀ n : ℕ, 8 < n → a n = 2*a (n-1) - a (n-2) + a (n-3) - 2*a (n-4) + a (n-5)
  refine ⟨?_, recZ⟩
  have hD : (((1 - X) ^ 3 * (1 + X + X ^ 2)) : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 0 - C (2 : ℤ) * X ^ 1 + C (1 : ℤ) * X ^ 2 - C (1 : ℤ) * X ^ 3 + C (2 : ℤ) * X ^ 4 - C (1 : ℤ) * X ^ 5 := by
    simp only [map_one, map_ofNat]; ring
  have hN : (1 + 2 * X + 4 * X ^ 2 + 4 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 - 2 * X ^ 8 : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 0 + C (2 : ℤ) * X ^ 1 + C (4 : ℤ) * X ^ 2 + C (4 : ℤ) * X ^ 3 + C (3 : ℤ) * X ^ 4 + C (2 : ℤ) * X ^ 5 - C (2 : ℤ) * X ^ 8 := by
    simp only [map_one, map_ofNat]; ring
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℤ, ∀ n, z n = a n := ⟨_, fun _ => rfl⟩
  have hfun : a = z := funext fun n => (hz n).symm
  have w0 : z 0 = 1 := (hz 0).trans v0
  have w1 : z 1 = 4 := (hz 1).trans v1
  have w2 : z 2 = 11 := (hz 2).trans v2
  have w3 : z 3 = 23 := (hz 3).trans v3
  have w4 : z 4 = 40 := (hz 4).trans v4
  have w5 : z 5 = 63 := (hz 5).trans v5
  have w6 : z 6 = 91 := (hz 6).trans v6
  have w7 : z 7 = 124 := (hz 7).trans v7
  have w8 : z 8 = 161 := (hz 8).trans v8
  rw [hfun, hD, hN]
  simp only [mul_add, mul_sub]
  simp only [← mul_assoc, mul_comm (PowerSeries.mk _) (C _)]
  simp only [mul_assoc]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases Nat.lt_or_ge n 9 with hn | hn
  · interval_cases n <;> simp [w0, w1, w2, w3, w4, w5, w6, w7, w8]
  · have hr := recZ n (by omega)
    rw [← hz n, ← hz (n - 1), ← hz (n - 2), ← hz (n - 3), ← hz (n - 4), ← hz (n - 5)] at hr
    have i1 : 1 ≤ n := by omega
    have i2 : 2 ≤ n := by omega
    have i3 : 3 ≤ n := by omega
    have i4 : 4 ≤ n := by omega
    have i5 : 5 ≤ n := by omega
    have j0 : n ≠ 0 := by omega
    have j1 : n - 1 ≠ 0 := by omega
    have j2 : n - 2 ≠ 0 := by omega
    have j3 : n - 3 ≠ 0 := by omega
    have j4 : n - 4 ≠ 0 := by omega
    have j5 : n - 5 ≠ 0 := by omega
    have j8 : n - 8 ≠ 0 := by omega
    simp [i1, i2, i3, i4, i5, j0, j1, j2, j3, j4, j5, j8]
    linarith

end OMA.P_oeis_a298023_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a298023_c2.main :=
  OMA.P_oeis_a298023_c2.main'
