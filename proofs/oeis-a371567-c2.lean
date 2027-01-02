import OMAStatements.S_oeis_a371567_c2
import Mathlib

/-! Proof of oeis-a371567-c2. Part (i) is the proof on upstream main by @oceancheol (PR #52348), copied
with renamed namespaces. For (iii), the Dyck paths are grown step by step: the completions of a path
at height h with u up-steps left are built as a Finset by the same case split as `walk`, their weight
(the peak product, with the factor of a peak that closes at the first step) satisfies the recursion of
`walk`, and they are exactly the words with u up-steps whose prefixes stay at height >= -h and end at
height -h. Part (ii) is (i) combined with (iii). -/

namespace DyckPeaksC2

open OMA.S_oeis_a371567_c2

theorem walk_false (u h : ℕ) :
    walk (u + 1) h false = ∑ j ∈ Finset.range (h + 1), walk u (j + 1) true := by
  induction h with
  | zero => simp [walk]
  | succ h ih =>
    rw [walk, ih, Finset.sum_range_succ (n := h + 1)]
    simp
    ring

theorem table_eq (n k : ℕ) : table n k = walk n (k + 1) true := by
  induction n generalizing k with
  | zero =>
    have : ∀ h, walk 0 h false = 1 := fun h => by induction h <;> simp_all [walk]
    simp [walk, this, table]
  | succ n ih => simp [table, walk, walk_false, ih]

theorem part1 : ∀ n : ℕ, table n 0 = a (n + 1) := fun n => by
  rw [table_eq, a, walk]

/-! Heights. -/

theorem height_nil : height [] = 0 := by simp [height]

theorem height_cons (x : Bool) (w : List Bool) :
    height (x :: w) = (if x then 1 else -1) + height w := by
  cases x <;> simp [height] <;> ring

/-- Peak product with the heights shifted by `c`. -/
def P (c : ℤ) (w : List Bool) : ℤ :=
  ∏ i ∈ Finset.range w.length,
    if w[i]? = some true ∧ w[i + 1]? = some false then c + height (w.take (i + 1)) else 1

theorem P_nil (c : ℤ) : P c [] = 1 := by simp [P]

theorem P_cons (c : ℤ) (x : Bool) (w : List Bool) :
    P c (x :: w) = P (c + (if x then 1 else -1)) w *
      (if x = true ∧ w[0]? = some false then c + 1 else 1) := by
  unfold P
  rw [List.length_cons, Finset.prod_range_succ']
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    simp only [List.getElem?_cons_succ, List.take_succ_cons, height_cons]
    congr 1
    ring
  · cases x <;> simp [height_cons, height_nil]

theorem peakProduct_eq (w : List Bool) : peakProduct w = P 0 w := by
  unfold peakProduct P; simp

/-- The completions of a path at height `h` with `u` up-steps still to come. -/
def comp : ℕ → ℕ → Finset (List Bool)
  | 0, 0 => {[]}
  | u + 1, 0 => (comp u 1).image (List.cons true)
  | 0, h + 1 => (comp 0 h).image (List.cons false)
  | u + 1, h + 1 => (comp u (h + 2)).image (List.cons true) ∪ (comp (u + 1) h).image (List.cons false)
termination_by u h => 2 * u + h
decreasing_by all_goals omega

/-- Weight of a completion: the peak closing at the first step (if the previous step was U)
times the peak product of the rest. -/
def wt (h : ℕ) (b : Bool) (w : List Bool) : ℤ :=
  (if b = true ∧ w[0]? = some false then (h : ℤ) else 1) * P h w

theorem sum_comp (u h : ℕ) (b : Bool) : ∑ w ∈ comp u h, wt h b w = walk u h b := by
  induction' hm : 2 * u + h using Nat.strong_induction_on with m ih generalizing u h b
  subst hm
  match u, h with
  | 0, 0 => simp [comp, walk, wt, P_nil]
  | u + 1, 0 =>
    rw [comp, Finset.sum_image (fun x _ y _ h => List.cons_injective h), walk,
      ← ih (2 * u + 1) (by omega) u 1 true rfl]
    apply Finset.sum_congr rfl
    intro w _
    simp [wt, P_cons]
  | 0, h + 1 =>
    rw [comp, Finset.sum_image (fun x _ y _ h => List.cons_injective h), walk]
    push_cast
    rw [← ih h (by omega) 0 h false (by ring), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    simp only [wt, P_cons]
    cases b <;> simp
  | u + 1, h + 1 =>
    rw [comp, Finset.sum_union, Finset.sum_image (fun x _ y _ h => List.cons_injective h),
      Finset.sum_image (fun x _ y _ h => List.cons_injective h), walk]
    · push_cast
      rw [← ih (2 * u + (h + 2)) (by omega) u (h + 2) true rfl,
        ← ih (2 * (u + 1) + h) (by omega) (u + 1) h false rfl, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro w _
        simp only [wt, P_cons]
        push_cast
        simp
        ring_nf
      · apply Finset.sum_congr rfl
        intro w _
        simp only [wt, P_cons]
        cases b <;> simp
    · rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨x, _, rfl⟩ := h1
      obtain ⟨y, _, hy⟩ := h2
      simp at hy

/-- Recursive description of the completions. -/
def ok : ℕ → ℕ → List Bool → Prop
  | u, h, [] => u = 0 ∧ h = 0
  | u, h, true :: w => ∃ u', u = u' + 1 ∧ ok u' (h + 1) w
  | u, h, false :: w => ∃ h', h = h' + 1 ∧ ok u h' w

theorem mem_comp (u h : ℕ) (w : List Bool) : w ∈ comp u h ↔ ok u h w := by
  induction w generalizing u h with
  | nil =>
    match u, h with
    | 0, 0 => simp [comp, ok]
    | u + 1, 0 => simp [comp, ok]
    | 0, h + 1 => simp [comp, ok]
    | u + 1, h + 1 => simp [comp, ok]
  | cons x w ih =>
    match u, h, x with
    | 0, 0, true => simp [comp, ok]
    | 0, 0, false => simp [comp, ok]
    | u + 1, 0, true => simp [comp, ok, ih]
    | u + 1, 0, false => simp [comp, ok]
    | 0, h + 1, true => simp [comp, ok]
    | 0, h + 1, false => simp [comp, ok, ih]
    | u + 1, h + 1, true => simp [comp, ok, ih]
    | u + 1, h + 1, false => simp [comp, ok, ih]

theorem count_add (w : List Bool) : w.count true + w.count false = w.length := by
  induction w with
  | nil => simp
  | cons x w ih => cases x <;> simp <;> omega

/-- Direct description: `u` up-steps, every prefix at height `>= -h`, ending at height `-h`. -/
theorem ok_iff (u h : ℕ) (w : List Bool) :
    ok u h w ↔ w.count true = u ∧ (h : ℤ) + height w = 0 ∧
      ∀ k, 0 ≤ (h : ℤ) + height (w.take k) := by
  induction w generalizing u h with
  | nil =>
    simp only [ok, List.count_nil, height_nil, List.take_nil]
    constructor
    · rintro ⟨rfl, rfl⟩; simp
    · rintro ⟨h1, h2, -⟩; omega
  | cons x w ih =>
    cases x with
    | true =>
      simp only [ok, ih, List.count_cons_self, height_cons, if_true]
      constructor
      · rintro ⟨u', rfl, h1, h2, h3⟩
        refine ⟨by omega, by push_cast at h2 ⊢; linarith, fun k => ?_⟩
        cases k with
        | zero => simp [height_nil]
        | succ k => rw [List.take_succ_cons, height_cons]; have := h3 k; push_cast at this; simp; linarith
      · rintro ⟨h1, h2, h3⟩
        refine ⟨w.count true, by omega, rfl, by push_cast; linarith, fun k => ?_⟩
        have := h3 (k + 1)
        rw [List.take_succ_cons, height_cons] at this
        push_cast; simp at this; linarith
    | false =>
      simp only [ok, ih, height_cons]
      simp
      constructor
      · rintro ⟨h', rfl, h1, h2, h3⟩
        refine ⟨h1, by push_cast; linarith, fun k => ?_⟩
        cases k with
        | zero => simp [height_nil]; omega
        | succ k => rw [List.take_succ_cons, height_cons]; have := h3 k; push_cast at this ⊢; simp; linarith
      · rintro ⟨h1, h2, h3⟩
        have h0 := h3 1
        rw [List.take_succ_cons, height_cons, List.take_zero, height_nil] at h0
        simp at h0
        obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
        refine ⟨h', rfl, h1, by push_cast at h2 ⊢; linarith, fun k => ?_⟩
        have := h3 (k + 1)
        rw [List.take_succ_cons, height_cons] at this
        push_cast at this ⊢; simp at this; linarith

theorem dyck_eq (n : ℕ) : dyckPaths n = comp n 0 := by
  ext w
  rw [mem_comp, ok_iff, dyckPaths, Finset.mem_filter]
  have hw : w ∈ words (2 * n) ↔ w.length = 2 * n := by
    constructor
    · intro hw
      simp only [words, Finset.mem_image] at hw
      obtain ⟨v, -, rfl⟩ := hw
      exact v.toList_length
    · intro hl
      simp only [words, Finset.mem_image]
      exact ⟨⟨w, hl⟩, Finset.mem_univ _, rfl⟩
  rw [hw]
  have hc := count_add w
  have htake : ∀ k, w.length ≤ k → w.take k = w := fun k hk => List.take_of_length_le hk
  constructor
  · rintro ⟨hl, ⟨-, h2, h3⟩⟩
    have : (w.count true : ℤ) = w.count false := by unfold height at h3; linarith
    refine ⟨by omega, by simpa using h3, fun k => ?_⟩
    by_cases hk : k ≤ w.length
    · simpa using h2 k (Finset.mem_range.2 (by omega))
    · rw [htake k (by omega)]; simp [h3]
  · rintro ⟨h1, h2, h3⟩
    simp only [Nat.cast_zero, zero_add] at h2 h3
    have : (w.count true : ℤ) = w.count false := by unfold height at h2; linarith
    refine ⟨by omega, ⟨by omega, fun k _ => h3 k, h2⟩⟩

theorem part3 (n : ℕ) : (a n : ℤ) = ∑ w ∈ dyckPaths n, peakProduct w := by
  rw [dyck_eq, a, ← sum_comp n 0 false]
  apply Finset.sum_congr rfl
  intro w _
  simp [wt, peakProduct_eq]

end DyckPeaksC2

theorem OMA.solution : type_of% @OMA.S_oeis_a371567_c2.main := by
  refine ⟨DyckPeaksC2.part1, fun n => ?_, DyckPeaksC2.part3⟩
  rw [← DyckPeaksC2.part3, DyckPeaksC2.part1]
