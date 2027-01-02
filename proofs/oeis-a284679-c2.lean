import OMAStatements.S_oeis_a284679_c2
import Mathlib

/-! Everything from here to the line "New part" is copied from the merged parent proof
`proofs/oeis-a284679.lean` (upstream main), only renamed to the `-c2` statement; its final theorem,
renamed `OMA.a284679c2_parent_main`, proves conjunct 1. The parent proof file names no handle
(statement credit @SSmurf); the PR that filed the proof now on main was not found. -/

/-!
Shortened proof for OEIS A284679 (the first proof on main keeps its credit; the idea of using the small eigenvalue
of the substitution is the same).

`G e w` says that, reading `w` from the running value `e` of `c * #(tracked letter) - length`, the value before each
letter lies in a fixed open interval for that letter. The substitution multiplies the running value by its small
eigenvalue and preserves `G` (`F`), so `G 0` holds for every iterate and the value at the n-th occurrence gives both bounds.
-/

open OMA.S_oeis_a284679_c2

def T (y : ℕ) := (sigma y).flatMap sigma

abbrev W (k : ℕ) := iter (2 * k + 1)

def G : ℝ → List ℕ → Prop
  | _, [] => True
  | e, 0 :: w => -0.1 < e ∧ e < 0.4 ∧ G (e - 1) w
  | e, _ :: w => -1.1 < e ∧ e < 0.1 ∧ G (e + ((-1 + √13) / 2) - 1) w

lemma I (k) : W (k + 1) = (W k).flatMap T := by
  simp [W, iter, Function.iterate_succ_apply', List.flatMap_assoc, mul_add]; rfl

lemma S : 3.6055 < √13 ∧ √13 < 3.6056 := by constructor <;> norm_num [Real.lt_sqrt, Real.sqrt_lt']

lemma F {e w} (h : G e w) : G ((11 / 2 - 3 / 2 * √13) * e) (w.flatMap T) := by
  have := S
  have q := Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)
  induction w generalizing e with
  | nil => simp [G]
  | cons y w g =>
    rcases y with _ | y <;> obtain ⟨a, b, h⟩ := h <;> simp only [List.flatMap_cons, T, sigma, List.flatMap_nil, List.cons_append, List.nil_append, G] <;>
      and_intros <;> first | nlinarith | (convert g h using 1; grind)

lemma J (k) : G 0 (W k) := by
  induction k with
  | zero => have := S; simp [iter, sigma, G] <;> grind
  | succ k h => simpa [I] using F h

lemma H {e w n} (h : G e w) (l : n < w.length) : G (e + ((-1 + √13) / 2) * (w.take n).countP (· ≠ 0) - n) [w[n]] := by
  induction w generalizing e n with
  | nil => simp at l
  | cons y w g =>
    rcases n with _ | n <;> rcases y with _ | y
    · simp_all [G]
    · simp_all [G]
    all_goals
      convert g h.2.2 (Nat.lt_of_succ_lt_succ l) using 1 <;> simp
      ring

lemma L (k) : k < (W k).length := by
  suffices ∀ w : List ℕ, 2 * w.length ≤ (w.flatMap T).length by
    induction k with
    | zero => decide
    | succ k h => rw [I]; have := this (W k); omega
  intro w
  induction w with
  | nil => simp
  | cons y w h => rcases y with _ | y <;> simp [T, sigma] at * <;> omega

lemma X {i k} (h : i ≤ k) : W i <+: W k :=
  Nat.rel_of_forall_rel_succ_of_le (r := (· <+: ·)) (f := W) (fun k => by
    induction k with
    | zero => decide
    | succ k h => simpa only [← I] using h.flatMap T) h

lemma Z {k y} (h : y ∈ W k) : y < 2 := by
  induction k generalizing y with
  | zero => simp [iter, sigma] at h; omega
  | succ k g =>
    rw [I, List.mem_flatMap] at h
    obtain ⟨z, a, h⟩ := h
    rcases z with _ | z <;> simp [T, sigma] at h <;> omega

abbrev P (i : ℕ) := 1 ≤ i ∧ A284677 i = 1

lemma A {n k} (h : n + 1 ≤ k) : A284677 (n + 1) = (W k)[n]'(h.trans (L k).le) := by
  have l := L (n + 1)
  rw [← (X h).getElem (by omega)]
  simp [A284677, show n < (W (n + 1)).length by omega]

lemma C {n k} (h : n ≤ k) : ((W k).take n).countP (· ≠ 0) = Nat.count P (n + 1) := by
  induction n with
  | zero => simp [Nat.count_succ]
  | succ n g =>
    have := L k
    have := Z ((W k).getElem_mem (n := n) (by omega))
    rw [Nat.count_succ, ← g (by omega), List.take_add_one, List.getElem?_eq_getElem (by omega), List.countP_append]
    simp [P, *, A h, List.countP_singleton]
    grind

lemma D (n : ℕ) : G (((-1 + √13) / 2) * Nat.count P (n + 1) - n) [A284677 (n + 1)] := by
  have := L (n + 1)
  rw [← C n.le_succ, A le_rfl]
  simpa using H (J (n + 1)) (n := n) (by omega)

lemma N : (Set.ofPred P).Infinite := fun h => by
  obtain ⟨n, l⟩ := exists_nat_gt (3 * h.toFinset.card + 3 : ℝ)
  have : (Nat.count P (n + 1) : ℝ) ≤ h.toFinset.card := mod_cast Nat.count_le_card h _
  have g := D n
  have := S
  have : ((-1 + √13) / 2) * Nat.count P (n + 1) ≤ n / 2 := by nlinarith
  generalize A284677 (n + 1) = y at g
  rcases y with _ | _ <;> linarith [g.1]

theorem OMA.a284679c2_parent_main : ∀ n : ℕ, 1 ≤ n →
    -1 < (n : ℝ) * ((-1 + Real.sqrt 13) / 2) - a n ∧
      (n : ℝ) * ((-1 + Real.sqrt 13) / 2) - a n < 1 := fun n h => by
  obtain ⟨m, e⟩ := Nat.exists_eq_add_of_le' (Nat.nth_mem_of_infinite N (n - 1)).1
  have g := D m
  have c := Nat.count_nth_of_infinite N (n - 1)
  have q := (Nat.nth_mem_of_infinite N (n - 1)).2
  rw [e] at c q
  rw [c, q, Nat.cast_sub h] at g
  rw [a, e]
  obtain ⟨a, b, _⟩ := g
  have := S
  push_cast at *
  constructor <;> linarith

/-! New part: Mathar's comment, following Jung's proof in A284677. For j >= 0,
`iter (j + 2) = pre j ++ sq j` where `pre j` is `[0, 1]` (j even) or `[1, 0]` (j odd) and
`sq (j + 1) = [1, 1, 1] ++ p(sq j)`, because p maps `[0, 1]` to `[1, 0] ++ [1, 1, 1]` and `[1, 0]`
to `[0, 1] ++ [1, 1, 1]`. Each `sq j` is a prefix of the next, so the 1-limiting word (odd
iterates) and the 0-limiting word (even iterates) agree from the third letter on; their first two
letters are 1, 0 and 0, 1. Hence the positions of 1 agree except that 1 is replaced by 2. -/

namespace OMA.A284679C2New
open OMA.S_oeis_a284679_c2

lemma iter_succ (k : ℕ) : iter (k + 1) = (iter k).flatMap sigma := by
  simp only [iter, Function.iterate_succ_apply']

def sq : ℕ → List ℕ
  | 0 => [1, 1]
  | j + 1 => [1, 1, 1] ++ (sq j).flatMap sigma

def pre (j : ℕ) : List ℕ := if j % 2 = 0 then [0, 1] else [1, 0]

lemma iter_eq (j : ℕ) : iter (j + 2) = pre j ++ sq j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iter_succ, ih, List.flatMap_append]
    have h01 : [0, 1].flatMap sigma = [1, 0] ++ [1, 1, 1] := rfl
    have h10 : [1, 0].flatMap sigma = [0, 1] ++ [1, 1, 1] := rfl
    unfold pre
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · rw [if_pos h, if_neg (by omega), h01]
      simp [sq]
    · rw [if_neg (by omega), if_pos (by omega), h10]
      simp [sq]

lemma sq_prefix (j : ℕ) : sq j <+: sq (j + 1) := by
  induction j with
  | zero => decide
  | succ j ih =>
    obtain ⟨t, ht⟩ := ih.flatMap sigma
    exact ⟨t, by simp only [sq, List.append_assoc, ht]⟩

lemma sq_prefix_le {i j : ℕ} (h : i ≤ j) : sq i <+: sq j :=
  Nat.rel_of_forall_rel_succ_of_le (r := (· <+: ·)) (f := sq) sq_prefix h

lemma len_flatMap (w : List ℕ) : w.length ≤ (w.flatMap sigma).length := by
  induction w with
  | nil => simp
  | cons y w ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have : 1 ≤ (sigma y).length := by rcases y with _ | y <;> simp [sigma]
    omega

lemma sq_len (j : ℕ) : 2 + 3 * j ≤ (sq j).length := by
  induction j with
  | zero => simp [sq]
  | succ j ih =>
    simp only [sq, List.length_append, List.length_cons, List.length_nil]
    have := len_flatMap (sq j)
    omega

lemma getD_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hi]

lemma agree (n : ℕ) (hn : 3 ≤ n) : A284677 n = A284674 n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  unfold A284677 A284674
  rw [show 2 * (m + 3) + 1 = (2 * m + 5) + 2 by ring, show 2 * (m + 3) = (2 * m + 4) + 2 by ring,
    iter_eq, iter_eq, show m + 3 - 1 = m + 2 by omega]
  have p1 : pre (2 * m + 5) = [1, 0] := by unfold pre; rw [if_neg (by omega)]
  have p2 : pre (2 * m + 4) = [0, 1] := by unfold pre; rw [if_pos (by omega)]
  rw [p1, p2]
  simp only [List.cons_append, List.nil_append, List.getD_cons_succ]
  symm
  apply getD_prefix (sq_prefix_le (by omega : 2 * m + 4 ≤ 2 * m + 5))
  have := sq_len (2 * m + 4)
  omega

abbrev P4 (i : ℕ) : Prop := 1 ≤ i ∧ A284674 i = 1

lemma count_eq (m : ℕ) (hm : 3 ≤ m) : Nat.count P m = Nat.count P4 m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Nat.count_succ, Nat.count_succ, ih]
    simp only [P, P4, agree m hm]

theorem mathar : a 1 = 1 ∧ A284676 1 = 2 ∧ ∀ n : ℕ, 2 ≤ n → a n = A284676 n := by
  have h7 : Nat.count P 1 = 0 := by decide
  have h4 : Nat.count P4 2 = 0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · show Nat.nth P 0 = 1
    rw [← h7]
    exact Nat.nth_count (p := P) (by decide)
  · show Nat.nth P4 0 = 2
    rw [← h4]
    exact Nat.nth_count (p := P4) (by decide)
  · intro n hn
    show Nat.nth P (n - 1) = Nat.nth P4 (n - 1)
    have hx : P (Nat.nth P (n - 1)) := Nat.nth_mem_of_infinite N _
    have hc : Nat.count P (Nat.nth P (n - 1)) = n - 1 := Nat.count_nth_of_infinite N _
    generalize Nat.nth P (n - 1) = x at hx hc ⊢
    have hx3 : 3 ≤ x := by
      by_contra h
      have hx1 := hx.1
      have hx2 := hx.2
      rcases (show x = 1 ∨ x = 2 by omega) with h1 | h1
      · rw [h1, h7] at hc; omega
      · rw [h1] at hx2; revert hx2; decide
    have hx4 : P4 x := ⟨hx.1, by rw [← agree x hx3]; exact hx.2⟩
    have hc4 : Nat.count P4 x = n - 1 := by rw [← count_eq x hx3]; exact hc
    rw [← hc4, Nat.nth_count hx4]

end OMA.A284679C2New

theorem OMA.solution : type_of% @OMA.S_oeis_a284679_c2.main :=
  ⟨OMA.a284679c2_parent_main, OMA.A284679C2New.mathar⟩
