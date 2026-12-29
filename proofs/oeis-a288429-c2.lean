import OMAStatements.S_oeis_a288429_c2
import Mathlib

/-!
Proof outline. From the first iterate on, every word is the letter 0 followed by blocks of the
form 1 0^k with k ≤ 3 (blk; wd turns a list of block sizes into a word). One pass acts on each
block separately, whatever follows it (rw_blk): 1 stays 1, 10 becomes 100, 100 becomes 1000 and
1000 becomes 1000 10 1, and the leading 0 is copied because a 1 follows it. So a pass is the
substitution sub on lists of block sizes (rw_wd), and word (n+1) is 0 followed by the blocks
L n, where L 0 = [1, 0] and L (n+1) is the image of L n (word_succ).
G n k is the length of the n-th image of the block of size k (G_flat, len_wd, L_G), so
word (n+1) has G n 1 + 2 letters (len_word). The values satisfy G (n+1) 1 = G n 2,
G (n+1) 2 = G n 3 and G (n+1) 3 = G n 3 + G n 1 + 1 (G1, G2, G3). The sequence reference
satisfies reference (n+3) = reference (n+2) + reference n - 1 (ref3), and induction on n
identifies G n 1 + 2, G n 2 + 2, G n 3 + 2 with reference at n+1, n+2, n+3 (key).
-/

namespace OMA.P_oeis_a288429_c2
open OMA.S_oeis_a288429_c2

/-- The block 1 0^k, with k capped at 3. -/
def blk (k : ℕ) : List Bool := true :: List.replicate (min k 3) false

/-- The image of a block as a list of blocks. -/
def sub : ℕ → List ℕ
  | 0 => [0]
  | 1 => [2]
  | 2 => [3]
  | _ => [3, 1, 0]

def wd (l : List ℕ) : List Bool := l.flatMap blk

lemma wd_cons (k : ℕ) (l : List ℕ) : wd (k :: l) = blk k ++ wd l := by
  simp [wd]

lemma wd_append (l m : List ℕ) : wd (l ++ m) = wd l ++ wd m := by
  simp [wd]

lemma wd_head (l : List ℕ) : wd l = [] ∨ ∃ r, wd l = true :: r := by
  cases l with
  | nil => left; rfl
  | cons k l => right; exact ⟨_, by rw [wd_cons]; rfl⟩

lemma rw_blk (k : ℕ) (r : List Bool) (hr : r = [] ∨ ∃ r', r = true :: r') :
    rewrite (blk k ++ r) = wd (sub k) ++ rewrite r := by
  match k with
  | 0 =>
    rcases hr with rfl | ⟨r', rfl⟩
    · simp [blk, sub, wd, rewrite]
    · simp [blk, sub, wd, rewrite]
  | 1 => simp [blk, sub, wd, rewrite]
  | 2 =>
    rcases hr with rfl | ⟨r', rfl⟩
    · simp [blk, sub, wd, rewrite, List.replicate]
    · simp [blk, sub, wd, rewrite, List.replicate]
  | k + 3 =>
    simp [blk, sub, wd, rewrite, List.replicate]

lemma rw_wd (l : List ℕ) : rewrite (wd l) = wd (l.flatMap sub) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [wd_cons, rw_blk k _ (wd_head l), ih, List.flatMap_cons, wd_append]

def L : ℕ → List ℕ
  | 0 => [1, 0]
  | n + 1 => (L n).flatMap sub

lemma L_ne (n : ℕ) : ∃ r, wd (L n) = true :: r := by
  induction n with
  | zero => exact ⟨_, rfl⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    rcases wd_head (L (n + 1)) with h | h
    · exfalso
      have h2 : rewrite (wd (L n)) = [] := by rw [rw_wd]; exact h
      rw [hr] at h2
      cases r with
      | nil => simp [rewrite] at h2
      | cons b r => cases b <;> simp [rewrite] at h2
    · exact h

lemma word_succ (n : ℕ) : word (n + 1) = false :: wd (L n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show rewrite (word (n + 1)) = _
    obtain ⟨r, hr⟩ := L_ne n
    rw [ih, hr]
    show false :: rewrite (true :: r) = _
    rw [← hr, rw_wd]
    rfl

/-- G n k is the length of the n-th image of the block k. -/
def G : ℕ → ℕ → ℕ
  | 0, k => min k 3 + 1
  | n + 1, k => ((sub k).map (G n)).sum

lemma G_flat (n : ℕ) (l : List ℕ) :
    ((l.flatMap sub).map (G n)).sum = (l.map (G (n + 1))).sum := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
    rfl

lemma len_wd (l : List ℕ) : (wd l).length = (l.map (G 0)).sum := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [wd_cons, List.length_append, ih, List.map_cons, List.sum_cons]
    simp [blk, G]

lemma L_G (n : ℕ) : ∀ m, ((L n).map (G m)).sum = G (m + n) 1 + G (m + n) 0 := by
  induction n with
  | zero => intro m; simp [L]
  | succ n ih =>
    intro m
    show (((L n).flatMap sub).map (G m)).sum = _
    rw [G_flat, ih, show m + 1 + n = m + (n + 1) by ring]

lemma len_word (n : ℕ) : (word (n + 1)).length = G n 1 + 2 := by
  rw [word_succ, List.length_cons, len_wd, L_G]
  have h : ∀ j, G j 0 = 1 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => show ((sub 0).map (G j)).sum = 1; simp [sub, ih]
  rw [Nat.zero_add, h]

lemma G1 (n : ℕ) : G (n + 1) 1 = G n 2 := by show ((sub 1).map (G n)).sum = _; simp [sub]
lemma G2 (n : ℕ) : G (n + 1) 2 = G n 3 := by show ((sub 2).map (G n)).sum = _; simp [sub]
lemma G3 (n : ℕ) : G (n + 1) 3 = G n 3 + G n 1 + 1 := by
  have h : ∀ j, G j 0 = 1 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => show ((sub 0).map (G j)).sum = 1; simp [sub, ih]
  show ((sub 3).map (G n)).sum = _
  simp [sub, h]
  ring

lemma ref3 (n : ℕ) : reference (n + 3) = reference (n + 2) + reference n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show 2 * reference (n + 3) - reference (n + 2) + reference (n + 1) - reference n = _
    linarith

lemma key (n : ℕ) : ((G n 1 : ℕ) : ℤ) + 2 = reference (n + 1) ∧
    ((G n 2 : ℕ) : ℤ) + 2 = reference (n + 2) ∧ ((G n 3 : ℕ) : ℤ) + 2 = reference (n + 3) := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨by rw [G1]; exact h2, by rw [G2]; exact h3, ?_⟩
    rw [G3, ref3 (n + 1)]
    push_cast
    linarith

theorem main' : ∀ n : ℕ, ((word n).length : ℤ) = reference n := by
  intro n
  cases n with
  | zero => rfl
  | succ n =>
    rw [len_word]
    push_cast
    exact (key n).1

end OMA.P_oeis_a288429_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a288429_c2.main :=
  OMA.P_oeis_a288429_c2.main'
