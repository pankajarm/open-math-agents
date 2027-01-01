import OMAStatements.S_arxiv_2601_09447_c2
import Mathlib

namespace PancakeC2
open OMA.S_arxiv_2601_09447_c2

/-- One round: flip `n-1`, then flip `n`. -/
def step (n : ℕ) (s : List ℤ) : List ℤ := OMA.S_arxiv_2601_09447_c2.flip n (OMA.S_arxiv_2601_09447_c2.flip (n - 1) s)

lemma step_eq (n : ℕ) (l : List ℤ) (a : ℤ) (hl : l.length + 1 = n) :
    step n (l ++ [a]) = (-a) :: l := by
  have h1 : OMA.S_arxiv_2601_09447_c2.flip (n - 1) (l ++ [a]) = (l.reverse.map (fun x => -x)) ++ [a] := by
    unfold OMA.S_arxiv_2601_09447_c2.flip
    have : n - 1 = l.length := by omega
    rw [this, List.take_left', List.drop_left'] <;> rfl
  unfold step
  rw [h1]
  unfold OMA.S_arxiv_2601_09447_c2.flip
  have hlen : ((l.reverse.map (fun x : ℤ => -x)) ++ [a]).length = n := by simp; omega
  rw [List.take_of_length_le (le_of_eq hlen), List.drop_of_length_le (le_of_eq hlen)]
  simp [List.map_reverse]

lemma step_iter (n : ℕ) : ∀ (k : ℕ) (A B : List ℤ), B.length = k → A.length + B.length = n →
    (step n)^[k] (A ++ B) = B.map (fun x => -x) ++ A := by
  intro k
  induction k with
  | zero => intro A B hB _; simp at hB; subst hB; simp
  | succ k ih =>
    intro A B hB hAB
    obtain ⟨B', b, rfl⟩ : ∃ B' b, B = B' ++ [b] := by
      rcases List.eq_nil_or_concat B with h | ⟨L, b, h⟩
      · subst h; simp at hB
      · exact ⟨L, b, by simpa using h⟩
    rw [Function.iterate_succ_apply, ← List.append_assoc,
      step_eq n (A ++ B') b (by simp at hB hAB ⊢; omega)]
    have := ih ((-b) :: A) B' (by simp at hB; omega) (by simp at hB hAB ⊢; omega)
    rw [List.cons_append] at this
    rw [this]
    simp

lemma apply_rep (n : ℕ) : ∀ (k : ℕ) (s : List ℤ),
    applyFlips s (List.replicate k [n - 1, n]).flatten = (step n)^[k] s := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
    intro s
    rw [List.replicate_succ, List.flatten_cons, Function.iterate_succ_apply, ← ih]
    unfold applyFlips
    rw [List.foldl_append]
    rfl

lemma witness (n : ℕ) (hn : 2 ≤ n) : 2 * n ∈ {m : ℕ | ∃ l : List ℕ, l.length = m ∧
    (∀ k ∈ l, 1 ≤ k ∧ k ≤ n) ∧ applyFlips (burntId n) l = sortedStack n} := by
  refine ⟨(List.replicate n [n - 1, n]).flatten, ?_, ?_, ?_⟩
  · simp [List.length_flatten]; ring
  · intro k hk
    simp [List.mem_flatten] at hk
    omega
  · rw [apply_rep]
    have := step_iter n n [] (burntId n) (by simp [burntId]) (by simp [burntId])
    rw [List.nil_append] at this
    rw [this]
    simp [burntId, sortedStack, Function.comp_def]

lemma upper (n : ℕ) (hn : 2 ≤ n) : T n ≤ 2 * n := Nat.sInf_le (witness n hn)

/-- All stacks reachable from `s` by at most `k` flips with sizes in `1..n`. -/
def reach (n : ℕ) : List ℤ → ℕ → List (List ℤ)
  | s, 0 => [s]
  | s, k + 1 => s :: (List.range n).flatMap (fun i => reach n (OMA.S_arxiv_2601_09447_c2.flip (i + 1) s) k)

lemma mem_reach (n : ℕ) : ∀ (l : List ℕ) (s : List ℤ) (k : ℕ), l.length ≤ k →
    (∀ x ∈ l, 1 ≤ x ∧ x ≤ n) → applyFlips s l ∈ reach n s k := by
  intro l
  induction l with
  | nil => intro s k _ _; cases k <;> simp [applyFlips, reach]
  | cons x l ih =>
    intro s k hk hx
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    simp only [reach, List.mem_cons, List.mem_flatMap, List.mem_range]
    right
    refine ⟨x - 1, by have := hx x (by simp); omega, ?_⟩
    have hx1 : x - 1 + 1 = x := by have := hx x (by simp); omega
    rw [hx1]
    exact ih (OMA.S_arxiv_2601_09447_c2.flip x s) k (by simp at hk; omega) (fun y hy => hx y (by simp [hy]))

lemma lower (n m : ℕ) (hn : 2 ≤ n) (hnot : sortedStack n ∉ reach n (burntId n) m) :
    m + 1 ≤ T n := by
  apply le_csInf ⟨_, witness n hn⟩
  rintro m' ⟨l, rfl, hk, he⟩
  by_contra h
  exact hnot (he ▸ mem_reach n l (burntId n) m (by omega) hk)

lemma exact_val (n : ℕ) (hn : 2 ≤ n) (hnot : sortedStack n ∉ reach n (burntId n) (2 * n - 1)) :
    T n = 2 * n := by
  have := lower n _ hn hnot
  have := upper n hn
  omega

theorem T2 : T 2 = 4 := exact_val 2 le_rfl (by decide +kernel)
theorem T3 : T 3 = 6 := exact_val 3 (by norm_num) (by decide +kernel)
theorem T4 : T 4 = 8 := exact_val 4 (by norm_num) (by decide +kernel)

end PancakeC2

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_09447_c2.main :=
  ⟨PancakeC2.upper, PancakeC2.T2, PancakeC2.T3, PancakeC2.T4⟩
