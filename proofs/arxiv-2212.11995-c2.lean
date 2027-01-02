import OMAStatements.S_arxiv_2212_11995_c2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open OMA.S_arxiv_2212_11995_c2

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_11995_c2.main := by
  intro J S _ _ w d inj tot sat a b ne
  have bound (x y : S) (n : Nat) (h : along w a b n x y) : n ≤ w x a := by
    have e := h a
    simp [ne] at e
    omega
  have ex (x : S) (n : Nat) (hn : n ≤ w x a) : ∃! y, along w a b n x y := by
    let f : J → Nat := fun i => w x i + (if i = b then n else 0) - (if i = a then n else 0)
    have eq (i : J) : f i + (if i = a then n else 0) =
        w x i + (if i = b then n else 0) := by
      unfold f
      apply Nat.sub_add_cancel
      split
      · subst i
        omega
      · omega
    have ht := sum_congr (show (univ : Finset J) = univ from rfl) (fun i _ => eq i)
    rw [sum_add_distrib, sum_add_distrib, tot] at ht
    have hf : ∑ i, f i = d := by simpa [Finset.sum_ite_eq'] using ht
    obtain ⟨y,hy⟩ := sat f hf
    refine ⟨y, ?_, ?_⟩
    · intro i
      rw [hy]
      exact eq i
    · intro z hz
      apply inj
      rw [hy]
      funext i
      exact Nat.add_right_cancel ((hz i).trans (eq i).symm)
  refine ⟨fun x n => ⟨?_, ex x n⟩, fun x y n => ⟨fun h i => (h i).symm,
    fun h i => (h i).symm⟩, ?_⟩
  · rintro ⟨y,hy,_⟩
    exact bound _ _ _ hy
  · intro x z n m
    constructor
    · intro h
      obtain ⟨y,hy,_⟩ := ex x n (le_trans (Nat.le_add_right _ _) (bound _ _ _ h))
      refine ⟨y,hy,?_⟩
      intro i
      have e := h i
      have e' := hy i
      by_cases hi : i = a <;> by_cases hj : i = b <;> simp [hi, hj, ne, Ne.symm ne] at e e' ⊢ <;> omega
    · rintro ⟨y,hy,hz⟩ i
      have e := hy i
      have e' := hz i
      by_cases hi : i = a <;> by_cases hj : i = b <;> simp [hi, hj, ne, Ne.symm ne] at e e' ⊢ <;> omega
