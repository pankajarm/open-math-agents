import OMAStatements.S_arxiv_2206_00456_c2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2206_00456_c2

open Finset

private theorem stepDim (d : ℕ → ℕ) (i : ℕ) :
    dimFlag d (i+1) =
      dimFlag d i + ((∑ j ∈ range i, d j * d (i+1)) + d i * d (i+1)) := by
  unfold dimFlag
  rw [sum_range_succ]
  congr 1
  rw [sum_range_succ]

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_00456_c2.main := by
  intro d k r hk hr pos deg
  have lower (i : ℕ) (hi : i < r) : k-1 ≤ d i * d (i+1) := by
    have ha := pos i (by omega)
    have hb := pos (i+1) hi
    have h := deg i hi
    nlinarith [Nat.sub_add_cancel hk]
  have weak (i : ℕ) (hi : i ≤ r) : i*(k-1) ≤ dimFlag d i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_mul, stepDim]
      exact Nat.add_le_add (ih (by omega)) (le_trans (lower i hi) (Nat.le_add_left _ _))
  have strict (h : 2 ≤ r) : r*(k-1) < dimFlag d r := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    have lt : 0 < i := by omega
    have large : 0 < ∑ j ∈ range i, d j * d (i+1) := by
      have le : d 0 * d (i+1) ≤ ∑ j ∈ range i, d j * d (i+1) :=
        single_le_sum (f := fun j => d j * d (i+1)) (fun _ _ => Nat.zero_le _) (mem_range.mpr lt)
      exact lt_of_lt_of_le (Nat.mul_pos (pos 0 (by omega)) (pos (i+1) (by omega))) le
    rw [hi, Nat.succ_mul, stepDim]
    exact Nat.add_lt_add_of_le_of_lt (weak i (by omega))
      (lt_of_le_of_lt (lower i (by omega)) (Nat.lt_add_of_pos_left large))
  refine ⟨weak r le_rfl, strict, ?_⟩
  intro eq
  have h1 : r = 1 := by
    by_contra hn
    exact (strict (by omega)).ne eq
  subst r
  have ha := pos 0 (by decide)
  have hb := pos 1 le_rfl
  have h := deg 0 (by decide)
  simp [dimFlag, sum_range_succ] at eq
  have edge : d 0 = 1 ∨ d 1 = 1 := by
    by_contra! bad
    have aa : 2 ≤ d 0 := by omega
    have bb : 2 ≤ d 1 := by omega
    nlinarith [Nat.sub_add_cancel hk]
  refine ⟨rfl, edge, ?_⟩
  rcases edge with ha' | hb' <;> simp [*] at eq <;> omega
