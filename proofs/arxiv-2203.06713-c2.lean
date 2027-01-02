import OMAStatements.S_arxiv_2203_06713_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2203_06713_c2

open Finset

private theorem isolate (u : ℕ → ℝ) (inj : Function.Injective u) (S : Finset ℕ) :
    ∀ d : ℕ → ℝ, (∀ k : ℕ, ∑ i ∈ S, d i * u i ^ k = 0) → ∀ i ∈ S, d i = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    intro d h
    have lower (k : ℕ) : ∑ i ∈ S, d i * (u i - u a) * u i ^ k = 0 := by
      calc
        _ = (∑ i ∈ S, d i * u i ^ (k+1)) - (∑ i ∈ S, d i * u i ^ k) * u a := by
          rw [Finset.sum_mul,←Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [pow_succ]
          ring
        _ = 0 := by
          have e := h k
          have f := h (k+1)
          rw [Finset.sum_insert ha] at e f
          rw [pow_succ] at f
          linarith only [f,congrArg (fun x => x * u a) e]
    have rest (i : ℕ) (hi : i ∈ S) : d i = 0 := by
      have ne : u i ≠ u a := fun hia => ha (inj hia ▸ hi)
      exact (mul_eq_zero.mp (ih (fun j => d j*(u j-u a)) lower i hi)).resolve_right
        (sub_ne_zero.mpr ne)
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · have e := h 0
      rw [sum_insert ha,Finset.sum_eq_zero (fun j hj => by rw [rest j hj,zero_mul])] at e
      simpa using e
    · exact rest i hi

private theorem invert (u : ℕ → ℝ) (inj : Function.Injective u) (S : Finset ℕ)
    (a b : ℕ → ℝ) (h : ∀ k : ℕ, ∑ i ∈ S, a i * u i ^ k = ∑ i ∈ S, b i * u i ^ k)
    (i : ℕ) (hi : i ∈ S) : a i = b i := by
  apply sub_eq_zero.mp
  apply isolate u inj S (fun j => a j-b j) _ i hi
  intro k
  simp only [sub_mul,Finset.sum_sub_distrib,h k,sub_self]

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_06713_c2.main := by
  intro q S P Q pos small momentEq
  have anti : StrictAnti (fun i : ℕ => q^i) := by
    apply strictAnti_nat_of_succ_lt
    intro i
    exact (pow_succ q i).trans_lt (mul_lt_of_lt_one_right (pow_pos pos _) small)
  have atom (n i : ℕ) (hi : i ∈ S n) (j : ℕ) (hj : j ∈ S n) : P n i j = Q n i j := by
    apply invert _ anti.injective (S n) (P n i) (Q n i) _ j hj
    intro l
    exact invert _ anti.injective (S n) (fun a => ∑ b ∈ S n, P n a b * (q^b)^l)
      (fun a => ∑ b ∈ S n, Q n a b * (q^b)^l) (fun k => momentEq n k l) i hi
  refine ⟨atom,?_⟩
  intro x y a
  have same : (fun n => cdf (S n) (P n) (x n) (y n)) =
      (fun n => cdf (S n) (Q n) (x n) (y n)) := by
    funext n
    unfold cdf
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [atom n i hi j hj]
  rw [same]
