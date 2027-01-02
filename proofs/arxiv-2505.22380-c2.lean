import OMAStatements.S_arxiv_2505_22380_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_arxiv_2505_22380_c2

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_22380_c2.main := by
  intro A B E a b hp ha e t
  have iffTest (N : Series) : B = mirror A E N ↔ pf A (mirror A E N) := by
    constructor
    · intro eq
      rw [← eq]
      exact hp
    · intro hs
      funext n
      induction n with
      | zero => simp [mirror,b]
      | succ i ih =>
        have hi := hp i
        rw [ih] at hi
        have h := add_right_cancel (hi.trans (hs i).symm)
        have pos : 0 < (i:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
        exact mul_left_cancel₀ (pow_ne_zero 3 pos.ne') h
  refine ⟨iffTest, ?_⟩
  intro N h
  have hn := (iffTest N).mpr h
  constructor
  · intro M hm
    have eq := hn.symm.trans ((iffTest M).mpr hm)
    funext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have g := congrFun eq (n+1)
      unfold mirror at g
      have v := add_left_cancel g
      rw [sum_range_succ, sum_range_succ] at v
      have l : (∑ i ∈ range n, N i * E (i+1) (n+1-(i+1))) =
          ∑ i ∈ range n, M i * E (i+1) (n+1-(i+1)) := by
        apply sum_congr rfl
        intro i hi
        rw [ih i (mem_range.mp hi)]
      rw [l] at v
      simpa only [Nat.sub_self,e,mul_one] using add_left_cancel v
  · have x := ha 0
    have y := ha 1
    have z := hp 0
    have w := hp 1
    norm_num [P,D,a,b] at x y z w
    have d : A 1 = 6 := by linarith
    have f : A 2 = 45 := by linarith
    have g : B 1 = 9 := by linarith
    have j : B 2 = 423/4 := by linarith
    have l := congrFun hn 1
    have m := congrFun hn 2
    norm_num [mirror,sum_range_succ,a,e,t,d] at l m
    constructor <;> linarith
