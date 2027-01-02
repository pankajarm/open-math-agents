import OMAStatements.S_arxiv_2009_07381_c2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Fintype.Basic

open OMA.S_arxiv_2009_07381_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_07381_c2.main := by
  intro A _ n m I w M c d weight x hx
  have zero : base w (scale w 0 x) := by
    intro j hj
    simp [scale, zero_pow hj.ne']
  refine ⟨?_, ?_, zero, ?_, ?_, ?_⟩
  · intro t i
    calc
      _ = t^(d i) * ∑ k, c i k * ∏ j, x j ^ M i k j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        simp only [scale, mul_pow, ← pow_mul, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum, weight]
        rw [mul_left_comm]
      _ = 0 := by rw [hx i, mul_zero]
  · funext j
    simp [scale]
  · constructor
    · intro h t
      funext j
      by_cases h0 : w j = 0
      · simp [scale,h0]
      · simp [scale,h j (Nat.pos_of_ne_zero h0)]
    · intro h
      rw [h 0] at zero
      exact zero
  · intro t u
    funext j
    simp [scale, mul_pow, mul_assoc]
  · intro B _ φ t
    funext j
    simp [scale]
