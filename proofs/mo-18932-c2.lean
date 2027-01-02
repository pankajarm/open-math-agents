import OMAStatements.S_mo_18932_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_mo_18932_c2

theorem OMA.solution : type_of% @OMA.S_mo_18932_c2.main := by
  intro S N m r large counts
  have identity : family S m ^ 2 * (∏ p ∈ S, localZ p ^ (r p)) =
      (∏ p ∈ S, localZ p)^N := by
    unfold family
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have pair : ((p:ℝ)/(p-1:ℝ)) * ((p:ℝ)/(p+1:ℝ)) = localZ p := by
      rw [div_mul_div_comm]
      unfold localZ
      congr 1 <;> ring
    rw [← mul_pow, pair, ← pow_mul, ← pow_add, Nat.mul_comm (m p), counts p hp]
  refine ⟨identity, ?_, ?_⟩
  · intro p hp
    have h : (1:ℝ) < p := by exact_mod_cast large p hp
    have sq : (1:ℝ) < (p:ℝ)^2 := by
      rw [pow_two]
      exact lt_trans h (lt_mul_self h)
    exact (one_lt_div (sub_pos.mpr sq)).mpr (sub_lt_self _ zero_lt_one)
  · intro unram
    have prod : (∏ p ∈ S, localZ p ^ (r p)) = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      rw [unram p hp, pow_zero]
    rwa [prod, mul_one] at identity
