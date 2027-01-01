import OMAStatements.S_mo_447580_c2
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finsupp.SMulWithZero

open OMA.S_mo_447580_c2

open Finset

private theorem tri (d : ℕ) : 2 * (∑ i ∈ range (d+1), (i:ℤ)) = d*((d:ℤ)+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

private theorem doubleWeight (d : ℕ) (x y : ℤ) :
    2 * weights d x y = d * ((d:ℤ)+1) * (x+y) := by
  unfold weights
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib, sum_const,
    card_range, nsmul_eq_mul]
  push_cast
  have t := tri d
  linear_combination (x-y)*t

theorem OMA.solution : type_of% @OMA.S_mo_447580_c2.main := by
  intro X G _ n d H K x y P deg f₀ hxy heff hdeg pos prin adj m hm
  let C := (d:ℤ)*((d:ℤ)+1) - 2*((n:ℤ)+1)
  have coeff : (2:ℤ) • (K - P f₀) = C • H := by
    apply Finsupp.ext
    intro z
    simp only [Finsupp.smul_apply, Finsupp.sub_apply, zsmul_eq_mul, Int.cast_id]
    have h := doubleWeight d (x z) (y z)
    rw [hxy z] at h
    unfold C
    linarith [adj z]
  have tri' : (↑(2*n : ℕ) : ℤ) < ↑(d*(d+1) : ℕ) ↔ 0 ≤ C := by
    push_cast
    have h := tri d
    unfold C
    omega
  have iff : 2*n < d*(d+1) ↔ 0 ≤ C := by
    rw [← tri', Nat.cast_lt]
  rw [iff]
  constructor
  · rintro ⟨f,hf⟩
    have h := pos _ hf
    rw [map_sub, map_nsmul, prin, sub_zero, nsmul_eq_mul] at h
    have eq := congrArg deg coeff
    rw [map_zsmul, map_zsmul, map_sub, prin, sub_zero, zsmul_eq_mul, zsmul_eq_mul, Int.cast_id, Int.cast_id] at eq
    by_contra! hc
    have hk : deg K < 0 := by linarith [mul_neg_of_neg_of_pos hc hdeg]
    exact (not_lt.mpr h) (mul_neg_of_pos_of_neg (show (0:ℤ) < m by omega) hk)
  · intro hc
    refine ⟨m • f₀, ?_⟩
    intro z
    have hz := DFunLike.congr_fun coeff z
    simp only [Finsupp.smul_apply, Finsupp.sub_apply, zsmul_eq_mul, Int.cast_id] at hz
    have h : 0 ≤ K z - P f₀ z := by linarith [mul_nonneg hc (heff z)]
    rw [map_nsmul, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      nsmul_eq_mul, nsmul_eq_mul, ← mul_sub]
    exact mul_nonneg (Int.ofNat_nonneg _) h
