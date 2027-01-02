import OMAStatements.S_mo_195742_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open OMA.S_mo_195742_c2

theorem OMA.solution : type_of% @OMA.S_mo_195742_c2.main := by
  intro n f pos chord
  have hn : (0:ℝ) < (n:ℝ) := Nat.cast_pos.mpr pos
  have nonneg (i : ℕ) (hi : i ∈ Finset.range (n+1)) : 0 ≤ paired n f i := by
    have h : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have other := chord (n-i) (Nat.sub_le _ _)
    rw [Nat.cast_sub h] at other
    apply nonneg_of_mul_nonneg_right _ hn
    unfold paired
    linarith [chord i h]
  unfold intervalTest
  refine ⟨Finset.sum_nonneg nonneg, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg nonneg]
  constructor
  · intro zero i hi
    have z := zero i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    have nz := congrArg (fun a : ℝ => (n:ℝ)*a) z
    change (n:ℝ) * (f 0 + f n - (f i + f (n-i))) = (n:ℝ) * 0 at nz
    have other := chord (n-i) (Nat.sub_le _ _)
    rw [Nat.cast_sub hi] at other
    linarith [chord i hi]
  · intro affine i hi
    have h : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have other := affine (n-i) (Nat.sub_le _ _)
    rw [Nat.cast_sub h] at other
    apply mul_left_cancel₀ hn.ne'
    unfold paired
    linarith [affine i h]
