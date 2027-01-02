import OMAStatements.S_mo_139338_c2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Card

open OMA.S_mo_139338_c2

theorem OMA.solution : type_of% @OMA.S_mo_139338_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V inst g d e hg hd hs
    have h : (∑ _i : V, (3 : ℕ)) ≤ ∑ i, (2 * g i + d i) :=
      Finset.sum_le_sum fun i _ => hs i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id,
      Finset.sum_add_distrib, ← Finset.mul_sum, hd] at h
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro he
    have hp : Fintype.card V ≠ 0 := by
      intro hz
      have := Fintype.card_eq_zero_iff.mp hz
      simp [he] at hd
    by_cases ht : Fintype.card V = 1
    · left
      omega
    · right
      refine ⟨by omega, fun i hi => ?_⟩
      have := hs i
      omega
  · intro a b r s t
    unfold twoVertex
    omega
  · intro K inst e
    classical
    constructor
    · intro x
      simp [Finset.prod_eq_zero_iff]
    · intro S
      refine ⟨fun i => if i ∈ S then 0 else 1, fun i => ?_⟩
      by_cases hi : i ∈ S <;> simp [hi]
