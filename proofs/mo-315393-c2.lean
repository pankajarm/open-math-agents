import OMAStatements.S_mo_315393_c2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.Ring

open Finset

private lemma twiceUpper (m n : ℕ) :
    2 * (∑ i ∈ range n, (m+i+1)) = n*(2*m+n+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; ring

theorem OMA.solution : type_of% @OMA.S_mo_315393_c2.main := by
  intro m V _ S kill ann
  constructor
  · intro x hx
    have low : (∑ i ∈ range m, (2*(i+1)/(2*m+1)) • S (i+1) x) = 0 := by
      apply sum_eq_zero
      intro i hi
      have : i < m := mem_range.mp hi
      rw [Nat.div_eq_of_lt (show 2*(i+1) < 2*m+1 by omega), zero_smul]
    have high : (∑ i ∈ range m, (2*(m+i+1)/(2*m+1)) • S (m+i+1) x) =
        (∑ i ∈ range m, (m+i+1)) • x := by
      rw [sum_smul]
      apply sum_congr rfl
      intro i hi
      have : i < m := mem_range.mp hi
      have eq : 2*(m+i+1)/(2*m+1) = 1 := by
        apply Nat.div_eq_of_lt_le <;> omega
      rw [eq, one_smul, hx _ (by omega) (by omega)]
    have h := ann 2 (.inl rfl) x
    rw [show 2*m = m+m by omega, sum_range_add] at h
    simp only [← two_mul m] at h
    rw [low, high, zero_add] at h
    have id : 8 * (∑ i ∈ range m, (m+i+1)) + (2*m+1) = 6*m*(2*m+1) + 1 := by
      rw [show 8 = 4*2 by decide, mul_assoc, twiceUpper]
      ring
    have res := congrArg (fun k : ℕ => k • x) id
    simp only [add_smul, mul_smul 8, h, smul_zero, kill, zero_add, mul_smul (6*m), one_smul] at res
    exact res.symm
  · intro x hx
    have h := ann (2*m+2) (.inr rfl) x
    have eq : (∑ i ∈ range (2*m), ((2*m+2)*(i+1)/(2*m+1)) • S (i+1) x) =
        (2*m) • x := by
      rw [← card_range (2*m), ← sum_const, card_range]
      apply sum_congr rfl
      intro i hi
      have : i < 2*m := mem_range.mp hi
      have div : (2*m+2)*(i+1)/(2*m+1) = i+1 := by
        rw [show (2*m+2)*(i+1) = (i+1)+(2*m+1)*(i+1) by ring,
          Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
      rw [div, hx _ (by omega) (by omega)]
    rw [eq] at h
    simpa only [add_smul, h, zero_add, one_smul] using kill x
