import OMAStatements.S_mo_233457_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_233457_c2

theorem OMA.solution : type_of% @OMA.S_mo_233457_c2.main := by
  intro q hq
  have h0 : q ≠ 0 := ne_of_gt (lt_trans zero_lt_one hq)
  have recD : ∀ n, D q (n+1) = (q^(n+1)-1) * q^n * D q n := by
    intro n
    unfold D
    rw [Finset.prod_range_succ', pow_zero]
    have he : (∏ k ∈ Finset.range n, (q^(n+1) - q^(k+1))) =
        ∏ k ∈ Finset.range n, q * (q^n - q^k) := by
      apply Finset.prod_congr rfl
      intro k _
      rw [pow_succ, pow_succ]
      ring
    rw [he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    ring
  refine ⟨recD,?_⟩
  intro N z
  have hd : ∀ n, D q n ≠ 0 := by
    intro n
    induction n with
    | zero => simp [D]
    | succ n ih =>
      rw [recD]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀ hq (Nat.succ_ne_zero n)))) (pow_ne_zero _ h0)) ih
  rw [← sub_eq_iff_eq_add]
  unfold P
  rw [← Finset.sum_sub_distrib, Finset.sum_range_succ', Finset.sum_mul]
  simp only [pow_zero, sub_self, add_zero, zero_add]
  apply Finset.sum_congr rfl
  intro n _
  have hn : q^(n+1)-1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀ hq (Nat.succ_ne_zero n)))
  rw [recD, div_pow, div_pow]
  have hdn := hd n
  field_simp
  ring
