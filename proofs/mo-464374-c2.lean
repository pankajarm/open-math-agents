import OMAStatements.S_mo_464374_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_mo_464374_c2

private theorem stepBound (x a : ℝ) (h : 1 ≤ a) :
    2 * (x/a) ≤ x^2 + 2/a - 2/(a+1) := by
  have ha : 0 < a := by linarith
  have hb : 0 < a+1 := by linarith
  have haux : (1/a)^2 ≤ 2/a - 2/(a+1) := by
    field_simp
    nlinarith
  have he : 2 * (x/a) ≤ x^2 + (1/a)^2 := by
    rw [div_eq_mul_one_div x]
    nlinarith [sq_nonneg (x - 1/a)]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_464374_c2.main := by
  intro u hn hm n
  induction n with
  | zero => norm_num [initial]
  | succ n ih =>
    have h : 1 ≤ (n:ℝ) + 1 := by
      have h₀ : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
      linarith
    simp only [initial, Nat.cast_succ]
    constructor
    · linarith [ih.1, stepBound (u n) _ h]
    · have hs := hm (Nat.zero_le n)
      have he : u n ^ 2 / ((n:ℝ)+1) ≤ u 0 * (u n / ((n:ℝ)+1)) := by
        rw [← mul_div_assoc, pow_two]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs (hn n)) (by linarith)
      linarith [ih.2]
