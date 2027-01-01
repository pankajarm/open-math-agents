import OMAStatements.S_oeis_a401900_c2
import Mathlib

namespace A401900Proof
open OMA.S_oeis_a401900_c2

lemma poch_one (n : ℕ) : (ascPochhammer ℚ n).eval (1 : ℚ) = (n.factorial : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]; push_cast; ring

lemma poch_half (n : ℕ) :
    4 ^ n * (ascPochhammer ℚ n).eval (1 / 2 : ℚ) * (n.factorial : ℚ) = ((2 * n).factorial : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, show 2 * (n + 1) = (2 * n + 1) + 1 by ring,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    rw [← ih]; ring

lemma poch_pos (n : ℕ) : 0 < (ascPochhammer ℚ n).eval (3 / 2 : ℚ) :=
  ascPochhammer_pos n _ (by norm_num)

lemma T_zero (n : ℕ) : T n 0 = (catalan n : ℚ) := by
  have hc : ((n + 1 : ℕ) : ℚ) * (catalan n : ℚ) * (n.factorial : ℚ) * (n.factorial : ℚ)
      = ((2 * n).factorial : ℚ) := by
    have h1 := succ_mul_catalan_eq_centralBinom n
    rw [Nat.centralBinom_eq_two_mul_choose] at h1
    have h2 := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
    rw [show 2 * n - n = n by omega] at h2
    rw [← h1] at h2
    exact_mod_cast h2
  simp only [T, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.choose_zero_right,
    Nat.cast_one, one_mul, Nat.sub_zero, P, Nat.cast_zero, zero_add]
  rw [poch_one]
  have hp := (poch_pos n).ne'
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  have hf1 : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
  rw [div_eq_iff (by positivity)]
  rw [Nat.factorial_succ] at hf1 ⊢
  push_cast at hc ⊢
  have hh := poch_half n
  linear_combination (ascPochhammer ℚ n).eval (3 / 2 : ℚ) * hh - (ascPochhammer ℚ n).eval (3 / 2 : ℚ) * hc


end A401900Proof

open A401900Proof OMA.S_oeis_a401900_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a401900_c2.main := by
  refine ⟨T_zero, ?_, ?_⟩
  · simp [T, P, Finset.sum_range_succ, Nat.factorial, Nat.choose]
    norm_num
  · simp [T, P, Finset.sum_range_succ, Nat.factorial, Nat.choose, ascPochhammer_succ_eval]
    norm_num
