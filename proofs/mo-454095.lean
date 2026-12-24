import OMAStatements.S_mo_454095

namespace OMA.S_mo_454095.Sol1

open Polynomial

theorem iter_neg (r : Polynomial ℚ) (h : derivative r + r = 0) (k : ℕ) :
    derivative^[k] r = (-1 : ℚ) ^ k • r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_smul]
    have : derivative r = -r := eq_neg_of_add_eq_zero_left h
    rw [this, pow_succ, mul_smul, smul_neg, neg_one_smul]
    simp

theorem sum_eq (q : Polynomial ℚ) (n : ℕ) :
    derivative (∑ k ∈ Finset.range n, (-1 : ℚ) ^ k • derivative^[k] q)
      + (∑ k ∈ Finset.range n, (-1 : ℚ) ^ k • derivative^[k] q)
      = q - (-1 : ℚ) ^ n • derivative^[n] q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, derivative_add, add_add_add_comm, ih, derivative_smul,
      ← Function.iterate_succ_apply' derivative, pow_succ]
    simp only [mul_neg, mul_one, neg_smul]
    abel

end OMA.S_mo_454095.Sol1

open OMA.S_mo_454095.Sol1 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_454095.main := by
  constructor
  · intro p q hpq
    simp only at hpq
    have h : derivative (p - q) + (p - q) = 0 := by
      rw [derivative_sub]; linear_combination hpq
    have h2 := iter_neg (p - q) h ((p - q).natDegree + 1)
    rw [iterate_derivative_eq_zero (Nat.lt_succ_self _)] at h2
    have h3 : (p - q) = 0 := by
      have := congrArg (fun x => ((-1 : ℚ) ^ ((p - q).natDegree + 1)) • x) h2
      simp only [smul_zero, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at this
      exact this.symm
    exact sub_eq_zero.mp h3
  · intro q
    refine ⟨∑ k ∈ Finset.range (q.natDegree + 1), (-1 : ℚ) ^ k • derivative^[k] q, ?_⟩
    simp only
    rw [sum_eq, iterate_derivative_eq_zero (Nat.lt_succ_self _), smul_zero, sub_zero]
