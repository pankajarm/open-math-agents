import OMAStatements.S_mo_38411_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

open Finset OMA.S_mo_38411_c2

private noncomputable def alt (i : ℕ) : ℝ := if i % 2 = 0 then 1 else -1

private lemma variation_bound (f : ℕ → ℝ) (n : ℕ) :
    |∑ i ∈ range (2 * n), alt (i + 1) * f (i + 1)| ≤ variation f (2 * n) := by
  unfold variation
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ]
    have odd : alt (2 * n + 1) = -1 := if_neg (by omega)
    have even : alt (2 * n + 1 + 1) = 1 := if_pos (by omega)
    rw [odd, even, neg_one_mul, one_mul, add_assoc, add_comm (-f _), ← sub_eq_add_neg]
    exact le_trans (abs_add_le _ _) (le_trans (add_le_add ih le_rfl)
      (le_add_of_nonneg_right (abs_nonneg _)))

private lemma progression (d n : ℕ) (x : ℝ) :
    (∑ j ∈ range n, alt ((j + 1) * d) * x) =
    if d % 2 = 0 then (n : ℝ) * x else if n % 2 = 0 then 0 else -x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases h : d % 2 = 0
    · have t : ((n + 1) * d) % 2 = 0 := by rw [Nat.mul_mod, h]; simp
      simp only [alt, h, t, if_true, Nat.cast_add, Nat.cast_one]
      ring
    · have u : d % 2 = 1 := by omega
      have t : ((n + 1) * d) % 2 = (n + 1) % 2 := by rw [Nat.mul_mod, u]; simp
      by_cases e : n % 2 = 0
      · have e' : (n + 1) % 2 ≠ 0 := by omega
        simp [alt, t, h, e, e']
      · have e' : (n + 1) % 2 = 0 := by omega
        simp [alt, t, h, e, e']

private lemma multiples (d N : ℕ) (hd : 0 < d) (x : ℝ) :
    (∑ j ∈ range (N / d), alt ((j + 1) * d) * x) =
    ∑ i ∈ range N, alt (i + 1) * (if d ∣ i + 1 then x else 0) := by
  simp only [mul_ite, mul_zero, ← sum_filter]
  have pos (j : ℕ) : 0 < (j + 1) * d := Nat.mul_pos (by omega) hd
  refine sum_bij (fun j _ => (j + 1) * d - 1) ?_ ?_ ?_ ?_
  · intro j hj
    have h := (Nat.le_div_iff_mul_le hd).mp (mem_range.mp hj)
    change (j + 1) * d ≤ N at h
    rw [mem_filter, mem_range, Nat.sub_add_cancel (pos j)]
    exact ⟨by have := pos j; omega, dvd_mul_left d _⟩
  · intro j _ k _ e
    have a := pos j
    have b := pos k
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hd (by change (j + 1) * d = (k + 1) * d; omega))
  · intro i hi
    obtain ⟨hi, k, hk⟩ := mem_filter.mp hi
    rw [mem_range] at hi
    rw [Nat.mul_comm] at hk
    cases k with
    | zero => simp at hk
    | succ j =>
      refine ⟨j, mem_range.mpr ((Nat.le_div_iff_mul_le hd).mpr (by change (j + 1) * d ≤ N; omega)), ?_⟩
      omega
  · intro j _
    rw [Nat.sub_add_cancel (pos j)]

theorem OMA.solution : type_of% @OMA.S_mo_38411_c2.main := by
  intro D w N hd
  apply le_trans (le_of_eq _) (variation_bound (divisorSum D w) N)
  apply congrArg abs
  simp only [divisorSum, mul_sum]
  rw [sum_comm (s := range (2 * N))]
  apply sum_congr rfl
  intro d h
  rw [← multiples d _ (hd d h), progression]
