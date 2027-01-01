import OMAStatements.S_oeis_a246776_c2
import Mathlib

namespace K3B

theorem not_summable_nth : ¬ Summable (fun n : ℕ => (1 : ℝ) / (Nat.nth Nat.Prime n : ℝ)) := by
  intro h
  apply not_summable_one_div_on_primes
  have hinj := Nat.nth_injective Nat.infinite_setOfPred_prime
  rw [← hinj.summable_iff]
  · convert h using 1
    funext n
    simp
  · intro x hx
    rw [Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime] at hx
    exact Set.indicator_of_notMem hx _

end K3B

open OMA.S_oeis_a246776_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a246776_c2.main := by
  intro N
  by_contra hcon
  push Not at hcon
  set M := max N 2 with hM
  have hpos : ∀ n, (0 : ℝ) < prime n := fun n => by
    have := (Nat.prime_nth_prime (n - 1)).pos
    unfold prime; exact_mod_cast this
  have hstep : ∀ n, M ≤ n → Real.log (prime n) / n < Real.log (prime (n + 1)) / (n + 1 : ℕ) := by
    intro n hn
    have h1 := hcon n (by omega) (by omega)
    have h2 : (prime n : ℝ) ^ (1 + 1 / (n : ℝ)) < (prime (n + 1) : ℝ) := by
      have := Int.lt_floor_add_one ((prime n : ℝ) ^ (1 + 1 / (n : ℝ)))
      have h3 : ((⌊(prime n : ℝ) ^ (1 + 1 / (n : ℝ))⌋ : ℤ) : ℝ) + 1 ≤ ((prime (n + 1) : ℤ) : ℝ) := by
        have : ⌊(prime n : ℝ) ^ (1 + 1 / (n : ℝ))⌋ + 1 ≤ (prime (n + 1) : ℤ) := by unfold a at h1; omega
        exact_mod_cast this
      push_cast at h3
      linarith
    have h4 := Real.log_lt_log (Real.rpow_pos_of_pos (hpos n) _) h2
    rw [Real.log_rpow (hpos n)] at h4
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [div_lt_div_iff₀ hn0 (by positivity)]
    push_cast
    have : (1 + 1 / (n : ℝ)) * Real.log (prime n) * n = Real.log (prime n) * (n + 1) := by
      field_simp
    nlinarith
  have hmono : ∀ k, Real.log (prime M) / M ≤ Real.log (prime (M + k)) / (M + k : ℕ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hstep (M + k) (by omega)
      rw [show M + (k + 1) = M + k + 1 by omega]
      linarith
  set c := Real.log (prime M) / M with hc
  have hc0 : 0 < c := by
    have h2 : (2 : ℝ) ≤ prime M := by
      have := (Nat.prime_nth_prime (M - 1)).two_le
      unfold prime; exact_mod_cast this
    have : 0 < Real.log (prime M) := Real.log_pos (by linarith)
    have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    positivity
  apply K3B.not_summable_nth
  rw [← summable_nat_add_iff M]
  have hb : Summable (fun k : ℕ => (Real.exp (-c)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hb
  · positivity
  · 
    have he : (Nat.nth Nat.Prime (k + M) : ℝ) = prime (M + (k + 1)) := by
      unfold prime; congr 2; omega
    have hk := hmono (k + 1)
    have hMk : (0 : ℝ) < ((M + (k + 1) : ℕ) : ℝ) := by positivity
    have hlog : c * ((M + (k + 1) : ℕ) : ℝ) ≤ Real.log (prime (M + (k + 1))) := by
      rwa [le_div_iff₀ hMk] at hk
    have hge : Real.exp (c * k) ≤ prime (M + (k + 1)) := by
      rw [← Real.exp_log (hpos (M + (k + 1)))]
      apply Real.exp_le_exp.mpr
      refine le_trans ?_ hlog
      apply mul_le_mul_of_nonneg_left _ hc0.le
      push_cast; linarith
    rw [he, ← Real.exp_nat_mul, show (k : ℝ) * -c = -(c * k) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) hge
