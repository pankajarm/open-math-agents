import OMAStatements.S_oeis_a111002_c2

/-!
# Proof of A111002 (complete edition)

Proves both of Colin Barker's conjectures for OEIS A111002:
1. The order-21 linear recurrence `a(n) = 3*a(n - 7) - 3*a(n - 14) + a(n - 21)` for `n > 20`,
   adapting the current upstream proof of `oeis-a111002` on main (`@MMexicann` PR 260644,
   shortening `@ANaka`, `@vavo` PR 203772, `@V16-git` PR 176484, and `@agchua` PR 10477).
2. The explicit rational generating function in cleared-denominator `PowerSeries ℤ` form,
   using `((X - 1)^3 * (X^6 + X^5 + X^4 + X^3 + X^2 + X + 1)^3) = -(1 - 3*X^7 + 3*X^14 - X^21)`
   together with the recurrence for `n ≥ 21` and exact coefficient checks for `0 ≤ n ≤ 20`.

Credit: `@pankajarm`; extending `oeis-a111002` by `@agchua` (statement PR 9979, first proof
PR 10477), `@V16-git` (PR 176484), `@vavo` (PR 203772), `@ANaka` (shorter proof on main),
and `@MMexicann` (PR 260644, current proof on main).
-/

open OMA.S_oeis_a111002_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a111002_c2.main := by
  have hrec : ∀ n : ℕ, 20 < n →
      (a n : ℤ) = 3 * (a (n - 7) : ℤ) - 3 * (a (n - 14) : ℤ) + (a (n - 21) : ℤ) := by
    have formula (n : ℕ) : a n = (n ^ 2 + n + 1) * (7 : ℕ).gcd (2 * n + 1) := by
      let q := n ^ 2 + n + 1
      let b := n * (n - 1) + 1
      let m := 2 * n + 1
      have h : f n = q * b ∧ f (n + 1) = q * (b + 2 * m) ∧
          4 * b + 4 * m = 7 + m * m := by
        cases n <;> refine ⟨?_, ?_, ?_⟩ <;> simp [f, q, b, m] <;> ring1
      have hb : Nat.Coprime 2 b := (Nat.even_mul_pred_self n).add_one.coprime_two_left
      have hm : Nat.Coprime 4 m := (show Odd m from ⟨n, rfl⟩).coprime_two_left.pow_left 2
      rw [a, h.1, h.2.1, Nat.gcd_mul_left, Nat.gcd_self_add_right, hb.gcd_mul_left_cancel_right]
      calc
        _ = q * (4 * b + 4 * m).gcd m := by
          rw [Nat.gcd_add_mul_right_left, hm.gcd_mul_left_cancel]
        _ = _ := by rw [h.2.2, Nat.gcd_add_mul_right_left]
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 21 := ⟨n - 21, by omega⟩
    have period (k : ℕ) : (7 : ℕ).gcd (2 * (k + 7) + 1) = (7 : ℕ).gcd (2 * k + 1) := by
      rw [show 2 * (k + 7) + 1 = (2 * k + 1) + 2 * 7 by omega, Nat.gcd_add_mul_right_right]
    simp only [Nat.reduceSubDiff, Nat.add_sub_cancel, formula]
    rw [period (m + 14), period (m + 7), period m]
    push_cast
    ring1
  refine ⟨hrec, ?_⟩
  have hden :
      ((PowerSeries.X - 1 : PowerSeries ℤ) ^ 3 *
          (PowerSeries.X ^ 6 + PowerSeries.X ^ 5 + PowerSeries.X ^ 4 +
            PowerSeries.X ^ 3 + PowerSeries.X ^ 2 + PowerSeries.X + 1) ^ 3) =
        -(1 - 3 * PowerSeries.X ^ 7 + 3 * PowerSeries.X ^ 14 - PowerSeries.X ^ 21) := by
    ring
  rw [hden, mul_neg]
  congr 1
  set A : PowerSeries ℤ := PowerSeries.mk (fun n => (a n : ℤ))
  have hlhs :
      A * (1 - 3 * PowerSeries.X ^ 7 + 3 * PowerSeries.X ^ 14 - PowerSeries.X ^ 21) =
        A - PowerSeries.C 3 * (PowerSeries.X ^ 7 * A) +
          PowerSeries.C 3 * (PowerSeries.X ^ 14 * A) - PowerSeries.X ^ 21 * A := by
    have hC3 : (3 : PowerSeries ℤ) = PowerSeries.C 3 := rfl
    rw [← hC3]
    ring
  rw [hlhs]
  ext n
  have hC : ∀ (c : ℤ) (k : ℕ),
      PowerSeries.coeff n (PowerSeries.C c * (PowerSeries.X ^ k * A)) =
        if k ≤ n then c * (a (n - k) : ℤ) else 0 := by
    intro c k
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp [A]
  have hX21 : PowerSeries.coeff n (PowerSeries.X ^ 21 * A) =
      if 21 ≤ n then (a (n - 21) : ℤ) else 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp [A]
  simp only [map_sub, map_add, hC, hX21]
  have hAn : PowerSeries.coeff n A = (a n : ℤ) := PowerSeries.coeff_mk n _
  rw [hAn]
  simp only [← map_ofNat PowerSeries.C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_X, PowerSeries.coeff_one]
  by_cases h21 : 21 ≤ n
  · have hrec_n := hrec n (by omega)
    simp only [show 7 ≤ n by omega, show 14 ≤ n by omega, h21, ite_true,
      show ¬ n = 20 by omega, show ¬ n = 19 by omega, show ¬ n = 18 by omega,
      show ¬ n = 17 by omega, show ¬ n = 16 by omega, show ¬ n = 15 by omega,
      show ¬ n = 14 by omega, show ¬ n = 13 by omega, show ¬ n = 12 by omega,
      show ¬ n = 11 by omega, show ¬ n = 10 by omega, show ¬ n = 9 by omega,
      show ¬ n = 8 by omega, show ¬ n = 7 by omega, show ¬ n = 6 by omega,
      show ¬ n = 5 by omega, show ¬ n = 4 by omega, show ¬ n = 3 by omega,
      show ¬ n = 2 by omega, show ¬ n = 1 by omega, show ¬ n = 0 by omega, ite_false,
      mul_zero, add_zero]
    linarith
  · have hlt : n < 21 := by omega
    interval_cases n <;> decide
