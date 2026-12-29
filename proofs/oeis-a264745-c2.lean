import OMAStatements.S_oeis_a264745_c2
import Mathlib

namespace OMA.P_oeis_a264745_c2
open OMA.S_oeis_a264745_c2 Real PowerSeries

lemma pq_pow (k : ℕ) : goldenRatio ^ (2 * k) * goldenConj ^ (2 * k) = 1 := by
  rw [← mul_pow, goldenRatio_mul_goldenConj, pow_mul]; norm_num

lemma sq_alg (P Q : ℝ) (h : P * Q = 1) : (P + Q) ^ 2 - 2 = P ^ 2 + Q ^ 2 := by
  linear_combination 2 * h

/-- `A001566(k) = goldenRatio^(2^(k+1)) + goldenConj^(2^(k+1))`. -/
lemma luc (k : ℕ) : (A001566 k : ℝ) = goldenRatio ^ (2 ^ (k + 1)) + goldenConj ^ (2 ^ (k + 1)) := by
  induction k with
  | zero =>
    have h1 := goldenRatio_sq; have h2 := goldenConj_sq; have h3 := goldenRatio_add_goldenConj
    simp only [A001566]; norm_num; linarith
  | succ k ih =>
    have hpq : goldenRatio ^ (2 ^ (k + 1)) * goldenConj ^ (2 ^ (k + 1)) = 1 := by
      rw [pow_succ 2 k, mul_comm (2 ^ k) 2]; exact pq_pow _
    simp only [A001566]
    push_cast
    rw [ih, pow_succ 2 (k + 1), pow_mul, pow_mul]
    exact sq_alg _ _ hpq

lemma sqrt5_ne : (√5 : ℝ) ≠ 0 := by positivity

lemma core_step (x z P Q s : ℝ) (hs : s ≠ 0) (h : P * Q = 1) :
    (x * P * P - z * Q * Q) / s + (x - z) / s = (P + Q) * ((x * P - z * Q) / s) := by
  field_simp
  linear_combination (z - x) * h

/-- Three-term relation along steps of `2e`. -/
lemma fib_step (e y : ℕ) :
    (Nat.fib (y + 2 * e + 2 * e) : ℝ) + Nat.fib y
      = (goldenRatio ^ (2 * e) + goldenConj ^ (2 * e)) * Nat.fib (y + 2 * e) := by
  rw [coe_fib_eq, coe_fib_eq, coe_fib_eq, pow_add, pow_add, pow_add, pow_add]
  exact core_step _ _ _ _ _ sqrt5_ne (pq_pow e)

lemma core_first (a b p q s : ℝ) (hs : s ≠ 0) (hab : a * b = -1) (h : (p * a) * (q * b) = 1) :
    ((p * a) * (p * a) * (p * a) * a - (q * b) * (q * b) * (q * b) * b) / s + (p - q) / s
      = ((p * a) * (p * a) + (q * b) * (q * b)) * (((p * a) * a - (q * b) * b) / s) := by
  field_simp
  linear_combination ((p * a) * b - (q * b) * a) * h + (p - q) * hab

lemma fib_first (m : ℕ) (hm : Even m) (h1 : 1 ≤ m) :
    (Nat.fib (m + m + m + 1) : ℝ) + Nat.fib (m - 1)
      = (goldenRatio ^ (2 * m) + goldenConj ^ (2 * m)) * Nat.fib (m + 1) := by
  obtain ⟨t, ht⟩ := hm
  have hpq : goldenRatio ^ m * goldenConj ^ m = 1 := by
    rw [ht, ← two_mul]; exact pq_pow t
  obtain ⟨s, rfl⟩ : ∃ s, m = s + 1 := ⟨m - 1, by omega⟩
  rw [show s + 1 - 1 = s by omega, coe_fib_eq, coe_fib_eq, coe_fib_eq, two_mul]
  simp only [pow_add, pow_one] at hpq ⊢
  exact core_first _ _ _ _ _ sqrt5_ne goldenRatio_mul_goldenConj hpq

lemma row_first (n : ℕ) (hn : 1 ≤ n) :
    (Nat.fib (2 ^ (n - 1) * 3 + 1) : ℚ) + Nat.fib (2 ^ (n - 1) - 1)
      = (A001566 (n - 1) : ℚ) * Nat.fib (2 ^ (n - 1) + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have key : (Nat.fib (2 ^ k * 3 + 1) : ℝ) + Nat.fib (2 ^ k - 1)
      = (A001566 k : ℝ) * Nat.fib (2 ^ k + 1) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num [A001566, Nat.fib]
    · have hev : Even (2 ^ k) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
      have := fib_first (2 ^ k) hev Nat.one_le_two_pow
      rw [luc, pow_succ 2 k, mul_comm (2 ^ k) 2, show 2 ^ k * 3 + 1 = 2 ^ k + 2 ^ k + 2 ^ k + 1 by ring]
      exact this
  exact_mod_cast key

lemma row_step (n j : ℕ) (hn : 1 ≤ n) :
    (Nat.fib (2 ^ (n - 1) * (2 * (j + 2) + 1) + 1) : ℚ) + Nat.fib (2 ^ (n - 1) * (2 * j + 1) + 1)
      = (A001566 (n - 1) : ℚ) * Nat.fib (2 ^ (n - 1) * (2 * (j + 1) + 1) + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have key : (Nat.fib (2 ^ k * (2 * (j + 2) + 1) + 1) : ℝ) + Nat.fib (2 ^ k * (2 * j + 1) + 1)
      = (A001566 k : ℝ) * Nat.fib (2 ^ k * (2 * (j + 1) + 1) + 1) := by
    have := fib_step (2 ^ k) (2 ^ k * (2 * j + 1) + 1)
    rw [luc, pow_succ 2 k, mul_comm (2 ^ k) 2,
      show 2 ^ k * (2 * (j + 2) + 1) + 1 = 2 ^ k * (2 * j + 1) + 1 + 2 * 2 ^ k + 2 * 2 ^ k by ring,
      show 2 ^ k * (2 * (j + 1) + 1) + 1 = 2 ^ k * (2 * j + 1) + 1 + 2 * 2 ^ k by ring]
    exact this
  exact_mod_cast key

theorem main' : ∀ n : ℕ, 1 ≤ n →
    PowerSeries.X * PowerSeries.mk (fun j => (A n (j + 1) : ℚ)) *
        (1 - (PowerSeries.C : ℚ →+* PowerSeries ℚ) (A001566 (n - 1) : ℚ) * PowerSeries.X +
          PowerSeries.X ^ 2) =
      PowerSeries.X * ((PowerSeries.C : ℚ →+* PowerSeries ℚ) (Nat.fib (2 ^ (n - 1) + 1) : ℚ) -
        (PowerSeries.C : ℚ →+* PowerSeries ℚ) (Nat.fib (2 ^ (n - 1) - 1) : ℚ) *
          PowerSeries.X) := by
  intro n hn
  rw [mul_assoc]
  congr 1
  have hD : (1 - (PowerSeries.C : ℚ →+* PowerSeries ℚ) (A001566 (n - 1) : ℚ) * PowerSeries.X +
          PowerSeries.X ^ 2 : PowerSeries ℚ)
      = PowerSeries.C (1 : ℚ) * PowerSeries.X ^ 0
        - PowerSeries.C (A001566 (n - 1) : ℚ) * PowerSeries.X ^ 1
        + PowerSeries.C (1 : ℚ) * PowerSeries.X ^ 2 := by
    simp
  have hN : ((PowerSeries.C : ℚ →+* PowerSeries ℚ) (Nat.fib (2 ^ (n - 1) + 1) : ℚ) -
        (PowerSeries.C : ℚ →+* PowerSeries ℚ) (Nat.fib (2 ^ (n - 1) - 1) : ℚ) * PowerSeries.X)
      = PowerSeries.C (Nat.fib (2 ^ (n - 1) + 1) : ℚ) * PowerSeries.X ^ 0
        - PowerSeries.C (Nat.fib (2 ^ (n - 1) - 1) : ℚ) * PowerSeries.X ^ 1 := by
    simp
  rw [hD, hN, mul_add, mul_sub]
  simp only [← mul_assoc, mul_comm (PowerSeries.mk _) (PowerSeries.C _)]
  simp only [mul_assoc]
  ext i
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk, PowerSeries.coeff_C, A]
  have h1 := row_first n hn
  rcases i with _ | _ | j
  · simp
  · simp
    linarith
  · have h2 := row_step n j hn
    simp
    have e1 : 2 * (j + 1 + 1 + 1) - 1 = 2 * (j + 2) + 1 := by omega
    have e2 : 2 * (j + 1 + 1) - 1 = 2 * (j + 1) + 1 := by omega
    have e3 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    simp only [e1, e2, e3] at *
    linarith

end OMA.P_oeis_a264745_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a264745_c2.main :=
  OMA.P_oeis_a264745_c2.main'
