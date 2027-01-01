import OMAStatements.S_oeis_a334995_c2
import Mathlib

/-
The recurrence (second conjunct) is the earlier edition's statement; lemmas Lz, cass, recjn,
G_eq and the proof of rec below are the proof of @Genbox (pull request 81250 of
lefttosolve2/open-math-agents), copied with the namespace renamed. The generating function:
the coefficient of x^n in G * D is a(n) - 10 a(n-1) - 31 a(n-2) + 190 a(n-3) + 236 a(n-4)
- 190 a(n-5) - 31 a(n-6) + 10 a(n-7) + a(n-8) (terms with index below 1 dropped); for n >= 9 it
is 0 by the recurrence, and for n <= 8 it is checked from a(1), ..., a(8).
-/

namespace OMA.P_oeis_a334995_c2

open OMA.S_oeis_a334995_c2

def Lz (n : ℕ) : ℤ := 2 * Nat.fib (n + 1) - Nat.fib n

lemma cass (n : ℕ) : (Nat.fib (n+1) : ℤ) ^ 2 - Nat.fib (n+1) * Nat.fib n - (Nat.fib n : ℤ) ^ 2 = (-1) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.fib_add_two, pow_succ]; push_cast; linear_combination -ih

lemma recjn (m n : ℕ) : (Nat.fib (m + 2 * n) : ℤ) = Lz n * Nat.fib (m + n) - (-1) ^ n * Nat.fib m := by
  have : ((-1 : ℝ)) ^ n = Real.goldenRatio ^ n * Real.goldenConj ^ n := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj]
  rw [← Int.cast_inj (α := ℝ)]
  push_cast [Lz, Real.coe_fib_eq, pow_add, pow_mul', this]
  rw [Real.goldenRatio, Real.goldenConj]
  field_simp
  ring

lemma G_eq (n : ℕ) :
    (a (n+1) : ℤ) = (Nat.fib (n+1) : ℤ) ^ 2 * Lz (n+1) * (5 * (Nat.fib (n+1) : ℤ) ^ 2 + 2 * (-1) ^ (n+1) - 2) := by
  have f2 := recjn 0 (n+1)
  have f3 := recjn (n+1) (n+1)
  have f4 := recjn (2*(n+1)) (n+1)
  have f5 := recjn (3*(n+1)) (n+1)
  have f6 := recjn (4*(n+1)) (n+1)
  have := cass (n+1)
  have hu : (1 : ℤ) ≤ Nat.fib (n+1) := by exact_mod_cast Nat.fib_pos.mpr n.succ_pos
  have hw : (Nat.fib (n+1) : ℤ) ≤ Nat.fib (n + 1 + 1) := by exact_mod_cast Nat.fib_le_fib_succ
  unfold a twiceArea F
  generalize n + 1 = k at *
  have hT := mul_nonneg (mul_nonneg (sq_nonneg (Nat.fib k : ℤ)) (by unfold Lz; linarith : 0 ≤ Lz k)) (show 0 ≤ 5*(Nat.fib k : ℤ)^2 + 2*(-1)^k - 2 by rcases neg_one_pow_eq_or ℤ k with h | h <;> rw [h] <;> nlinarith)
  unfold Lz at *
  ring_nf at *
  rw [Int.natCast_natAbs, f6, f5, f4, f3, f2, abs_eq hT]
  rcases neg_one_pow_eq_or ℤ k with h | h <;> rw [h] at this ⊢
  · left; linear_combination 4 * (2 * Nat.fib (1+k) - Nat.fib k : ℤ) * Nat.fib k ^ 2 * this
  · right; linear_combination -4 * (2 * Nat.fib (1+k) - Nat.fib k : ℤ) * Nat.fib k ^ 2 * this

theorem rec : ∀ n : ℕ, 9 ≤ n →
    (a n : ℤ) = 10 * a (n - 1) + 31 * a (n - 2) - 190 * a (n - 3) - 236 * a (n - 4)
      + 190 * a (n - 5) + 31 * a (n - 6) - 10 * a (n - 7) - a (n - 8) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
  have cs := OMA.P_oeis_a334995_c2.cass m
  simp only [Nat.reduceSubDiff, OMA.P_oeis_a334995_c2.G_eq, OMA.P_oeis_a334995_c2.Lz, Nat.fib_add_two, pow_succ]
  push_cast
  generalize (Nat.fib m : ℤ) = u at *
  generalize (Nat.fib (m + 1) : ℤ) = w at *
  generalize ((-1 : ℤ) ^ m) = e at *
  linear_combination -(-480 * w ^ 3 - 1320 * w ^ 2 * (u+w) - 360 * w * (u+w) ^ 2 + 840 * (u+w) ^ 3) * cs

theorem den (G : PowerSeries ℤ) :
    G * ((1 + 4 * PowerSeries.X - PowerSeries.X ^ 2) * (1 + PowerSeries.X - PowerSeries.X ^ 2) *
      (1 - 4 * PowerSeries.X - PowerSeries.X ^ 2) * (1 - 11 * PowerSeries.X - PowerSeries.X ^ 2))
    = G - (10 : ℤ) • (PowerSeries.X ^ 1 * G) - (31 : ℤ) • (PowerSeries.X ^ 2 * G)
      + (190 : ℤ) • (PowerSeries.X ^ 3 * G) + (236 : ℤ) • (PowerSeries.X ^ 4 * G)
      - (190 : ℤ) • (PowerSeries.X ^ 5 * G) - (31 : ℤ) • (PowerSeries.X ^ 6 * G)
      + (10 : ℤ) • (PowerSeries.X ^ 7 * G) + PowerSeries.X ^ 8 * G := by
  simp only [zsmul_eq_mul]; push_cast; ring

theorem num :
    (PowerSeries.X * (1 + PowerSeries.X ^ 2) * (1 + 5 * PowerSeries.X + 74 * PowerSeries.X ^ 2
      - 5 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4) : PowerSeries ℤ)
    = PowerSeries.X ^ 1 + (5 : ℤ) • PowerSeries.X ^ 2 + (75 : ℤ) • PowerSeries.X ^ 3
      + (75 : ℤ) • PowerSeries.X ^ 5 - (5 : ℤ) • PowerSeries.X ^ 6 + PowerSeries.X ^ 7 := by
  simp only [zsmul_eq_mul]; push_cast; ring

theorem gf :
    (PowerSeries.mk fun n : ℕ => if 1 ≤ n then (a n : ℤ) else 0) *
        ((1 + 4 * PowerSeries.X - PowerSeries.X ^ 2) * (1 + PowerSeries.X - PowerSeries.X ^ 2) *
          (1 - 4 * PowerSeries.X - PowerSeries.X ^ 2) * (1 - 11 * PowerSeries.X - PowerSeries.X ^ 2)) =
      PowerSeries.X * (1 + PowerSeries.X ^ 2) * (1 + 5 * PowerSeries.X + 74 * PowerSeries.X ^ 2
        - 5 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4) := by
  rw [den, num]
  ext n
  simp only [map_add, map_sub, map_zsmul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk,
    PowerSeries.coeff_X_pow, smul_eq_mul]
  rcases lt_or_ge n 9 with hn | hn
  · interval_cases n <;> simp <;> decide
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    have r := rec (m + 9) hn
    simp only [show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega,
      show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega,
      show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega,
      show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega] at r ⊢
    simp only [show 1 ≤ m + 9 by omega, show 2 ≤ m + 9 by omega, show 3 ≤ m + 9 by omega,
      show 4 ≤ m + 9 by omega, show 5 ≤ m + 9 by omega, show 6 ≤ m + 9 by omega,
      show 7 ≤ m + 9 by omega, show 8 ≤ m + 9 by omega, show 1 ≤ m + 8 by omega,
      show 1 ≤ m + 7 by omega, show 1 ≤ m + 6 by omega, show 1 ≤ m + 5 by omega,
      show 1 ≤ m + 4 by omega, show 1 ≤ m + 3 by omega, show 1 ≤ m + 2 by omega,
      show 1 ≤ m + 1 by omega, if_true, show m + 9 ≠ 1 by omega, show m + 9 ≠ 2 by omega,
      show m + 9 ≠ 3 by omega, show m + 9 ≠ 5 by omega, show m + 9 ≠ 6 by omega,
      show m + 9 ≠ 7 by omega, if_false, mul_zero, add_zero, sub_zero]
    linear_combination r

end OMA.P_oeis_a334995_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a334995_c2.main :=
  ⟨OMA.P_oeis_a334995_c2.gf, OMA.P_oeis_a334995_c2.rec⟩
