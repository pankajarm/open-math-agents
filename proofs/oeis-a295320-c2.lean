import OMAStatements.S_oeis_a295320_c2
import Mathlib

/-
Route. The recurrence: closed form of a(n) by induction in ℚ, then substitution; this part is the proof of
the earlier edition oeis-a295320 (pull request 28485 by @ivillar, and the version of
proofs/oeis-a295320.lean on main), reused with credit. The generating function: the denominator expands to
(1 - X)(1 - X^4)^3 = 1 - X - 3X^4 + 3X^5 + 3X^8 - 3X^9 - X^12 + X^13, so the coefficient of X^n of the
product is a(n) - a(n-1) - 3a(n-4) + ... + a(n-13) (terms with negative index dropped). For n ≥ 14 it is 0 by
the recurrence, and for n ≤ 13 it is checked term by term.
-/

namespace OMA.P_oeis_a295320_c2

def F (n K s : ℚ) : ℚ := n * (K * (K + 1) - s * K) - 2 * K * (K + 1) * (2 * K + 1) / 3 + 2 * s * K * (K + 1) - s ^ 2 * K

theorem S (n m s : ℕ) (hs : s < 2) (hm : m ≤ n) :
    ((∑ i ∈ Finset.Icc 1 m, i * (n - i) * ((i + s + 1) % 2) : ℕ) : ℚ) = F n ((m + s) / 2 : ℕ) s := by
  induction m with
  | zero => simp [F, show s / 2 = 0 by omega]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_add, ih (by omega), Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (show m + 1 ≤ n by omega)]
    rcases Nat.mod_two_eq_zero_or_one (m + s) with h | h
    · rw [show (m + 1 + s + 1) % 2 = 0 by omega, show (m + 1 + s) / 2 = (m + s) / 2 by omega]
      simp
    · have e : (m : ℚ) + 1 + s = 2 * ((m + s) / 2 : ℕ) + 2 := by norm_cast; omega
      rw [show (m + 1 + s + 1) % 2 = 1 by omega, show (m + 1 + s) / 2 = (m + s) / 2 + 1 by omega]
      simp only [F]
      push_cast
      linear_combination (n - m - 3 + s - 2 * ((m + s) / 2 : ℕ) : ℚ) * e

theorem closed (x : ℕ) :
    (OMA.S_oeis_a295320_c2.a x : ℚ) = F x ((x - (x % 4 : ℕ)) / 4) ((x + 1) % 2 : ℕ) := by
  rw [show ((x : ℚ) - (x % 4 : ℕ)) / 4 = (((x - 1) / 2 + (x + 1) % 2) / 2 : ℕ) by
    rw [div_eq_iff (by norm_num), sub_eq_iff_eq_add]; norm_cast; omega, ← S x _ _ (by omega) (by omega)]
  exact congrArg _ (Finset.sum_congr rfl fun i hi => by simp at hi; congr 1; omega)

theorem rec : ∀ n : ℕ, 13 < n →
      (OMA.S_oeis_a295320_c2.a n : ℤ) = OMA.S_oeis_a295320_c2.a (n - 1) + 3 * OMA.S_oeis_a295320_c2.a (n - 4) - 3 * OMA.S_oeis_a295320_c2.a (n - 5) - 3 * OMA.S_oeis_a295320_c2.a (n - 8) + 3 * OMA.S_oeis_a295320_c2.a (n - 9) +
        OMA.S_oeis_a295320_c2.a (n - 12) - OMA.S_oeis_a295320_c2.a (n - 13) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
  qify
  simp [closed, F, Nat.add_mod]
  ring

open OMA.S_oeis_a295320_c2 PowerSeries

theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) ^ 4 * (1 + X) ^ 3 * (1 + X ^ 2) ^ 3) =
      X ^ 4 * (3 + 3 * X - X ^ 2 + 5 * X ^ 3 + 3 * X ^ 4 + 3 * X ^ 5 - X ^ 6 + X ^ 7) := by
  set A := PowerSeries.mk (fun n => (a n : ℚ))
  have hD : ((1 - X) ^ 4 * (1 + X) ^ 3 * (1 + X ^ 2) ^ 3 : ℚ⟦X⟧) =
      1 - X - 3 * X ^ 4 + 3 * X ^ 5 + 3 * X ^ 8 - 3 * X ^ 9 - X ^ 12 + X ^ 13 := by ring
  have hL : A * (1 - X - 3 * X ^ 4 + 3 * X ^ 5 + 3 * X ^ 8 - 3 * X ^ 9 - X ^ 12 + X ^ 13) =
      A - A * X ^ 1 - 3 * (A * X ^ 4) + 3 * (A * X ^ 5) + 3 * (A * X ^ 8) - 3 * (A * X ^ 9)
        - A * X ^ 12 + A * X ^ 13 := by ring
  have hR : (X ^ 4 * (3 + 3 * X - X ^ 2 + 5 * X ^ 3 + 3 * X ^ 4 + 3 * X ^ 5 - X ^ 6 + X ^ 7) : ℚ⟦X⟧) =
      3 * X ^ 4 + 3 * X ^ 5 - X ^ 6 + 5 * X ^ 7 + 3 * X ^ 8 + 3 * X ^ 9 - X ^ 10 + X ^ 11 := by ring
  rw [hD, hL, hR]
  ext n
  have h3 : ∀ f : ℚ⟦X⟧, coeff n (3 * f) = 3 * coeff n f := fun f => by
    rw [← map_ofNat C 3, coeff_C_mul]
  have h5 : ∀ f : ℚ⟦X⟧, coeff n (5 * f) = 5 * coeff n f := fun f => by
    rw [← map_ofNat C 5, coeff_C_mul]
  simp only [map_add, map_sub, coeff_mul_X_pow', h3, h5, PowerSeries.coeff_X_pow, A, PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 14 with hn | hn
  · interval_cases n <;> simp [a, Finset.sum_Icc_succ_top] <;> norm_num
  · have r := rec n (by omega)
    simp only [show 1 ≤ n by omega, show 4 ≤ n by omega, show 5 ≤ n by omega, show 8 ≤ n by omega,
      show 9 ≤ n by omega, show 12 ≤ n by omega, show 13 ≤ n by omega, if_true]
    simp only [show n ≠ 4 by omega, show n ≠ 5 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega,
      show n ≠ 8 by omega, show n ≠ 9 by omega, show n ≠ 10 by omega, show n ≠ 11 by omega, if_false]
    have r' : ((a n : ℤ) : ℚ) = ((a (n - 1) + 3 * a (n - 4) - 3 * a (n - 5) - 3 * a (n - 8) + 3 * a (n - 9) +
        a (n - 12) - a (n - 13) : ℤ) : ℚ) := by rw [r]
    push_cast at r'
    linarith

end OMA.P_oeis_a295320_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a295320_c2.main :=
  ⟨OMA.P_oeis_a295320_c2.rec, OMA.P_oeis_a295320_c2.gf⟩
