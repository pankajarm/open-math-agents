import OMAStatements.S_oeis_a296159_c2
import Mathlib

/-
Route. A step identity a(m+5) = a(m+1) + m/2 + 2 - ((m+1)/2) mod 2 (taken, with credit, from the proof of
the earlier edition oeis-a296159 upstream: @ivillar, pull request 13402, as shortened by @vubui,
@jured100 and @Ixionnyu in pull requests 50537, 109841 and 384202) gives Barker's recurrence for n > 9; the first ten coefficients
are computed directly. Then compare coefficients, using
(1 - x)^3 (1 + x)^2 (1 + x^2)^2 = 1 - x - 2x^4 + 2x^5 + x^8 - x^9.
-/

namespace OMA.P_oeis_a296159_c2

open OMA.S_oeis_a296159_c2 PowerSeries

theorem step (m : ℕ) : a (m + 5) = a (m + 1) + m / 2 + 2 - (m + 1) / 2 % 2 := by
  rw [a, a, show (m + 5 - 1) / 2 = m / 2 + 1 + 1 by omega, Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel, Finset.sum_congr rfl fun i hi =>
    show i * ((m + 5 - i) % 2) = i * ((m + 1 - i) % 2) by
      have := Finset.mem_Icc.1 hi
      congr 1
      omega]
  rcases Nat.mod_two_eq_zero_or_one (m + 5 - (m / 2 + 1)) with e | e <;> grind

theorem recur (m : ℕ) :
    (a (m + 10) : ℤ) = a (m + 9) + 2 * a (m + 6) - 2 * a (m + 5) - a (m + 2) + a (m + 1) := by
  have := step (m + 5); have := step (m + 4); have := step (m + 1); have := step m
  grind

/-- The series of the statement. -/
noncomputable def f : ℤ⟦X⟧ := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ))

theorem coeff_f (n : ℕ) : coeff n f = if n = 0 then (0 : ℤ) else (a n : ℤ) := by
  simp [f]

end OMA.P_oeis_a296159_c2

open OMA.S_oeis_a296159_c2 OMA.P_oeis_a296159_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a296159_c2.main := by
  change f * _ = _
  have hL : f * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2) ^ 2) =
      f - f * X ^ 1 - f * X ^ 4 - f * X ^ 4 + f * X ^ 5 + f * X ^ 5 + f * X ^ 8 - f * X ^ 9 := by
    ring
  have hR : (X ^ 4 * (1 + X - X ^ 2 + X ^ 3) : ℤ⟦X⟧) = X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7 := by ring
  rw [hL, hR]
  ext n
  simp only [map_sub, map_add, coeff_mul_X_pow', coeff_X_pow, coeff_f]
  rcases Nat.lt_or_ge n 10 with h | h
  · interval_cases n <;> simp [a] <;> decide
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
    have := recur m
    simp only [show m + 10 - 1 = m + 9 by omega, show m + 10 - 4 = m + 6 by omega,
      show m + 10 - 5 = m + 5 by omega, show m + 10 - 8 = m + 2 by omega,
      show m + 10 - 9 = m + 1 by omega]
    simp
    omega
