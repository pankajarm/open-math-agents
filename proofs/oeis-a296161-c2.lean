import OMAStatements.S_oeis_a296161_c2
import Mathlib

/-
Route. The recurrence: the closed form a(n) = k(n - k) with k = floor((floor(n/2)+1)/2), as in the
earlier proofs of oeis-a296161 (@ivillar, shortened by jacksundaynature and Ixionnyu). The generating
function: the denominator is 1 - x - 2x^4 + 2x^5 + x^8 - x^9, so the coefficient of x^n of the series
times the denominator is the recurrence's left side minus its right side for n >= 10, and a direct
computation for n <= 9.
-/

namespace OMA.P_oeis_a296161_c2

open OMA.S_oeis_a296161_c2 PowerSeries

theorem rec (n : ℕ) (hn : 9 < n) :
    (a n : ℤ) = a (n - 1) + 2 * a (n - 4) - 2 * a (n - 5) - a (n - 8) + a (n - 9) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 10 ≤ n from hn)
  have p : ∀ i c, (2*i+c)/2 = i + c/2 := by omega
  have s (n m : ℕ) (hm : m ≤ n) : ((∑ i ∈ Finset.Icc 1 m, (n - i) * (i % 2) : ℕ) : ℤ) =
      ((m+1)/2 : ℕ) * (n - ((m+1)/2 : ℕ)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_add, ih (by omega)]
      obtain ⟨j, rfl | rfl⟩ := m.even_or_odd' <;>
        simp [add_assoc, p, Nat.cast_sub hm, Nat.add_mod] <;> ring
  have g : ∀ x, ((x+4)/2+1)/2 = (x/2+1)/2 + 1 := by omega
  simp only [a, s _ _ (Nat.div_le_self _ 2), g, Nat.reduceSubDiff]
  push_cast
  ring

theorem den :
    ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2) ^ 2 : PowerSeries ℚ) =
      1 - X - 2 * X ^ 4 + 2 * X ^ 5 + X ^ 8 - X ^ 9 := by
  ring

theorem small : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 1 ∧ a 3 = 2 ∧ a 4 = 3 ∧ a 5 = 4 ∧ a 6 = 8 ∧
    a 7 = 10 ∧ a 8 = 12 ∧ a 9 = 14 := by
  decide

theorem gf :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) =
      X ^ 2 * (1 + X + X ^ 2 + X ^ 3 + 2 * X ^ 4) *
        ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2) ^ 2 : PowerSeries ℚ)⁻¹ := by
  have hF : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) =
      PowerSeries.mk (fun n => (a n : ℚ)) := by
    ext n
    rcases Nat.eq_zero_or_pos n with rfl | _
    · simp [small.1]
    · simp [Nat.pos_iff_ne_zero.mp ‹_›]
  rw [hF, PowerSeries.eq_mul_inv_iff_mul_eq (by simp), den]
  ext n
  have hexp : PowerSeries.mk (fun n => (a n : ℚ)) * (1 - X - 2 * X ^ 4 + 2 * X ^ 5 + X ^ 8 - X ^ 9) =
      PowerSeries.mk (fun n => (a n : ℚ)) - PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 1
        - (2 : ℚ) • (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 4)
        + (2 : ℚ) • (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 5)
        + PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 8
        - PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 9 := by
    simp only [smul_eq_C_mul, map_ofNat]
    ring
  have hnum : (X ^ 2 * (1 + X + X ^ 2 + X ^ 3 + 2 * X ^ 4) : PowerSeries ℚ) =
      X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + (2 : ℚ) • X ^ 6 := by
    simp only [smul_eq_C_mul, map_ofNat]
    ring
  rw [hexp, hnum]
  simp only [map_sub, map_add, LinearMap.map_smul, coeff_mul_X_pow', coeff_mk, coeff_X_pow,
    smul_eq_mul]
  by_cases h : n ≤ 9
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := small
    interval_cases n <;> simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] <;> norm_num
  · have r := rec n (by omega)
    have r' : (a n : ℚ) = a (n - 1) + 2 * a (n - 4) - 2 * a (n - 5) - a (n - 8) + a (n - 9) := by
      exact_mod_cast r
    simp only [show 1 ≤ n by omega, show 4 ≤ n by omega, show 5 ≤ n by omega, show 8 ≤ n by omega,
      show 9 ≤ n by omega, if_true, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega,
      show n ≠ 5 by omega, show n ≠ 6 by omega, if_false]
    linarith

end OMA.P_oeis_a296161_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a296161_c2.main :=
  ⟨OMA.P_oeis_a296161_c2.rec, OMA.P_oeis_a296161_c2.gf⟩
