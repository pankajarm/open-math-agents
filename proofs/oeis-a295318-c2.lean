import OMAStatements.S_oeis_a295318_c2
import Mathlib

/-
Route. The recurrence: with K = floor(floor((n-1)/2)/2), the summed i are 2, 4, ..., 2K, so
a(n) = n K (K+1) - 2K(K+1)(2K+1)/3 (induction on the upper limit, in ℚ); this is the idea of the proof
of oeis-a295318 on main (pull request 197536, @hamehrabi). K grows by 1 when n grows by 4, and the
recurrence is checked by substituting the closed form.
The generating function: (1-x)^4 (1+x)^3 (1+x^2)^3 = (1-x)(1-x^4)^3
= 1 - x - 3x^4 + 3x^5 + 3x^8 - 3x^9 - x^12 + x^13, so the coefficient of x^n in the product is the
left side minus the right side of the recurrence (with a(m) = 0 for m <= 0). It is 0 for n > 13 by the
recurrence, and for n <= 13 it is checked from the values a(0..13).
-/

namespace OMA.P_oeis_a295318_c2

open OMA.S_oeis_a295318_c2 PowerSeries

theorem partialSum (n m : ℕ) (hm : m ≤ n) :
    ((∑ i ∈ Finset.Icc 1 m, i * (n - i) * ((i + 1) % 2) : ℕ) : ℚ) =
      (n : ℚ) * ((m / 2 : ℕ) : ℚ) * (((m / 2 : ℕ) : ℚ) + 1) -
        2 * ((m / 2 : ℕ) : ℚ) * (((m / 2 : ℕ) : ℚ) + 1) * (2 * ((m / 2 : ℕ) : ℚ) + 1) / 3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_add, ih (by omega), Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (show m + 1 ≤ n by omega)]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · rw [show (m + 1 + 1) % 2 = 0 by omega, show (m + 1) / 2 = m / 2 by omega]
      generalize m / 2 = K
      push_cast
      ring
    · have e : (m : ℚ) + 1 = 2 * ((m / 2 : ℕ) : ℚ) + 2 := by
        have : m + 1 = 2 * (m / 2) + 2 := by omega
        exact_mod_cast this
      rw [show (m + 1 + 1) % 2 = 1 by omega, show (m + 1) / 2 = m / 2 + 1 by omega]
      generalize m / 2 = K at e ⊢
      push_cast
      rw [e]
      ring

theorem closed (x : ℕ) : (a x : ℚ) =
    (x : ℚ) * ((((x - 1) / 2) / 2 : ℕ) : ℚ) * (((((x - 1) / 2) / 2 : ℕ) : ℚ) + 1) -
      2 * ((((x - 1) / 2) / 2 : ℕ) : ℚ) * (((((x - 1) / 2) / 2 : ℕ) : ℚ) + 1) *
        (2 * ((((x - 1) / 2) / 2 : ℕ) : ℚ) + 1) / 3 := by
  unfold a
  exact partialSum x ((x - 1) / 2) (by omega)

theorem recurrence : ∀ n : ℕ, 13 < n →
    (a n : ℤ) = a (n - 1) + 3 * a (n - 4) - 3 * a (n - 5) - 3 * a (n - 8) + 3 * a (n - 9) +
      a (n - 12) - a (n - 13) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
  simp only [Nat.reduceSubDiff]
  have key : ((a (m + 13) : ℤ) : ℚ) = (((a (m + 12) : ℤ) + 3 * a (m + 9) -
      3 * a (m + 8) - 3 * a (m + 5) + 3 * a (m + 4) + a (m + 1) -
      a m : ℤ) : ℚ) := by
    push_cast
    simp only [closed, show (((m + 13) - 1) / 2) / 2 = (((m + 1) - 1) / 2) / 2 + 3 by omega,
      show (((m + 9) - 1) / 2) / 2 = (((m + 1) - 1) / 2) / 2 + 2 by omega,
      show (((m + 5) - 1) / 2) / 2 = (((m + 1) - 1) / 2) / 2 + 1 by omega,
      show (((m + 12) - 1) / 2) / 2 = ((m - 1) / 2) / 2 + 3 by omega,
      show (((m + 8) - 1) / 2) / 2 = ((m - 1) / 2) / 2 + 2 by omega,
      show (((m + 4) - 1) / 2) / 2 = ((m - 1) / 2) / 2 + 1 by omega]
    generalize (((m + 1) - 1) / 2) / 2 = A
    generalize ((m - 1) / 2) / 2 = B
    push_cast
    ring
  exact_mod_cast key

/-- The coefficient of `x^n` of the series times `x^k` is `a(n - k)` (natural subtraction is harmless,
since `a 0 = 0`). -/
theorem coeff_shift (n k : ℕ) :
    coeff n (mk (fun m => (a m : ℚ)) * X ^ k) = (a (n - k) : ℚ) := by
  rw [coeff_mul_X_pow', coeff_mk]
  split_ifs with h
  · rfl
  · rw [show n - k = 0 by omega]
    simp [a]

theorem gf :
    mk (fun n => (a n : ℚ)) * ((1 - X) ^ 4 * (1 + X) ^ 3 * (1 + X ^ 2) ^ 3) =
      2 * X ^ 5 * (3 + X + X ^ 2 + X ^ 3 + 2 * X ^ 4) := by
  set S : ℚ⟦X⟧ := mk (fun m => (a m : ℚ)) with hS
  have hL : S * ((1 - X) ^ 4 * (1 + X) ^ 3 * (1 + X ^ 2) ^ 3) =
      S * X ^ 0 - S * X ^ 1 - C (3 : ℚ) * (S * X ^ 4) + C (3 : ℚ) * (S * X ^ 5) +
        C (3 : ℚ) * (S * X ^ 8) - C (3 : ℚ) * (S * X ^ 9) - S * X ^ 12 + S * X ^ 13 := by
    simp only [map_ofNat]
    ring
  have hR : (2 * X ^ 5 * (3 + X + X ^ 2 + X ^ 3 + 2 * X ^ 4) : ℚ⟦X⟧) =
      C (6 : ℚ) * X ^ 5 + C (2 : ℚ) * X ^ 6 + C (2 : ℚ) * X ^ 7 + C (2 : ℚ) * X ^ 8 +
        C (4 : ℚ) * X ^ 9 := by
    simp only [map_ofNat]
    ring
  rw [hL, hR]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_shift, coeff_X_pow, hS]
  rcases lt_or_ge 13 n with hn | hn
  · have r := recurrence n hn
    have r' : (a n : ℚ) = a (n - 1) + 3 * a (n - 4) - 3 * a (n - 5) - 3 * a (n - 8) +
        3 * a (n - 9) + a (n - 12) - a (n - 13) := by exact_mod_cast r
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), Nat.sub_zero, r']
    ring
  · interval_cases n <;> simp [a, Finset.sum_Icc_succ_top] <;> norm_num

end OMA.P_oeis_a295318_c2

open OMA.P_oeis_a295318_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a295318_c2.main :=
  ⟨gf, recurrence⟩
