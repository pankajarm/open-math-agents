import OMAStatements.S_oeis_a027116_c2
import Mathlib

/-
Route. The recurrence: the lemma `L` and its use are the proof of oeis-a027116 on main (pull requests
19369, 36232, 44583, 402612; see the statement's docstring), adapted to this namespace. Row n + 3
of the triangle agrees with the tribonacci-type sequence t up to k = n + 6, except for the
corrections 4 and 4n + 17 at k = n + 5 and k = n + 6.
The generating function: (1-x)^2 (1-x-x^2-x^3) = 1 - 3x + 2x^2 + x^4 - x^5, so the coefficient of
x^n of the product is the left side minus the right side of the recurrence (with the terms of index
< 3 taken as 0). It is 0 for n >= 8 by the recurrence, and for n < 8 it is checked from the values
a(3..7) = 7, 23, 56, 120, 241.
-/

namespace OMA.P_oeis_a027116_c2

open OMA.S_oeis_a027116_c2 PowerSeries

def t : ℕ → ℕ
  | 0 | 1 => 1
  | 2 => 2
  | n + 3 => t n + t (n + 1) + t (n + 2)

theorem L {n k} (hk : k ≤ n + 6) :
    T (n + 3) k + (if k = n + 5 then 4 else if k = n + 6 then 4 * n + 17 else 0) = t k := by
  induction n generalizing k with
  | zero => interval_cases k <;> rfl
  | succ n ih =>
    match k with
    | 0 | 1 | 2 => rfl
    | j + 3 =>
      rw [T, t]
      grind

theorem recurrence : ∀ n : ℕ, 8 ≤ n →
    (a n : ℤ) = 3 * a (n - 1) - 2 * a (n - 2) - a (n - 4) + a (n - 5) := fun n hn => by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have := @L (m + 5) _ le_rfl
  have := @L (m + 4) _ le_rfl
  have := @L (m + 3) _ le_rfl
  have := @L (m + 1) _ le_rfl
  have := @L m _ le_rfl
  simp [t, a] at *; ring_nf at *
  omega

/-- The sequence with the terms of index `< 3` set to 0. -/
def b (n : ℕ) : ℤ := if n < 3 then 0 else (a n : ℤ)

theorem coeff_shift (n k : ℕ) :
    coeff n (mk b * X ^ k) = if k ≤ n then b (n - k) else 0 := by
  rw [coeff_mul_X_pow', coeff_mk]

theorem gf :
    mk (fun n => if n < 3 then (0 : ℤ) else (a n : ℤ)) *
        ((1 - X) ^ 2 * (1 - X - X ^ 2 - X ^ 3)) =
      X ^ 3 * (7 + 2 * X + X ^ 2 - 2 * X ^ 3) := by
  change mk b * _ = _
  have hL : mk b * ((1 - X) ^ 2 * (1 - X - X ^ 2 - X ^ 3)) =
      mk b * X ^ 0 - C (3 : ℤ) * (mk b * X ^ 1) + C (2 : ℤ) * (mk b * X ^ 2) +
        mk b * X ^ 4 - mk b * X ^ 5 := by
    simp only [map_ofNat]
    ring
  have hR : (X ^ 3 * (7 + 2 * X + X ^ 2 - 2 * X ^ 3) : ℤ⟦X⟧) =
      C (7 : ℤ) * X ^ 3 + C (2 : ℤ) * X ^ 4 + X ^ 5 - C (2 : ℤ) * X ^ 6 := by
    simp only [map_ofNat]
    ring
  rw [hL, hR]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_shift, coeff_X_pow]
  rcases lt_or_ge n 8 with hn | hn
  · interval_cases n <;> simp [b] <;> decide
  · have r := recurrence n hn
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
      if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp only [b, Nat.sub_zero, if_neg (show ¬ n < 3 by omega), if_neg (show ¬ n - 1 < 3 by omega),
      if_neg (show ¬ n - 2 < 3 by omega), if_neg (show ¬ n - 4 < 3 by omega),
      if_neg (show ¬ n - 5 < 3 by omega)]
    rw [r]
    ring

end OMA.P_oeis_a027116_c2

open OMA.P_oeis_a027116_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a027116_c2.main :=
  ⟨gf, recurrence⟩
