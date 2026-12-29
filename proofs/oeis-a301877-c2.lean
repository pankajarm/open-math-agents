import OMAStatements.S_oeis_a301877_c2

/-!
Proof outline. Write N for Narayana's cows sequence. The sizes of the groups before group
n ≥ 2 add up to N(n), so group n starts at N(n) + 1 and has N(n-2) terms, and
2 a(n) = N(n-2) (2 N(n) + N(n-2) + 1). The denominator of the generating function is
1 - 2x - 3x^3 + 3x^4 + 3x^5 + 3x^6 - x^8 - x^9. For n ≥ 11 the coefficient of x^n in the
product is a combination of a(n-9), ..., a(n) that vanishes identically once every N(k) is
written through three consecutive values, by N(k+3) = N(k+2) + N(k). For n ≤ 10 the
coefficients are checked with the values a(1..10).
-/

namespace OMA.P_oeis_a301877_c2

open OMA.S_oeis_a301877_c2
open PowerSeries Finset

theorem N_rec (k : ℕ) : N (k + 3) = N (k + 2) + N k := rfl

theorem sumN (m : ℕ) : ∑ k ∈ range m, N k + 1 = N (m + 2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sum_range_succ, N_rec]
    omega

theorem size_shift (i : ℕ) : size (i + 2) = N i := by
  unfold size
  rw [if_neg (by omega)]
  simp

theorem first_eq (m : ℕ) : first (m + 2) = N (m + 2) + 1 := by
  unfold first
  rw [sum_Ico_eq_sum_range, show m + 2 - 1 = m + 1 by omega, sum_range_succ']
  have h1 : ∀ i ∈ range m, size (1 + (i + 1)) = N i := by
    intro i _
    rw [show 1 + (i + 1) = i + 2 by ring, size_shift]
  rw [sum_congr rfl h1]
  have h2 : size (1 + 0) = 1 := by decide
  rw [h2]
  have h3 : (range m).sum N + 1 = N (m + 2) := sumN m
  omega

theorem gauss (c s : ℕ) : 2 * ∑ j ∈ range s, (c + j) + s = s * (2 * c + s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ]
    nlinarith [ih]

theorem closed (m : ℕ) :
    2 * (a (m + 2) : ℤ) = (N m : ℤ) * (2 * (N (m + 2) : ℤ) + (N m : ℤ) + 1) := by
  have h := gauss (N (m + 2) + 1) (N m)
  have ha : a (m + 2) = ∑ j ∈ range (N m), (N (m + 2) + 1 + j) := by
    unfold a
    rw [size_shift, first_eq]
  rw [← ha] at h
  have hz : (2 * (a (m + 2) : ℤ)) + (N m : ℤ) = (N m : ℤ) * (2 * ((N (m + 2) : ℤ) + 1) + (N m : ℤ)) := by
    exact_mod_cast h
  linarith

/-- The combination of ten consecutive terms that the denominator gives. -/
theorem comb (m : ℕ) :
    (1) * (a (m + 11) : ℤ) + (-2) * (a (m + 10) : ℤ) + (-3) * (a (m + 8) : ℤ) + (3) * (a (m + 7) : ℤ) + (3) * (a (m + 6) : ℤ) + (3) * (a (m + 5) : ℤ) + (-1) * (a (m + 3) : ℤ) + (-1) * (a (m + 2) : ℤ) = 0 := by
  have e2 := closed (m + 0)
  rw [show m + 0 + 2 = m + 2 by ring] at e2
  have e3 := closed (m + 1)
  rw [show m + 1 + 2 = m + 3 by ring] at e3
  have e4 := closed (m + 2)
  rw [show m + 2 + 2 = m + 4 by ring] at e4
  have e5 := closed (m + 3)
  rw [show m + 3 + 2 = m + 5 by ring] at e5
  have e6 := closed (m + 4)
  rw [show m + 4 + 2 = m + 6 by ring] at e6
  have e7 := closed (m + 5)
  rw [show m + 5 + 2 = m + 7 by ring] at e7
  have e8 := closed (m + 6)
  rw [show m + 6 + 2 = m + 8 by ring] at e8
  have e9 := closed (m + 7)
  rw [show m + 7 + 2 = m + 9 by ring] at e9
  have e10 := closed (m + 8)
  rw [show m + 8 + 2 = m + 10 by ring] at e10
  have e11 := closed (m + 9)
  rw [show m + 9 + 2 = m + 11 by ring] at e11
  have r3 : (N (m + 3) : ℤ) = N (m + 2) + N m := by exact_mod_cast N_rec m
  have r4 : (N (m + 4) : ℤ) = N (m + 3) + N (m + 1) := by exact_mod_cast N_rec (m + 1)
  have r5 : (N (m + 5) : ℤ) = N (m + 4) + N (m + 2) := by exact_mod_cast N_rec (m + 2)
  have r6 : (N (m + 6) : ℤ) = N (m + 5) + N (m + 3) := by exact_mod_cast N_rec (m + 3)
  have r7 : (N (m + 7) : ℤ) = N (m + 6) + N (m + 4) := by exact_mod_cast N_rec (m + 4)
  have r8 : (N (m + 8) : ℤ) = N (m + 7) + N (m + 5) := by exact_mod_cast N_rec (m + 5)
  have r9 : (N (m + 9) : ℤ) = N (m + 8) + N (m + 6) := by exact_mod_cast N_rec (m + 6)
  have r10 : (N (m + 10) : ℤ) = N (m + 9) + N (m + 7) := by exact_mod_cast N_rec (m + 7)
  have r11 : (N (m + 11) : ℤ) = N (m + 10) + N (m + 8) := by exact_mod_cast N_rec (m + 8)
  generalize (N m : ℤ) = n0 at *
  generalize (N (m + 1) : ℤ) = n1 at *
  generalize (N (m + 2) : ℤ) = n2 at *
  generalize (N (m + 3) : ℤ) = n3 at *
  generalize (N (m + 4) : ℤ) = n4 at *
  generalize (N (m + 5) : ℤ) = n5 at *
  generalize (N (m + 6) : ℤ) = n6 at *
  generalize (N (m + 7) : ℤ) = n7 at *
  generalize (N (m + 8) : ℤ) = n8 at *
  generalize (N (m + 9) : ℤ) = n9 at *
  generalize (N (m + 10) : ℤ) = n10 at *
  generalize (N (m + 11) : ℤ) = n11 at *
  subst r3 r4 r5 r6 r7 r8 r9 r10 r11
  have h2 : 2 * ((1) * (a (m + 11) : ℤ) + (-2) * (a (m + 10) : ℤ) + (-3) * (a (m + 8) : ℤ) + (3) * (a (m + 7) : ℤ) + (3) * (a (m + 6) : ℤ) + (3) * (a (m + 5) : ℤ) + (-1) * (a (m + 3) : ℤ) + (-1) * (a (m + 2) : ℤ)) = 0 := by
    linear_combination (1) * e11 + (-2) * e10 + (-3) * e8 + (3) * e7 + (3) * e6 + (3) * e5 + (-1) * e3 + (-1) * e2
  omega

theorem a_1 : a 1 = 1 := by decide
theorem a_2 : a 2 = 2 := by decide
theorem a_3 : a 3 = 3 := by decide
theorem a_4 : a 4 = 4 := by decide
theorem a_5 : a 5 = 11 := by decide
theorem a_6 : a 6 = 24 := by decide
theorem a_7 : a 7 = 46 := by decide
theorem a_8 : a 8 = 99 := by decide
theorem a_9 : a 9 = 216 := by decide
theorem a_10 : a 10 = 455 := by decide

theorem coeff_lhs (f : ℕ → ℤ) (n : ℕ) :
    coeff n (PowerSeries.mk f * ((1 + X ^ 2 - X ^ 3) * (1 - X - X ^ 3) * (1 - X - 2 * X ^ 2 - X ^ 3))) =
      f n - 2 * (if 1 ≤ n then f (n - 1) else 0) - 3 * (if 3 ≤ n then f (n - 3) else 0) +
        3 * (if 4 ≤ n then f (n - 4) else 0) + 3 * (if 5 ≤ n then f (n - 5) else 0) +
        3 * (if 6 ≤ n then f (n - 6) else 0) - (if 8 ≤ n then f (n - 8) else 0) -
        (if 9 ≤ n then f (n - 9) else 0) := by
  have e : PowerSeries.mk f * ((1 + X ^ 2 - X ^ 3) * (1 - X - X ^ 3) * (1 - X - 2 * X ^ 2 - X ^ 3)) =
      PowerSeries.mk f - C 2 * (PowerSeries.mk f * X ^ 1) - C 3 * (PowerSeries.mk f * X ^ 3) + C 3 * (PowerSeries.mk f * X ^ 4) +
        C 3 * (PowerSeries.mk f * X ^ 5) + C 3 * (PowerSeries.mk f * X ^ 6) - PowerSeries.mk f * X ^ 8 - PowerSeries.mk f * X ^ 9 := by
    simp only [map_ofNat]
    ring
  rw [e]
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk]

theorem coeff_rhs (n : ℕ) :
    coeff n (X * (1 - X) * (1 + X - 5 * X ^ 3 - 5 * X ^ 4 - 3 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + X ^ 8) :
        PowerSeries ℤ) =
      (if n = 1 then 1 else 0) - (if n = 3 then 1 else 0) - (if n = 4 then 5 else 0) +
      (if n = 6 then 2 else 0) + (if n = 7 then 4 else 0) + (if n = 8 then 1 else 0) -
      (if n = 9 then 1 else 0) - (if n = 10 then 1 else 0) := by
  have hN : (X * (1 - X) * (1 + X - 5 * X ^ 3 - 5 * X ^ 4 - 3 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + X ^ 8) :
        PowerSeries ℤ) =
      X ^ 1 - X ^ 3 - C 5 * X ^ 4 + C 2 * X ^ 6 + C 4 * X ^ 7 + X ^ 8 - X ^ 9 - X ^ 10 := by
    simp only [map_ofNat]
    ring
  rw [hN]
  simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow]
  simp only [mul_ite, mul_one, mul_zero]

theorem main' :
    PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℤ)) *
        ((1 + X ^ 2 - X ^ 3) * (1 - X - X ^ 3) * (1 - X - 2 * X ^ 2 - X ^ 3)) =
      (X * (1 - X) * (1 + X - 5 * X ^ 3 - 5 * X ^ 4 - 3 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + X ^ 8) :
        PowerSeries ℤ) := by
  ext n
  rw [coeff_lhs, coeff_rhs]
  rcases Nat.lt_or_ge n 11 with h | h
  · interval_cases n <;>
      simp [a_1, a_2, a_3, a_4, a_5, a_6, a_7, a_8, a_9, a_10]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
    have hc := comb m
    have c1 : 1 ≤ m + 11 := by omega
    have c3 : 3 ≤ m + 11 := by omega
    have c4 : 4 ≤ m + 11 := by omega
    have c5 : 5 ≤ m + 11 := by omega
    have c6 : 6 ≤ m + 11 := by omega
    have c8 : 8 ≤ m + 11 := by omega
    have c9 : 9 ≤ m + 11 := by omega
    have z0 : ¬ m + 11 = 0 := by omega
    have z1 : ¬ m + 11 - 1 = 0 := by omega
    have z3 : ¬ m + 11 - 3 = 0 := by omega
    have z4 : ¬ m + 11 - 4 = 0 := by omega
    have z5 : ¬ m + 11 - 5 = 0 := by omega
    have z6 : ¬ m + 11 - 6 = 0 := by omega
    have z8 : ¬ m + 11 - 8 = 0 := by omega
    have z9 : ¬ m + 11 - 9 = 0 := by omega
    have q1 : ¬ m + 11 = 1 := by omega
    have q3 : ¬ m + 11 = 3 := by omega
    have q4 : ¬ m + 11 = 4 := by omega
    have q6 : ¬ m + 11 = 6 := by omega
    have q7 : ¬ m + 11 = 7 := by omega
    have q8 : ¬ m + 11 = 8 := by omega
    have q9 : ¬ m + 11 = 9 := by omega
    have q10 : ¬ m + 11 = 10 := by omega
    simp only [if_pos c1, if_pos c3, if_pos c4, if_pos c5, if_pos c6, if_pos c8, if_pos c9,
      if_neg z0, if_neg z1, if_neg z3, if_neg z4, if_neg z5, if_neg z6, if_neg z8, if_neg z9,
      if_neg q1, if_neg q3, if_neg q4, if_neg q6, if_neg q7, if_neg q8, if_neg q9, if_neg q10]
    rw [show m + 11 - 1 = m + 10 by omega, show m + 11 - 3 = m + 8 by omega,
      show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega,
      show m + 11 - 6 = m + 5 by omega, show m + 11 - 8 = m + 3 by omega,
      show m + 11 - 9 = m + 2 by omega]
    linarith

end OMA.P_oeis_a301877_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a301877_c2.main := OMA.P_oeis_a301877_c2.main'
