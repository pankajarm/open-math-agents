import OMAStatements.S_oeis_a267187_c2
import Mathlib

namespace OMA.P_oeis_a267187_c2
open OMA.S_oeis_a267187_c2 PowerSeries

lemma T_zero (j : ℕ) : T 0 j = 0 := by rw [T]; simp
lemma T_self (i : ℕ) : T i i = 0 := by rw [T]; simp
lemma T_gt {i j : ℕ} (h : j < i) : T i j = T j i + 1 := by
  rw [T]; rw [dif_neg (by omega), dif_pos h]
lemma T_lt {i j : ℕ} (h0 : i ≠ 0) (h : i < j) : T i j = T i (j - i) + 1 := by
  rw [T]; rw [dif_neg (by omega), dif_neg (by omega)]

lemma T14 : T 1 4 = 3 := by
  rw [T_lt (by norm_num) (by norm_num), T_lt (by norm_num) (by norm_num),
    T_lt (by norm_num) (by norm_num), T_self]
lemma T24 : T 2 4 = 1 := by rw [T_lt (by norm_num) (by norm_num), T_self]
lemma T31 : T 3 1 = 3 := by
  rw [T_gt (by norm_num), T_lt (by norm_num) (by norm_num), T_lt (by norm_num) (by norm_num), T_self]
lemma T34 : T 3 4 = 4 := by
  rw [T_lt (by norm_num) (by norm_num)]; exact congrArg (· + 1) T31
lemma T41 : T 4 1 = 4 := by rw [T_gt (by norm_num), T14]
lemma T42 : T 4 2 = 2 := by rw [T_gt (by norm_num), T24]
lemma T43 : T 4 3 = 5 := by rw [T_gt (by norm_num), T34]

lemma T4 (q : ℕ) : T 4 (4 * q + 4) = q ∧ T 4 (4 * q + 5) = q + 5 ∧ T 4 (4 * q + 6) = q + 3 ∧
    T 4 (4 * q + 7) = q + 6 := by
  induction q with
  | zero =>
    refine ⟨T_self 4, ?_, ?_, ?_⟩
    · rw [T_lt (by norm_num) (by norm_num)]; exact congrArg (· + 1) T41
    · rw [T_lt (by norm_num) (by norm_num)]; exact congrArg (· + 1) T42
    · rw [T_lt (by norm_num) (by norm_num)]; exact congrArg (· + 1) T43
  | succ q ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [T_lt (by norm_num) (by omega), show 4 * (q + 1) + 4 - 4 = 4 * q + 4 by omega, h0]
    · rw [T_lt (by norm_num) (by omega), show 4 * (q + 1) + 5 - 4 = 4 * q + 5 by omega, h1]
    · rw [T_lt (by norm_num) (by omega), show 4 * (q + 1) + 6 - 4 = 4 * q + 6 by omega, h2]
    · rw [T_lt (by norm_num) (by omega), show 4 * (q + 1) + 7 - 4 = 4 * q + 7 by omega, h3]

/-- Closed form of column 4 from `n = 5` on. -/
lemma a_form (q : ℕ) : a (4 * q + 8) = q + 2 ∧ a (4 * q + 5) = q + 6 ∧ a (4 * q + 6) = q + 4 ∧
    a (4 * q + 7) = q + 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold a; rw [T_gt (by omega), show 4 * q + 8 = 4 * (q + 1) + 4 by ring, (T4 (q + 1)).1]
  · unfold a; rw [T_gt (by omega), (T4 q).2.1]
  · unfold a; rw [T_gt (by omega), (T4 q).2.2.1]
  · unfold a; rw [T_gt (by omega), (T4 q).2.2.2]

lemma a0 : a 0 = 0 := T_zero 4
lemma a1 : a 1 = 3 := T14
lemma a2 : a 2 = 1 := T24
lemma a3 : a 3 = 4 := T34
lemma a4 : a 4 = 0 := T_self 4
lemma a5 : a 5 = 6 := (a_form 0).2.1
lemma a6 : a 6 = 4 := (a_form 0).2.2.1
lemma a7 : a 7 = 7 := (a_form 0).2.2.2
lemma a8 : a 8 = 2 := (a_form 0).1
lemma a9 : a 9 = 7 := (a_form 1).2.1

/-- The recurrence for `n ≥ 10`, from the closed form. -/
lemma rec10 (n : ℕ) (h : 9 < n) : (a n : ℤ) = a (n - 1) + a (n - 4) - a (n - 5) := by
  obtain ⟨q, hq | hq | hq | hq⟩ :
      ∃ q, n = 4 * q + 10 ∨ n = 4 * q + 11 ∨ n = 4 * q + 12 ∨ n = 4 * q + 13 :=
    ⟨(n - 10) / 4, by omega⟩
  · subst hq
    rw [show 4 * q + 10 = 4 * (q + 1) + 6 by ring, (a_form (q + 1)).2.2.1,
      show 4 * (q + 1) + 6 - 1 = 4 * (q + 1) + 5 by omega, (a_form (q + 1)).2.1,
      show 4 * (q + 1) + 6 - 4 = 4 * q + 6 by omega, (a_form q).2.2.1,
      show 4 * (q + 1) + 6 - 5 = 4 * q + 5 by omega, (a_form q).2.1]
    push_cast; ring
  · subst hq
    rw [show 4 * q + 11 = 4 * (q + 1) + 7 by ring, (a_form (q + 1)).2.2.2,
      show 4 * (q + 1) + 7 - 1 = 4 * (q + 1) + 6 by omega, (a_form (q + 1)).2.2.1,
      show 4 * (q + 1) + 7 - 4 = 4 * q + 7 by omega, (a_form q).2.2.2,
      show 4 * (q + 1) + 7 - 5 = 4 * q + 6 by omega, (a_form q).2.2.1]
    push_cast; ring
  · subst hq
    rw [show 4 * q + 12 = 4 * (q + 1) + 8 by ring, (a_form (q + 1)).1,
      show 4 * (q + 1) + 8 - 1 = 4 * (q + 1) + 7 by omega, (a_form (q + 1)).2.2.2,
      show 4 * (q + 1) + 8 - 4 = 4 * q + 8 by omega, (a_form q).1,
      show 4 * (q + 1) + 8 - 5 = 4 * q + 7 by omega, (a_form q).2.2.2]
    push_cast; ring
  · subst hq
    rw [show 4 * q + 13 = 4 * (q + 2) + 5 by ring, (a_form (q + 2)).2.1,
      show 4 * (q + 2) + 5 - 1 = 4 * (q + 1) + 8 by omega, (a_form (q + 1)).1,
      show 4 * (q + 2) + 5 - 4 = 4 * (q + 1) + 5 by omega, (a_form (q + 1)).2.1,
      show 4 * (q + 2) + 5 - 5 = 4 * q + 8 by omega, (a_form q).1]
    push_cast; ring

lemma gf : mk (fun n => (a n : ℤ)) * ((1 - X) ^ 2 * (1 + X) * (1 + X ^ 2)) =
      (X * (3 - 2 * X + 3 * X ^ 2 - 4 * X ^ 3 + 3 * X ^ 4 - X ^ 7 - X ^ 8) : PowerSeries ℤ) := by
  have hD : ((1 - X) ^ 2 * (1 + X) * (1 + X ^ 2) : PowerSeries ℤ) = 1 - X ^ 1 - X ^ 4 + X ^ 5 := by
    ring
  have hN : (X * (3 - 2 * X + 3 * X ^ 2 - 4 * X ^ 3 + 3 * X ^ 4 - X ^ 7 - X ^ 8) : PowerSeries ℤ)
      = C 3 * X ^ 1 - C 2 * X ^ 2 + C 3 * X ^ 3 - C 4 * X ^ 4 + C 3 * X ^ 5 - X ^ 8 - X ^ 9 := by
    simp only [map_ofNat]; ring
  rw [hD, hN, mul_add, mul_sub, mul_sub, mul_one]
  ext n
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_C]
  by_cases h10 : 9 < n
  · have hr := rec10 n h10
    simp only [show (1 ≤ n) = True from eq_true (by omega), show (4 ≤ n) = True from eq_true (by omega),
      show (5 ≤ n) = True from eq_true (by omega), show (2 ≤ n) = True from eq_true (by omega),
      show (3 ≤ n) = True from eq_true (by omega),
      show (n - 1 = 0) = False from eq_false (by omega), show (n - 2 = 0) = False from eq_false (by omega),
      show (n - 3 = 0) = False from eq_false (by omega), show (n - 4 = 0) = False from eq_false (by omega),
      show (n - 5 = 0) = False from eq_false (by omega), show (n = 8) = False from eq_false (by omega),
      show (n = 9) = False from eq_false (by omega), if_true, if_false]
    linarith
  · have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by
      omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]

end OMA.P_oeis_a267187_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a267187_c2.main :=
  ⟨OMA.P_oeis_a267187_c2.rec10, OMA.P_oeis_a267187_c2.gf⟩
