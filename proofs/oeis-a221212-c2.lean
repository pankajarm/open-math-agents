import OMAStatements.S_oeis_a221212_c2
import Mathlib

namespace OMA.P_oeis_a221212_c2
open OMA.S_oeis_a221212_c2 PowerSeries Real

/-- `Lu n` is the Lucas number `L(n+1)`. -/
def Lu (n : ℕ) : ℤ := Nat.fib (n + 1) + 2 * Nat.fib n

lemma Lu_rec (m : ℕ) : Lu (m + 4) = 3 * Lu (m + 2) - Lu m := by
  unfold Lu
  have h2 := Nat.fib_add_two (n := m)
  have h3 := Nat.fib_add_two (n := m + 1)
  have h4 := Nat.fib_add_two (n := m + 2)
  have h5 := Nat.fib_add_two (n := m + 3)
  push_cast [h2, h3, h4, h5]
  ring

lemma phi_pow (n : ℕ) : goldenRatio ^ (n + 1) = (Lu n : ℝ) - goldenConj ^ (n + 1) := by
  have h1 := goldenRatio_mul_fib_succ_add_fib n
  have h2 := goldenConj_mul_fib_succ_add_fib n
  have h3 := goldenRatio_add_goldenConj
  unfold Lu
  push_cast
  linear_combination -h1 - h2 + (Nat.fib (n + 1) : ℝ) * h3

lemma sqrt5_lo : (2.22 : ℝ) < √5 := by
  rw [show (2.22 : ℝ) = √(2.22 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma sqrt5_hi : √5 < (2.24 : ℝ) := by
  rw [show (2.24 : ℝ) = √(2.24 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma s_lo : (0.38 : ℝ) < goldenConj ^ 2 := by
  rw [goldenConj_sq]; unfold goldenConj; have := sqrt5_hi; linarith

lemma s_hi : goldenConj ^ 2 < (0.39 : ℝ) := by
  rw [goldenConj_sq]; unfold goldenConj; have := sqrt5_lo; linarith

lemma phi_lo : (1.61 : ℝ) < goldenRatio := by
  unfold goldenRatio; have := sqrt5_lo; linarith

lemma phi_hi : goldenRatio < (1.62 : ℝ) := by
  unfold goldenRatio; have := sqrt5_hi; linarith

lemma rnd (z : ℤ) (y : ℝ) (h1 : (z : ℝ) - 1 / 2 ≤ y) (h2 : y < z + 1 / 2) : round y = z := by
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> linarith

/-- Bounds for even powers of `ψ`. -/
lemma s_pow_pos (j : ℕ) : 0 < goldenConj ^ (2 * j) := by
  rw [pow_mul]; exact pow_pos (by linarith [s_lo]) j

lemma s_pow_le (j : ℕ) : goldenConj ^ (2 * (j + 1)) ≤ goldenConj ^ 2 := by
  rw [pow_mul]
  exact pow_le_of_le_one (by linarith [s_lo]) (by linarith [s_hi]) (by omega)

lemma sq_bd (s : ℝ) (h0 : 0.38 < s) (h1 : s < 0.39) : s ^ 2 ≤ 0.1521 ∧ 0.1444 ≤ s ^ 2 := by
  constructor <;> nlinarith

lemma s_pow_le2 (j : ℕ) : goldenConj ^ (2 * (j + 2)) ≤ (0.1521 : ℝ) := by
  rw [pow_mul]
  have h : (goldenConj ^ 2) ^ (j + 2) ≤ (goldenConj ^ 2) ^ 2 :=
    pow_le_pow_of_le_one (by linarith [s_lo]) (by linarith [s_hi]) (by omega)
  have h2 := (sq_bd _ s_lo s_hi).1
  linarith

lemma x_even (j : ℕ) : x (2 * j + 4) = goldenRatio ^ (2 * j + 4) := by
  rw [x, if_pos (by omega)]
  have := goldenRatio_mul_fib_succ_add_fib (2 * j + 3)
  linarith

lemma x_two : x 2 = goldenRatio ^ 2 := by
  rw [goldenRatio_sq]; simp [x]

lemma x_odd (j : ℕ) : x (2 * j + 7) = goldenRatio ^ (2 * j + 6) + goldenRatio ^ (2 * j + 4) := by
  rw [show 2 * j + 7 = (2 * j + 3) + 4 by ring, x, if_neg (by omega),
    show 2 * j + 3 + 3 = 2 * (j + 1) + 4 by ring, x_even, x_even]

lemma a_even (j : ℕ) : a (2 * j + 4) = Lu (2 * j + 3) := by
  unfold a
  rw [x_even, phi_pow]
  have h1 := s_pow_pos (j + 2)
  have h2 := s_pow_le (j + 1)
  have h3 := s_hi
  rw [show 2 * (j + 2) = 2 * j + 3 + 1 by ring] at h1
  rw [show 2 * (j + 1 + 1) = 2 * j + 3 + 1 by ring] at h2
  apply rnd <;> linarith

lemma a_odd (j : ℕ) : a (2 * j + 7) = Lu (2 * j + 5) + Lu (2 * j + 3) := by
  unfold a
  rw [x_odd, phi_pow, phi_pow]
  have h1 := s_pow_pos (j + 2)
  have h2 := s_pow_pos (j + 3)
  have h3 := s_pow_le2 j
  have h4 := s_pow_le2 (j + 1)
  rw [show 2 * (j + 2) = 2 * j + 3 + 1 by ring] at h1 h3
  rw [show 2 * (j + 3) = 2 * j + 5 + 1 by ring] at h2
  rw [show 2 * (j + 1 + 2) = 2 * j + 5 + 1 by ring] at h4
  apply rnd <;> push_cast <;> linarith

lemma a0 : a 0 = 0 := by simp [a, x]
lemma a1 : a 1 = 1 := by simp [a, x]
lemma a2 : a 2 = 3 := by
  unfold a; apply rnd <;> simp only [x] <;> push_cast <;> linarith [phi_lo, phi_hi]
lemma a3 : a 3 = 4 := by
  unfold a; apply rnd <;> simp only [x] <;> push_cast <;> linarith [phi_lo, phi_hi]
lemma a4 : a 4 = 7 := by have := a_even 0; simpa [Lu, Nat.fib] using this
lemma a5 : a 5 = 9 := by
  unfold a
  have hx : x 5 = goldenRatio ^ 4 + goldenRatio ^ 2 := by
    rw [show (5 : ℕ) = 1 + 4 by norm_num, x, if_neg (by omega)]
    have := x_even 0
    simp only [Nat.mul_zero, Nat.zero_add] at this
    rw [show 1 + 3 = 4 by norm_num, show 1 + 1 = 2 by norm_num, this, x_two]
  rw [hx]
  have L3 : Lu 3 = 7 := by simp [Lu, Nat.fib]
  have L1 : Lu 1 = 3 := by simp [Lu, Nat.fib]
  have e4 : goldenRatio ^ 4 = ((Lu 3 : ℤ) : ℝ) - goldenConj ^ 4 := phi_pow 3
  have e2 : goldenRatio ^ 2 = ((Lu 1 : ℤ) : ℝ) - goldenConj ^ 2 := phi_pow 1
  rw [L3] at e4
  rw [L1] at e2
  have h1 := s_lo
  have h2 := s_hi
  have h3 : goldenConj ^ 4 = (goldenConj ^ 2) ^ 2 := by ring
  obtain ⟨h4, h5⟩ := sq_bd _ s_lo s_hi
  rw [e4, e2, h3]
  generalize goldenConj ^ 2 = s at *
  apply rnd <;> push_cast <;> linarith
lemma a6 : a 6 = 18 := by have := a_even 1; simpa [Lu, Nat.fib] using this
lemma a7 : a 7 = 25 := by have := a_odd 0; simpa [Lu, Nat.fib] using this
lemma a8 : a 8 = 47 := by have := a_even 2; simpa [Lu, Nat.fib] using this
lemma a9 : a 9 = 65 := by have := a_odd 1; simpa [Lu, Nat.fib] using this

lemma rec10 : ∀ n : ℕ, 9 < n → (a n : ℤ) = 3 * a (n - 2) - a (n - 4) := by
  intro n hn
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 4 := ⟨k - 4, by omega⟩
    rw [show 2 * (i + 4) = 2 * (i + 2) + 4 by ring, show 2 * (i + 2) + 4 - 2 = 2 * (i + 1) + 4 by omega,
      show 2 * (i + 2) + 4 - 4 = 2 * i + 4 by omega, a_even, a_even, a_even,
      show 2 * (i + 2) + 3 = 2 * i + 3 + 4 by ring, show 2 * (i + 1) + 3 = 2 * i + 3 + 2 by ring]
    exact Lu_rec _
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 5 := ⟨k - 5, by omega⟩
    rw [show 2 * (i + 5) + 1 = 2 * (i + 2) + 7 by ring, show 2 * (i + 2) + 7 - 2 = 2 * (i + 1) + 7 by omega,
      show 2 * (i + 2) + 7 - 4 = 2 * i + 7 by omega, a_odd, a_odd, a_odd]
    have h1 := Lu_rec (2 * i + 5)
    have h2 := Lu_rec (2 * i + 3)
    rw [show 2 * (i + 2) + 5 = 2 * i + 5 + 4 by ring, show 2 * (i + 2) + 3 = 2 * i + 3 + 4 by ring,
      show 2 * (i + 1) + 5 = 2 * i + 5 + 2 by ring, show 2 * (i + 1) + 3 = 2 * i + 3 + 2 by ring]
    linarith

lemma gf : PowerSeries.mk (fun n => (a n : ℤ)) * ((X ^ 2 - X - 1) * (X ^ 2 + X - 1)) =
      (- X * (X + 1) * (X ^ 7 - X ^ 6 - X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 - 2 * X - 1) : PowerSeries ℤ) := by
  have hD : ((X ^ 2 - X - 1) * (X ^ 2 + X - 1) : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 0 - C (3 : ℤ) * X ^ 2 + C (1 : ℤ) * X ^ 4 := by
    simp only [map_one, map_ofNat]; ring
  have hN : (- X * (X + 1) * (X ^ 7 - X ^ 6 - X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 - 2 * X - 1) : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 1 + C (3 : ℤ) * X ^ 2 + C (1 : ℤ) * X ^ 3 - C (2 : ℤ) * X ^ 4
        - C (2 : ℤ) * X ^ 5 + C (2 : ℤ) * X ^ 7 - C (1 : ℤ) * X ^ 9 := by
    simp only [map_one, map_ofNat]; ring
  rw [hD, hN, mul_add, mul_sub]
  simp only [← mul_assoc, mul_comm (PowerSeries.mk _) (C _)]
  simp only [mul_assoc]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases lt_or_ge n 10 with h | h
  · interval_cases n <;> simp [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
    have hr := rec10 (m + 10) (by omega)
    rw [show m + 10 - 2 = m + 8 by omega, show m + 10 - 4 = m + 6 by omega] at hr
    have e1 : m + 10 - 2 = m + 8 := by omega
    have e2 : m + 10 - 4 = m + 6 := by omega
    simp [e1, e2]
    linarith

end OMA.P_oeis_a221212_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a221212_c2.main :=
  ⟨OMA.P_oeis_a221212_c2.rec10, OMA.P_oeis_a221212_c2.gf⟩
