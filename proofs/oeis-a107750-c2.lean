import OMAStatements.S_oeis_a107750_c2
import Mathlib

namespace OMA.P_oeis_a107750_c2
open OMA.S_oeis_a107750_c2 PowerSeries

lemma z_even (m : ℕ) (hm : 0 < m) : zeros (2 * m) = zeros m + 1 := by
  unfold zeros
  rw [if_neg (by omega), if_neg (by omega), Nat.digits_def' (by norm_num) (by omega)]
  rw [Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by norm_num)]
  simp

lemma z_odd (m : ℕ) (hm : 0 < m) : zeros (2 * m + 1) = zeros m := by
  unfold zeros
  rw [if_neg (by omega), if_neg (by omega), Nat.digits_def' (by norm_num) (by omega)]
  rw [show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]
  simp

lemma z0 : zeros 0 = 1 := by simp [zeros]
lemma z1 : zeros 1 = 0 := by norm_num [zeros]

/-- Adding one lowers the number of zeros by at most one. -/
lemma z_le : ∀ k : ℕ, zeros k ≤ zeros (k + 1) + 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [z0, z1]
    · rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
      · rw [z_even j (by omega), z_odd j (by omega)]
      · rcases Nat.eq_zero_or_pos j with rfl | hj
        · norm_num [zeros]
        · have := ih j (by omega)
          rw [z_odd j hj, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, z_even (j + 1) (by omega)]
          omega

lemma z4_0 (j : ℕ) (hj : 0 < j) : zeros (4 * j) = zeros j + 2 := by
  rw [show 4 * j = 2 * (2 * j) by ring, z_even _ (by omega), z_even _ hj]
lemma z4_1 (j : ℕ) (hj : 0 < j) : zeros (4 * j + 1) = zeros j + 1 := by
  rw [show 4 * j + 1 = 2 * (2 * j) + 1 by ring, z_odd _ (by omega), z_even _ hj]
lemma z4_2 (j : ℕ) (hj : 0 < j) : zeros (4 * j + 2) = zeros j + 1 := by
  rw [show 4 * j + 2 = 2 * (2 * j + 1) by ring, z_even _ (by omega), z_odd _ hj]
lemma z4_3 (j : ℕ) (hj : 0 < j) : zeros (4 * j + 3) = zeros j := by
  rw [show 4 * j + 3 = 2 * (2 * j + 1) + 1 by ring, z_odd _ (by omega), z_odd _ hj]

lemma step1 (n : ℕ) (h : zeros (a n + 1) ≠ zeros (a n)) : a (n + 1) = a n + 1 := by
  have hmem : a n + 1 ∈ {m | a n < m ∧ zeros m ≠ zeros (a n)} := ⟨by omega, h⟩
  rw [a]
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply le_csInf ⟨_, hmem⟩
    intro m hm
    exact Nat.succ_le_of_lt hm.1

lemma step2 (n : ℕ) (h1 : zeros (a n + 1) = zeros (a n)) (h2 : zeros (a n + 2) ≠ zeros (a n)) :
    a (n + 1) = a n + 2 := by
  have hmem : a n + 2 ∈ {m | a n < m ∧ zeros m ≠ zeros (a n)} := ⟨by omega, h2⟩
  rw [a]
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply le_csInf ⟨_, hmem⟩
    intro m hm
    rcases hm with ⟨hlt, hne⟩
    by_contra hcon
    have : m = a n + 1 := by omega
    rw [this] at hne
    exact hne h1

lemma a0 : a 0 = 0 := by rw [a]
lemma a1 : a 1 = 1 := by
  have := step1 0 (by rw [a0]; norm_num [zeros]); rw [this, a0]
lemma a2 : a 2 = 2 := by
  have := step1 1 (by rw [a1]; norm_num [zeros]); rw [this, a1]
lemma a3 : a 3 = 3 := by
  have := step1 2 (by rw [a2]; norm_num [zeros]); rw [this, a2]
lemma a4 : a 4 = 4 := by
  have := step1 3 (by rw [a3]; norm_num [zeros]); rw [this, a3]
lemma a5 : a 5 = 5 := by
  have := step1 4 (by rw [a4]; norm_num [zeros]); rw [this, a4]
lemma a6 : a 6 = 7 := by
  have := step2 5 (by rw [a5]; norm_num [zeros]) (by rw [a5]; norm_num [zeros]); rw [this, a5]

lemma triple : ∀ t : ℕ, a (3 * t + 6) = 4 * t + 7 ∧ a (3 * t + 7) = 4 * t + 8 ∧
    a (3 * t + 8) = 4 * t + 9 := by
  intro t
  induction t with
  | zero =>
    have h7 : a 7 = 8 := by
      have := step1 6 (by rw [a6]; norm_num [zeros]); rw [this, a6]
    have h8 : a 8 = 9 := by
      have := step1 7 (by rw [h7]; norm_num [zeros]); rw [this, h7]
    exact ⟨a6, h7, h8⟩
  | succ t ih =>
    obtain ⟨_, _, h8⟩ := ih
    have e9 : a (3 * t + 9) = 4 * t + 11 := by
      have := step2 (3 * t + 8)
        (by rw [h8, show 4 * t + 9 + 1 = 4 * (t + 2) + 2 by ring,
              show 4 * t + 9 = 4 * (t + 2) + 1 by ring, z4_2 _ (by omega), z4_1 _ (by omega)])
        (by rw [h8, show 4 * t + 9 + 2 = 4 * (t + 2) + 3 by ring,
              show 4 * t + 9 = 4 * (t + 2) + 1 by ring, z4_3 _ (by omega), z4_1 _ (by omega)]
            omega)
      rw [this, h8]
    have e10 : a (3 * t + 10) = 4 * t + 12 := by
      have := step1 (3 * t + 9)
        (by rw [e9, show 4 * t + 11 + 1 = 4 * (t + 3) by ring,
              show 4 * t + 11 = 4 * (t + 2) + 3 by ring, z4_0 _ (by omega), z4_3 _ (by omega)]
            have := z_le (t + 2)
            rw [show t + 2 + 1 = t + 3 by ring] at this
            omega)
      rw [this, e9]
    have e11 : a (3 * t + 11) = 4 * t + 13 := by
      have := step1 (3 * t + 10)
        (by rw [e10, show 4 * t + 12 + 1 = 4 * (t + 3) + 1 by ring,
              show 4 * t + 12 = 4 * (t + 3) by ring, z4_1 _ (by omega), z4_0 _ (by omega)]
            omega)
      rw [this, e10]
    refine ⟨?_, ?_, ?_⟩
    · rw [show 3 * (t + 1) + 6 = 3 * t + 9 by ring, e9]; ring
    · rw [show 3 * (t + 1) + 7 = 3 * t + 10 by ring, e10]; ring
    · rw [show 3 * (t + 1) + 8 = 3 * t + 11 by ring, e11]; ring

lemma shift (n : ℕ) (hn : 6 ≤ n) : a (n + 3) = a n + 4 := by
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 3 ∧ n = 3 * t + 6 + r :=
    ⟨(n - 6) / 3, (n - 6) % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  obtain ⟨h1, h2, h3⟩ := triple t
  obtain ⟨g1, g2, g3⟩ := triple (t + 1)
  interval_cases r
  · rw [show 3 * t + 6 + 0 + 3 = 3 * (t + 1) + 6 by ring, g1, show 3 * t + 6 + 0 = 3 * t + 6 by ring, h1]; ring
  · rw [show 3 * t + 6 + 1 + 3 = 3 * (t + 1) + 7 by ring, g2, show 3 * t + 6 + 1 = 3 * t + 7 by ring, h2]; ring
  · rw [show 3 * t + 6 + 2 + 3 = 3 * (t + 1) + 8 by ring, g3, show 3 * t + 6 + 2 = 3 * t + 8 by ring, h3]; ring

lemma a7 : a 7 = 8 := (triple 0).2.1
lemma a8 : a 8 = 9 := (triple 0).2.2
lemma a9 : a 9 = 11 := by have := shift 6 (by norm_num); rw [a6] at this; exact this

lemma rec7 : ∀ n : ℕ, 6 < n → (a n : ℤ) = a (n - 1) + a (n - 3) - a (n - 4) := by
  intro n hn
  rcases lt_or_ge n 10 with h | h
  · interval_cases n <;> simp [a3, a4, a5, a6, a7, a8, a9]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
    have h1 := shift (m + 7) (by omega)
    have h2 := shift (m + 6) (by omega)
    rw [show m + 10 - 1 = m + 6 + 3 by omega, show m + 10 - 3 = m + 7 by omega,
      show m + 10 - 4 = m + 6 by omega, show m + 10 = m + 7 + 3 by omega, h1, h2]
    push_cast; ring

lemma gf : PowerSeries.mk (fun n => (a n : ℤ)) *
        ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
      PowerSeries.X * (1 + PowerSeries.X) *
        (1 + PowerSeries.X ^ 2 - PowerSeries.X ^ 3 + PowerSeries.X ^ 4) := by
  have hD : ((1 - X) ^ 2 * (1 + X + X ^ 2) : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 0 - C (1 : ℤ) * X ^ 1 - C (1 : ℤ) * X ^ 3 + C (1 : ℤ) * X ^ 4 := by
    simp only [map_one]; ring
  have hN : (X * (1 + X) * (1 + X ^ 2 - X ^ 3 + X ^ 4) : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 1 + C (1 : ℤ) * X ^ 2 + C (1 : ℤ) * X ^ 3 + C (1 : ℤ) * X ^ 6 := by
    simp only [map_one]; ring
  rw [hD, hN, mul_add, mul_sub, mul_sub]
  simp only [← mul_assoc, mul_comm (PowerSeries.mk _) (C _)]
  simp only [mul_assoc]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases lt_or_ge n 7 with h | h
  · interval_cases n <;> simp [a0, a1, a2, a3, a4, a5, a6]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    have hr := rec7 (m + 7) (by omega)
    have e1 : m + 7 - 1 = m + 6 := by omega
    have e3 : m + 7 - 3 = m + 4 := by omega
    have e4 : m + 7 - 4 = m + 3 := by omega
    rw [e1, e3, e4] at hr
    simp [e1, e3, e4]
    linarith

end OMA.P_oeis_a107750_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a107750_c2.main :=
  ⟨OMA.P_oeis_a107750_c2.gf, OMA.P_oeis_a107750_c2.rec7⟩
