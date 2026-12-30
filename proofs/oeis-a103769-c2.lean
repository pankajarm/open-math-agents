import OMAStatements.S_oeis_a103769_c2

namespace OMA.P_oeis_a103769_c2

/-- Coefficients of (y^-2 + y^-1 + 3 + y + y^2)^N, by the Pascal-type rule. -/
def d : ℕ → ℤ → ℤ
  | 0, s => if s = 0 then 1 else 0
  | N + 1, s => d N (s + 2) + d N (s + 1) + 3 * d N s + d N (s - 1) + d N (s - 2)

theorem d_symm (N : ℕ) (s : ℤ) : d N (-s) = d N s := by
  induction N generalizing s with
  | zero => simp [d]
  | succ N ih =>
    simp only [d]
    rw [show -s + 2 = -(s - 2) by ring, show -s + 1 = -(s - 1) by ring,
      show -s - 1 = -(s + 1) by ring, show -s - 2 = -(s + 2) by ring]
    simp only [ih]
    ring

theorem d_support (N : ℕ) (s : ℤ) (h : s < -(2 * (N : ℤ))) : d N s = 0 := by
  induction N generalizing s with
  | zero =>
    have : s ≠ 0 := by
      intro h0
      simp [h0] at h
    simp [d, this]
  | succ N ih =>
    push_cast at h
    simp only [d]
    rw [ih (s + 2) (by omega), ih (s + 1) (by omega), ih s (by omega), ih (s - 1) (by omega),
      ih (s - 2) (by omega)]
    ring

/-- The derivative relation: P * (P^N)' = N * P' * P^N, read off coefficient by coefficient. -/
theorem d_deriv (N : ℕ) (s : ℤ) :
    (s + 2 * ((N : ℤ) + 1)) * d N (s + 2) + (s + ((N : ℤ) + 1)) * d N (s + 1) + 3 * s * d N s
      + (s - ((N : ℤ) + 1)) * d N (s - 1) + (s - 2 * ((N : ℤ) + 1)) * d N (s - 2) = 0 := by
  induction N generalizing s with
  | zero =>
    simp only [d]
    split_ifs <;> push_cast <;> omega
  | succ N ih =>
    have h1 := ih (s + 2)
    have h2 := ih (s + 1)
    have h3 := ih s
    have h4 := ih (s - 1)
    have h5 := ih (s - 2)
    simp only [d]
    push_cast
    ring_nf at h1 h2 h3 h4 h5 ⊢
    linear_combination h1 + h2 + 3 * h3 + h4 + h5

theorem lvl1 (M : ℕ) : d (M + 1) 0 + d (M + 1) 1 = 4 * d M 0 + 6 * d M 1 + 3 * d M 2 + 1 * d M 3 := by
  simp only [d]
  norm_num
  simp only [d_symm]
  ring

theorem lvl2 (M : ℕ) : d (M + 2) 0 + d (M + 2) 1 = 21 * d M 0 + 36 * d M 1 + 24 * d M 2 + 12 * d M 3 + 4 * d M 4 + 1 * d M 5 := by
  simp only [d]
  norm_num
  simp only [d_symm]
  ring

theorem lvl3 (M : ℕ) : d (M + 3) 0 + d (M + 3) 1 = 123 * d M 0 + 222 * d M 1 + 166 * d M 2 + 101 * d M 3 + 49 * d M 4 + 19 * d M 5 + 5 * d M 6 + 1 * d M 7 := by
  simp only [d]
  norm_num
  simp only [d_symm]
  ring

theorem lvl4 (M : ℕ) : d (M + 4) 0 + d (M + 4) 1 = 757 * d M 0 + 1401 * d M 1 + 1116 * d M 2 + 759 * d M 3 + 438 * d M 4 + 213 * d M 5 + 84 * d M 6 + 27 * d M 7 + 6 * d M 8 + 1 * d M 9 := by
  simp only [d]
  norm_num
  simp only [d_symm]
  ring

theorem d_rec (M : ℕ) :
    4 * ((M : ℤ) + 4) * (2 * ((M : ℤ) + 4) + 1) * (d (M + 4) 0 + d (M + 4) 1)
    + 2 * (-61 * ((M : ℤ) + 4) ^ 2 + 57 * ((M : ℤ) + 4) - 20) * (d (M + 3) 0 + d (M + 3) 1)
    + 3 * (205 * ((M : ℤ) + 4) ^ 2 - 523 * ((M : ℤ) + 4) + 346) * (d (M + 2) 0 + d (M + 2) 1)
    - 72 * (((M : ℤ) + 4) - 2) * (16 * ((M : ℤ) + 4) - 33) * (d (M + 1) 0 + d (M + 1) 1)
    + 567 * (((M : ℤ) + 4) - 2) * (((M : ℤ) + 4) - 3) * (d M 0 + d M 1) = 0 := by
  have D1 := d_deriv M 1
  have D2 := d_deriv M 2
  have D3 := d_deriv M 3
  have D4 := d_deriv M 4
  have D5 := d_deriv M 5
  have D6 := d_deriv M 6
  have D7 := d_deriv M 7
  norm_num at D1 D2 D3 D4 D5 D6 D7
  simp only [d_symm] at D1
  rw [lvl4 M, lvl3 M, lvl2 M, lvl1 M]
  linear_combination (18 * (M : ℤ) + 126) * D1 + (29 * (M : ℤ) + 248) * D2
    + (8 * (M : ℤ) + 274) * D3 + (15 * (M : ℤ) + 248) * D4 + (36 * (M : ℤ) + 196) * D5
    + (22 * (M : ℤ) + 92) * D6 + (4 * (M : ℤ) + 16) * D7


open Polynomial

/-- y^2 times the trinomial 1 + t + t^2 at t = y + 1/y. -/
noncomputable def R : ℤ[X] := X ^ 4 + X ^ 3 + C 3 * X ^ 2 + X ^ 1 + 1

theorem shift_coeff (N i k : ℕ) :
    (if i ≤ k then d N (((k - i : ℕ) : ℤ) - 2 * (N : ℤ)) else 0)
      = d N ((k : ℤ) - (i : ℤ) - 2 * (N : ℤ)) := by
  split_ifs with h
  · rw [Nat.cast_sub h]
  · symm
    apply d_support
    omega

theorem coeff_R_pow (N k : ℕ) : (R ^ N).coeff k = d N ((k : ℤ) - 2 * (N : ℤ)) := by
  induction N generalizing k with
  | zero => simp [d, coeff_one]
  | succ N ih =>
    have e : R ^ (N + 1) = X ^ 4 * R ^ N + X ^ 3 * R ^ N + C 3 * (X ^ 2 * R ^ N) + X ^ 1 * R ^ N
        + R ^ N := by
      rw [pow_succ]
      nth_rewrite 2 [R]
      ring
    rw [e]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow_mul', ih, shift_coeff, d]
    push_cast
    ring_nf

theorem coeff_central (m : ℕ) :
    ((1 + X) * (1 + X ^ 2) ^ m : ℤ[X]).coeff m = (m.choose (m / 2) : ℤ) := by
  have h : ∀ i, ((1 + X ^ 2) ^ m : ℤ[X]).coeff i = if 2 ∣ i then (m.choose (i / 2) : ℤ) else 0 := by
    intro i
    have e : ((1 + X ^ 2) ^ m : ℤ[X]) = expand ℤ 2 ((1 + X) ^ m) := by
      simp [map_pow]
    rw [e, coeff_expand (by norm_num), coeff_one_add_X_pow]
  rcases m with _ | m
  · simp
  · rw [add_mul, one_mul, coeff_add, coeff_X_mul, h, h]
    by_cases hm : 2 ∣ m
    · have h1 : ¬ 2 ∣ m + 1 := by omega
      have h2 : (m + 1) / 2 = m / 2 := by omega
      simp [hm, h1, h2]
    · have h1 : 2 ∣ m + 1 := by omega
      simp [hm, h1]

theorem R_pow (n : ℕ) :
    R ^ n = ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
      ((n.choose j * j.choose k : ℕ) : ℤ[X]) * (X ^ (2 * n - j - k) * (1 + X ^ 2) ^ (j + k)) := by
  have hR : R = (1 + X ^ 2) * ((1 + X ^ 2) + X) + X ^ 2 := by
    unfold R
    simp only [map_ofNat]
    ring
  rw [hR, add_pow, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := by
    have := Finset.mem_range.mp hj
    omega
  rw [mul_pow, add_pow (1 + X ^ 2) X j]
  have ext : ∑ k ∈ Finset.range (n + 1),
        ((n.choose j * j.choose k : ℕ) : ℤ[X]) * (X ^ (2 * n - j - k) * (1 + X ^ 2) ^ (j + k))
      = ∑ k ∈ Finset.range (j + 1),
        ((n.choose j * j.choose k : ℕ) : ℤ[X]) * (X ^ (2 * n - j - k) * (1 + X ^ 2) ^ (j + k)) := by
    symm
    apply Finset.sum_subset
    · intro k hk
      have := Finset.mem_range.mp hk
      exact Finset.mem_range.mpr (by omega)
    · intro k _ hk
      have hlt : j < k := by
        by_contra hc
        exact hk (Finset.mem_range.mpr (by omega))
      simp [Nat.choose_eq_zero_of_lt hlt]
  rw [ext, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hkj : k ≤ j := by
    have := Finset.mem_range.mp hk
    omega
  have he : 2 * n - j - k = (j - k) + 2 * (n - j) := by omega
  rw [he, pow_add, pow_mul, pow_add]
  push_cast
  ring

open OMA.S_oeis_a103769_c2 in
theorem a_eq (n : ℕ) : ((a n : ℕ) : ℤ) = d n 0 + d n 1 := by
  have key : ((1 + X) * R ^ n : ℤ[X]).coeff (2 * n) = ((a n : ℕ) : ℤ) := by
    rw [R_pow, Finset.mul_sum, finsetSum_coeff, a, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mul_sum, finsetSum_coeff, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j ≤ n := by
      have := Finset.mem_range.mp hj
      omega
    by_cases hkj : k ≤ j
    · have e : ((1 + X) * (((n.choose j * j.choose k : ℕ) : ℤ[X])
          * (X ^ (2 * n - j - k) * (1 + X ^ 2) ^ (j + k))) : ℤ[X])
          = C ((n.choose j * j.choose k : ℕ) : ℤ)
            * (X ^ (2 * n - j - k) * ((1 + X) * (1 + X ^ 2) ^ (j + k))) := by
        simp only [map_natCast]
        ring
      rw [e, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega),
        show 2 * n - (2 * n - j - k) = j + k by omega, coeff_central]
      push_cast
      ring
    · have hlt : j < k := by omega
      simp [Nat.choose_eq_zero_of_lt hlt]
  rw [← key]
  rcases n with _ | n
  · simp [d]
  · rw [add_mul, one_mul, coeff_add, show 2 * (n + 1) = (2 * n + 1) + 1 by ring, coeff_X_mul,
      coeff_R_pow, coeff_R_pow, ← d_symm (n + 1) 1]
    push_cast
    ring_nf

end OMA.P_oeis_a103769_c2

open OMA.S_oeis_a103769_c2 OMA.P_oeis_a103769_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a103769_c2.main := by
  intro n hn
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 4 := ⟨n - 4, by omega⟩
  have h := d_rec M
  have e1 : M + 4 - 1 = M + 3 := rfl
  have e2 : M + 4 - 2 = M + 2 := rfl
  have e3 : M + 4 - 3 = M + 1 := rfl
  have e4 : M + 4 - 4 = M := rfl
  rw [e1, e2, e3, e4, a_eq, a_eq, a_eq, a_eq, a_eq]
  push_cast
  linear_combination h
