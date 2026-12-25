import OMAStatements.S_mo_206818

namespace OMA.S_mo_206818.Sol2
open PowerSeries OMA.S_mo_206818

theorem hS0 : constantCoeff S = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [S]

theorem XS : X * S = 1 - rescale (-1 : ℚ) (exp ℚ) := by
  ext n
  cases n with
  | zero => rw [coeff_zero_X_mul, map_sub, coeff_one, coeff_rescale, coeff_exp]; simp
  | succ k =>
    rw [coeff_succ_X_mul]
    simp [S, coeff_rescale, coeff_exp, pow_succ, div_eq_mul_inv]

theorem TS : T * S = 1 := PowerSeries.inv_mul_cancel _ (by rw [hS0]; norm_num)

theorem hE : exp ℚ * rescale (-1 : ℚ) (exp ℚ) = 1 := exp_mul_exp_neg_eq_one

theorem K1 : rescale (-1 : ℚ) T = T - X := by
  have h1 : rescale (-1 : ℚ) T * rescale (-1 : ℚ) S = 1 := by
    rw [← map_mul, TS, map_one]
  have h2 : X * rescale (-1 : ℚ) S = exp ℚ - 1 := by
    have := congrArg (rescale (-1 : ℚ)) XS
    rw [map_mul, rescale_neg_one_X, map_sub, map_one, rescale_rescale] at this
    norm_num at this
    linear_combination -this
  have h3 : X * ((T - X) * rescale (-1 : ℚ) S) = X * 1 := by
    have hT : T - X = T * rescale (-1 : ℚ) (exp ℚ) := by
      linear_combination (-T) * XS + X * TS
    calc X * ((T - X) * rescale (-1 : ℚ) S) = (T - X) * (X * rescale (-1 : ℚ) S) := by ring
      _ = X * 1 := by rw [h2, hT]; linear_combination T * hE - T * XS + X * TS
  have h4 := mul_left_cancel₀ X_ne_zero h3
  calc rescale (-1 : ℚ) T = rescale (-1 : ℚ) T * ((T - X) * rescale (-1 : ℚ) S) := by rw [h4, mul_one]
    _ = T - X := by linear_combination (T - X) * h1

theorem DU : d⁄dX ℚ (X * S) = 1 - X * S := by
  ext n
  rw [coeff_derivative, coeff_succ_X_mul]
  cases n with
  | zero => simp [S]
  | succ k =>
    rw [map_sub, coeff_succ_X_mul]
    simp [S, Nat.factorial_succ, pow_succ]
    field_simp

theorem step (m : ℕ) : coeff (m + 1) (T ^ (m + 2)) = coeff m (T ^ (m + 1)) := by
  have hTU : T * (X * S) = X := by rw [mul_left_comm, TS, mul_one]
  have h1 : T * (1 - X * S) + (X * S) * d⁄dX ℚ T = 1 := by
    have := congrArg (d⁄dX ℚ) hTU
    rw [Derivation.leibniz, DU, smul_eq_mul, smul_eq_mul] at this
    have hX : d⁄dX ℚ (X : ℚ⟦X⟧) = 1 := by ext n; simp [coeff_derivative, coeff_X]
    rw [hX] at this
    linear_combination this
  have hp : d⁄dX ℚ (T ^ (m + 1)) = ((m : ℚ⟦X⟧) + 1) * T ^ m * d⁄dX ℚ T := by
    rw [derivative_pow]; push_cast; simp
  have key : ((m : ℚ⟦X⟧) + 1) * (T ^ (m + 2) - X * T ^ (m + 1)) =
      ((m : ℚ⟦X⟧) + 1) * T ^ (m + 1) - X * d⁄dX ℚ (T ^ (m + 1)) := by
    rw [hp]
    linear_combination (((m : ℚ⟦X⟧) + 1) * T ^ (m + 1)) * h1 - (((m : ℚ⟦X⟧) + 1) * T ^ m * (d⁄dX ℚ T - T)) * hTU
  have hc : ((m : ℚ⟦X⟧) + 1) = C ((m : ℚ) + 1) := by simp
  rw [hc] at key
  have := congrArg (coeff (m + 1)) key
  simp only [map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_derivative] at this
  have hm : (m : ℚ) + 1 ≠ 0 := by positivity
  have := mul_left_cancel₀ hm (show ((m:ℚ)+1) * (coeff (m + 1) (T ^ (m + 2)) - coeff m (T ^ (m + 1))) = ((m:ℚ)+1) * 0 by
    rw [this]; push_cast; ring)
  linear_combination this

theorem K2 (m : ℕ) : coeff m (T ^ (m + 1)) = 1 := by
  induction m with
  | zero =>
    have : constantCoeff T = 1 := by
      have := congrArg constantCoeff TS
      rw [map_mul, hS0, map_one, mul_one] at this; exact this
    simpa using this
  | succ k ih => rw [step, ih]

theorem binom (n d : ℕ) : coeff d ((1 + X : ℚ⟦X⟧) ^ n) = n.choose d := by
  have : (1 + X : ℚ⟦X⟧) ^ n = (((Polynomial.X + 1 : Polynomial ℚ) ^ n : Polynomial ℚ) : ℚ⟦X⟧) := by
    push_cast; ring
  rw [this, Polynomial.coeff_coe, Polynomial.coeff_X_add_one_pow]

theorem binom' (n d : ℕ) : coeff d ((1 - X : ℚ⟦X⟧) ^ n) = (-1) ^ d * n.choose d := by
  have : (1 - X : ℚ⟦X⟧) ^ n = rescale (-1 : ℚ) ((1 + X) ^ n) := by
    rw [map_pow, map_add, map_one, rescale_neg_one_X]; ring
  rw [this, coeff_rescale, binom]

end OMA.S_mo_206818.Sol2

open PowerSeries OMA.S_mo_206818 OMA.S_mo_206818.Sol2 in
theorem OMA.solution : type_of% @OMA.S_mo_206818.main := by
  refine ⟨XS, TS, fun n hn => ⟨fun e he => ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩⟩
  · simp only [chernTop, pow_zero, mul_one]
    rw [binom, Nat.choose_succ_self_right]
    rcases he with rfl | rfl
    · push_cast; intro h; linarith
    · push_cast; intro h; have : (n : ℚ) ≥ 1 := by exact_mod_cast hn
      linarith
  · simp only [toddTop, pow_zero, mul_one]
    rw [K2]; rcases he with rfl | rfl <;> norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [chernTop, pow_one, mul_sub, mul_one, map_sub, coeff_succ_mul_X, binom]
    rw [Nat.choose_self, Nat.choose_succ_self_right]; push_cast; ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [toddTop, pow_one, K1, mul_sub, map_sub, coeff_succ_mul_X]
    rw [← pow_succ, K2, K2]; ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [chernTop, pow_one, add_mul, one_mul, map_add, binom', mul_comm X, coeff_succ_mul_X]
    rw [Nat.choose_self, Nat.choose_succ_self_right]
    rename_i hev
    rcases hev with ⟨r, hr⟩
    have : (-1 : ℚ) ^ (k + 1) = 1 := by rw [show k + 1 = r + r from hr]; exact Even.neg_one_pow ⟨r, rfl⟩
    have h2 : (-1 : ℚ) ^ k = -1 := by
      have : (-1 : ℚ) ^ (k + 1) = (-1) ^ k * (-1) := pow_succ _ _
      linarith
    rw [this, h2]; push_cast; ring
  · simp only [toddTop, pow_one, K1]
    rw [sub_eq_add_neg, add_pow, Finset.mul_sum, map_sum]
    have : ∀ m ∈ Finset.range (n + 1), coeff n (T * (T ^ m * (-X) ^ (n - m) * (n.choose m : ℚ⟦X⟧)))
        = (1 : ℚ) ^ m * (-1) ^ (n - m) * (n.choose m : ℚ) := by
      intro m hm
      have hm' : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have : T * (T ^ m * (-X) ^ (n - m) * (n.choose m : ℚ⟦X⟧)) =
          C ((-1) ^ (n - m) * (n.choose m : ℚ)) * (X ^ (n - m) * T ^ (m + 1)) := by
        rw [neg_pow]; simp; ring
      rw [this, coeff_C_mul, coeff_X_pow_mul', if_pos (Nat.sub_le _ _), Nat.sub_sub_self hm', K2]
      ring
    rw [Finset.sum_congr rfl this, ← add_pow]
    norm_num
    omega
