import OMAStatements.S_mo_75514

namespace OMA.S_mo_75514.Sol1

theorem nd_iff (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) : n + d = n * d ↔ (n = 2 ∧ d = 2) := by
  constructor
  · intro h
    obtain ⟨a, rfl⟩ : ∃ a, n = a + 1 := ⟨n - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, d = b + 1 := ⟨d - 1, by omega⟩
    have hab : a * b = 1 := by nlinarith
    rw [mul_eq_one] at hab
    omega
  · rintro ⟨rfl, rfl⟩
    rfl

end OMA.S_mo_75514.Sol1

open OMA.S_mo_75514.Sol1 in
theorem OMA.solution : type_of% @OMA.S_mo_75514.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ d F r hr
    have h : r • (1 : Matrix (Fin d) (Fin d) K) - F = r • (1 - r⁻¹ • F) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hr, one_smul]
    rw [h, Matrix.det_smul, Fintype.card_fin, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hr), one_mul]
  · intro q n d hq hn
    have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
    have hx : (2 : ℚ) ≤ (q : ℚ) ^ n := by
      calc (2 : ℚ) ≤ q := hq'
        _ = (q : ℚ) ^ 1 := (pow_one _).symm
        _ ≤ (q : ℚ) ^ n := pow_le_pow_right₀ (by linarith) hn
    have hx0 : (q : ℚ) ^ n ≠ 0 := by positivity
    refine ⟨?_, ?_⟩
    · rw [pow_mul, ← inv_pow, ← mul_pow]
      congr 1
      field_simp
    · intro hd
      have h1 : 0 < 1 - ((q : ℚ) ^ n)⁻¹ := by
        rw [sub_pos]; apply inv_lt_one_of_one_lt₀; linarith
      have h2 : 1 - ((q : ℚ) ^ n)⁻¹ < 1 := by
        have : 0 < ((q : ℚ) ^ n)⁻¹ := by positivity
        linarith
      exact ⟨pow_pos h1 _, pow_lt_one₀ h1.le h2 (by omega)⟩
  · intro q n d hq hn hd
    have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
    have hx : (2 : ℚ) ≤ (q : ℚ) ^ n := by
      calc (2 : ℚ) ≤ q := hq'
        _ = (q : ℚ) ^ 1 := (pow_one _).symm
        _ ≤ (q : ℚ) ^ n := pow_le_pow_right₀ (by linarith) hn
    have hne : ((q : ℚ) ^ n - 1) ^ d ≠ 0 := pow_ne_zero _ (by linarith)
    rw [mul_left_inj' hne, inv_inj, ← nd_iff n d hn hd]
    constructor
    · intro h
      exact Nat.pow_right_injective hq (by exact_mod_cast h)
    · intro h; rw [h]
