import OMAStatements.S_oeis_a269018_c2
import Mathlib

namespace OMA.P269018c2

open OMA.S_oeis_a269018_c2 Nat

/-- For k ≡ 3 (mod 4) the value 2^k - 3 is divisible by 5. -/
private theorem five_dvd (t : ℕ) : (5 : ℤ) ∣ 2 ^ (4 * t + 3) - 3 := by
  have h : (15 : ℤ) ∣ 16 ^ t - 1 := by
    simpa using sub_dvd_pow_sub_pow (16 : ℤ) 1 t
  obtain ⟨c, hc⟩ := h
  refine ⟨8 * (3 * c) + 1, ?_⟩
  have e : (2 : ℤ) ^ (4 * t + 3) = 8 * 16 ^ t := by
    rw [pow_add, pow_mul]
    norm_num
    ring
  rw [e]
  linarith

private theorem restrict (k : ℕ) (h : IsTermIndex k) :
    k = 0 ∨ (∃ m : ℕ, k = 2 ^ (m + 1)) ∨ k = 3 ∨ k % 4 = 1 := by
  obtain ⟨p, hp, hk⟩ := h
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · -- k = 2 j : the value is 2^(2j) + 1
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact .inl (by omega)
    have e : p = 2 ^ (2 * j) + 1 := by
      simp [pow_mul] at hk
      zify
      simp [pow_mul]
      omega
    obtain ⟨m, hm⟩ := pow_of_pow_add_prime one_lt_two (by omega) (e ▸ hp)
    refine .inr (.inl ⟨m - 1, ?_⟩)
    have hm1 : 1 ≤ m := by
      by_contra hc
      have : m = 0 := by omega
      rw [this] at hm
      omega
    have : m - 1 + 1 = m := by omega
    rw [this, ← hm]
  · -- k = 2 j + 1 : the value is 2^(2j+1) - 3
    have hodd : (-1 : ℤ) ^ (2 * j + 1) = -1 := Odd.neg_one_pow ⟨j, rfl⟩
    rw [hodd] at hk
    rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
    · exact .inr (.inr (.inr (by omega)))
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact .inr (.inr (.inl (by omega)))
    -- k = 4 t + 3 with t ≥ 1 : 5 divides the value, which exceeds 5
    exfalso
    have key : 2 * (2 * t + 1) + 1 = 4 * t + 3 := by ring
    rw [key] at hk
    have h5 : (5 : ℤ) ∣ (p : ℤ) := by
      rw [hk]
      have := five_dvd t
      have e : (2 : ℤ) ^ (4 * t + 3) + 2 * -1 - 1 = 2 ^ (4 * t + 3) - 3 := by ring
      rw [e]
      exact this
    have h5n : 5 ∣ p := by exact_mod_cast h5
    have hbig : 125 ≤ p := by
      have h1 : (2 : ℤ) ^ 7 ≤ 2 ^ (4 * t + 3) := by
        apply pow_le_pow_right₀ (by norm_num)
        omega
      have : (128 : ℤ) ≤ 2 ^ (4 * t + 3) := by norm_num at h1 ⊢; linarith
      have : (125 : ℤ) ≤ (p : ℤ) := by rw [hk]; linarith
      exact_mod_cast this
    rcases (hp.eq_one_or_self_of_dvd 5 h5n) with h | h <;> omega

private theorem small (k : ℕ) (hk : k < 10) :
    IsTermIndex k ↔ k = 0 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 8 ∨ k = 9 := by
  constructor
  · rintro ⟨p, hp, h⟩
    interval_cases k
    · norm_num
    · exfalso
      norm_num at h
      omega
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exfalso
      norm_num at h
      have h65 : p = 65 := by exact_mod_cast h
      rw [h65] at hp
      norm_num at hp
    · exfalso
      norm_num at h
      have h125 : p = 125 := by exact_mod_cast h
      rw [h125] at hp
      norm_num at hp
    · norm_num
    · norm_num
  · intro h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num⟩
    · exact ⟨29, by norm_num, by norm_num⟩
    · exact ⟨257, by norm_num, by norm_num⟩
    · exact ⟨509, by norm_num, by norm_num⟩

end OMA.P269018c2

open OMA.S_oeis_a269018_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a269018_c2.main :=
  ⟨OMA.P269018c2.restrict, OMA.P269018c2.small⟩
