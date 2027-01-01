import OMAStatements.S_oeis_a260407_c2
import Mathlib

namespace OMA.P260407c2

open OMA.S_oeis_a260407_c2

/-- If a divides b then 2^a - 1 divides 2^b - 1. -/
private theorem mersenne_dvd {a b : ℕ} (h : a ∣ b) : 2 ^ a - 1 ∣ 2 ^ b - 1 := by
  obtain ⟨t, rfl⟩ := h
  have := Nat.sub_dvd_pow_sub_pow (2 ^ a) 1 t
  simpa [← pow_mul] using this

/-- k + 2 ≤ 2 ^ k for k ≥ 2: the exponent bound behind the restriction k > 1. -/
private theorem add_two_le (k : ℕ) (hk : 2 ≤ k) : k + 2 ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · omega
      · norm_num
    · have := ih h
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      omega

/-- 2^(2^(k+1))+1 divides 2^(2^(k+2)) - 1, by the factorization x^2 - 1 = (x+1)(x-1). -/
private theorem succ_dvd (k : ℕ) : 2 ^ 2 ^ (k + 1) + 1 ∣ 2 ^ 2 ^ (k + 2) - 1 := by
  obtain ⟨y, hy⟩ : ∃ y, 2 ^ 2 ^ (k + 1) = y + 1 :=
    ⟨2 ^ 2 ^ (k + 1) - 1, by have : 1 ≤ 2 ^ 2 ^ (k + 1) := Nat.one_le_two_pow; omega⟩
  refine ⟨y, ?_⟩
  have e : 2 ^ 2 ^ (k + 2) = (2 ^ 2 ^ (k + 1)) ^ 2 := by
    rw [← pow_mul, ← pow_succ]
  rw [e, hy]
  have : (y + 1) ^ 2 = (y + 1 + 1) * y + 1 := by ring
  omega

/-- Hasler's claim: every Fermat number with k ≥ 2 is a term. -/
private theorem key (k : ℕ) (hk : 2 ≤ k) : IsTerm (fermat k) := by
  refine ⟨by simp [fermat], ?_⟩
  have hm : fermat k - 1 = 2 ^ 2 ^ k := by simp [fermat]
  rw [hm]
  have e2 : ((2 : ℕ) ^ 2 ^ k) ^ 2 = 2 ^ 2 ^ (k + 1) := by
    rw [← pow_mul, ← pow_succ]
  rw [e2]
  refine dvd_trans (succ_dvd k) (mersenne_dvd ?_)
  exact pow_dvd_pow 2 (add_two_le k hk)

end OMA.P260407c2

open OMA.S_oeis_a260407_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a260407_c2.main := by
  intro k
  constructor
  · intro h
    by_contra hc
    interval_cases k
    · norm_num [IsTerm, fermat] at h
    · norm_num [IsTerm, fermat] at h
  · exact OMA.P260407c2.key k
