import OMAStatements.S_oeis_a173643_c2

/-!
Proof outline. Write l = k + L and m = l + D with L, D >= 1. Then
x = 2^k * (2^(L+D) - 2^L - 3) and the second factor is odd, so the odd part o of x/9
satisfies 9*o + 3 + 2^L = 2^(L+D). Reading this modulo 9 (the powers of 2 have period 6)
leaves two cases: L even and D = 2 mod 6, or L odd and D = 4 mod 6. In the first case
k = L/2 and m = (D+1)/3 work, in the second k = (L-1)/2 and m = (D+2)/3.
-/

namespace OMA.P_oeis_a173643_c2

open OMA.S_oeis_a173643_c2

theorem odd_part (e k : ℕ) (u v : ℤ) (hu : Odd u) (hv : Odd v)
    (h : (2 : ℤ) ^ e * u = 2 ^ k * v) : u = v := by
  have h2 : ∀ n : ℕ, (2 : ℤ) ^ n ≠ 0 := fun n => pow_ne_zero n (by norm_num)
  obtain ⟨s, hs⟩ := hu
  obtain ⟨t, ht⟩ := hv
  rcases lt_trichotomy e k with hlt | heq | hgt
  · obtain ⟨d, rfl⟩ : ∃ d, k = e + (d + 1) := ⟨k - e - 1, by omega⟩
    have h3 : (2 : ℤ) ^ e * u = 2 ^ e * (2 * (2 ^ d * v)) := by rw [h]; ring
    have h4 := mul_left_cancel₀ (h2 e) h3
    generalize (2 : ℤ) ^ d * v = y at h4
    omega
  · subst heq
    exact mul_left_cancel₀ (h2 e) h
  · obtain ⟨d, rfl⟩ : ∃ d, e = k + (d + 1) := ⟨e - k - 1, by omega⟩
    have h3 : (2 : ℤ) ^ k * v = 2 ^ k * (2 * (2 ^ d * u)) := by rw [← h]; ring
    have h4 := mul_left_cancel₀ (h2 k) h3
    generalize (2 : ℤ) ^ d * u = y at h4
    omega

theorem pow_mod9 (n : ℕ) : 2 ^ n % 9 = 2 ^ (n % 6) % 9 := by
  have h : 2 ^ n = (2 ^ 6) ^ (n / 6) * 2 ^ (n % 6) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [h, Nat.mul_mod, Nat.pow_mod]
  norm_num

theorem cases36 : ∀ p < 6, ∀ s < 6, (3 + 2 ^ p % 9) % 9 = 2 ^ ((p + s) % 6) % 9 →
    (p % 2 = 0 ∧ s = 2) ∨ (p % 2 = 1 ∧ s = 4) := by
  decide

theorem residues (o L D : ℕ) (h : 9 * o + 3 + 2 ^ L = 2 ^ (L + D)) :
    (L % 2 = 0 ∧ D % 6 = 2) ∨ (L % 2 = 1 ∧ D % 6 = 4) := by
  have h1 : (9 * o + 3 + 2 ^ L) % 9 = 2 ^ (L + D) % 9 := by rw [h]
  rw [pow_mod9 (L + D)] at h1
  have h2 : (9 * o + 3 + 2 ^ L) % 9 = (3 + 2 ^ (L % 6) % 9) % 9 := by
    rw [← pow_mod9]; omega
  have h3 : (L + D) % 6 = (L % 6 + D % 6) % 6 := by omega
  rw [h2, h3] at h1
  have h4 := cases36 (L % 6) (Nat.mod_lt _ (by norm_num)) (D % 6) (Nat.mod_lt _ (by norm_num)) h1
  omega

theorem main' : ∀ x e o : ℕ, InA172233 x → 9 ∣ x → x / 9 = 2 ^ e * o → Odd o →
    ∃ k m : ℕ, 0 < m ∧
      (o : ℚ) = ((1 / 6) * ((8 : ℚ) ^ m - (-1) ^ m - 3) * 4 ^ k - 1) / 3 := by
  intro x e o hx h9 hdiv hodd
  obtain ⟨hpos, m, l, k, hlm, hkl, hxe⟩ := hx
  obtain ⟨L', rfl⟩ : ∃ L', l = k + (L' + 1) := ⟨l - k - 1, by omega⟩
  obtain ⟨D', rfl⟩ : ∃ D', m = k + (L' + 1) + (D' + 1) := ⟨m - (k + (L' + 1)) - 1, by omega⟩
  have hx9 : x = 9 * (2 ^ e * o) := Nat.eq_mul_of_div_eq_right h9 hdiv
  have hoddv : Odd ((2 : ℤ) ^ (L' + 1 + (D' + 1)) - 2 ^ (L' + 1) - 3) :=
    ⟨2 ^ (L' + (D' + 1)) - 2 ^ L' - 2, by ring⟩
  have hoddu : Odd ((9 : ℤ) * (o : ℤ)) := by
    obtain ⟨t, ht⟩ := hodd
    exact ⟨9 * (t : ℤ) + 4, by rw [ht]; push_cast; ring⟩
  have heq : (2 : ℤ) ^ e * (9 * (o : ℤ))
      = 2 ^ k * (2 ^ (L' + 1 + (D' + 1)) - 2 ^ (L' + 1) - 3) := by
    have hc : (x : ℤ) = 9 * (2 ^ e * (o : ℤ)) := by rw [hx9]; push_cast; ring
    rw [hc] at hxe
    rw [show (2 : ℤ) ^ e * (9 * (o : ℤ)) = 9 * (2 ^ e * (o : ℤ)) by ring, hxe]
    ring
  have hval := odd_part e k _ _ hoddu hoddv heq
  have hnat : 9 * o + 3 + 2 ^ (L' + 1) = 2 ^ (L' + 1 + (D' + 1)) := by
    have : ((9 * o + 3 + 2 ^ (L' + 1) : ℕ) : ℤ) = ((2 ^ (L' + 1 + (D' + 1)) : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast this
  have hQ : (9 * (o : ℚ) + 3 + 2 ^ (L' + 1)) = 2 ^ (L' + 1) * 2 ^ (D' + 1) := by
    rw [← pow_add]; exact_mod_cast hnat
  rcases residues o (L' + 1) (D' + 1) hnat with ⟨hL, hD⟩ | ⟨hL, hD⟩
  · obtain ⟨a, ha⟩ : ∃ a, L' + 1 = 2 * a := ⟨(L' + 1) / 2, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j, D' + 1 = 6 * j + 2 := ⟨(D' + 1) / 6, by omega⟩
    refine ⟨a, 2 * j + 1, by omega, ?_⟩
    have h8 : (8 : ℚ) ^ (2 * j + 1) = 2 * 2 ^ (D' + 1) := by
      rw [hj, show (8 : ℚ) = 2 ^ 3 by norm_num, ← pow_mul]; ring
    have h4 : (4 : ℚ) ^ a = 2 ^ (L' + 1) := by
      rw [ha, show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]
    have hn : (-1 : ℚ) ^ (2 * j + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [h8, h4, hn]
    linear_combination (1 / 9 : ℚ) * hQ
  · obtain ⟨a, ha⟩ : ∃ a, L' + 1 = 2 * a + 1 := ⟨(L' + 1) / 2, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j, D' + 1 = 6 * j + 4 := ⟨(D' + 1) / 6, by omega⟩
    refine ⟨a, 2 * j + 2, by omega, ?_⟩
    have h8 : (8 : ℚ) ^ (2 * j + 2) = 4 * 2 ^ (D' + 1) := by
      rw [hj, show (8 : ℚ) = 2 ^ 3 by norm_num, ← pow_mul]; ring
    have h4 : (4 : ℚ) ^ a * 2 = 2 ^ (L' + 1) := by
      rw [ha, show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
    have hn : (-1 : ℚ) ^ (2 * j + 2) = 1 := by
      rw [show 2 * j + 2 = 2 * (j + 1) by ring, pow_mul]; norm_num
    rw [h8, hn]
    linear_combination (1 / 9 : ℚ) * hQ - (1 / 9 : ℚ) * (2 ^ (D' + 1) - 1) * h4

end OMA.P_oeis_a173643_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a173643_c2.main := OMA.P_oeis_a173643_c2.main'
