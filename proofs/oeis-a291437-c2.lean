import OMAStatements.S_oeis_a291437_c2
import Mathlib

namespace A291437Proof

theorem mod_eq_of_period (k p m : ℕ) (hp : 3 ^ 144 % p = 1) :
    (k * 3 ^ m + 1) % p = (k * 3 ^ (m % 144) + 1) % p := by
  have h3 : 3 ^ m % p = 3 ^ (m % 144) % p := by
    conv_lhs => rw [← Nat.div_add_mod m 144, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod, hp, one_pow, Nat.one_mod_eq_one.mpr, one_mul, Nat.mod_mod]
    · rintro rfl; simp at hp
  rw [Nat.add_mod, Nat.mul_mod, h3, ← Nat.mul_mod, ← Nat.add_mod]

theorem cover : ∀ r < 144, ∃ p ∈ [5, 7, 13, 17, 19, 37, 41, 73, 193, 757],
    (125050976086 * 3 ^ r + 1) % p = 0 := by decide +kernel

theorem period : ∀ p ∈ [5, 7, 13, 17, 19, 37, 41, 73, 193, 757], 3 ^ 144 % p = 1 := by decide +kernel

theorem never (m : ℕ) : ¬ (2 * 62525488043 * 3 ^ m + 1).Prime := by
  intro hpr
  obtain ⟨p, hp, hdvd⟩ := cover (m % 144) (Nat.mod_lt _ (by norm_num))
  have h1 := mod_eq_of_period 125050976086 p m (period p hp)
  have hd : p ∣ 2 * 62525488043 * 3 ^ m + 1 := by
    apply Nat.dvd_of_mod_eq_zero; norm_num only at h1 ⊢; omega
  have hp2 : 2 ≤ p ∧ p ≤ 757 := by simp at hp; omega
  rcases hpr.eq_one_or_self_of_dvd p hd with h | h
  · omega
  · have : 757 < 2 * 62525488043 * 3 ^ m + 1 := by
      have := Nat.one_le_pow m 3 (by norm_num); nlinarith
    omega

end A291437Proof

open OMA.S_oeis_a291437_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a291437_c2.main := by
  refine ⟨?_, ?_⟩
  · unfold a
    rw [dif_neg]
    rintro ⟨m, hm⟩
    exact A291437Proof.never m hm
  · intro n h1 h2
    unfold a
    split_ifs
    · positivity
    · exfalso
      rename_i h
      apply h
      interval_cases n
      · exact ⟨0, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨2, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨4, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨2, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨2, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨9, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨4, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨2, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨2, by norm_num⟩
      · exact ⟨4, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨2, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨3, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨2, by norm_num⟩
      · exact ⟨4, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨2, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨5, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨2, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨2, by norm_num⟩
