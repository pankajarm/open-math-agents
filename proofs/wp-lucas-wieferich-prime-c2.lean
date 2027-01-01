import OMAStatements.S_wp_lucas_wieferich_prime_c2
import Mathlib

namespace LWP
open OMA.S_wp_lucas_wieferich_prime_c2

lemma dvd_even (a : ℤ) : ∀ m : ℕ, a ∣ lucasU a (2 * m)
  | 0 => by simp [lucasU]
  | m + 1 => by
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, lucasU]
    exact dvd_add (dvd_mul_right _ _) (dvd_even a m)

def step (a : ℤ) (x : ℤ × ℤ) : ℤ × ℤ := (x.2, a * x.2 + x.1)

lemma iter (a : ℤ) : ∀ n : ℕ, (step a)^[n] (0, 1) = (lucasU a n, lucasU a (n + 1))
  | 0 => by simp [lucasU]
  | n + 1 => by
    rw [Function.iterate_succ_apply', iter a n]
    simp [step, lucasU]

lemma val (a : ℤ) (n : ℕ) : lucasU a n = ((step a)^[n] (0, 1)).1 := by
  rw [iter]

end LWP

open LWP OMA.S_wp_lucas_wieferich_prime_c2 in
theorem OMA.solution : type_of% @OMA.S_wp_lucas_wieferich_prime_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha p hp hp2 hpa
    refine ⟨hp, ?_⟩
    have hJ : jacobiSym (a ^ 2 + 4) p = 1 := by
      have hpa' : (p : ℤ) ∣ a := (dvd_pow_self _ two_ne_zero).trans hpa
      have h1 : jacobiSym (a ^ 2 + 4) p = jacobiSym (2 ^ 2) p := by
        apply jacobiSym.mod_left'
        obtain ⟨c, hc⟩ := hpa'
        rw [hc, show ((p : ℤ) * c) ^ 2 + 4 = 2 ^ 2 + p * (p * c ^ 2) by ring,
          Int.add_mul_emod_self_left]
      rw [h1]
      apply jacobiSym.sq_one'
      have : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
      simpa [Int.gcd] using this
    rw [hJ]
    obtain ⟨m, hm⟩ : ∃ m, p - 1 = 2 * m := by
      rcases hp.eq_two_or_odd' with h | ⟨k, hk⟩
      · exact absurd h hp2
      · exact ⟨k, by omega⟩
    have : ((p : ℤ) - 1).toNat = 2 * m := by
      have := hp.one_lt
      omega
    rw [this]
    exact hpa.trans (dvd_even a m)
  · refine ⟨by norm_num, ?_⟩
    have : jacobiSym ((2:ℤ) ^ 2 + 4) 13 = -1 := by norm_num
    rw [this, show ((13:ℕ):ℤ) - -1 = 14 by norm_num, show (14:ℤ).toNat = 14 by rfl, val]
    decide
  · refine ⟨by norm_num, ?_⟩
    have : jacobiSym ((2:ℤ) ^ 2 + 4) 31 = 1 := by norm_num
    rw [this, show ((31:ℕ):ℤ) - 1 = 30 by norm_num, show (30:ℤ).toNat = 30 by rfl, val]
    decide
