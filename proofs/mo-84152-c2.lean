import OMAStatements.S_mo_84152_c2
import Mathlib

/-!
Mod 8, `y² = x³ + 7` forces `x ≡ 1 (mod 4)`. Then `y² + 1 = (x + 2)(x² - 2x + 4)` and
`n = x² - 2x + 4 = (x - 1)² + 3 ≡ 3 (mod 4)`. Every prime `p ∣ n` divides `y² + 1`, so `-1` is a
square mod `p` and `p ≢ 3 (mod 4)`; `n` is odd, so all its prime factors are `≡ 1 (mod 4)` and
hence `n ≡ 1 (mod 4)`: contradiction.
-/

namespace W4_mo_84152

theorem mod4_of_primes (n : ℕ) (h : ∀ p, p.Prime → p ∣ n → p % 4 = 1) : n % 4 = 1 ∨ n = 0 := by
  induction n using induction_on_primes with
  | zero => right; rfl
  | one => left; rfl
  | prime_mul p a hp ih =>
    have hp1 := h p hp (dvd_mul_right p a)
    rcases ih (fun q hq hqa => h q hq (dvd_mul_of_dvd_right hqa p)) with ha | ha
    · left
      rw [Nat.mul_mod, hp1, ha]
    · right
      rw [ha, mul_zero]

theorem key : ∀ a b : ZMod 8, b ^ 2 = a ^ 3 + 7 → a = 1 ∨ a = 5 := by decide

end W4_mo_84152

open W4_mo_84152

theorem OMA.solution : type_of% @OMA.S_mo_84152_c2.main := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨x, y, h⟩
  have h' : y ^ 2 = x ^ 3 + 7 := by linarith
  -- `x ≡ 1 (mod 4)`
  have h8 := key (x : ZMod 8) (y : ZMod 8) (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 8) h')
  have hx4 : (4 : ℤ) ∣ x - 1 := by
    rcases h8 with h8 | h8
    · have : ((x - 1 : ℤ) : ZMod 8) = 0 := by push_cast; rw [h8]; ring
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
      exact dvd_trans (by norm_num) this
    · have : ((x - 5 : ℤ) : ZMod 8) = 0 := by push_cast; rw [h8]; ring
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
      obtain ⟨c, hc⟩ := this
      exact ⟨2 * c + 1, by push_cast at hc; linarith⟩
  obtain ⟨k, hk⟩ := hx4
  let n : ℕ := 16 * k.natAbs ^ 2 + 3
  have hn : (n : ℤ) = x ^ 2 - 2 * x + 4 := by
    have : ((k.natAbs ^ 2 : ℕ) : ℤ) = k ^ 2 := by rw [Nat.cast_pow]; exact Int.natAbs_sq k
    have hx : x = 4 * k + 1 := by linarith
    simp only [n]
    push_cast at this ⊢
    rw [this, hx]
    ring
  have hdvd : (n : ℤ) ∣ y ^ 2 + 1 := ⟨x + 2, by rw [hn, h']; ring⟩
  have hprimes : ∀ p, p.Prime → p ∣ n → p % 4 = 1 := by
    intro p hp hpn
    have : Fact p.Prime := ⟨hp⟩
    have hpy : ((y ^ 2 + 1 : ℤ) : ZMod p) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact dvd_trans (Int.natCast_dvd_natCast.mpr hpn) hdvd
    have hsq : (y : ZMod p) ^ 2 = -1 := by
      push_cast at hpy
      exact eq_neg_of_add_eq_zero_left hpy
    have h3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq
    rcases hp.eq_two_or_odd with h2 | hodd
    · subst h2
      have : 2 ∣ n := hpn
      omega
    · omega
  rcases mod4_of_primes n hprimes with h1 | h0
  · omega
  · omega
