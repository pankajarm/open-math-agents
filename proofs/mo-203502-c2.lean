import OMAStatements.S_mo_203502_c2
import Mathlib

namespace W2M203502

/-- Every prime factor of `2^p - 1` is `1 mod 2p` (`p` an odd prime). -/
lemma prime_factor (p q : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hd : q ∣ 2 ^ p - 1) :
    q % (2 * p) = 1 := by
  have := Fact.mk hq
  have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have hq2 : q ≠ 2 := by
    rintro rfl
    have : ¬ 2 ∣ 2 ^ p - 1 := by
      rw [← even_iff_two_dvd, Nat.even_sub h1]
      simp [Nat.even_pow, hp.ne_zero]
    exact this hd
  have hpow : (2 : ZMod q) ^ p = 1 := by
    have : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
    rw [Nat.cast_sub h1] at this
    push_cast at this
    exact sub_eq_zero.1 this
  have hne1 : (2 : ZMod q) ≠ 1 := by
    intro h
    have : (1 : ZMod q) = 0 := by linear_combination h
    exact one_ne_zero this
  have hne0 : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at hpow
    exact zero_ne_one hpow
  have := Fact.mk hp
  have hord : orderOf (2 : ZMod q) = p := orderOf_eq_prime hpow hne1
  have hdvd : p ∣ q - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hne0
  have hodd : 2 ∣ q - 1 := by
    rcases hq.eq_two_or_odd with h | h
    · exact absurd h hq2
    · omega
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
  have h2p : 2 * p ∣ q - 1 := hcop.mul_dvd_of_dvd_of_dvd hodd hdvd
  have hp1 : 1 < 2 * p := by have := hp.two_le; omega
  have hq1 := hq.one_lt
  obtain ⟨k, hk⟩ := h2p
  have : q = 1 + 2 * p * k := by omega
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp1]

/-- Every divisor of `2^p - 1` is `1 mod 2p`. -/
lemma divisor (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : ∀ d : ℕ, d ∣ 2 ^ p - 1 → d % (2 * p) = 1 := by
  have hp1 : 1 < 2 * p := by have := hp.two_le; omega
  have hM : 2 ^ p - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ p := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp.one_lt.le
    omega
  intro d
  induction d using Nat.recOnMul with
  | zero => intro h; exact absurd (Nat.eq_zero_of_zero_dvd h) hM
  | one => intro _; exact Nat.mod_eq_of_lt hp1
  | prime q hq => exact prime_factor p q hp hp2 hq
  | mul m n hm hn =>
    intro h
    have h1 := hm (Dvd.dvd.trans (Dvd.intro n rfl) h)
    have h2 := hn (Dvd.dvd.trans (Dvd.intro_left m rfl) h)
    rw [Nat.mul_mod, h1, h2, Nat.mod_eq_of_lt hp1]

end W2M203502

theorem OMA.solution : type_of% @OMA.S_mo_203502_c2.main := by
  intro p hp hp2 a b h _
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hmod := W2M203502.divisor p hp hp2 a (Dvd.intro _ h.symm)
  -- `2^p - 1 ≡ 7 (mod 8)` for `p ≥ 3`
  have h8 : (2 ^ p - 1) % 8 = 7 := by
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
    rw [pow_add]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  have hb : b % 2 = 1 := by
    by_contra hb
    have : 2 ∣ b := by omega
    have : 2 ∣ 2 ^ p - 1 := h ▸ Dvd.dvd.mul_left (Dvd.dvd.pow this two_ne_zero) a
    omega
  have hb8 : b ^ 2 % 8 = 1 := by
    have : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by omega
    rw [pow_two, Nat.mul_mod]
    rcases this with h | h | h | h <;> rw [h]
  have ha8 : a % 8 = 7 := by
    rw [h, Nat.mul_mod, hb8] at h8
    simpa using h8
  refine ⟨hmod, ha8, ?_⟩
  have ha1 : a ≠ 1 := by rintro rfl; norm_num at ha8
  have : a = a % (2 * p) + 2 * p * (a / (2 * p)) := (Nat.mod_add_div a (2 * p)).symm
  rw [hmod] at this
  rcases Nat.eq_zero_or_pos (a / (2 * p)) with h0 | h0
  · rw [h0] at this; omega
  · nlinarith
