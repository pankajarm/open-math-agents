import OMAStatements.S_mo_315621_c2
import Mathlib

namespace W4a315621

/-- A natural number `≡ 3 mod 4` has a prime factor `≡ 3 mod 4`. -/
theorem exists_prime (n : ℕ) (h : n % 4 = 3) : ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 : n ≠ 1 := by omega
    have hp := Nat.minFac_prime h1
    obtain ⟨m, hm⟩ := Nat.minFac_dvd n
    by_cases h3 : n.minFac % 4 = 3
    · exact ⟨_, hp, h3, Nat.minFac_dvd n⟩
    · have hmod : (n.minFac % 4) * (m % 4) % 4 = 3 := by rw [← Nat.mul_mod, ← hm, h]
      have hlt : n.minFac % 4 < 4 := Nat.mod_lt _ (by norm_num)
      have hlt' : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
      have hm3 : m % 4 = 3 := by
        generalize n.minFac % 4 = u at *
        generalize m % 4 = v at *
        interval_cases u <;> interval_cases v <;> omega
      have hmn : m < n := by
        have h2 := hp.two_le
        have : 0 < m := by omega
        calc m < 2 * m := by omega
          _ ≤ n.minFac * m := Nat.mul_le_mul_right _ h2
          _ = n := hm.symm
      obtain ⟨p, a, b, c⟩ := ih m hmn hm3
      exact ⟨p, a, b, c.trans ⟨n.minFac, by rw [mul_comm]; exact hm⟩⟩

/-- If a prime `p ≡ 3 mod 4` divides `y² + z²` then it divides `z`. -/
theorem dvd_of_sq {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) {y z : ℤ} (h : (p : ℤ) ∣ y ^ 2 + z ^ 2) :
    (p : ℤ) ∣ z := by
  have := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
  push_cast at h
  by_contra hz
  have hm : IsSquare (-1 : ZMod p) := by
    refine ⟨(y : ZMod p) / z, ?_⟩
    field_simp
    linear_combination -h
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hm) h3

end W4a315621

open W4a315621 in
theorem OMA.solution : type_of% @OMA.S_mo_315621_c2.main := by
  refine ⟨?_, ?_⟩
  · intro a b hb
    rw [Set.eq_empty_iff_forall_notMem]
    rintro ⟨x, y⟩ h
    change y ^ 2 = x ^ 3 - (4 * b ^ 2 - (4 * a - 1) ^ 3) at h
    have hx : x % 4 = 1 := by
      have h4 := congrArg (fun z : ℤ => (z : ZMod 4)) h
      push_cast at h4
      have e : (4 : ZMod 4) = 0 := by decide
      rw [e] at h4
      have key : ∀ u v : ZMod 4, v ^ 2 = u ^ 3 - (0 * (b : ZMod 4) ^ 2 - (0 * (a : ZMod 4) - 1) ^ 3) → u = 1 := by
        intro u v huv
        rw [zero_mul, zero_mul] at huv
        revert u v
        decide
      have := key _ _ h4
      have h' : ((x : ℤ) : ZMod 4) = ((1 : ℤ) : ZMod 4) := by simpa using this
      have := (ZMod.intCast_eq_intCast_iff' x 1 4).mp h'
      simpa using this
    set c : ℤ := 4 * a - 1 with hc
    have hfac : y ^ 2 + (2 * b) ^ 2 = (x + c) * (x ^ 2 - c * x + c ^ 2) := by linear_combination h
    set q : ℤ := x ^ 2 - c * x + c ^ 2 with hq
    have hq0 : 0 ≤ q := by nlinarith [sq_nonneg (2 * x - c), sq_nonneg c]
    have hq3 : q % 4 = 3 := by
      obtain ⟨u, hu⟩ : ∃ u, x = 4 * u + 1 := ⟨x / 4, by omega⟩
      have : q = 4 * (4 * u ^ 2 + 2 * u - 4 * a * u - a + u + 4 * a ^ 2 - 2 * a) + 3 := by
        rw [hq, hc, hu]; ring
      omega
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hq0
    obtain ⟨p, hp, hp3, hpn⟩ := exists_prime n (by omega)
    have hpq : (p : ℤ) ∣ y ^ 2 + (2 * b) ^ 2 := by
      rw [hfac, hn]
      exact (Int.natCast_dvd_natCast.mpr hpn).mul_left _
    have h2b := dvd_of_sq hp hp3 hpq
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h2b with h2 | h2
    · have : p ∣ 2 := by exact_mod_cast h2
      have := Nat.le_of_dvd (by norm_num) this
      omega
    · exact hb p hp hp3 h2
  · intro d k hk
    refine ⟨?_, ?_⟩
    · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (mul_left_cancel₀ (pow_ne_zero 2 hk) h.1) (mul_left_cancel₀ (pow_ne_zero 3 hk) h.2)
    · rintro ⟨x, y⟩ h
      change y ^ 2 = x ^ 3 - d at h
      change (k ^ 3 * y) ^ 2 = (k ^ 2 * x) ^ 3 - d * k ^ 6
      linear_combination k ^ 6 * h
