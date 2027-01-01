import OMAStatements.S_mo_225699_c2
import Mathlib

namespace Dioph225699

lemma cop_of (a b : ℤ) (h : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ a → (q : ℤ) ∣ b → False) :
    IsCoprime a b := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
  have h1 : (q : ℤ) ∣ (Int.gcd a b : ℤ) := Int.natCast_dvd_natCast.mpr hqd
  exact h q hq (h1.trans (Int.gcd_dvd_left a b)) (h1.trans (Int.gcd_dvd_right a b))

lemma two_cop_of_odd (z : ℤ) (hz : ¬ (2 : ℤ) ∣ z) : IsCoprime (2 : ℤ) z := by
  obtain ⟨m, hm⟩ : Odd z := Int.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])
  exact ⟨-m, 1, by rw [hm]; ring⟩

lemma qprime {q : ℕ} (hq : q.Prime) : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq

lemma dvd_two {q : ℕ} (hq : q.Prime) (h : (q : ℤ) ∣ 2) : q = 2 := by
  have : q ∣ 2 := by exact_mod_cast h
  exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this

lemma dvd_of_dvd_two_pow_mul {q : ℕ} (hq : q.Prime) {n : ℕ} {a : ℤ} {p : ℕ}
    (h : (q : ℤ) ∣ 2 ^ n * a ^ p) : q = 2 ∨ (q : ℤ) ∣ a := by
  rcases (qprime hq).dvd_or_dvd h with h | h
  · exact Or.inl (dvd_two hq ((qprime hq).dvd_of_dvd_pow h))
  · exact Or.inr ((qprime hq).dvd_of_dvd_pow h)

lemma not_unit {q : ℕ} (hq : q.Prime) : ¬ IsUnit (q : ℤ) := (qprime hq).not_isUnit

end Dioph225699

open Dioph225699 OMA.S_mo_225699_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_225699_c2.main := by
  intro p r hp hp7 hr2 hrp
  refine ⟨?_, ?_⟩
  · intro x y z hx hy hz hprim hsol
    unfold Sol at hsol
    have hp0 : p ≠ 0 := by omega
    by_cases hy2 : (2 : ℤ) ∣ y
    · right
      -- z is odd
      have hz2 : ¬ (2 : ℤ) ∣ z := by
        intro hz2
        have hx2 : (2 : ℤ) ∣ x ^ 2 := by
          rw [hsol]
          exact dvd_add (dvd_pow hy2 hp0) (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
        have := hprim 2 (Int.prime_two.dvd_of_dvd_pow hx2) hy2 hz2
        exact Int.prime_two.not_isUnit this
      obtain ⟨y', rfl⟩ := hy2
      set m : ℤ := z ^ p + 2 ^ (p - r) * y' ^ p with hm
      have hmodd : ¬ (2 : ℤ) ∣ m := by
        intro h
        apply hz2
        have h2 : (2 : ℤ) ∣ 2 ^ (p - r) * y' ^ p :=
          dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
        have : (2 : ℤ) ∣ z ^ p := by
          have := dvd_sub h h2
          rwa [hm, add_sub_cancel_right] at this
        exact Int.prime_two.dvd_of_dvd_pow this
      have hxm : x ^ 2 = 2 ^ r * m := by
        rw [hsol, hm, mul_pow]
        have : (2 : ℤ) ^ p = 2 ^ r * 2 ^ (p - r) := by
          rw [← pow_add]; congr 1; omega
        rw [this]; ring
      have hm0 : m ≠ 0 := by rintro h; exact hmodd (h ▸ dvd_zero 2)
      -- valuations
      have hnat : x.natAbs ^ 2 = 2 ^ r * m.natAbs := by
        have := congrArg Int.natAbs hxm
        simpa [Int.natAbs_pow, Int.natAbs_mul] using this
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hv := congrArg (padicValNat 2) hnat
      have hmA : ¬ 2 ∣ m.natAbs := by
        intro h; exact hmodd (Int.natCast_dvd.mpr h)
      rw [padicValNat.pow, padicValNat.mul (by positivity)
        (by simpa using hm0), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd hmA] at hv
      set k := padicValNat 2 x.natAbs with hk
      have hrk : r = 2 * k := by omega
      refine ⟨k, hrk, ?_⟩
      have hdvd : ((2 : ℕ) ^ k : ℤ) ∣ x := Int.natCast_dvd.mpr pow_padicValNat_dvd
      obtain ⟨x', hx'⟩ := hdvd
      push_cast at hx'
      have hx'sol : x' ^ 2 = m := by
        have h1 : (2 : ℤ) ^ r * x' ^ 2 = 2 ^ r * m := by
          rw [← hxm, hx', hrk, mul_pow, ← pow_mul]; ring
        exact mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) h1
      refine ⟨x', y', hx', rfl, ?_, ?_⟩
      · unfold Sol; rw [hx'sol, hm]
      · have hx'odd : ¬ (2 : ℤ) ∣ x' := by
          intro h; apply hmodd; rw [← hx'sol]; exact dvd_pow h two_ne_zero
        have hprimq : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ x' → (q : ℤ) ∣ y' → (q : ℤ) ∣ z → False := by
          intro q hq h1 h2 h3
          exact not_unit hq (hprim _ (hx' ▸ dvd_mul_of_dvd_right h1 _)
            (dvd_mul_of_dvd_right h2 _) h3)
        refine ⟨cop_of _ _ ?_, cop_of _ _ ?_, cop_of _ _ ?_⟩
        · intro q hq h1 h2
          have : (q : ℤ) ∣ 2 ^ (p - r) * y' ^ p := by
            have := dvd_sub (hx'sol ▸ dvd_pow h1 two_ne_zero : (q : ℤ) ∣ m) (dvd_pow h2 hp0)
            rwa [hm, add_sub_cancel_left] at this
          rcases dvd_of_dvd_two_pow_mul hq this with h | h
          · subst h; exact hz2 h2
          · exact hprimq q hq h1 h h2
        · intro q hq h1 h2
          have : (q : ℤ) ∣ z ^ p := by
            have := dvd_sub (hx'sol ▸ dvd_pow h1 two_ne_zero : (q : ℤ) ∣ m)
              (dvd_mul_of_dvd_right (dvd_pow h2 hp0) (2 ^ (p - r)))
            rwa [hm, add_sub_cancel_right] at this
          exact hprimq q hq h1 h2 ((qprime hq).dvd_of_dvd_pow this)
        · intro q hq h1 h2
          have : (q : ℤ) ∣ x' ^ 2 := by
            rw [hx'sol, hm]
            exact dvd_add (dvd_pow h1 hp0) (dvd_mul_of_dvd_right (dvd_pow h2 hp0) _)
          exact hprimq q hq ((qprime hq).dvd_of_dvd_pow this) h2 h1
    · left
      have hprimq : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ x → (q : ℤ) ∣ y → (q : ℤ) ∣ z → False :=
        fun q hq h1 h2 h3 => not_unit hq (hprim _ h1 h2 h3)
      refine ⟨cop_of _ _ ?_, cop_of _ _ ?_, cop_of _ _ ?_⟩
      · intro q hq h1 h2
        have : (q : ℤ) ∣ 2 ^ r * z ^ p := by
          have := dvd_sub (hsol ▸ dvd_pow h1 two_ne_zero : (q : ℤ) ∣ y ^ p + 2 ^ r * z ^ p)
            (dvd_pow h2 hp0)
          rwa [add_sub_cancel_left] at this
        rcases dvd_of_dvd_two_pow_mul hq this with h | h
        · subst h; exact hy2 h2
        · exact hprimq q hq h1 h2 h
      · intro q hq h1 h2
        have : (q : ℤ) ∣ y ^ p := by
          have := dvd_sub (hsol ▸ dvd_pow h1 two_ne_zero : (q : ℤ) ∣ y ^ p + 2 ^ r * z ^ p)
            (dvd_mul_of_dvd_right (dvd_pow h2 hp0) (2 ^ r))
          rwa [add_sub_cancel_right] at this
        exact hprimq q hq h1 ((qprime hq).dvd_of_dvd_pow this) h2
      · intro q hq h1 h2
        have : (q : ℤ) ∣ x ^ 2 := by
          rw [hsol]
          exact dvd_add (dvd_pow h1 hp0) (dvd_mul_of_dvd_right (dvd_pow h2 hp0) _)
        exact hprimq q hq ((qprime hq).dvd_of_dvd_pow this) h1 h2
  · intro k hk x' y' z hx' hy' hz hsol hpc
    unfold Sol at hsol ⊢
    have hp0 : p ≠ 0 := by omega
    obtain ⟨hxz, hxy, hzy⟩ := hpc
    have hz2 : ¬ (2 : ℤ) ∣ z := by
      intro h
      have : (2 : ℤ) ∣ x' := by
        apply Int.prime_two.dvd_of_dvd_pow (n := 2)
        rw [hsol]
        exact dvd_add (dvd_pow h hp0) (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
      exact Int.prime_two.not_isUnit (hxz.isUnit_of_dvd' this h)
    refine ⟨?_, ?_⟩
    · intro d h1 _ h3
      have hc : IsCoprime (2 ^ k * x') z :=
        IsCoprime.mul_left ((two_cop_of_odd z hz2).pow_left) hxz
      exact hc.isUnit_of_dvd' h1 h3
    · have : (2 : ℤ) ^ p = 2 ^ r * 2 ^ (p - r) := by
        rw [← pow_add]; congr 1; omega
      rw [mul_pow, mul_pow, ← pow_mul, hsol, this, hk]
      ring
