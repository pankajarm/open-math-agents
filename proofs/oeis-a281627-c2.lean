import OMAStatements.S_oeis_a281627_c2
import Mathlib

open ArithmeticFunction OMA.S_oeis_a281627_c2

namespace OMA.P_oeis_a281627_c2

lemma s2 (e : ℕ) : sigma 1 (2 ^ e) = 2 ^ (e + 1) - 1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_two, Nat.geomSum_eq le_rfl, Nat.div_one]

lemma d2 (e : ℕ) : (Nat.divisors (2 ^ e)).card = e + 1 := by
  rw [← sigma_zero_apply, sigma_zero_apply_prime_pow Nat.prime_two]

/-- For k > 2, phi(k) = 2^e * m with m odd and e ≥ 1. -/
lemma split (k : ℕ) (hk : 2 < k) :
    ∃ e m, 1 ≤ e ∧ Odd m ∧ Nat.totient k = 2 ^ e * m := by
  obtain ⟨e, m, hm, hn⟩ :=
    Nat.exists_eq_two_pow_mul_odd (Nat.totient_pos.2 (by omega : 0 < k)).ne'
  refine ⟨e, m, ?_, hm, hn⟩
  have := Nat.totient_even hk
  rcases Nat.eq_zero_or_pos e with rfl | h
  · rw [hn, pow_zero, one_mul] at this
    exact absurd this (Nat.not_even_iff_odd.mpr hm)
  · exact h

lemma small (k : ℕ) (h0 : 0 < k) (hk : k ≤ 2) : Nat.totient k = 1 := by
  interval_cases k <;> decide

/-- sigma(phi(k)) = 2^p - 1 (a prime) iff phi(k) = 2^(p-1). -/
lemma sigmaIff (p k : ℕ) (hp : (2 ^ p - 1).Prime) (h0 : 0 < k) :
    sigma 1 (Nat.totient k) = 2 ^ p - 1 ↔ Nat.totient k = 2 ^ (p - 1) := by
  have p2 : 2 ≤ p := by
    rcases p with _ | _ | p
    · norm_num at hp
    · norm_num at hp
    · omega
  constructor
  · intro h
    rcases Nat.lt_or_ge 2 k with hk | hk
    · obtain ⟨e, m, he, hm, hn⟩ := split k hk
      rw [hn, isMultiplicative_sigma.map_mul_of_coprime
        ((Nat.coprime_two_left.2 hm).pow_left e)] at h
      have hq := h ▸ hp
      rcases Nat.prime_mul_iff.1 hq with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [sigma_eq_one_iff] at h1
      · subst h1
        rw [isMultiplicative_sigma.map_one, mul_one, s2] at h
        have h' : 2 ^ (e + 1) = 2 ^ p := by
          have := Nat.one_le_two_pow (n := e + 1)
          have := Nat.one_le_two_pow (n := p)
          omega
        have := Nat.pow_right_injective le_rfl h'
        rw [hn, mul_one]
        congr 1
        omega
      · have : 2 ^ 1 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
        omega
    · rw [small k h0 hk] at h
      rw [sigma_one_apply, Nat.divisors_one, Finset.sum_singleton] at h
      rw [← h] at hp
      exact absurd hp Nat.not_prime_one
  · intro h
    rw [h, s2]
    congr 2
    omega

/-- For a prime p, phi(k) has exactly p divisors iff phi(k) = 2^(p-1). -/
lemma divIff (p k : ℕ) (hp : p.Prime) (h0 : 0 < k) :
    (Nat.divisors (Nat.totient k)).card = p ↔ Nat.totient k = 2 ^ (p - 1) := by
  constructor
  · intro h
    rcases Nat.lt_or_ge 2 k with hk | hk
    · obtain ⟨e, m, he, hm, hn⟩ := split k hk
      rw [hn, Nat.Coprime.card_divisors_mul ((Nat.coprime_two_left.2 hm).pow_left e), d2] at h
      have hq := h ▸ hp
      rcases Nat.prime_mul_iff.1 hq with ⟨-, h1⟩ | ⟨-, h1⟩
      · rw [Nat.divisors_card_eq_one_iff] at h1
        subst h1
        rw [Nat.divisors_one, Finset.card_singleton, mul_one] at h
        rw [hn, mul_one]
        congr 1
        omega
      · omega
    · rw [small k h0 hk, Nat.divisors_one, Finset.card_singleton] at h
      rw [← h] at hp
      exact absurd hp Nat.not_prime_one
  · intro h
    rw [h, d2]
    have := hp.two_le
    omega

/-- Every k with phi(k) = 2^60 is at least 2^61 (uses that 2^32 + 1 is not prime). -/
lemma minimal (k : ℕ) (h : Nat.totient k = 2 ^ 60) : 2 ^ 61 ≤ k := by
  have k0 : k ≠ 0 := by rintro rfl; simp at h
  obtain ⟨a, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd k0
  have cop : Nat.Coprime (2 ^ a) o := (Nat.coprime_two_left.2 ho).pow_left a
  rw [Nat.totient_mul cop] at h
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exfalso
    simp only [pow_zero, Nat.totient_one, one_mul] at h
    have o0 : o ≠ 0 := by rintro rfl; simp at h
    -- every prime factor q of o is one of 3, 5, 17, 257, 65537
    have fac : ∀ q ∈ o.primeFactors, q ∈ ({3, 5, 17, 257, 65537} : Finset ℕ) := by
      intro q hq
      have qp := Nat.prime_of_mem_primeFactors hq
      have qd := Nat.dvd_of_mem_primeFactors hq
      have t := Nat.totient_dvd_of_dvd qd
      rw [Nat.totient_prime qp, h] at t
      obtain ⟨s, hs, hs'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 t
      have qodd : Odd q := ho.of_dvd_nat qd
      have q3 : 3 ≤ q := by
        have := qp.two_le
        rcases qodd with ⟨r, hr⟩
        omega
      have qe : q = 2 ^ s + 1 := by omega
      have s0 : s ≠ 0 := by rintro rfl; simp at hs'; omega
      obtain ⟨m, rfl⟩ := Nat.pow_of_pow_add_prime (by norm_num) s0 (qe ▸ qp)
      have m5 : m ≤ 5 := by
        by_contra hm
        have : 2 ^ 6 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      interval_cases m <;> rw [qe] at qp ⊢
      all_goals try simp
      have h641 : 641 ∣ 2 ^ 2 ^ 5 + 1 := by norm_num
      rcases qp.eq_one_or_self_of_dvd 641 h641 with h | h <;> norm_num at h
    -- o is squarefree
    have sq : Squarefree o := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro q qp hq
      have t := Nat.totient_dvd_of_dvd hq
      rw [← pow_two, Nat.totient_prime_pow qp (by norm_num), h] at t
      have : q ∣ 2 ^ 60 := (Dvd.intro _ rfl).trans (by simpa using t)
      have q2 := (Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).1 (qp.dvd_of_dvd_pow this)
      subst q2
      have : 2 ∣ o := (Dvd.intro 2 rfl).trans hq
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr this)
    -- phi(o) = prod (q - 1) divides 2^31
    have e1 := Nat.totient_mul_prod_primeFactors o
    rw [Nat.prod_primeFactors_of_squarefree sq] at e1
    have pos : 0 < o := Nat.pos_of_ne_zero o0
    have e2 : Nat.totient o = ∏ q ∈ o.primeFactors, (q - 1) := by
      exact Nat.eq_of_mul_eq_mul_right pos (e1.trans (mul_comm _ _))
    have d : ∏ q ∈ o.primeFactors, (q - 1) ∣ ∏ q ∈ ({3, 5, 17, 257, 65537} : Finset ℕ), (q - 1) :=
      Finset.prod_dvd_prod_of_subset _ _ _ fac
    rw [← e2, h] at d
    have : (∏ q ∈ ({3, 5, 17, 257, 65537} : Finset ℕ), (q - 1)) = 2 ^ 31 := by decide
    rw [this] at d
    have := Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2) |>.1 d
    omega
  · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ Nat.prime_two] at h
    have lt := Nat.totient_le o
    have h' : 2 ^ b * Nat.totient o = 2 ^ 60 := by simpa using h
    calc 2 ^ 61 = 2 * (2 ^ b * Nat.totient o) := by rw [h']; norm_num
      _ = 2 ^ (b + 1) * Nat.totient o := by ring
      _ ≤ 2 ^ (b + 1) * o := Nat.mul_le_mul_left _ lt

lemma qprime : (6597069766657 : ℕ).Prime := by
  apply lucas_primality 6597069766657 5
  · reduce_mod_char
  · intro r hr hd
    have e : 6597069766657 - 1 = 3 * 2 ^ 41 := by norm_num
    rw [e] at hd
    rcases (Nat.Prime.dvd_mul hr).1 hd with h3 | h2
    · rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 h3]
      reduce_mod_char; decide
    · rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h2)]
      reduce_mod_char; decide

/-- Conjecture 1, the parent's merged claim. This proof is the proof merged upstream for oeis-a281627, by
@OFSkean (pull request 144875; an earlier proof by @Masquer, pull request 42753), copied with credit; its lemma
`OMA.s2` is the lemma `s2` above (same statement and proof). -/
theorem conj1 :
    {q : ℕ | q.Prime ∧ ∃ k, ArithmeticFunction.sigma 1 (Nat.totient k) = q} =
      {q : ℕ | q.Prime ∧ ∃ m, q = 2 ^ m - 1} := by
  ext q
  refine ⟨fun ⟨hq, k, hk⟩ => ⟨hq, ?_⟩, fun ⟨hq, m, hm⟩ => ⟨hq, 2 ^ m, ?_⟩⟩
  · rcases Nat.lt_or_ge 2 k with h2 | h2
    · obtain ⟨e, m, hm, hn⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.totient_pos.2 (by omega : 0 < k)).ne'
      have := Nat.totient_even h2
      rw [hn, isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_two_left.2 hm).pow_left e)] at hk
      rcases Nat.prime_mul_iff.1 (hk ▸ hq) with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [sigma_eq_one_iff] at h
      · subst h
        exact ⟨e + 1, by rw [← hk, s2]; simp⟩
      · simp_all [← Nat.not_even_iff_odd]
    · interval_cases k <;> simp at hk <;> subst hk <;> norm_num at hq
  · obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by rcases m with _ | _ <;> simp_all [Nat.not_prime_zero]⟩
    rw [Nat.totient_prime_pow_succ Nat.prime_two, hm]
    simp [s2]

end OMA.P_oeis_a281627_c2

open OMA.P_oeis_a281627_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a281627_c2.main := by
  refine ⟨conj1, ⟨by norm_num, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, ⟨?_, ⟨?_, ?_⟩, ?_, by norm_num⟩⟩
  · refine ⟨by norm_num, ?_⟩
    show sigma 1 (Nat.totient 3) = 3
    rw [Nat.totient_prime Nat.prime_three, show 3 - 1 = 2 ^ 1 by rfl, s2]
    norm_num
  · rintro k ⟨h0, hk⟩
    by_contra hlt
    have : k ≤ 2 := by omega
    rw [small k h0 this, sigma_one_apply, Nat.divisors_one, Finset.sum_singleton] at hk
    norm_num at hk
  · exact ⟨by norm_num, by decide⟩
  · rintro k ⟨h0, -⟩
    exact h0
  · intro p hp
    have pp : p.Prime := Nat.prime_of_pow_sub_one_prime (by rintro rfl; norm_num at hp) hp |>.2
    ext k
    simp only [sigmaPhiSet, divisorSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h0, h⟩
      exact ⟨h0, (divIff p k pp h0).2 ((sigmaIff p k hp h0).1 h)⟩
    · rintro ⟨h0, h⟩
      exact ⟨h0, (sigmaIff p k hp h0).2 ((divIff p k pp h0).1 h)⟩
  · exact lucas_lehmer_sufficiency 61 (by norm_num) (by norm_num)
  · have hp : (2 ^ 61 - 1).Prime := lucas_lehmer_sufficiency 61 (by norm_num) (by norm_num)
    refine ⟨by positivity, (sigmaIff 61 _ hp (by positivity)).2 ?_⟩
    rw [show 61 = 60 + 1 by rfl, Nat.totient_prime_pow_succ Nat.prime_two]
    norm_num
  · have hp : (2 ^ 61 - 1).Prime := lucas_lehmer_sufficiency 61 (by norm_num) (by norm_num)
    rintro k ⟨h0, h⟩
    exact minimal k ((sigmaIff 61 k hp h0).1 h)
  · refine ⟨by norm_num, ?_⟩
    have q := qprime
    have p5 : (5 : ℕ).Prime := by norm_num
    have p6 : (65537 : ℕ).Prime := by norm_num
    have c1 : Nat.Coprime 6597069766657 5 := (Nat.coprime_primes q p5).2 (by norm_num)
    have c2 : Nat.Coprime (6597069766657 * 5) 65537 :=
      Nat.Coprime.mul_left ((Nat.coprime_primes q p6).2 (by norm_num))
        ((Nat.coprime_primes p5 p6).2 (by norm_num))
    rw [show 3 * 2 ^ 41 + 1 = 6597069766657 by norm_num, Nat.totient_mul c2, Nat.totient_mul c1,
      Nat.totient_prime q, Nat.totient_prime p5, Nat.totient_prime p6,
      show (6597069766657 - 1) * (5 - 1) * (65537 - 1) = 3 * 2 ^ 59 by norm_num,
      cardFactors_mul (by norm_num) (by norm_num), cardFactors_apply_prime Nat.prime_three,
      cardFactors_apply_prime_pow Nat.prime_two]
