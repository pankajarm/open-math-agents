import OMAStatements.S_oeis_a247822_c2
import Mathlib

namespace KB247822
open OMA.S_oeis_a247822_c2
open ArithmeticFunction (sigma)
open Finset

lemma par {r : ℕ} (hr : Odd r) (n : ℕ) : (∑ i ∈ range n, r ^ i) % 2 = n % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := Nat.odd_iff.1 (hr.pow (n := n))
    rw [sum_range_succ]; omega

lemma split (r h : ℕ) : ∑ i ∈ range (2 * h), r ^ i = (1 + r) * ∑ i ∈ range h, (r ^ 2) ^ i := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show 2 * (h + 1) = 2 * h + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring

lemma two (n : ℕ) : ∑ i ∈ range n, 2 ^ i = 2 ^ n - 1 := by
  have : ∑ i ∈ range n, 2 ^ i + 1 = 2 ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, pow_succ]; omega
  omega

lemma big {r n : ℕ} (_ : 1 ≤ r) (hn : 2 ≤ n) : 1 + r ≤ ∑ i ∈ range n, r ^ i := by
  calc 1 + r = ∑ i ∈ range 2, r ^ i := by simp [sum_range_succ]
    _ ≤ _ := sum_le_sum_of_subset (range_mono hn)

lemma evn {x e : ℕ} (h : x ∣ 2 ^ e) (h1 : 1 < x) : 2 ∣ x := by
  obtain ⟨a, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h
  cases a with
  | zero => simp at h1
  | succ a => exact dvd_pow_self 2 (by omega)

/-- a repunit in an odd base dividing a power of two has length two -/
lemma len {r n e : ℕ} (hr : Odd r) (h3 : 3 ≤ r) (hn : 2 ≤ n) (h : ∑ i ∈ range n, r ^ i ∣ 2 ^ e) :
    n = 2 ∧ ∃ a, r + 1 = 2 ^ a := by
  have h1 := par hr n
  have h2 := evn h (by have := big (by omega : 1 ≤ r) hn; omega)
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
  rw [split] at h
  have h4 : 1 + r ∣ 2 ^ e := (dvd_mul_right _ _).trans h
  have h5 := (dvd_mul_left _ _).trans h
  constructor
  · by_contra hk
    have hk2 : 2 ≤ k := by omega
    have h6 := par (hr.pow (n := 2)) k
    have h7 := evn h5 (by have := big (Nat.one_le_pow _ _ (by omega) : 1 ≤ r ^ 2) hk2; nlinarith)
    obtain ⟨l, rfl⟩ : ∃ l, k = 2 * l := ⟨k / 2, by omega⟩
    rw [split] at h5
    have h8 : 1 + r ^ 2 ∣ 2 ^ e := (dvd_mul_right _ _).trans h5
    obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h8
    obtain ⟨t, rfl⟩ := hr
    have h9 : 1 + (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 2 := by ring
    rcases a with _ | _ | a
    · simp at ha
    · have : 0 < t ^ 2 + t := by have : 0 < t := by omega
                                 positivity
      omega
    · have : 2 ^ (a + 2) = 4 * 2 ^ a := by ring
      omega
  · obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h4
    exact ⟨a, by omega⟩

lemma sig_prod {m : ℕ} (hm : m ≠ 0) :
    sigma 1 m = ∏ r ∈ m.primeFactors, ∑ i ∈ range (m.factorization r + 1), r ^ i := by
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm]
  simp

/-- `σ(N)` prime forces `N` to be a prime power -/
lemma ppow {N : ℕ} (h : (sigma 1 N).Prime) : ∃ q e, q.Prime ∧ 1 ≤ e ∧ N = q ^ e := by
  have hN0 : N ≠ 0 := by rintro rfl; simp at h; exact Nat.not_prime_zero h
  have hN1 : N ≠ 1 := by
    rintro rfl
    rw [ArithmeticFunction.sigma_one] at h; exact Nat.not_prime_one h
  have hq := Nat.minFac_prime hN1
  set q := N.minFac
  have he : 1 ≤ N.factorization q := hq.factorization_pos_of_dvd hN0 (Nat.minFac_dvd N)
  have h1 := Nat.ordProj_mul_ordCompl_eq_self N q
  have hc : Nat.Coprime (q ^ N.factorization q) (N / q ^ N.factorization q) :=
    (Nat.coprime_ordCompl hq hN0).pow_left _
  have h2 := ArithmeticFunction.isMultiplicative_sigma (k := 1) |>.map_mul_of_coprime hc
  rw [h1] at h2
  rw [h2, Nat.prime_mul_iff] at h
  refine ⟨q, _, hq, he, ?_⟩
  rcases h with ⟨_, h3⟩ | ⟨_, h3⟩
  · rw [ArithmeticFunction.sigma_eq_one_iff] at h3
    rw [h3, mul_one] at h1; exact h1.symm
  · rw [ArithmeticFunction.sigma_eq_one_iff] at h3
    exact absurd h3 (Nat.one_lt_pow (by omega) hq.one_lt).ne'

lemma sq_of_even {m : ℕ} (hm : m ≠ 0) (h : ∀ r ∈ m.primeFactors, Even (m.factorization r)) :
    IsSquare m := by
  refine ⟨∏ r ∈ m.primeFactors, r ^ (m.factorization r / 2), ?_⟩
  rw [← prod_mul_distrib]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  rw [Finsupp.prod, Nat.support_factorization]
  refine prod_congr rfl (fun r hr => ?_)
  obtain ⟨a, ha⟩ := h r hr
  rw [← pow_add]; congr 1; omega

lemma odd_of_mem {m r : ℕ} (hm : Odd m) (hr : r ∈ m.primeFactors) : Odd r :=
  hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr)

lemma sig_even {m : ℕ} (hm : Odd m) (hs : ¬ IsSquare m) : 2 ∣ sigma 1 m := by
  by_contra hc
  apply hs
  refine sq_of_even hm.pos.ne' (fun r hr => ?_)
  by_contra hr2
  rw [Nat.not_even_iff_odd] at hr2
  apply hc
  rw [sig_prod hm.pos.ne']
  refine Dvd.dvd.trans ?_ (dvd_prod_of_mem _ hr)
  have := par (odd_of_mem hm hr) (m.factorization r + 1)
  obtain ⟨a, ha⟩ := hr2
  omega

lemma sig_odd {m : ℕ} (hm : Odd m) (hs : IsSquare m) : Odd (sigma 1 m) := by
  rw [sig_prod hm.pos.ne']
  refine prod_induction _ Odd (fun _ _ => Odd.mul) odd_one (fun r hr => ?_)
  have := par (odd_of_mem hm hr) (m.factorization r + 1)
  obtain ⟨s, rfl⟩ := hs
  have hs0 : s ≠ 0 := by rintro rfl; simp at hm
  rw [Nat.factorization_mul hs0 hs0, Finsupp.add_apply] at this ⊢
  rw [Nat.odd_iff]; omega

lemma mer_inj {a b : ℕ} (ha : (2 ^ a - 1).Prime) (h : 2 ^ a - 1 = 2 ^ b - 1) : a = b := by
  have h1 := ha.two_le
  have h2 : 0 < 2 ^ b := by positivity
  exact Nat.pow_right_injective le_rfl (show 2 ^ a = 2 ^ b by omega)

lemma sig_T (T : Finset ℕ) (hT : ∀ e ∈ T, (2 ^ e - 1).Prime) :
    sigma 1 (∏ e ∈ T, (2 ^ e - 1)) = 2 ^ ∑ e ∈ T, e := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have h1 : ∀ e ∈ T, (2 ^ e - 1).Prime := fun e he => hT e (mem_insert_of_mem he)
    have h2 := hT a (mem_insert_self _ _)
    have hc : Nat.Coprime (2 ^ a - 1) (∏ e ∈ T, (2 ^ e - 1)) := by
      refine Nat.Coprime.prod_right (fun e he => ?_)
      refine (Nat.coprime_primes h2 (h1 e he)).2 (fun h => ha ?_)
      rw [mer_inj h2 h]; exact he
    rw [prod_insert ha, sum_insert ha,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc, ih h1, pow_add]
    congr 1
    have := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) h2
    rw [pow_one] at this
    rw [this]
    have h3 := h2.two_le
    simp [sum_range_succ]; omega

lemma sig_two (n : ℕ) : sigma 1 (2 ^ n) = 2 ^ (n + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two, two]

lemma part1 (m : ℕ) (hm : Odd m) (hs : ¬ IsSquare m) : ((sigma 1 (sigma 1 m)).Prime ↔
      ∃ T : Finset ℕ, (∀ e ∈ T, (2 ^ e - 1).Prime) ∧ m = ∏ e ∈ T, (2 ^ e - 1) ∧
        sigma 1 (sigma 1 m) = 2 ^ (∑ e ∈ T, e + 1) - 1 ∧ (2 ^ (∑ e ∈ T, e + 1) - 1).Prime) := by
  constructor
  · intro h
    obtain ⟨q, e, hq, he, hN⟩ := ppow h
    have h2 := sig_even hm hs
    rw [hN] at h2
    have hq2 : q = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1
      (Nat.prime_two.dvd_of_dvd_pow h2)).symm
    subst hq2
    have hm0 := hm.pos.ne'
    have key : ∀ r ∈ m.primeFactors, m.factorization r = 1 ∧ ∃ a, r + 1 = 2 ^ a := by
      intro r hr
      have hp := Nat.prime_of_mem_primeFactors hr
      have ho := odd_of_mem hm hr
      have h3 : 3 ≤ r := by
        have := hp.two_le
        obtain ⟨t, rfl⟩ := ho; omega
      have h4 := hp.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hr)
      have h5 := len ho h3 (n := m.factorization r + 1) (e := e) (by omega) (by
        rw [← hN, sig_prod hm0]; exact dvd_prod_of_mem _ hr)
      exact ⟨by omega, h5.2⟩
    have hf1 := fun r hr => (key r hr).1
    have key2 := fun r hr => (key r hr).2
    choose! f hf2 using key2
    have hval : ∀ r ∈ m.primeFactors, 2 ^ f r - 1 = r := fun r hr => by
      have := hf2 r hr; omega
    have hinj : Set.InjOn f m.primeFactors := by
      intro a ha b hb hab
      rw [← hval a ha, ← hval b hb, hab]
    have hT : ∀ e ∈ m.primeFactors.image f, (2 ^ e - 1).Prime := by
      intro e he
      obtain ⟨r, hr, rfl⟩ := mem_image.1 he
      rw [hval r hr]; exact Nat.prime_of_mem_primeFactors hr
    have hmT : m = ∏ e ∈ m.primeFactors.image f, (2 ^ e - 1) := by
      rw [prod_image hinj, prod_congr rfl hval]
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
      rw [Finsupp.prod, Nat.support_factorization]
      exact prod_congr rfl (fun r hr => by rw [hf1 r hr, pow_one])
    have hv : sigma 1 (sigma 1 m) = 2 ^ (∑ e ∈ m.primeFactors.image f, e + 1) - 1 := by
      conv_lhs => rw [hmT, sig_T _ hT, sig_two]
    exact ⟨_, hT, hmT, hv, hv ▸ h⟩
  · rintro ⟨T, _, _, h3, h4⟩
    rw [h3]; exact h4

lemma part3 (m : ℕ) (hm : Odd m) (hs : IsSquare m) (h : (sigma 1 (sigma 1 m)).Prime) :
      (∃ q e, q.Prime ∧ Odd q ∧ Even e ∧ sigma 1 m = q ^ e) ∧
      ∀ r : ℕ, r.Prime → m ≠ r ^ 2 ∧ m ≠ r ^ 4 := by
  have h0 : ∃ q e, q.Prime ∧ Odd q ∧ Even e ∧ sigma 1 m = q ^ e := by
    obtain ⟨q, e, hq, he, hN⟩ := ppow h
    have h1 := sig_odd hm hs
    rw [hN] at h1
    have hqo : Odd q := h1.of_dvd_nat (dvd_pow_self q (by omega))
    refine ⟨q, e, hq, hqo, ?_, hN⟩
    rw [hN, ArithmeticFunction.sigma_one_apply_prime_pow hq] at h
    have h2 := par hqo (e + 1)
    have h3 := big hq.one_lt.le (show 2 ≤ e + 1 by omega)
    have h4 := hq.two_le
    have h5 := h.eq_two_or_odd
    rw [Nat.even_iff]; omega
  refine ⟨h0, fun r hr => ?_⟩
  obtain ⟨q, e, hq, _, ⟨c, rfl⟩, hN⟩ := h0
  rw [pow_add] at hN
  have hr2 := hr.two_le
  constructor
  · rintro rfl
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hr] at hN
    simp only [sum_range_succ, range_zero, sum_empty] at hN
    generalize q ^ c = y at hN
    have h1 : r < y := by nlinarith
    have h2 : y < r + 1 := by nlinarith
    omega
  · rintro rfl
    have hN' := hN
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hr] at hN
    simp only [sum_range_succ, range_zero, sum_empty] at hN
    generalize q ^ c = y at hN hN'
    have h1 : 2 * r ^ 2 + r < 2 * y := by
      by_contra hc
      push Not at hc
      nlinarith [Nat.mul_le_mul hc hc]
    have h2 : 2 * y < 2 * r ^ 2 + r + 2 := by
      by_contra hc
      push Not at hc
      nlinarith [Nat.mul_le_mul hc hc]
    have h3 : 2 * y = 2 * r ^ 2 + r + 1 := by omega
    have h4 : (2 * y) * (2 * y) = 4 * (y * y) := by ring
    rw [h3, ← hN] at h4
    have h5 : r = 3 := by
      have : r * r = 2 * r + 3 := by nlinarith
      nlinarith
    subst h5
    have hy : y = 11 := by omega
    subst hy
    rw [hN', show 11 * 11 = 11 ^ 2 by norm_num,
      ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)] at h
    revert h
    simp only [sum_range_succ, range_zero, sum_empty]
    norm_num

end KB247822

open KB247822 OMA.S_oeis_a247822_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a247822_c2.main := by
  refine ⟨part1, ⟨fun h s hs hp => ?_, fun h p hp => ?_⟩, part3⟩
  · have h1 := hs.pow (n := 2)
    obtain ⟨t, ht⟩ := h1
    exact h _ ⟨hp, t + 1, by omega, by rw [show 2 * (t + 1) - 1 = s ^ 2 by omega]⟩
  · obtain ⟨hp, k, hk, rfl⟩ := hp
    have ho : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
    by_cases hs : IsSquare (2 * k - 1)
    · obtain ⟨s, hs⟩ := hs
      rw [← pow_two] at hs
      rw [hs] at hp ho ⊢
      exact h s ((Nat.odd_pow_iff (by norm_num)).1 ho) hp
    · obtain ⟨T, _, _, h3, _⟩ := (part1 _ ho hs).1 hp
      exact ⟨_, h3⟩
