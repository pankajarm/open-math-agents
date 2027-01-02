import OMAStatements.S_oeis_a064415_c2
import Mathlib

/-!
Proof of the completing edition of A064415.

Part (i) is the proof now on upstream main (proofs/oeis-a064415.lean, from @Volkopat's PR #34815),
copied with its namespace renamed.

The additions use a(p) = a(p-1) for odd primes p (from (i)), generic lemmas that sums and products
over the prime factorization are completely additive or multiplicative, and strong induction over
1, primes and products of two factors at least 2 (for F2 read with A054725 and for Sigrist's F4),
or over the step n -> n - n/p with p the largest prime factor (for F5 and F6).
-/

namespace P064415c2

open OMA.S_oeis_a064415_c2

private lemma iterPhi_ge_two (n : ℕ) (hn : 2 ≤ n) :
    iterPhi n = 1 + iterPhi (Nat.totient n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [iterPhi]

private lemma iterPhi_pos (n : ℕ) (hn : 2 ≤ n) : 1 ≤ iterPhi n := by
  rw [iterPhi_ge_two n hn]; omega

private lemma totient_even : ∀ n : ℕ, 3 ≤ n → Nat.totient n % 2 = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h2 : n % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      by_cases hm2 : 2 ∣ m
      · rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two hm2]; omega
      · have hm3 : 3 ≤ m := by omega
        have hcop : Nat.Coprime 2 m := by
          rw [Nat.coprime_two_left]; exact Nat.odd_iff.mpr (by omega)
        rw [Nat.totient_mul hcop, Nat.totient_two, one_mul]
        exact ih m (by omega) hm3
    · let p := n.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      have hp_odd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with h | h
        · rw [h] at hpdvd; omega
        · exact h
      obtain ⟨m, hm⟩ := hpdvd
      by_cases hpm : p ∣ m
      · have hm3 : 3 ≤ m := by
          have := Nat.le_of_dvd (by nlinarith) hpm
          have := hp.two_le
          omega
        rw [hm, Nat.totient_mul_of_prime_of_dvd hp hpm, Nat.mul_mod, ih m (by nlinarith [hp.two_le]) hm3]
        simp
      · have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpm
        rw [hm, Nat.totient_mul hcop, Nat.totient_prime hp, Nat.mul_mod]
        have : (p - 1) % 2 = 0 := by omega
        rw [this]; simp

private lemma a064415_one : a064415 1 = 0 := by
  simp [a064415, iterPhi]

private lemma a064415_two : a064415 2 = 1 := by
  have h : iterPhi 2 = 1 := by
    rw [iterPhi_ge_two 2 (le_refl 2), Nat.totient_two, iterPhi]
  simp [a064415, h]

private lemma a064415_of_odd_ge_three (n : ℕ) (hn : 3 ≤ n) (hodd : n % 2 = 1) :
    a064415 n = a064415 (Nat.totient n) := by
  simp only [a064415, show ¬(n % 2 = 0) by omega, ↓reduceIte, totient_even n hn]
  rw [iterPhi_ge_two n (by omega)]
  omega

private lemma a064415_two_mul : ∀ m : ℕ, 1 ≤ m → a064415 (2 * m) = a064415 m + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hm1 : m = 1
    · subst hm1; simp [a064415_one, a064415_two]
    · by_cases hev : m % 2 = 0
      · -- m >= 2 even, phi(2*m) = 2 * phi(m)!
        have hphi : Nat.totient (2 * m) = 2 * Nat.totient m :=
          Nat.totient_mul_of_prime_of_dvd Nat.prime_two (Nat.dvd_of_mod_eq_zero hev)
        have hphim_pos : 1 ≤ Nat.totient m := Nat.totient_pos.mpr (by omega)
        have hphim_lt : Nat.totient m < m := Nat.totient_lt m (by omega)
        have h1 : a064415 (2 * m) = 1 + iterPhi (2 * Nat.totient m) := by
          simp only [a064415, show (2 * m) % 2 = 0 by omega, ↓reduceIte]
          rw [iterPhi_ge_two (2 * m) (by omega), hphi]
        have h2 : a064415 m = 1 + iterPhi (Nat.totient m) := by
          simp only [a064415, hev, ↓reduceIte]
          rw [iterPhi_ge_two m (by omega)]
        have h3 : iterPhi (2 * Nat.totient m) = a064415 (2 * Nat.totient m) := by
          simp [a064415]
        have h4 : a064415 (2 * Nat.totient m) = a064415 (Nat.totient m) + 1 :=
          ih (Nat.totient m) hphim_lt hphim_pos
        have h5 : a064415 (Nat.totient m) = iterPhi (Nat.totient m) := by
          by_cases hm2 : m = 2
          · subst hm2; simp [Nat.totient_two, a064415_one, iterPhi]
          · simp [a064415, totient_even m (by omega)]
        omega
      · -- m >= 3 odd, phi(2*m) = phi(m)!
        have hcop : Nat.Coprime 2 m := by
          rw [Nat.coprime_two_left]; exact Nat.odd_iff.mpr (by omega)
        have hphi : Nat.totient (2 * m) = Nat.totient m := by
          rw [Nat.totient_mul hcop, Nat.totient_two, one_mul]
        have h1 : a064415 (2 * m) = 1 + iterPhi (Nat.totient m) := by
          simp only [a064415, show (2 * m) % 2 = 0 by omega, ↓reduceIte]
          rw [iterPhi_ge_two (2 * m) (by omega), hphi]
        have h2 : a064415 m = iterPhi (Nat.totient m) := by
          simp only [a064415, hev, ↓reduceIte]
          rw [iterPhi_ge_two m (by omega)]
          omega
        omega

private lemma a064415_mul :
    ∀ N : ℕ, ∀ m n : ℕ, m * n = N → 1 ≤ m → 1 ≤ n → a064415 (m * n) = a064415 m + a064415 n := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro m n hmn hm hn
    by_cases hm1 : m = 1
    · subst hm1; simp [a064415_one]
    · by_cases hn1 : n = 1
      · subst hn1; simp [a064415_one]
      · by_cases hm2 : m % 2 = 0
        · obtain ⟨m', hm'⟩ : ∃ m', m = 2 * m' := ⟨m / 2, by omega⟩
          have hm'1 : 1 ≤ m' := by omega
          rw [hm', mul_assoc, a064415_two_mul (m' * n) (by nlinarith), a064415_two_mul m' hm'1]
          have hlt : m' * n < N := by nlinarith
          rw [ih (m' * n) hlt m' n rfl hm'1 hn]
          ring
        · by_cases hn2 : n % 2 = 0
          · obtain ⟨n', hn'⟩ : ∃ n', n = 2 * n' := ⟨n / 2, by omega⟩
            have hn'1 : 1 ≤ n' := by omega
            rw [hn', show m * (2 * n') = 2 * (m * n') by ring,
              a064415_two_mul (m * n') (by nlinarith), a064415_two_mul n' hn'1]
            have hlt : m * n' < N := by nlinarith
            rw [ih (m * n') hlt m n' rfl hm hn'1]
            ring
          · -- Both m >= 3 and n >= 3 are odd! Factor out a prime p dividing n!
            have hn_ge3 : 3 ≤ n := by omega
            have hm_ge3 : 3 ≤ m := by omega
            let p := n.minFac
            have hp_prime : Nat.Prime p := Nat.minFac_prime (by omega)
            have hp_dvd : p ∣ n := Nat.minFac_dvd n
            have hp_ge3 : 3 ≤ p := by
              have hp2 := hp_prime.two_le
              have hp_ne2 : p ≠ 2 := by
                intro h2; rw [h2] at hp_dvd; omega
              omega
            have hp_odd : p % 2 = 1 := by
              rcases hp_prime.eq_two_or_odd with h2 | hodd
              · omega
              · exact hodd
            obtain ⟨n', hn'⟩ := hp_dvd
            have hn'1 : 1 ≤ n' := by
              by_contra h0; push Not at h0
              have : n' = 0 := by omega
              rw [this, mul_zero] at hn'; omega
            -- First prove a(k * p) = a(k) + a(p) for any odd k >= 3 with k * p <= N!
            have hmul_p : ∀ k : ℕ, 3 ≤ k → k % 2 = 1 → k * p ≤ N →
                a064415 (k * p) = a064415 k + a064415 p := by
              intro k hk3 hk_odd hkpN
              have hkp_odd : (k * p) % 2 = 1 := by
                rw [Nat.mul_mod, hk_odd, hp_odd]
              rw [a064415_of_odd_ge_three (k * p) (by nlinarith) hkp_odd]
              have hphik_pos : 1 ≤ Nat.totient k := Nat.totient_pos.mpr (by omega)
              have hphik_lt : Nat.totient k < k := Nat.totient_lt k (by omega)
              by_cases hpk : p ∣ k
              · have hphi : Nat.totient (k * p) = Nat.totient k * p := by
                  rw [mul_comm k p, Nat.totient_mul_of_prime_of_dvd hp_prime hpk, mul_comm p]
                rw [hphi]
                have hlt : Nat.totient k * p < N := by nlinarith
                rw [ih (Nat.totient k * p) hlt (Nat.totient k) p rfl hphik_pos (by omega)]
                rw [← a064415_of_odd_ge_three k hk3 hk_odd]
              · have hcop : Nat.Coprime k p := (hp_prime.coprime_iff_not_dvd.mpr hpk).symm
                have hphi : Nat.totient (k * p) = Nat.totient k * (p - 1) := by
                  rw [Nat.totient_mul hcop, Nat.totient_prime hp_prime]
                rw [hphi]
                have hp1_lt : p - 1 < p := by omega
                have hlt : Nat.totient k * (p - 1) < N := by nlinarith
                rw [ih (Nat.totient k * (p - 1)) hlt (Nat.totient k) (p - 1) rfl hphik_pos (by omega)]
                rw [← a064415_of_odd_ge_three k hk3 hk_odd]
                have hap : a064415 p = a064415 (p - 1) := by
                  rw [a064415_of_odd_ge_three p hp_ge3 hp_odd, Nat.totient_prime hp_prime]
                rw [hap]
            by_cases hn'1_eq : n' = 1
            · -- n = p!
              have hnp : n = p := by rw [hn', hn'1_eq, mul_one]
              rw [hnp]
              exact hmul_p m hm_ge3 (by omega) (by rw [← hnp]; exact le_of_eq hmn)
            · -- n = p * n' with n' >= 3 odd!
              have hn'_odd : n' % 2 = 1 := by
                by_contra h
                have : 2 ∣ n' := Nat.dvd_of_mod_eq_zero (by omega)
                have : 2 ∣ n := dvd_trans this ⟨p, by rw [hn', mul_comm]⟩
                omega
              have hmn'_lt : m * n' < N := by nlinarith
              have hpn'_lt : p * n' < N := by nlinarith
              have hmn'_odd : (m * n') % 2 = 1 := by
                rw [Nat.mul_mod, show m % 2 = 1 by omega, hn'_odd]
              rw [hn', show m * (p * n') = (m * n') * p by ring,
                hmul_p (m * n') (by nlinarith) hmn'_odd (by nlinarith),
                ih (m * n') hmn'_lt m n' rfl hm hn'1,
                mul_comm p n', hmul_p n' (by omega) hn'_odd (by nlinarith)]
              ring

private theorem main_proved :
    (a064415 1 = 0 ∧ a064415 2 = 1) ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a064415 (m * n) = a064415 m + a064415 n) ∧
    (∀ p : ℕ, Nat.Prime p → 3 ≤ p → a064415 p = 1 + a064415 ((p - 1) / 2)) ∧
    (∀ k : ℕ, a064415 (2 ^ k) = k ∧ a064415 (3 ^ k) = k) := by
  have hmul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a064415 (m * n) = a064415 m + a064415 n :=
    fun m n hm hn => a064415_mul (m * n) m n rfl hm hn
  refine ⟨⟨a064415_one, a064415_two⟩, hmul, ?_, ?_⟩
  · intro p hp hp3
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h2 | hodd <;> omega
    rw [a064415_of_odd_ge_three p hp3 hp_odd, Nat.totient_prime hp]
    have h2 : p - 1 = 2 * ((p - 1) / 2) := by omega
    conv_lhs => rw [h2]
    rw [a064415_two_mul ((p - 1) / 2) (by omega), add_comm]
  · intro k
    have ha3 : a064415 3 = 1 := by
      rw [a064415_of_odd_ge_three 3 (le_refl 3) (by decide), Nat.totient_prime Nat.prime_three]
      simpa using a064415_two
    induction k with
    | zero => simp [a064415_one]
    | succ k ih =>
      constructor
      · rw [pow_succ, hmul (2 ^ k) 2 (Nat.one_le_two_pow) (by omega), ih.1, a064415_two]
      · rw [pow_succ, hmul (3 ^ k) 3 (Nat.one_le_iff_ne_zero.mpr (by positivity)) (by omega), ih.2, ha3]


/-! The additions. -/

lemma sum_pf_eq (n : ℕ) (w : ℕ → ℕ) :
    ∑ p ∈ n.primeFactors, n.factorization p * w p =
      n.factorization.sum (fun p e => e * w p) := by
  simp [Finsupp.sum, Nat.support_factorization]

lemma prod_pf_eq (n : ℕ) (w : ℕ → ℕ) :
    ∏ p ∈ n.primeFactors, (w p) ^ n.factorization p =
      n.factorization.prod (fun p e => w p ^ e) := by
  simp [Finsupp.prod, Nat.support_factorization]

lemma F_mul (w : ℕ → ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    ∑ p ∈ (m * n).primeFactors, (m * n).factorization p * w p =
      ∑ p ∈ m.primeFactors, m.factorization p * w p +
        ∑ p ∈ n.primeFactors, n.factorization p * w p := by
  rw [sum_pf_eq, sum_pf_eq, sum_pf_eq, Nat.factorization_mul hm hn]
  exact Finsupp.sum_add_index' (by simp) (fun _ _ _ => add_mul _ _ _)

lemma G_mul (w : ℕ → ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    ∏ p ∈ (m * n).primeFactors, (w p) ^ (m * n).factorization p =
      (∏ p ∈ m.primeFactors, (w p) ^ m.factorization p) *
        ∏ p ∈ n.primeFactors, (w p) ^ n.factorization p := by
  rw [prod_pf_eq, prod_pf_eq, prod_pf_eq, Nat.factorization_mul hm hn]
  exact Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _)

lemma F_prime (w : ℕ → ℕ) {p : ℕ} (hp : p.Prime) :
    ∑ q ∈ p.primeFactors, p.factorization q * w q = w p := by
  simp [hp.primeFactors, hp.factorization]

lemma G_prime (w : ℕ → ℕ) {p : ℕ} (hp : p.Prime) :
    ∏ q ∈ p.primeFactors, (w q) ^ p.factorization q = w p := by
  simp [hp.primeFactors, hp.factorization]

lemma c_eq (n : ℕ) :
    a309243 n = ∏ p ∈ n.primeFactors, (p * a309243 (p - 1)) ^ n.factorization p := by
  rw [a309243]
  exact Finset.prod_attach n.primeFactors (fun p => (p * a309243 (p - 1)) ^ n.factorization p)

lemma q_eq (n : ℕ) :
    a064097 n = ∑ p ∈ n.primeFactors, n.factorization p * (1 + a064097 (p - 1)) := by
  rw [a064097]
  exact Finset.sum_attach n.primeFactors (fun p => n.factorization p * (1 + a064097 (p - 1)))

lemma b_eq (n : ℕ) (hn : n ≠ 1) :
    a054725 n = ∑ p ∈ n.primeFactors, n.factorization p * a054725 (p - 1) := by
  rw [a054725, if_neg hn]
  exact Finset.sum_attach n.primeFactors (fun p => n.factorization p * a054725 (p - 1))

lemma b_one : a054725 1 = 1 := by
  rw [a054725, if_pos rfl]

lemma ind_mul (P : ℕ → Prop) (h1 : P 1)
    (hp : ∀ p : ℕ, p.Prime → (∀ m : ℕ, 1 ≤ m → m < p → P m) → P p)
    (hmul : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → P a → P b → P (a * b)) :
    ∀ n : ℕ, 1 ≤ n → P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases Nat.lt_or_ge n 2 with h | h
    · obtain rfl : n = 1 := by omega
      exact h1
    by_cases hpn : n.Prime
    · exact hp n hpn (fun m hm hmn => ih m hmn hm)
    · obtain ⟨m, ⟨k, hk⟩, hm2, hmn⟩ := Nat.exists_dvd_of_not_prime2 h hpn
      subst hk
      have hk2 : 2 ≤ k := by
        by_contra hc
        have : k ≤ 1 := by omega
        nlinarith
      exact hmul m k hm2 hk2 (ih m hmn (by omega)) (ih k (by nlinarith) (by omega))

lemma parent_main :
    (a064415 1 = 0 ∧ a064415 2 = 1) ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a064415 (m * n) = a064415 m + a064415 n) ∧
    (∀ p : ℕ, Nat.Prime p → 3 ≤ p → a064415 p = 1 + a064415 ((p - 1) / 2)) ∧
    (∀ k : ℕ, a064415 (2 ^ k) = k ∧ a064415 (3 ^ k) = k) := main_proved

lemma a_one : a064415 1 = 0 := parent_main.1.1
lemma a_two : a064415 2 = 1 := parent_main.1.2
lemma a_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) : a064415 (m * n) = a064415 m + a064415 n :=
  parent_main.2.1 m n hm hn

lemma a_prime_pred {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) : a064415 p = a064415 (p - 1) := by
  rw [parent_main.2.2.1 p hp h3]
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  have h2 : p - 1 = 2 * ((p - 1) / 2) := by omega
  rw [h2, a_mul (by norm_num) (by omega), a_two]
  congr 2
  omega

/-- Karttunen's sum formula, read with A054725 (which has value 1 at 1). -/
lemma S_eq : ∀ n : ℕ, 1 ≤ n →
    ∑ p ∈ n.primeFactors, n.factorization p * a054725 (p - 1) = a064415 n := by
  apply ind_mul
  · simp [a_one]
  · intro p hp ih
    rw [F_prime (fun q => a054725 (q - 1)) hp]
    rcases Nat.lt_or_ge p 3 with h | h
    · have : p = 2 := by have := hp.two_le; omega
      subst this
      simp [b_one, a_two]
    · rw [b_eq _ (by omega), ih (p - 1) (by omega) (by omega), a_prime_pred hp h]
  · intro a b ha hb iha ihb
    rw [F_mul (fun q => a054725 (q - 1)) (by omega) (by omega), iha, ihb,
      a_mul (by omega) (by omega)]

lemma b_eq_a {n : ℕ} (hn : 2 ≤ n) : a054725 n = a064415 n := by
  rw [b_eq n (by omega), S_eq n (by omega)]

lemma odd_sum {n : ℕ} (hn : 2 < n) (hodd : n % 2 = 1) :
    a064415 n = ∑ p ∈ n.primeFactors, n.factorization p * a064415 (p - 1) := by
  rw [← S_eq n (by omega)]
  apply Finset.sum_congr rfl
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have h3 : 3 ≤ p := by
    rcases hpp.eq_two_or_odd with h | h
    · subst h; omega
    · have := hpp.two_le; omega
  rw [b_eq_a (by omega)]

lemma literal_fails : ¬ (∀ n : ℕ, 2 < n →
      a064415 n = ∑ p ∈ n.primeFactors, n.factorization p * a064415 (p - 1)) := by
  intro h
  have h4 := h 4 (by norm_num)
  rw [show (4 : ℕ) = 2 ^ 2 from rfl, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
    (parent_main.2.2.2 2).1] at h4
  simp [a_one] at h4

lemma c_one : a309243 1 = 1 := by
  rw [c_eq]; simp

lemma c_prime {p : ℕ} (hp : p.Prime) : a309243 p = p * a309243 (p - 1) := by
  rw [c_eq p]
  exact G_prime (fun q => q * a309243 (q - 1)) hp

lemma c_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) : a309243 (m * n) = a309243 m * a309243 n := by
  rw [c_eq (m * n), c_eq m, c_eq n]
  exact G_mul (fun q => q * a309243 (q - 1)) (by omega) (by omega)

lemma c_ne_zero : ∀ n : ℕ, 1 ≤ n → a309243 n ≠ 0 := by
  apply ind_mul
  · rw [c_one]; norm_num
  · intro p hp ih
    rw [c_prime hp]
    exact mul_ne_zero hp.ne_zero (ih (p - 1) (by have := hp.two_le; omega) (by have := hp.two_le; omega))
  · intro a b ha hb iha ihb
    rw [c_mul (by omega) (by omega)]
    exact mul_ne_zero iha ihb

lemma sigrist : ∀ n : ℕ, 1 ≤ n → a064415 n = padicValNat 2 (a309243 n) := by
  apply ind_mul
  · rw [c_one, a_one]; simp
  · intro p hp ih
    have hp2 := hp.two_le
    rw [c_prime hp, padicValNat.mul hp.ne_zero (c_ne_zero (p - 1) (by omega)),
      ← ih (p - 1) (by omega) (by omega)]
    rcases Nat.lt_or_ge p 3 with h | h
    · have : p = 2 := by omega
      subst this
      simp [a_one, a_two]
    · have hnd : ¬ 2 ∣ p := by
        intro hd
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
        omega
      rw [padicValNat.eq_zero_of_not_dvd hnd, a_prime_pred hp h]
      simp
  · intro a b ha hb iha ihb
    rw [c_mul (by omega) (by omega), padicValNat.mul (c_ne_zero a (by omega))
      (c_ne_zero b (by omega)), a_mul (by omega) (by omega), iha, ihb]

lemma pow_two_case {n : ℕ} (h : IsPowTwo n) : a064415 n = padicValNat 2 n := by
  obtain ⟨k, rfl⟩ := h
  rw [(parent_main.2.2.2 k).1, padicValNat.prime_pow]

lemma gpf_mem {n : ℕ} (hn : 2 ≤ n) : a006530 n ∈ n.primeFactors := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup n.primeFactors
    (Nat.nonempty_primeFactors.mpr (by omega)) id
  unfold a006530
  rw [he]
  exact hi

lemma not_pow_two_ge {n : ℕ} (hn : 1 ≤ n) (h : ¬ IsPowTwo n) : 2 ≤ n := by
  by_contra hc
  exact h ⟨0, by simp; omega⟩

lemma gpf_ne_two {n : ℕ} (hn : 1 ≤ n) (h : ¬ IsPowTwo n) : a006530 n ≠ 2 := by
  intro h2
  apply h
  refine ⟨n.factorization 2, ?_⟩
  have hsub : n.primeFactors ⊆ {2} := by
    intro q hq
    have hle : q ≤ a006530 n := Finset.le_sup (f := id) hq
    have := (Nat.prime_of_mem_primeFactors hq).two_le
    rw [Finset.mem_singleton]
    omega
  have hn0 : n ≠ 0 := by omega
  have e1 : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    simp [Finsupp.prod, Nat.support_factorization]
  conv_lhs => rw [e1]
  rw [Finset.prod_subset hsub]
  · simp
  · intro x hx hnx
    rw [Finset.mem_singleton] at hx
    subst hx
    have : n.factorization 2 = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      rw [Nat.mem_primeFactors] at hnx
      tauto
    simp [this]

lemma step_facts {n : ℕ} (hn : 1 ≤ n) (h : ¬ IsPowTwo n) :
    ∃ m p : ℕ, p.Prime ∧ 3 ≤ p ∧ 1 ≤ m ∧ n = m * p ∧
      step329697 n = m * (p - 1) ∧ a052126 n = m ∧ a171462 n = m * (p - 1) := by
  have h2 := not_pow_two_ge hn h
  have hmem := gpf_mem h2
  have hne := gpf_ne_two hn h
  set p := a006530 n with hpdef
  have hpp := Nat.prime_of_mem_primeFactors hmem
  have hpd := Nat.dvd_of_mem_primeFactors hmem
  have hp3 : 3 ≤ p := by have := hpp.two_le; omega
  obtain ⟨m, hm⟩ := hpd
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; omega
    · exact h0
  have hdiv : n / p = m := by
    rw [hm, Nat.mul_div_cancel_left m (by omega)]
  have hsub : n - m = m * (p - 1) := by
    rw [hm, Nat.mul_sub_one, mul_comm]
  have h52 : a052126 n = m := by
    unfold a052126
    rw [if_neg (by omega), ← hpdef, hdiv]
  refine ⟨m, p, hpp, hp3, hm1, by rw [hm, mul_comm], ?_, h52, ?_⟩
  · unfold step329697
    rw [← hpdef, hdiv, hsub]
  · unfold a171462
    rw [h52, hsub]

lemma non_pow_two_case {n : ℕ} (hn : 1 ≤ n) (h : ¬ IsPowTwo n) :
    a064415 n = a064415 (n - a052126 n) ∧ a064415 n = a064415 (a171462 n) := by
  obtain ⟨m, p, hpp, hp3, hm1, hn', _, h52, h17⟩ := step_facts hn h
  have key : a064415 n = a064415 (m * (p - 1)) := by
    rw [hn', a_mul hm1 (by omega), a_mul hm1 (by omega), a_prime_pred hpp hp3]
  have h' : n - a052126 n = a171462 n := rfl
  rw [h', h17]
  exact ⟨key, key⟩

lemma q_one : a064097 1 = 0 := by
  rw [q_eq]; simp

lemma q_prime {p : ℕ} (hp : p.Prime) : a064097 p = 1 + a064097 (p - 1) := by
  rw [q_eq p]
  exact F_prime (fun q => 1 + a064097 (q - 1)) hp

lemma q_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) : a064097 (m * n) = a064097 m + a064097 n := by
  rw [q_eq (m * n), q_eq m, q_eq n]
  exact F_mul (fun q => 1 + a064097 (q - 1)) (by omega) (by omega)

lemma q_two_pow (k : ℕ) : a064097 (2 ^ k) = k := by
  induction k with
  | zero => simp [q_one]
  | succ k ih =>
    rw [pow_succ, q_mul (Nat.one_le_two_pow) (by norm_num), ih, q_prime Nat.prime_two]
    simp [q_one]

lemma r_pow_two {n : ℕ} (h : IsPowTwo n) : a329697 n = 0 := by
  unfold a329697
  apply Nat.sInf_eq_zero.mpr
  left
  simpa using h

lemma r_nonempty : ∀ n : ℕ, 1 ≤ n → ∃ i, IsPowTwo (step329697^[i] n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : IsPowTwo n
    · exact ⟨0, by simpa using h⟩
    · obtain ⟨m, p, hpp, hp3, hm1, hn', hst, _, _⟩ := step_facts hn h
      have hlt : step329697 n < n := by
        rw [hst, hn']
        exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have hge : 1 ≤ step329697 n := by
        rw [hst]; exact Nat.mul_pos hm1 (by omega)
      obtain ⟨i, hi⟩ := ih _ hlt hge
      exact ⟨i + 1, by rw [Function.iterate_succ_apply]; exact hi⟩

lemma r_step {n : ℕ} (hn : 1 ≤ n) (h : ¬ IsPowTwo n) (hst : 1 ≤ step329697 n) :
    a329697 n = 1 + a329697 (step329697 n) := by
  unfold a329697
  set T := {i : ℕ | IsPowTwo (step329697^[i] n)}
  set U := {i : ℕ | IsPowTwo (step329697^[i] (step329697 n))}
  have hU : U.Nonempty := r_nonempty _ hst
  have hT : T.Nonempty := r_nonempty n hn
  have hsU : sInf U ∈ U := Nat.sInf_mem hU
  have hsT : sInf T ∈ T := Nat.sInf_mem hT
  have h1 : sInf T ≤ sInf U + 1 := by
    apply Nat.sInf_le
    show IsPowTwo (step329697^[sInf U + 1] n)
    rw [Function.iterate_succ_apply]
    exact hsU
  have h0 : sInf T ≠ 0 := by
    intro h0
    have : IsPowTwo (step329697^[sInf T] n) := hsT
    rw [h0] at this
    exact h (by simpa using this)
  obtain ⟨j, hj⟩ : ∃ j, sInf T = j + 1 := ⟨sInf T - 1, by omega⟩
  have hjU : j ∈ U := by
    have : IsPowTwo (step329697^[sInf T] n) := hsT
    rw [hj, Function.iterate_succ_apply] at this
    exact this
  have h2 : sInf U ≤ j := Nat.sInf_le hjU
  omega

lemma q_decomp : ∀ n : ℕ, 1 ≤ n → a064415 n + a329697 n = a064097 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : IsPowTwo n
    · rw [r_pow_two h]
      obtain ⟨k, rfl⟩ := h
      rw [(parent_main.2.2.2 k).1, q_two_pow]
      simp
    · obtain ⟨m, p, hpp, hp3, hm1, hn', hst, _, _⟩ := step_facts hn h
      have hge : 1 ≤ step329697 n := by
        rw [hst]; exact Nat.mul_pos hm1 (by omega)
      have hlt : step329697 n < n := by
        rw [hst, hn']
        exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have ihs := ih _ hlt hge
      rw [hst] at ihs
      rw [r_step hn h hge, hst]
      have ha : a064415 n = a064415 (m * (p - 1)) := by
        rw [hn', a_mul hm1 (by omega), a_mul hm1 (by omega), a_prime_pred hpp hp3]
      have hq : a064097 n = 1 + a064097 (m * (p - 1)) := by
        rw [hn', q_mul hm1 (by omega), q_mul hm1 (by omega), q_prime hpp]
        ring
      rw [ha, hq, ← ihs]
      ring

theorem main_c2 :
    ((a064415 1 = 0 ∧ a064415 2 = 1) ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a064415 (m * n) = a064415 m + a064415 n) ∧
    (∀ p : ℕ, Nat.Prime p → 3 ≤ p → a064415 p = 1 + a064415 ((p - 1) / 2)) ∧
    (∀ k : ℕ, a064415 (2 ^ k) = k ∧ a064415 (3 ^ k) = k)) ∧
    (∀ n : ℕ, 1 < n → a064415 n = iterPhi n - n % 2) ∧
    (∀ n : ℕ, 2 ≤ n →
      a064415 n = ∑ p ∈ n.primeFactors, n.factorization p * a054725 (p - 1)) ∧
    (∀ n : ℕ, 2 ≤ n → a054725 n = a064415 n) ∧
    (∀ n : ℕ, 2 < n → n % 2 = 1 →
      a064415 n = ∑ p ∈ n.primeFactors, n.factorization p * a064415 (p - 1)) ∧
    ¬ (∀ n : ℕ, 2 < n →
      a064415 n = ∑ p ∈ n.primeFactors, n.factorization p * a064415 (p - 1)) ∧
    (a309243 1 = 1 ∧ (∀ p : ℕ, Nat.Prime p → a309243 p = p * a309243 (p - 1)) ∧
      ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a309243 (m * n) = a309243 m * a309243 n) ∧
    (∀ n : ℕ, 1 ≤ n → a064415 n = padicValNat 2 (a309243 n)) ∧
    (∀ n : ℕ, 1 ≤ n → IsPowTwo n → a064415 n = padicValNat 2 n) ∧
    (∀ n : ℕ, 1 ≤ n → ¬ IsPowTwo n →
      a064415 n = a064415 (n - a052126 n) ∧ a064415 n = a064415 (a171462 n)) ∧
    (a064097 1 = 0 ∧ (∀ p : ℕ, Nat.Prime p → a064097 p = 1 + a064097 (p - 1)) ∧
      ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a064097 (m * n) = a064097 m + a064097 n) ∧
    (∀ n : ℕ, 1 ≤ n → (∃ i : ℕ, IsPowTwo (step329697^[i] n)) ∧
      a064415 n + a329697 n = a064097 n ∧ a064415 n = a064097 n - a329697 n) := by
  refine ⟨parent_main, ?_, fun n hn => (S_eq n (by omega)).symm, fun n hn => b_eq_a hn,
    fun n hn ho => odd_sum hn ho, literal_fails, ⟨c_one, fun p hp => c_prime hp,
    fun m n hm hn => c_mul hm hn⟩, sigrist, fun n _ h => pow_two_case h,
    fun n hn h => non_pow_two_case hn h, ⟨q_one, fun p hp => q_prime hp,
    fun m n hm hn => q_mul hm hn⟩, ?_⟩
  · intro n hn
    unfold a064415
    split_ifs <;> omega
  · intro n hn
    have := q_decomp n hn
    exact ⟨r_nonempty n hn, this, by omega⟩

end P064415c2

theorem OMA.solution : type_of% @OMA.S_oeis_a064415_c2.main :=
  P064415c2.main_c2
