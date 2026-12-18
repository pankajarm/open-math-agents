import OMAStatements.S_mo_393579

namespace OMA.S_mo_393579

open Real Finset

private lemma log_one_add_le {u : ℝ} (hu : 0 < u) : log (1 + u) ≤ u := by
  have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + u)
  linarith

private lemma div_one_add_le_log_one_add {u : ℝ} (hu : 0 < u) :
    u / (1 + u) ≤ log (1 + u) := by
  have h1 : (0 : ℝ) < 1 + u := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at h
  have h2 : 1 - (1 + u)⁻¹ = u / (1 + u) := by
    field_simp
    ring
  linarith

private lemma log_succ_sub_log_le (k : ℕ) (hk : 1 ≤ k) :
    log ((k + 1 : ℕ) : ℝ) - log (k : ℝ) ≤ 1 / (k : ℝ) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 + 1 / (k : ℝ) := by
    push_cast
    field_simp
  rw [← Real.log_div (by positivity) (ne_of_gt hk0), h1]
  exact log_one_add_le (by positivity)

private lemma inv_succ_le_log_succ_sub_log (k : ℕ) (hk : 1 ≤ k) :
    1 / ((k + 1 : ℕ) : ℝ) ≤ log ((k + 1 : ℕ) : ℝ) - log (k : ℝ) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 + 1 / (k : ℝ) := by
    push_cast
    field_simp
  have h2 : (1 / (k : ℝ)) / (1 + 1 / (k : ℝ)) = 1 / ((k + 1 : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [← Real.log_div (by positivity) (ne_of_gt hk0), h1, ← h2]
  exact div_one_add_le_log_one_add (by positivity)

private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h := Real.log_le_sub_one_of_pos hs
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
  have hlog : log x = 2 * log (Real.sqrt x) := by
    conv_lhs => rw [← hsq]
    rw [Real.log_pow]
    ring
  linarith

private lemma sum_inv_k_sqrt_le (n : ℕ) :
    ∑ k ∈ Finset.Icc 2 n, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ 2 := by
  have hterm : ∀ k ∈ Finset.Icc 2 n,
      (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
      2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt (k : ℝ) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsk1 : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1
    have hsk0 : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk0
    have hle : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega))
    have hdiff : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this]
      push_cast
      ring
    have hprod : (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) *
        (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) = 1 := by
      have : (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) *
          (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) =
          Real.sqrt (k : ℝ) ^ 2 - Real.sqrt ((k - 1 : ℕ) : ℝ) ^ 2 := by ring
      rw [this, Real.sq_sqrt (le_of_lt hk0), Real.sq_sqrt (le_of_lt hk1), hdiff]
    have hsub : 2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt (k : ℝ) =
        2 * (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) /
        (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)) := by
      field_simp
    rw [hsub]
    rw [div_le_div_iff₀ (mul_pos hk0 hsk0) (mul_pos hsk1 hsk0)]
    have h1 : Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) *
        (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) ≤
        2 * (k : ℝ) * Real.sqrt (k : ℝ) := by
      have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt (le_of_lt hk0)
      nlinarith
    have h2 : 1 * (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)) *
        (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) ≤
        2 * (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) *
        (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) * ((k : ℝ) * Real.sqrt (k : ℝ)) := by
      rw [mul_assoc 2, hprod]
      nlinarith
    have hpos : 0 < Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) := by positivity
    nlinarith
  calc ∑ k ∈ Finset.Icc 2 n, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ))
      ≤ ∑ k ∈ Finset.Icc 2 n, (2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt (k : ℝ)) :=
        Finset.sum_le_sum hterm
    _ ≤ 2 := by
        induction n with
        | zero => simp
        | succ m ih =>
          by_cases hm : m < 1
          · have : m = 0 := by omega
            subst this
            simp
          · have hsub : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsub, Finset.sum_insert (by simp)]
            by_cases hm1 : m = 1
            · subst hm1
              simp only [Finset.Icc_eq_empty (by omega : ¬(2 ≤ 1)), Finset.sum_empty, add_zero]
              have h21 : ((1 + 1 - 1 : ℕ) : ℝ) = 1 := by norm_num
              rw [h21, Real.sqrt_one, div_one]
              have : 0 ≤ 2 / Real.sqrt (2 : ℝ) := by positivity
              linarith
            · have htele : ∀ r : ℕ, 1 ≤ r →
                  ∑ k ∈ Finset.Icc 2 r, (2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt (k : ℝ)) =
                  2 - 2 / Real.sqrt (r : ℝ) := by
                intro r hr
                induction r with
                | zero => omega
                | succ s ihs =>
                  by_cases hs : s = 0
                  · subst hs; simp
                  · have hsub' : Finset.Icc 2 (s + 1) = insert (s + 1) (Finset.Icc 2 s) := by
                      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                    rw [hsub', Finset.sum_insert (by simp), ihs (by omega)]
                    simp only [Nat.add_sub_cancel]
                    ring
              rw [htele m (by omega)]
              simp only [Nat.add_sub_cancel]
              have : 0 ≤ 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by positivity
              linarith

private lemma log_factorial_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * log (n : ℝ) - (n : ℝ) ≤ log (n.factorial : ℝ) := by
  have h1 : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) (n + 1)
    have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun i => (n : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) hmem
    linarith
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hpos : (0 : ℝ) < (n : ℝ) ^ n / (n.factorial : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hlog := Real.log_le_log hpos h1
  rw [Real.log_exp, Real.log_div (by positivity) (ne_of_gt hfac), Real.log_pow] at hlog
  linarith

private lemma padicValNat_factorial_le (p n : ℕ) (hp : p.Prime) :
    (padicValNat p n.factorial : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
  have hp1 : 1 < p := hp.one_lt
  have : Fact p.Prime := ⟨hp⟩
  have hlt : n < p ^ (n + 1) := by
    calc n < 2 ^ n := Nat.lt_two_pow_self
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ p ^ (n + 1) := Nat.pow_le_pow_left hp.two_le (n + 1)
  have hloglt : Nat.log p n < n + 1 := by
    by_cases hn0 : n = 0
    · subst hn0; simp
    · exact Nat.log_lt_of_lt_pow hn0 hlt
  have hleg : padicValNat p n.factorial = ∑ i ∈ Finset.Ico 1 (n + 1), n / p ^ i :=
    padicValNat_factorial hloglt
  have hp1r : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp1
    linarith
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  rw [hleg, le_div_iff₀ hp1r, Nat.cast_sum, Finset.sum_mul]
  calc ∑ i ∈ Finset.Ico 1 (n + 1), ((n / p ^ i : ℕ) : ℝ) * ((p : ℝ) - 1)
      ≤ ∑ i ∈ Finset.Ico 1 (n + 1),
          ((n : ℝ) / (p : ℝ) ^ (i - 1) - (n : ℝ) / (p : ℝ) ^ i) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_Ico] at hi
        have hdiv : ((n / p ^ i : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) ^ i := by
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self n (p ^ i)
        have hpow : (p : ℝ) ^ i = (p : ℝ) ^ (i - 1) * (p : ℝ) := by
          conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
        have hsub : (n : ℝ) / (p : ℝ) ^ i * ((p : ℝ) - 1) =
            (n : ℝ) / (p : ℝ) ^ (i - 1) - (n : ℝ) / (p : ℝ) ^ i := by
          rw [hpow]
          field_simp
        rw [← hsub]
        exact mul_le_mul_of_nonneg_right hdiv (le_of_lt hp1r)
    _ ≤ (n : ℝ) := by
        have htele : ∀ m : ℕ,
            ∑ i ∈ Finset.Ico 1 (m + 1), ((n : ℝ) / (p : ℝ) ^ (i - 1) - (n : ℝ) / (p : ℝ) ^ i) =
            (n : ℝ) - (n : ℝ) / (p : ℝ) ^ m := by
          intro m
          induction m with
          | zero => simp
          | succ k ihk =>
            rw [Finset.sum_Ico_succ_top (by omega), ihk]
            simp only [Nat.add_sub_cancel]
            ring
        rw [htele n]
        have : 0 ≤ (n : ℝ) / (p : ℝ) ^ n := by positivity
        linarith

private lemma mertens_lower (n : ℕ) (hn : 2 ≤ n) :
    log (n : ℝ) - 9 ≤ ∑ p ∈ n.primesLE, log (p : ℝ) / (p : ℝ) := by
  have hfac_ne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hprod : (n.factorial : ℝ) =
      ∏ p ∈ n.factorial.primeFactors, ((p : ℝ) ^ (n.factorial.factorization p)) := by
    have h := Nat.prod_factorization_pow_eq_self hfac_ne
    have hcast : (n.factorial : ℝ) = ((n.factorial.factorization.prod fun p k => p ^ k : ℕ) : ℝ) :=
      congrArg (fun m : ℕ => (m : ℝ)) h.symm
    rw [hcast, Finsupp.prod]
    push_cast
    rfl
  have hlog_fac : log (n.factorial : ℝ) =
      ∑ p ∈ n.factorial.primeFactors, (n.factorial.factorization p : ℝ) * log (p : ℝ) := by
    rw [hprod, Real.log_prod]
    · apply Finset.sum_congr rfl
      intro p _
      rw [Real.log_pow]
    · intro p hp
      have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hp'.ne_zero)
  have hpf_sub : n.factorial.primeFactors ⊆ n.primesLE := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ n.factorial := Nat.dvd_of_mem_primeFactors hp
    have hp_le : p ≤ n := hp_prime.dvd_factorial.mp hp_dvd
    exact Nat.mem_primesLE.mpr ⟨hp_le, hp_prime⟩
  have hfac_le : log (n.factorial : ℝ) ≤
      ∑ p ∈ n.primesLE, ((n : ℝ) / ((p : ℝ) - 1)) * log (p : ℝ) := by
    rw [hlog_fac]
    calc ∑ p ∈ n.factorial.primeFactors, (n.factorial.factorization p : ℝ) * log (p : ℝ)
        ≤ ∑ p ∈ n.factorial.primeFactors, ((n : ℝ) / ((p : ℝ) - 1)) * log (p : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
          have : Fact p.Prime := ⟨hp_prime⟩
          have hlog0 : 0 ≤ log (p : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hp_prime.one_lt.le)
          have hval : n.factorial.factorization p = padicValNat p n.factorial :=
            Nat.factorization_def n.factorial hp_prime
          rw [hval]
          exact mul_le_mul_of_nonneg_right (padicValNat_factorial_le p n hp_prime) hlog0
      _ ≤ ∑ p ∈ n.primesLE, ((n : ℝ) / ((p : ℝ) - 1)) * log (p : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hpf_sub
          intro p hp _
          have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp).2
          have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
            have : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp_prime.one_lt
            linarith
          have hlog0 : 0 ≤ log (p : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hp_prime.one_lt.le)
          positivity
  have hsplit : ∑ p ∈ n.primesLE, ((n : ℝ) / ((p : ℝ) - 1)) * log (p : ℝ) =
      (n : ℝ) * (∑ p ∈ n.primesLE, log (p : ℝ) / (p : ℝ)) +
      (n : ℝ) * (∑ p ∈ n.primesLE, log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    have hp1 : (p : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp_prime.one_lt
      linarith
    field_simp
    ring
  have herr_sum : ∑ p ∈ n.primesLE, log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 := by
    have hsub : n.primesLE ⊆ Finset.Icc 2 n := by
      intro p hp
      obtain ⟨hle, hp_prime⟩ := Nat.mem_primesLE.mp hp
      exact Finset.mem_Icc.mpr ⟨hp_prime.two_le, hle⟩
    calc ∑ p ∈ n.primesLE, log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
        ≤ ∑ k ∈ Finset.Icc 2 n, log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro k hk _
          rw [Finset.mem_Icc] at hk
          have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk.1
            linarith
          have hlog0 : 0 ≤ log (k : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
          positivity
      _ ≤ ∑ k ∈ Finset.Icc 2 n, 4 * ((1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ))) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [Finset.mem_Icc] at hk
          have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk.1
          have hk1 : (k : ℝ) / 2 ≤ (k : ℝ) - 1 := by linarith
          have hlog_le : log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := log_le_two_sqrt hk0
          have hsk0 : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk0
          have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt (le_of_lt hk0)
          rw [mul_one_div, div_le_div_iff₀ (mul_pos hk0 (by linarith)) (mul_pos hk0 hsk0)]
          have hmul1 : log (k : ℝ) * ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
              (2 * Real.sqrt (k : ℝ)) * ((k : ℝ) * Real.sqrt (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hlog_le (by positivity)
          have hmul2 : (2 * Real.sqrt (k : ℝ)) * ((k : ℝ) * Real.sqrt (k : ℝ)) = 2 * (k : ℝ) ^ 2 := by
            calc (2 * Real.sqrt (k : ℝ)) * ((k : ℝ) * Real.sqrt (k : ℝ))
                = 2 * (k : ℝ) * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by ring
              _ = 2 * (k : ℝ) * (k : ℝ) := by rw [hsq]
              _ = 2 * (k : ℝ) ^ 2 := by ring
          nlinarith
      _ = 4 * ∑ k ∈ Finset.Icc 2 n, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ 4 * 2 := mul_le_mul_of_nonneg_left (sum_inv_k_sqrt_le n) (by norm_num)
      _ = 8 := by norm_num
  have hge := log_factorial_ge n (by omega)
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcomb : (n : ℝ) * log (n : ℝ) - (n : ℝ) ≤
      (n : ℝ) * (∑ p ∈ n.primesLE, log (p : ℝ) / (p : ℝ)) + (n : ℝ) * 8 := by
    calc (n : ℝ) * log (n : ℝ) - (n : ℝ)
        ≤ log (n.factorial : ℝ) := hge
      _ ≤ ∑ p ∈ n.primesLE, ((n : ℝ) / ((p : ℝ) - 1)) * log (p : ℝ) := hfac_le
      _ = (n : ℝ) * (∑ p ∈ n.primesLE, log (p : ℝ) / (p : ℝ)) +
          (n : ℝ) * (∑ p ∈ n.primesLE, log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := hsplit
      _ ≤ (n : ℝ) * (∑ p ∈ n.primesLE, log (p : ℝ) / (p : ℝ)) + (n : ℝ) * 8 := by
          gcongr
  nlinarith

private lemma primesLE_card_sub (k : ℕ) (hk : 1 ≤ k) :
    (k.primesLE.card : ℝ) - ((k - 1).primesLE.card : ℝ) = if k.Prime then 1 else 0 := by
  by_cases hp : k.Prime
  · rw [if_pos hp]
    have hset : k.primesLE = insert k (k - 1).primesLE := by
      ext p
      simp only [Nat.mem_primesLE, Finset.mem_insert]
      constructor
      · rintro ⟨hle, hpp⟩
        by_cases hpk : p = k
        · exact Or.inl hpk
        · exact Or.inr ⟨by omega, hpp⟩
      · rintro (rfl | ⟨hle, hpp⟩)
        · exact ⟨le_rfl, hp⟩
        · exact ⟨by omega, hpp⟩
    have hnot : k ∉ (k - 1).primesLE := by
      simp only [Nat.mem_primesLE]; omega
    rw [hset, Finset.card_insert_of_notMem hnot]
    push_cast
    ring
  · rw [if_neg hp]
    have hset : k.primesLE = (k - 1).primesLE := by
      ext p
      simp only [Nat.mem_primesLE]
      constructor
      · rintro ⟨hle, hpp⟩
        have hne : p ≠ k := fun h => hp (h ▸ hpp)
        exact ⟨by omega, hpp⟩
      · rintro ⟨hle, hpp⟩
        exact ⟨by omega, hpp⟩
    rw [hset, sub_self]

private lemma sum_by_parts (N n : ℕ) (hNn : N + 1 ≤ n) (a f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc (N + 1) n, (a k - a (k - 1)) * f k =
    a n * f n - a N * f (N + 1) +
    ∑ k ∈ Finset.Icc (N + 1) (n - 1), a k * (f k - f (k + 1)) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = N
    · subst hm
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.add_sub_cancel,
        Finset.Icc_eq_empty (by omega : ¬(m + 1 ≤ m)), Finset.sum_empty, add_zero]
      ring
    · have hsub1 : Finset.Icc (N + 1) (m + 1) = insert (m + 1) (Finset.Icc (N + 1) m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsub2 : Finset.Icc (N + 1) m = insert m (Finset.Icc (N + 1) (m - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub1, Finset.sum_insert (by simp), ih (by omega)]
      simp only [Nat.add_sub_cancel]
      rw [hsub2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      ring

private lemma exists_large_N0 (B : ℝ) (hB : 0 < B) (X : ℝ) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ X ≤ (N₀ : ℝ) ∧
      ∀ k : ℕ, N₀ ≤ k → (1 : ℝ) ≤ Real.sqrt (k : ℝ) * (log (k : ℝ)) ^ (-B) := by
  have hr : 0 < 1 / (2 * B) := by positivity
  have hlim := isLittleO_log_rpow_atTop hr
  have hev := (hlim.bound (by norm_num : (0 : ℝ) < 1)).mono (fun x hx => hx)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  let N₀ : ℕ := max 16 (max (⌈X⌉₊) (⌈M⌉₊ + 1))
  refine ⟨N₀, le_max_left _ _, ?_, ?_⟩
  · exact le_trans (Nat.le_ceil X) (Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_max_right _ _)))
  · intro k hk
    have hk16 : 16 ≤ k := le_trans (le_max_left _ _) hk
    have hkM : M ≤ (k : ℝ) := by
      have : ⌈M⌉₊ ≤ k := le_trans (by omega : ⌈M⌉₊ ≤ ⌈M⌉₊ + 1)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk))
      exact le_trans (Nat.le_ceil M) (Nat.cast_le.mpr this)
    have hlog_pos : 0 < log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbound := hM (k : ℝ) hkM
    rw [Real.norm_of_nonneg (le_of_lt hlog_pos),
      Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hk_pos) _), one_mul] at hbound
    have hpow : (log (k : ℝ)) ^ B ≤ Real.sqrt (k : ℝ) := by
      calc (log (k : ℝ)) ^ B
          ≤ ((k : ℝ) ^ (1 / (2 * B))) ^ B :=
            Real.rpow_le_rpow (le_of_lt hlog_pos) hbound (le_of_lt hB)
        _ = (k : ℝ) ^ (1 / (2 * B) * B) := (Real.rpow_mul (le_of_lt hk_pos) _ _).symm
        _ = (k : ℝ) ^ ((1 : ℝ) / 2) := by
            congr 1; field_simp
        _ = Real.sqrt (k : ℝ) := (Real.sqrt_eq_rpow (k : ℝ)).symm
    rw [Real.rpow_neg (le_of_lt hlog_pos), ← div_eq_mul_inv,
      one_le_div (Real.rpow_pos_of_pos hlog_pos B)]
    exact hpow

end OMA.S_mo_393579

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393579.main) := by
  open OMA.S_mo_393579 Real Finset in
  intro hmain
  obtain ⟨B, hB, hBprop⟩ := hmain 3 (by norm_num)
  obtain ⟨X, hX⟩ := hBprop 1 (by norm_num) 1 (by norm_num)
  obtain ⟨N₀, hN0_16, hN0_X, hN0_B⟩ := exists_large_N0 B hB X
  have hpi_upper : ∀ k : ℕ, N₀ ≤ k →
      (k.primesLE.card : ℝ) ≤ (k : ℝ) / log (k : ℝ) + (k : ℝ) / (log (k : ℝ)) ^ 3 := by
    intro k hk
    have hk16 : 16 ≤ k := le_trans hN0_16 hk
    have hkX : X ≤ (k : ℝ) := le_trans hN0_X (Nat.cast_le.mpr hk)
    have hloglog : (1 : ℝ) ≤ log (log (k : ℝ)) := by
      have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have h16 : Real.exp (Real.exp 1) ≤ (k : ℝ) := by
        have hlt : Real.exp (Real.exp 1) ≤ Real.exp (11 / 4 : ℝ) :=
          Real.exp_le_exp.mpr (by linarith)
        have hpow4 : (Real.exp (11 / 4 : ℝ)) ^ 4 = Real.exp 11 := by
          rw [← Real.exp_nat_mul]; norm_num
        have h11 : Real.exp 11 = (Real.exp 1) ^ 11 := by
          rw [← Real.exp_nat_mul]; norm_num
        have h272 : (2.72 : ℝ) ^ 11 < (16 : ℝ) ^ 4 := by norm_num
        have hexp11 : Real.exp 11 < (16 : ℝ) ^ 4 := by
          rw [h11]
          exact lt_trans (pow_lt_pow_left₀ he1 (le_of_lt (Real.exp_pos 1)) (by norm_num)) h272
        have hlt16 : Real.exp (11 / 4 : ℝ) < 16 := by
          by_contra hge
          push Not at hge
          have : (16 : ℝ) ^ 4 ≤ (Real.exp (11 / 4 : ℝ)) ^ 4 :=
            pow_le_pow_left₀ (by norm_num) hge 4
          linarith
        have hk16r : (16 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk16
        linarith
      have hlog1 : Real.exp 1 ≤ log (k : ℝ) := by
        rw [← Real.log_exp (Real.exp 1)]
        exact Real.log_le_log (Real.exp_pos _) h16
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hlog1
    have hS := hX (k : ℝ) hkX {1}
      (by simp only [Finset.card_singleton, Nat.cast_one, one_mul]; exact hloglog)
      (by intro q hq; rw [Finset.mem_singleton] at hq; subst hq; exact ⟨le_rfl, by simpa using hN0_B k hk⟩)
      (fun _ => 0) (fun _ => (k : ℝ))
      (by
        intro q hq
        rw [Finset.mem_singleton] at hq; subst hq
        refine ⟨by norm_num, (Nat.coprime_zero_left 1).mpr rfl, ?_, le_rfl⟩
        exact_mod_cast (by omega : 2 ≤ k))
    rw [Finset.sum_singleton] at hS
    unfold err count at hS
    simp only [Nat.floor_natCast, Nat.mod_one, Finset.filter_true, Nat.totient_one,
      Nat.cast_one, one_mul] at hS
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hS
    have habs := (abs_le.mp hS).2
    linarith
  -- Upper bound on ∑ p ∈ n.primesLE, log p / p
  let S0 : ℝ := ∑ p ∈ N₀.primesLE, log (p : ℝ) / (p : ℝ)
  have hupper : ∀ n : ℕ, N₀ + 2 ≤ n →
      ∑ p ∈ n.primesLE, log (p : ℝ) / (p : ℝ) ≤
      S0 + 3 + log (n : ℝ) - (1 / 2) * (log (log (n : ℝ)) - log (log ((N₀ + 1 : ℕ) : ℝ))) := by
    intro n hn
    have hsplit : ∑ p ∈ n.primesLE, log (p : ℝ) / (p : ℝ) =
        S0 + ∑ k ∈ Finset.Icc (N₀ + 1) n,
          ((k.primesLE.card : ℝ) - ((k - 1).primesLE.card : ℝ)) * (log (k : ℝ) / (k : ℝ)) := by
      have hdisj : Disjoint N₀.primesLE (n.primesLE \ N₀.primesLE) := Finset.disjoint_sdiff
      have hunion : n.primesLE = N₀.primesLE ∪ (n.primesLE \ N₀.primesLE) := by
        ext p
        simp only [Finset.mem_union, Finset.mem_sdiff, Nat.mem_primesLE]
        constructor
        · intro ⟨hle, hp⟩
          by_cases hle0 : p ≤ N₀
          · exact Or.inl ⟨hle0, hp⟩
          · exact Or.inr ⟨⟨hle, hp⟩, fun h => hle0 h.1⟩
        · rintro (⟨hle0, hp⟩ | ⟨h, _⟩)
          · exact ⟨by omega, hp⟩
          · exact h
      conv_lhs => rw [hunion, Finset.sum_union hdisj]
      congr 1
      have hfilt : n.primesLE \ N₀.primesLE = (Finset.Icc (N₀ + 1) n).filter Nat.Prime := by
        ext p
        simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hle, hp⟩, hnot⟩
          have hgt : N₀ + 1 ≤ p := by
            by_contra hlt
            exact hnot ⟨by omega, hp⟩
          exact ⟨⟨hgt, hle⟩, hp⟩
        · rintro ⟨⟨h1, h2⟩, hp⟩
          exact ⟨⟨h2, hp⟩, fun h => by omega⟩
      rw [hfilt, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [primesLE_card_sub k (by omega)]
      split_ifs <;> ring
    rw [hsplit]
    let f : ℕ → ℝ := fun k => log (k : ℝ) / (k : ℝ)
    let a : ℕ → ℝ := fun k => (k.primesLE.card : ℝ)
    rw [sum_by_parts N₀ n (by omega) a f]
    have h1 : a n * f n ≤ 2 := by
      have hlogn : 1 ≤ log (n : ℝ) := by
        rw [← Real.log_exp 1]
        apply Real.log_le_log (Real.exp_pos 1)
        have : (16 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
        linarith [Real.exp_one_lt_d9]
      have hpi := hpi_upper n (by omega)
      have hf0 : 0 ≤ f n := by
        dsimp [f]; positivity
      calc a n * f n
          ≤ ((n : ℝ) / log (n : ℝ) + (n : ℝ) / (log (n : ℝ)) ^ 3) * (log (n : ℝ) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hpi hf0
        _ = 1 + 1 / (log (n : ℝ)) ^ 2 := by
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hl0 : log (n : ℝ) ≠ 0 := ne_of_gt (by linarith)
            field_simp
        _ ≤ 2 := by
            have : 1 / (log (n : ℝ)) ^ 2 ≤ 1 := by
              rw [div_le_one (by positivity)]
              nlinarith
            linarith
    have h2 : 0 ≤ a N₀ * f (N₀ + 1) := by
      dsimp [a, f]
      have : 0 ≤ log ((N₀ + 1 : ℕ) : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
      positivity
    have hsum_bound : ∑ k ∈ Finset.Icc (N₀ + 1) (n - 1), a k * (f k - f (k + 1)) ≤
        log (n : ℝ) + 1 - (1 / 2) * (log (log (n : ℝ)) - log (log ((N₀ + 1 : ℕ) : ℝ))) := by
      have hterm : ∀ k ∈ Finset.Icc (N₀ + 1) (n - 1),
          a k * (f k - f (k + 1)) ≤
          (log ((k + 1 : ℕ) : ℝ) - log (k : ℝ)) +
          (1 / log ((k - 1 : ℕ) : ℝ) - 1 / log (k : ℝ)) -
          (1 / 2) * (log (log ((k + 1 : ℕ) : ℝ)) - log (log (k : ℝ))) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hk16 : 16 ≤ k := by omega
        have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlogk : 1 ≤ log (k : ℝ) := by
          rw [← Real.log_exp 1]
          apply Real.log_le_log (Real.exp_pos 1)
          have : (16 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk16
          linarith [Real.exp_one_lt_d9]
        have hlogk_pos : 0 < log (k : ℝ) := by linarith
        have hf_diff : f k - f (k + 1) =
            log (k : ℝ) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) -
            (log ((k + 1 : ℕ) : ℝ) - log (k : ℝ)) / ((k + 1 : ℕ) : ℝ) := by
          dsimp [f]
          push_cast
          field_simp
          ring
        have hf_nonneg : 0 ≤ f k - f (k + 1) := by
          rw [hf_diff]
          have hstep := log_succ_sub_log_le k (by omega)
          have : (log ((k + 1 : ℕ) : ℝ) - log (k : ℝ)) / ((k + 1 : ℕ) : ℝ) ≤
              (1 / (k : ℝ)) / ((k + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hstep (le_of_lt hk1)
          have : (1 / (k : ℝ)) / ((k + 1 : ℕ) : ℝ) ≤ log (k : ℝ) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
            rw [div_div]
            exact div_le_div_of_nonneg_right hlogk (by positivity)
          linarith
        have hpi := hpi_upper k (by omega)
        have hmul := mul_le_mul_of_nonneg_right hpi hf_nonneg
        -- Part A: (k / log k) * (f k - f (k + 1))
        have hA : ((k : ℝ) / log (k : ℝ)) * (f k - f (k + 1)) ≤
            1 / ((k + 1 : ℕ) : ℝ) - 1 / (2 * (k : ℝ) * log (k : ℝ)) := by
          rw [hf_diff, mul_sub]
          have hA1 : ((k : ℝ) / log (k : ℝ)) * (log (k : ℝ) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) =
              1 / ((k + 1 : ℕ) : ℝ) := by
            field_simp
          have hA2 : 1 / (2 * (k : ℝ) * log (k : ℝ)) ≤
              ((k : ℝ) / log (k : ℝ)) * ((log ((k + 1 : ℕ) : ℝ) - log (k : ℝ)) / ((k + 1 : ℕ) : ℝ)) := by
            have hstep := inv_succ_le_log_succ_sub_log k (by omega)
            have h1 : ((k : ℝ) / log (k : ℝ)) * ((1 / ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ)) ≤
                ((k : ℝ) / log (k : ℝ)) * ((log ((k + 1 : ℕ) : ℝ) - log (k : ℝ)) / ((k + 1 : ℕ) : ℝ)) := by
              gcongr
            have h2 : 1 / (2 * (k : ℝ) * log (k : ℝ)) ≤
                ((k : ℝ) / log (k : ℝ)) * ((1 / ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ)) := by
              have hsq : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (k : ℝ) ^ 2 := by
                have hk3 : (3 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
                push_cast
                nlinarith
              rw [div_div, div_mul_div_comm, mul_one,
                div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            linarith
          linarith
        -- Part B: (k / (log k)^3) * (f k - f (k + 1))
        have hB' : ((k : ℝ) / (log (k : ℝ)) ^ 3) * (f k - f (k + 1)) ≤
            1 / log ((k - 1 : ℕ) : ℝ) - 1 / log (k : ℝ) := by
          have hf_le : f k - f (k + 1) ≤ log (k : ℝ) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
            rw [hf_diff]
            have h0 : 0 ≤ (log ((k + 1 : ℕ) : ℝ) - log (k : ℝ)) / ((k + 1 : ℕ) : ℝ) :=
              div_nonneg (le_trans (by positivity) (inv_succ_le_log_succ_sub_log k (by omega))) (le_of_lt hk1)
            linarith
          have hB1 : ((k : ℝ) / (log (k : ℝ)) ^ 3) * (f k - f (k + 1)) ≤
              1 / ((k : ℝ) * (log (k : ℝ)) ^ 2) := by
            calc ((k : ℝ) / (log (k : ℝ)) ^ 3) * (f k - f (k + 1))
                ≤ ((k : ℝ) / (log (k : ℝ)) ^ 3) * (log (k : ℝ) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) :=
                  mul_le_mul_of_nonneg_left hf_le (by positivity)
              _ = 1 / (((k + 1 : ℕ) : ℝ) * (log (k : ℝ)) ^ 2) := by
                  field_simp
              _ ≤ 1 / ((k : ℝ) * (log (k : ℝ)) ^ 2) := by
                  apply one_div_le_one_div_of_le (by positivity)
                  have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
                  nlinarith
          have hB2 : 1 / ((k : ℝ) * (log (k : ℝ)) ^ 2) ≤
              1 / log ((k - 1 : ℕ) : ℝ) - 1 / log (k : ℝ) := by
            have hlogkm1_pos : 0 < log ((k - 1 : ℕ) : ℝ) :=
              Real.log_pos (Nat.one_lt_cast.mpr (by omega))
            have hlogkm1_le : log ((k - 1 : ℕ) : ℝ) ≤ log (k : ℝ) :=
              Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega))
            have hstep := inv_succ_le_log_succ_sub_log (k - 1) (by omega)
            have hkm1 : (k - 1) + 1 = k := by omega
            rw [hkm1] at hstep
            have hsub_eq : 1 / log ((k - 1 : ℕ) : ℝ) - 1 / log (k : ℝ) =
                (log (k : ℝ) - log ((k - 1 : ℕ) : ℝ)) / (log ((k - 1 : ℕ) : ℝ) * log (k : ℝ)) := by
              field_simp
            rw [hsub_eq]
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : (log (k : ℝ) - log ((k - 1 : ℕ) : ℝ)) * (k : ℝ) ≥ 1 := by
              have := mul_le_mul_of_nonneg_right hstep (le_of_lt hk0)
              rw [one_div_mul_cancel (ne_of_gt hk0)] at this
              exact this
            nlinarith
          linarith
        -- Part C: log (log (k+1)) - log (log k) ≤ 1 / (k * log k)
        have hC : log (log ((k + 1 : ℕ) : ℝ)) - log (log (k : ℝ)) ≤
            1 / ((k : ℝ) * log (k : ℝ)) := by
          have hlogk1_pos : 0 < log ((k + 1 : ℕ) : ℝ) :=
            Real.log_pos (Nat.one_lt_cast.mpr (by omega))
          have hdiv : log ((k + 1 : ℕ) : ℝ) / log (k : ℝ) =
              1 + (log ((k + 1 : ℕ) : ℝ) - log (k : ℝ)) / log (k : ℝ) := by
            field_simp
            ring
          have hdiff_pos : 0 < (log ((k + 1 : ℕ) : ℝ) - log (k : ℝ)) / log (k : ℝ) :=
            div_pos (lt_of_lt_of_le (by positivity) (inv_succ_le_log_succ_sub_log k (by omega))) hlogk_pos
          rw [← Real.log_div (ne_of_gt hlogk1_pos) (ne_of_gt hlogk_pos), hdiv]
          calc log (1 + (log ((k + 1 : ℕ) : ℝ) - log (k : ℝ)) / log (k : ℝ))
              ≤ (log ((k + 1 : ℕ) : ℝ) - log (k : ℝ)) / log (k : ℝ) :=
                log_one_add_le hdiff_pos
            _ ≤ (1 / (k : ℝ)) / log (k : ℝ) :=
                div_le_div_of_nonneg_right (log_succ_sub_log_le k (by omega)) (le_of_lt hlogk_pos)
            _ = 1 / ((k : ℝ) * log (k : ℝ)) := by rw [div_div]
        have hstep1 := inv_succ_le_log_succ_sub_log k (by omega)
        have hexpand : a k * (f k - f (k + 1)) ≤
            ((k : ℝ) / log (k : ℝ)) * (f k - f (k + 1)) +
            ((k : ℝ) / (log (k : ℝ)) ^ 3) * (f k - f (k + 1)) := by
          linarith [add_mul ((k : ℝ) / log (k : ℝ)) ((k : ℝ) / (log (k : ℝ)) ^ 3) (f k - f (k + 1))]
        have hhalf : (1 / 2 : ℝ) * (1 / ((k : ℝ) * log (k : ℝ))) =
            1 / (2 * (k : ℝ) * log (k : ℝ)) := by ring
        linarith
      calc ∑ k ∈ Finset.Icc (N₀ + 1) (n - 1), a k * (f k - f (k + 1))
          ≤ ∑ k ∈ Finset.Icc (N₀ + 1) (n - 1),
              ((log ((k + 1 : ℕ) : ℝ) - log (k : ℝ)) +
               (1 / log ((k - 1 : ℕ) : ℝ) - 1 / log (k : ℝ)) -
               (1 / 2) * (log (log ((k + 1 : ℕ) : ℝ)) - log (log (k : ℝ)))) :=
            Finset.sum_le_sum hterm
        _ = (∑ k ∈ Finset.Icc (N₀ + 1) (n - 1), (log ((k + 1 : ℕ) : ℝ) - log (k : ℝ))) +
            (∑ k ∈ Finset.Icc (N₀ + 1) (n - 1), (1 / log ((k - 1 : ℕ) : ℝ) - 1 / log (k : ℝ))) -
            (1 / 2) * (∑ k ∈ Finset.Icc (N₀ + 1) (n - 1),
              (log (log ((k + 1 : ℕ) : ℝ)) - log (log (k : ℝ)))) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ log (n : ℝ) + 1 - (1 / 2) * (log (log (n : ℝ)) - log (log ((N₀ + 1 : ℕ) : ℝ))) := by
            have htele1 : ∀ (g : ℕ → ℝ) (a b : ℕ), a ≤ b →
                ∑ k ∈ Finset.Icc a b, (g (k + 1) - g k) = g (b + 1) - g a := by
              intro g a b hab
              induction b with
              | zero =>
                have : a = 0 := by omega
                subst this; simp
              | succ m ihm =>
                by_cases ham : a = m + 1
                · subst ham; simp
                · have hsub : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
                    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                  rw [hsub, Finset.sum_insert (by simp), ihm (by omega)]
                  ring
            have htele2 : ∀ (g : ℕ → ℝ) (a b : ℕ), 1 ≤ a → a ≤ b →
                ∑ k ∈ Finset.Icc a b, (g (k - 1) - g k) = g (a - 1) - g b := by
              intro g a b ha hab
              induction b with
              | zero => omega
              | succ m ihm =>
                by_cases ham : a = m + 1
                · subst ham; simp
                · have hsub : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
                    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                  rw [hsub, Finset.sum_insert (by simp), ihm (by omega)]
                  simp only [Nat.add_sub_cancel]
                  ring
            rw [htele1 (fun k => log (k : ℝ)) (N₀ + 1) (n - 1) (by omega),
              htele2 (fun k => 1 / log (k : ℝ)) (N₀ + 1) (n - 1) (by omega) (by omega),
              htele1 (fun k => log (log (k : ℝ))) (N₀ + 1) (n - 1) (by omega)]
            have hnm1 : (n - 1) + 1 = n := by omega
            rw [hnm1, Nat.add_sub_cancel]
            have hlogN01 : 0 ≤ log ((N₀ + 1 : ℕ) : ℝ) :=
              Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
            have hlogN0 : 1 ≤ log (N₀ : ℝ) := by
              rw [← Real.log_exp 1]
              apply Real.log_le_log (Real.exp_pos 1)
              have : (16 : ℝ) ≤ (N₀ : ℝ) := Nat.ofNat_le_cast.mpr hN0_16
              linarith [Real.exp_one_lt_d9]
            have h1div : 1 / log (N₀ : ℝ) ≤ 1 := by
              rw [div_le_one (by linarith)]
              exact hlogN0
            have h1div_pos : 0 ≤ 1 / log ((n - 1 : ℕ) : ℝ) := by
              have : 0 < log ((n - 1 : ℕ) : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
              positivity
            linarith
    linarith
  -- Choose n large enough to get a contradiction
  let C : ℝ := S0 + 12 + (1 / 2) * log (log ((N₀ + 1 : ℕ) : ℝ))
  let n : ℕ := max (N₀ + 2) (⌈Real.exp (Real.exp (2 * (C + 1)))⌉₊)
  have hn_ge : N₀ + 2 ≤ n := le_max_left _ _
  have hlo := mertens_lower n (by omega)
  have hhi := hupper n hn_ge
  have hll : 2 * (C + 1) ≤ log (log (n : ℝ)) := by
    have h1 : Real.exp (Real.exp (2 * (C + 1))) ≤ (n : ℝ) := by
      have : ⌈Real.exp (Real.exp (2 * (C + 1)))⌉₊ ≤ n := le_max_right _ _
      exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr this)
    have h2 : Real.exp (2 * (C + 1)) ≤ log (n : ℝ) := by
      rw [← Real.log_exp (Real.exp (2 * (C + 1)))]
      exact Real.log_le_log (Real.exp_pos _) h1
    rw [← Real.log_exp (2 * (C + 1))]
    exact Real.log_le_log (Real.exp_pos _) h2
  dsimp only [C] at hll
  linarith
