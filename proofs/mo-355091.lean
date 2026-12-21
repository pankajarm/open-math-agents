import OMAStatements.S_mo_355091
import Mathlib
-- Credit: @pankajarm

open scoped BigOperators

namespace OMA.X360W1

open NumberField

theorem exists_prime_mem {K : Type} [Field K] [NumberField K]
    (P : Ideal (𝓞 K)) (hP : P.IsPrime) (hne : P ≠ ⊥) :
    ∃ q : ℕ, q.Prime ∧ q ≤ Ideal.absNorm P ∧ ((q : 𝓞 K) ∈ P) := by
  have ha : Ideal.absNorm P ≠ 0 := by
    rwa [Ne, Ideal.absNorm_eq_zero_iff]
  have hmem := Ideal.absNorm_mem P
  rw [← Nat.prod_factorization_pow_eq_self ha, Nat.cast_finsuppProd] at hmem
  rw [Finsupp.prod] at hmem
  obtain ⟨q, hq, hqP⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hP)).mp hmem
  have hq' : q.Prime := Nat.prime_of_mem_primeFactors hq
  refine ⟨q, hq', Nat.le_of_dvd (Nat.pos_of_ne_zero ha) (Nat.dvd_of_mem_primeFactors hq), ?_⟩
  push_cast at hqP
  exact hP.mem_of_pow_mem _ hqP

theorem sum_log_le {K : Type} [Field K] [NumberField K] (a : ℕ) (ha : 0 < a)
    (F : Finset (Ideal (𝓞 K)))
    (hF : ∀ P ∈ F, P.IsPrime ∧ P ≠ ⊥ ∧ ((a : 𝓞 K) ∈ P)) :
    ∑ P ∈ F, Real.log (Ideal.absNorm P : ℝ) ≤
      (Module.finrank ℚ K : ℝ) * Real.log a := by
  have hdvd : ∏ P ∈ F, P ∣ Ideal.span {(a : 𝓞 K)} := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro P hP Q hQ hPQ
      rw [Function.onFun, Ideal.isCoprime_iff_sup_eq]
      exact Ideal.IsMaximal.coprime_of_ne ((hF P hP).1.isMaximal (hF P hP).2.1)
        ((hF Q hQ).1.isMaximal (hF Q hQ).2.1) hPQ
    · intro P hP
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact (hF P hP).2.2
  have hN := map_dvd Ideal.absNorm hdvd
  rw [map_prod, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank] at hN
  have hle := Nat.le_of_dvd (pow_pos ha _) hN
  have hpos : ∀ P ∈ F, (Ideal.absNorm P : ℝ) ≠ 0 := by
    intro P hP
    have : Ideal.absNorm P ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact (hF P hP).2.1
    exact_mod_cast this
  rw [← Real.log_prod hpos, ← Real.log_pow]
  apply Real.log_le_log
  · exact Finset.prod_pos fun P hP => lt_of_le_of_ne (Nat.cast_nonneg _) (hpos P hP).symm
  · exact_mod_cast hle

theorem prod_pow_dvd_factorial (n : ℕ) :
    ∏ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)), p ^ (n / p) ∣ n.factorial := by
  rw [← Int.natCast_dvd_natCast]
  push_cast
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro p hp q hq hpq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
    rw [Function.onFun]
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr
      (((Nat.coprime_primes hp.2 hq.2).mpr hpq).pow _ _)
  · intro p hp
    rw [Finset.mem_filter] at hp
    have h := (hp.2.pow_dvd_factorial_iff (n := n) (r := n / p) (b := Nat.log p n + 2)
      (by omega)).mpr (by
        have h1 : (1 : ℕ) ∈ Finset.Ico 1 (Nat.log p n + 2) := by simp
        have := Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1
        simpa using this)
    exact_mod_cast h

theorem log_four_gt_one : 1 < Real.log 4 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem mertens_bound (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)), Real.log p / p ≤
      Real.log 4 * (1 + Real.log n) := by
  set Pr := Finset.filter Nat.Prime (Finset.range (n + 1)) with hPr
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmem : ∀ p ∈ Pr, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  -- n * Σ log p / p ≤ Σ (n/p) log p + Σ log p
  have h1 : (n : ℝ) * ∑ p ∈ Pr, Real.log p / p ≤
      ∑ p ∈ Pr, ((n / p : ℕ) : ℝ) * Real.log p + ∑ p ∈ Pr, Real.log p := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hmem p hp).pos
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (hmem p hp).one_lt.le)
    have hdiv : (n : ℝ) / p ≤ ((n / p : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hp0]
      have := Nat.lt_div_mul_add (a := n) (hmem p hp).pos
      have : (n : ℝ) < ((n / p : ℕ) : ℝ) * p + p := by exact_mod_cast this
      nlinarith
    calc (n : ℝ) * (Real.log p / p) = (n / p) * Real.log p := by ring
      _ ≤ (((n / p : ℕ) : ℝ) + 1) * Real.log p := mul_le_mul_of_nonneg_right hdiv hlog
      _ = _ := by ring
  have h2 : ∑ p ∈ Pr, ((n / p : ℕ) : ℝ) * Real.log p ≤ n * Real.log n := by
    have hne : ∀ p ∈ Pr, ((p : ℝ) ^ (n / p)) ≠ 0 := fun p hp =>
      pow_ne_zero _ (by exact_mod_cast (hmem p hp).ne_zero)
    have : ∑ p ∈ Pr, ((n / p : ℕ) : ℝ) * Real.log p =
        Real.log (∏ p ∈ Pr, ((p : ℝ) ^ (n / p))) := by
      rw [Real.log_prod hne]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Real.log_pow]
    rw [this, ← Real.log_pow]
    apply Real.log_le_log
    · exact Finset.prod_pos fun p hp =>
        pow_pos (by exact_mod_cast (hmem p hp).pos) _
    · have hd := Nat.le_of_dvd (Nat.factorial_pos n) (prod_pow_dvd_factorial n)
      have hf := Nat.factorial_le_pow n
      have : ∏ p ∈ Pr, p ^ (n / p) ≤ n ^ n := hd.trans hf
      exact_mod_cast this
  have h3 : ∑ p ∈ Pr, Real.log p ≤ n * Real.log 4 := by
    have hne : ∀ p ∈ Pr, (p : ℝ) ≠ 0 := fun p hp => by exact_mod_cast (hmem p hp).ne_zero
    rw [← Real.log_prod hne, ← Real.log_pow]
    apply Real.log_le_log
    · exact Finset.prod_pos fun p hp => by exact_mod_cast (hmem p hp).pos
    · have := primorial_le_four_pow n
      have h' : ∏ p ∈ Pr, p ≤ 4 ^ n := this
      have h'' := (Nat.cast_le (α := ℝ)).mpr h'
      push_cast at h'' ⊢
      exact h''
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have h4 := log_four_gt_one
  have key : (n : ℝ) * ∑ p ∈ Pr, Real.log p / p ≤ n * (Real.log 4 * (1 + Real.log n)) := by
    have h5 : 0 ≤ (Real.log 4 - 1) * ((n : ℝ) * Real.log n) :=
      mul_nonneg (by linarith) (mul_nonneg hnR.le hlogn)
    nlinarith
  exact le_of_mul_le_mul_left key hnR

theorem finite_primes {K : Type} [Field K] [NumberField K] (n : ℕ) :
    Set.Finite {P : Ideal (𝓞 K) | P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ n} :=
  (Ideal.finite_setOfPred_absNorm_le n).subset fun _ h => h.2.2

theorem finsum_eq {K : Type} [Field K] [NumberField K] (n : ℕ) (g : Ideal (𝓞 K) → ℝ) :
    (∑ᶠ P : Ideal (𝓞 K), (open Classical in
      if P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ n then g P else 0)) =
      ∑ P ∈ (finite_primes (K := K) n).toFinset, g P := by
  classical
  rw [finsum_eq_sum_of_support_subset _ (s := (finite_primes (K := K) n).toFinset)]
  · refine Finset.sum_congr rfl fun P hP => ?_
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hP
    rw [if_pos hP]
  · intro P hP
    rw [Function.mem_support] at hP
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    rw [Set.mem_ofPred_eq]
    by_contra h
    exact hP (by rw [if_neg h])

theorem part_two {K : Type} [Field K] [NumberField K] (n : ℕ) :
    ∑ P ∈ (finite_primes (K := K) n).toFinset, Real.log (Ideal.absNorm P : ℝ) ≤
      (Module.finrank ℚ K : ℝ) * n * Real.log 4 := by
  have hF : ∀ P ∈ (finite_primes (K := K) n).toFinset,
      P.IsPrime ∧ P ≠ ⊥ ∧ (((primorial n : ℕ) : 𝓞 K) ∈ P) := by
    intro P hP
    rw [Set.Finite.mem_toFinset] at hP
    obtain ⟨hp, hne, hle⟩ := hP
    obtain ⟨q, hq, hqle, hqP⟩ := exists_prime_mem P hp hne
    refine ⟨hp, hne, ?_⟩
    have hdvd : q ∣ primorial n := by
      apply Finset.dvd_prod_of_mem
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hq⟩
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, Nat.cast_mul]
    exact P.mul_mem_right _ hqP
  have h := sum_log_le (primorial n) (primorial_pos n) _ hF
  have h4 : Real.log (primorial n) ≤ n * Real.log 4 := by
    rw [← Real.log_pow]
    apply Real.log_le_log
    · exact_mod_cast primorial_pos n
    · exact_mod_cast primorial_le_four_pow n
  have hd : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
  calc _ ≤ _ := h
    _ ≤ (Module.finrank ℚ K : ℝ) * (n * Real.log 4) := mul_le_mul_of_nonneg_left h4 hd
    _ = _ := by ring

theorem part_three {K : Type} [Field K] [NumberField K] (n : ℕ) (hn : 1 ≤ n) :
    ∑ P ∈ (finite_primes (K := K) n).toFinset,
      Real.log (Ideal.absNorm P : ℝ) / (Ideal.absNorm P : ℝ) ≤
      (Module.finrank ℚ K : ℝ) * Real.log 4 * (1 + Real.log n) := by
  classical
  set T := (finite_primes (K := K) n).toFinset with hT
  set Pr := Finset.filter Nat.Prime (Finset.range (n + 1)) with hPr
  have hex : ∀ P ∈ T, ∃ q : ℕ, q.Prime ∧ q ≤ Ideal.absNorm P ∧ ((q : 𝓞 K) ∈ P) := by
    intro P hP
    rw [hT, Set.Finite.mem_toFinset] at hP
    exact exists_prime_mem P hP.1 hP.2.1
  choose! π hπ using hex
  have hmaps : ∀ P ∈ T, π P ∈ Pr := by
    intro P hP
    have hP' := hP
    rw [hT, Set.Finite.mem_toFinset] at hP'
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by have := (hπ P hP).2.1; have := hP'.2.2; omega, (hπ P hP).1⟩
  have hd : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ p ∈ Pr, ∑ P ∈ T with π P = p,
        Real.log (Ideal.absNorm P : ℝ) / (Ideal.absNorm P : ℝ)
      ≤ ∑ p ∈ Pr, (Module.finrank ℚ K : ℝ) * (Real.log p / p) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
        calc ∑ P ∈ T with π P = p, Real.log (Ideal.absNorm P : ℝ) / (Ideal.absNorm P : ℝ)
            ≤ ∑ P ∈ T with π P = p, Real.log (Ideal.absNorm P : ℝ) / p := by
              apply Finset.sum_le_sum
              intro P hP
              rw [Finset.mem_filter] at hP
              obtain ⟨_, hle, _⟩ := hπ P hP.1
              rw [hP.2] at hle
              have hle' : (p : ℝ) ≤ Ideal.absNorm P := by exact_mod_cast hle
              apply div_le_div_of_nonneg_left _ hp0 hle'
              exact Real.log_nonneg (by
                have : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
                linarith)
          _ = (∑ P ∈ T with π P = p, Real.log (Ideal.absNorm P : ℝ)) / p := by
              rw [Finset.sum_div]
          _ ≤ ((Module.finrank ℚ K : ℝ) * Real.log p) / p := by
              apply div_le_div_of_nonneg_right _ hp0.le
              apply sum_log_le p hpp.pos
              intro P hP
              rw [Finset.mem_filter] at hP
              have hP' := hP.1
              rw [hT, Set.Finite.mem_toFinset] at hP'
              have := (hπ P hP.1).2.2
              rw [hP.2] at this
              exact ⟨hP'.1, hP'.2.1, this⟩
          _ = _ := by ring
    _ = (Module.finrank ℚ K : ℝ) * ∑ p ∈ Pr, Real.log p / p := by rw [Finset.mul_sum]
    _ ≤ (Module.finrank ℚ K : ℝ) * (Real.log 4 * (1 + Real.log n)) :=
        mul_le_mul_of_nonneg_left (mertens_bound n hn) hd
    _ = _ := by ring

end OMA.X360W1

theorem OMA.solution : type_of% @OMA.S_mo_355091.main := by
  intro K _ _
  refine ⟨fun n => OMA.X360W1.finite_primes n, fun n => ?_, fun n hn => ?_⟩
  · rw [OMA.X360W1.finsum_eq n (fun P => Real.log (Ideal.absNorm P : ℝ))]
    exact OMA.X360W1.part_two n
  · rw [OMA.X360W1.finsum_eq n
      (fun P => Real.log (Ideal.absNorm P : ℝ) / (Ideal.absNorm P : ℝ))]
    exact OMA.X360W1.part_three n hn
