import OMAReductions.R_oeis_a302993_R1

open Finset
open scoped BigOperators

-- A unitary divisor keeps the full prime power at each selected prime.
private def restrictedFactorization (m : ℕ) (s : Finset ℕ) : ℕ →₀ ℕ :=
  m.factorization.filter (· ∈ s)

private theorem restrictedFactorization_le (m : ℕ) (s : Finset ℕ) :
    restrictedFactorization m s ≤ m.factorization := by
  intro p
  simp only [restrictedFactorization, Finsupp.filter_apply]
  split <;> simp

private def divisorFromSubset (m : ℕ) (s : Finset ℕ) : ℕ :=
  (restrictedFactorization m s).prod (· ^ ·)

private theorem factorization_divisorFromSubset (m : ℕ) (s : Finset ℕ) :
    (divisorFromSubset m s).factorization = restrictedFactorization m s :=
  Nat.factorization_prod_pow_eq_self_of_le_factorization (restrictedFactorization_le m s)

private theorem primeFactors_divisorFromSubset {m : ℕ} {s : Finset ℕ}
    (hs : s ⊆ m.primeFactors) : (divisorFromSubset m s).primeFactors = s := by
  rw [← Nat.support_factorization, factorization_divisorFromSubset, restrictedFactorization,
    Finsupp.support_filter, Nat.support_factorization]
  ext p
  simp only [mem_filter]
  exact ⟨And.right, fun hp ↦ ⟨hs hp, hp⟩⟩

private theorem divisorFromSubset_eq_prod {m : ℕ} {s : Finset ℕ}
    (hs : s ⊆ m.primeFactors) : divisorFromSubset m s = ∏ p ∈ s, p ^ m.factorization p := by
  have hsupp : (restrictedFactorization m s).support = s := by
    rw [← factorization_divisorFromSubset, Nat.support_factorization,
      primeFactors_divisorFromSubset hs]
  unfold divisorFromSubset restrictedFactorization at *
  rw [Finsupp.prod_filter_index, hsupp]

private theorem divisorFromSubset_mem {m : ℕ} (hm : m ≠ 0) {s : Finset ℕ}
    (hs : s ⊆ m.primeFactors) :
    divisorFromSubset m s ∈ m.divisors.filter (fun d => d.Coprime (m / d)) := by
  let d := divisorFromSubset m s
  have hdvd : d ∣ m := Nat.prod_pow_dvd_of_le_factorization (restrictedFactorization_le m s)
  have hd : d ≠ 0 := ne_zero_of_dvd_ne_zero hm hdvd
  have hq : m / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd)
    (Nat.pos_of_ne_zero hd)).ne'
  refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hm⟩, ?_⟩
  apply (Nat.disjoint_primeFactors hd hq).mp
  rw [primeFactors_divisorFromSubset hs]
  refine disjoint_left.mpr fun p hp hqmem ↦ ?_
  have hzero : (m / d).factorization p = 0 := by
    rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_divisorFromSubset,
      restrictedFactorization, Finsupp.filter_apply, if_pos hp, tsub_self]
  exact (Finsupp.mem_support_iff.mp hqmem) hzero

private theorem divisorFromSubset_primeFactors {m d : ℕ} (hm : m ≠ 0)
    (hdvd : d ∣ m) (hcop : d.Coprime (m / d)) :
    divisorFromSubset m d.primeFactors = d := by
  have hd : d ≠ 0 := ne_zero_of_dvd_ne_zero hm hdvd
  have hrestrict : restrictedFactorization m d.primeFactors = d.factorization := by
    ext p
    rw [restrictedFactorization, Finsupp.filter_apply]
    by_cases hp : p ∈ d.primeFactors
    · rw [if_pos hp]
      have hnot : p ∉ (m / d).primeFactors := fun hq ↦
        disjoint_left.mp hcop.disjoint_primeFactors hp hq
      have hzero : (m / d).factorization p = 0 := Finsupp.notMem_support_iff.mp hnot
      have heq : m.factorization p = d.factorization p + (m / d).factorization p := by
        rw [← Nat.factorization_mul_apply_of_coprime hcop, Nat.mul_div_cancel' hdvd]
      simpa only [hzero, add_zero] using heq
    · exact (if_neg hp).trans (Finsupp.notMem_support_iff.mp hp).symm
  rw [divisorFromSubset, hrestrict, Nat.prod_factorization_pow_eq_self hd]

private theorem sum_unitary_divisors {m : ℕ} (hm : m ≠ 0) :
    ∑ d ∈ m.divisors.filter (fun d => d.Coprime (m / d)), d =
      ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p) := by
  rw [prod_one_add]
  symm
  refine sum_bij (fun s _ ↦ divisorFromSubset m s) ?_ ?_ ?_ ?_
  · exact fun s hs ↦ divisorFromSubset_mem hm (mem_powerset.mp hs)
  · intro s hs t ht h
    simpa only [primeFactors_divisorFromSubset (mem_powerset.mp hs),
      primeFactors_divisorFromSubset (mem_powerset.mp ht)] using
      congrArg Nat.primeFactors h
  · intro d hd
    obtain ⟨hdiv, hcop⟩ := mem_filter.mp hd
    have hdvd := (Nat.mem_divisors.mp hdiv).1
    exact ⟨d.primeFactors, mem_powerset.mpr (Nat.primeFactors_mono hdvd hm),
      divisorFromSubset_primeFactors hm hdvd hcop⟩
  · exact fun s hs ↦ (divisorFromSubset_eq_prod (mem_powerset.mp hs)).symm

theorem OMA.solution : OMA.R_oeis_a302993_R1.H1 := by
  intro m hm
  have hfactor : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hm.ne'
  rw [OMA.S_oeis_a302993.usigma, sum_unitary_divisors hm.ne']
  push_cast
  rw [hfactor, ← prod_div_distrib]
  refine prod_congr rfl fun p hp ↦ ?_
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [add_div, div_self (pow_ne_zero _ hp0), add_comm]
