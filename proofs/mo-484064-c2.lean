import OMAStatements.S_mo_484064_c2

open OMA.S_mo_484064_c2

namespace OMA.S_mo_484064_c2.Proof

/-! ### Part 1: Parent theorem `mo-484064` -/

private theorem part1 :
    ∀ p : ℕ, p.Prime →
      ((ArithmeticFunction.cardFactors (2 ^ p - 1) : ℕ) : ℝ) ≤ (p : ℝ) / Real.log p := by
  intro p hp
  have hp2 := hp.two_le
  have hpos : 0 < 2 ^ p - 1 := by
    have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by omega : 1 < p); omega
  have hA : ∀ q ∈ (2 ^ p - 1).primeFactorsList, p + 1 ≤ q := fun q hq => by
    have hqp := Nat.prime_of_mem_primeFactorsList hq
    have _ : Fact q.Prime := ⟨hqp⟩
    have h1 : (2 : ZMod q) ^ p = 1 := by
      have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mem_primeFactorsList hq)
      rw [Nat.cast_sub (by omega)] at h0; push_cast at h0; exact sub_eq_zero.mp h0
    have h5 : orderOf (2 : ZMod q) = p :=
      ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one h1)).resolve_left fun h =>
        hqp.one_lt.ne' (Nat.dvd_one.mp ((ZMod.natCast_eq_zero_iff 1 q).mp
          (by push_cast; linear_combination orderOf_eq_one_iff.mp h)))
    have h6 : (2 : ZMod q) ≠ 0 := by rintro h; simp [h, hp.ne_zero] at h1
    have h7 := Nat.le_of_dvd (by have := hqp.two_le; omega) (h5 ▸ ZMod.orderOf_dvd_card_sub_one h6)
    have := hqp.two_le; omega
  have hB : (p + 1) ^ ArithmeticFunction.cardFactors (2 ^ p - 1) ≤ 2 ^ p := by
    have h := List.pow_card_le_prod (2 ^ p - 1).primeFactorsList (p + 1) hA
    rw [Nat.prod_primeFactorsList hpos.ne', ← ArithmeticFunction.cardFactors_apply] at h; omega
  set k := ArithmeticFunction.cardFactors (2 ^ p - 1)
  rw [le_div_iff₀ (Real.log_pos (by exact_mod_cast hp.one_lt))]
  have h8 := Real.log_le_log (by positivity) (by exact_mod_cast hB : ((p : ℝ) + 1) ^ k ≤ 2 ^ p)
  simp only [Real.log_pow] at h8
  nlinarith [Real.log_le_log (by exact_mod_cast hp.pos : (0 : ℝ) < p) (show (p : ℝ) ≤ p + 1 by linarith),
    Real.log_two_lt_d9, (Nat.cast_nonneg k : (0 : ℝ) ≤ k), (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]

/-! ### Common arithmetic helpers -/

private theorem two_pow_sub_one_pos {n : ℕ} (hn : 1 ≤ n) : 0 < 2 ^ n - 1 := by
  have : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  omega

private theorem two_not_dvd_mersenne {n : ℕ} (hn : 1 ≤ n) : ¬ (2 ∣ 2 ^ n - 1) := by
  intro h
  have h2 : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  have h1 : 2 ∣ 1 := by
    have hsub : 2 ^ n - (2 ^ n - 1) = 1 := by
      have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      omega
    rw [← hsub]
    exact Nat.dvd_sub h2 h
  omega

private theorem cardFactors_eq_sum_factorization (m : ℕ) :
    ArithmeticFunction.cardFactors m = ∑ q ∈ m.primeFactors, m.factorization q := by
  by_cases hm : m = 0
  · subst hm; simp
  · rw [ArithmeticFunction.cardFactors_apply]
    have h1 : m.primeFactorsList.length =
        ∑ q ∈ m.primeFactorsList.toFinset, m.primeFactorsList.count q := by
      induction m.primeFactorsList with
      | nil => simp
      | cons a l ih =>
        simp only [List.length_cons, List.toFinset_cons]
        by_cases ha : a ∈ l
        · have hmem : a ∈ l.toFinset := List.mem_toFinset.2 ha
          rw [Finset.insert_eq_of_mem hmem, ih]
          rw [← Finset.add_sum_erase l.toFinset (fun q => (a :: l).count q) hmem,
            ← Finset.add_sum_erase l.toFinset (fun q => l.count q) hmem]
          simp only [List.count_cons_self]
          have hrest : ∑ x ∈ l.toFinset.erase a, (a :: l).count x =
              ∑ x ∈ l.toFinset.erase a, l.count x := by
            refine Finset.sum_congr rfl fun x hx => ?_
            exact List.count_cons_of_ne (Finset.ne_of_mem_erase hx).symm
          rw [hrest]
          omega
        · have hnot : a ∉ l.toFinset := fun h => ha (List.mem_toFinset.1 h)
          rw [Finset.sum_insert hnot, List.count_cons_self, List.count_eq_zero.2 ha, ih]
          have hrest : ∑ x ∈ l.toFinset, (a :: l).count x = ∑ x ∈ l.toFinset, l.count x := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hne : x ≠ a := fun h => hnot (h ▸ hx)
            exact List.count_cons_of_ne hne.symm
          rw [hrest]
          omega
    rw [h1, Nat.toFinset_factors]
    refine Finset.sum_congr rfl fun q _ => Nat.primeFactorsList_count_eq

private theorem divisors_card_eq_prod_factorization {m : ℕ} (hm : m ≠ 0) :
    m.divisors.card = ∏ q ∈ m.primeFactors, (m.factorization q + 1) := by
  rw [Nat.card_divisors hm]

private theorem divisors_card_le_two_pow_cardFactors {m : ℕ} (hm : m ≠ 0) :
    m.divisors.card ≤ 2 ^ (ArithmeticFunction.cardFactors m) := by
  rw [divisors_card_eq_prod_factorization hm, cardFactors_eq_sum_factorization,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod' fun q _ => ?_
  exact Nat.lt_two_pow_self

private theorem two_pow_primeFactors_le_divisors {m : ℕ} (hm : m ≠ 0) :
    2 ^ m.primeFactors.card ≤ m.divisors.card := by
  rw [divisors_card_eq_prod_factorization hm, ← Finset.prod_const]
  refine Finset.prod_le_prod' fun q hq => ?_
  have hpos : 1 ≤ m.factorization q := by
    rw [Nat.mem_primeFactors] at hq
    exact Nat.Prime.factorization_pos_of_dvd hq.1 hm hq.2.1
  omega

private theorem prod_factorization_le {m : ℕ} (hm : m ≠ 0) (S : Finset ℕ) (hS : S ⊆ m.primeFactors) :
    ∏ q ∈ S, q ^ (m.factorization q) ≤ m := by
  have hdvd : (∏ q ∈ S, q ^ (m.factorization q)) ∣ m := by
    have hfull : ∏ q ∈ m.primeFactors, q ^ (m.factorization q) = m :=
      Nat.prod_factorization_pow_eq_self hm
    conv_rhs => rw [← hfull]
    exact Finset.prod_dvd_prod_of_subset S m.primeFactors (fun q => q ^ m.factorization q) hS
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd

private theorem prod_primeFactors_le {m : ℕ} (hm : m ≠ 0) (S : Finset ℕ) (hS : S ⊆ m.primeFactors) :
    ∏ q ∈ S, q ≤ m := by
  refine le_trans ?_ (prod_factorization_le hm S hS)
  refine Finset.prod_le_prod' fun q hq => ?_
  have hmem := Nat.mem_primeFactors.1 (hS hq)
  have hpos : 1 ≤ m.factorization q :=
    Nat.Prime.factorization_pos_of_dvd hmem.1 hm hmem.2.1
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ m.factorization q := Nat.pow_le_pow_right hmem.1.pos hpos

/-! ### Part 2: Sharpened prime-exponent bounds -/

private theorem odd_prime_dvd_mersenne_mod {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hdvd : q ∣ 2 ^ p - 1) :
    ∃ k : ℕ, 1 ≤ k ∧ q = 2 * p * k + 1 := by
  have hpos : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact two_not_dvd_mersenne hp.one_le hdvd
  have _ : Fact q.Prime := ⟨hq⟩
  have h1 : (2 : ZMod q) ^ p = 1 := by
    have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub hpos] at h0
    push_cast at h0
    exact sub_eq_zero.mp h0
  have hord : orderOf (2 : ZMod q) = p :=
    ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one h1)).resolve_left fun h =>
      hq.one_lt.ne' (Nat.dvd_one.mp ((ZMod.natCast_eq_zero_iff 1 q).mp
        (by push_cast; linear_combination orderOf_eq_one_iff.mp h)))
  have h2ne : (2 : ZMod q) ≠ 0 := by
    rintro h
    simp [h, hp.ne_zero] at h1
  have hp_dvd : p ∣ q - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one h2ne
  have h2_dvd : 2 ∣ q - 1 := by
    have hodd : Odd q := hq.odd_of_ne_two hq2
    rcases hodd with ⟨t, rfl⟩
    exact ⟨t, by omega⟩
  have hcop : Nat.Coprime 2 p := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 fun h =>
    hp2 ((Nat.dvd_prime hp).1 h |>.resolve_left (by decide)).symm
  have h2p_dvd : 2 * p ∣ q - 1 := hcop.mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd
  rcases h2p_dvd with ⟨k, hk⟩
  have hk1 : 1 ≤ k := by
    have hq3 : 3 ≤ q := by
      have := hq.two_le; omega
    by_contra h0
    have : k = 0 := by omega
    subst this
    omega
  exact ⟨k, hk1, by have := hq.one_le; omega⟩

private theorem part2a :
    ∀ p : ℕ, p.Prime → p ≠ 2 →
      ((ArithmeticFunction.cardFactors (2 ^ p - 1) : ℕ) : ℝ) ≤
        Real.log 2 * (p : ℝ) / Real.log (2 * (p : ℝ) + 1) ∧
      ((2 ^ p - 1).divisors.card : ℝ) ≤
        (2 : ℝ) ^ (Real.log 2 * (p : ℝ) / Real.log (2 * (p : ℝ) + 1)) := by
  intro p hp hp2
  have hpos : 0 < 2 ^ p - 1 := two_pow_sub_one_pos hp.one_le
  have hA : ∀ q ∈ (2 ^ p - 1).primeFactorsList, 2 * p + 1 ≤ q := by
    intro q hq
    obtain ⟨k, hk1, hqeq⟩ := odd_prime_dvd_mersenne_mod hp hp2
      (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq)
    nlinarith
  have hB : (2 * p + 1) ^ ArithmeticFunction.cardFactors (2 ^ p - 1) ≤ 2 ^ p := by
    have h := List.pow_card_le_prod (2 ^ p - 1).primeFactorsList (2 * p + 1) hA
    rw [Nat.prod_primeFactorsList hpos.ne', ← ArithmeticFunction.cardFactors_apply] at h
    omega
  set k := ArithmeticFunction.cardFactors (2 ^ p - 1)
  have hlog_pos : 0 < Real.log (2 * (p : ℝ) + 1) := by
    have hp2' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    exact Real.log_pos (by linarith)
  have hbound : (k : ℝ) ≤ Real.log 2 * (p : ℝ) / Real.log (2 * (p : ℝ) + 1) := by
    rw [le_div_iff₀ hlog_pos]
    have hreal : ((2 * (p : ℝ) + 1) : ℝ) ^ k ≤ (2 : ℝ) ^ p := by
      exact_mod_cast hB
    have hlog := Real.log_le_log (by positivity) hreal
    simp only [Real.log_pow] at hlog
    linarith
  refine ⟨hbound, ?_⟩
  have hd : ((2 ^ p - 1).divisors.card : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast divisors_card_le_two_pow_cardFactors hpos.ne'
  calc ((2 ^ p - 1).divisors.card : ℝ)
      ≤ (2 : ℝ) ^ k := hd
    _ = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
    _ ≤ (2 : ℝ) ^ (Real.log 2 * (p : ℝ) / Real.log (2 * (p : ℝ) + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hbound

private theorem tendsto_log_log_div_log :
    Filter.Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (1 : ℝ)) Filter.atTop (nhds 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero |>.congr fun x => by
      simp [Real.rpow_one]
  have h2 : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
    simpa [Real.rpow_one] using h1
  exact h2.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private theorem tendsto_inv_log :
    Filter.Tendsto (fun n : ℕ => (1 : ℝ) / Real.log (n : ℝ)) Filter.atTop (nhds 0) := by
  have h := Filter.Tendsto.inv_tendsto_atTop
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact h.congr fun n => by simp [one_div]

private theorem tendsto_log_sq_div_self :
    Filter.Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) Filter.atTop (nhds 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have h' : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) Filter.atTop (nhds 0) := by
    simpa using h
  exact h'.comp tendsto_natCast_atTop_atTop

private theorem part2b :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in Filter.atTop, p.Prime →
      ((2 ^ p - 1).primeFactors.card : ℝ) ≤
        (Real.log 2 / 2 + ε) * (p : ℝ) / Real.log p := by
  intro ε hε
  set c : ℝ := Real.log 2 / 2 + ε with hc_def
  have hc_pos : 0 < c := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    rw [hc_def]; linarith
  have hc2 : Real.log 2 < 2 * c := by rw [hc_def]; linarith
  set δ : ℝ := (2 * c - Real.log 2) / (2 * c)
  have hδ_pos : 0 < δ := div_pos (by linarith) (by linarith)
  have hδ_lt : δ < 1 := by
    rw [div_lt_one (by linarith)]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    linarith
  have hll : ∀ᶠ p : ℕ in Filter.atTop,
      Real.log (Real.log (p : ℝ)) / Real.log (p : ℝ) < δ / 2 :=
    tendsto_log_log_div_log.eventually (Iio_mem_nhds (by linarith))
  have hC : Filter.Tendsto
      (fun p : ℕ => |Real.log (2 * c / Real.exp 1)| / Real.log (p : ℝ))
      Filter.atTop (nhds 0) := by
    have h := tendsto_inv_log.const_mul |Real.log (2 * c / Real.exp 1)|
    simpa [div_eq_mul_inv] using h
  have hconst : ∀ᶠ p : ℕ in Filter.atTop,
      |Real.log (2 * c / Real.exp 1)| / Real.log (p : ℝ) < δ / 2 :=
    hC.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [Filter.eventually_ge_atTop 10, hll, hconst] with p hp10 hllp hconstp hp
  have hp2 : p ≠ 2 := by omega
  have hpos : 0 < 2 ^ p - 1 := two_pow_sub_one_pos hp.one_le
  set S : Finset ℕ := (2 ^ p - 1).primeFactors
  set r : ℕ := S.card
  by_contra hgt
  push Not at hgt
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hr_pos_real : (0 : ℝ) < r := by
    have : 0 < c * (p : ℝ) / Real.log (p : ℝ) := by positivity
    linarith
  have hr_pos : 0 < r := by exact_mod_cast hr_pos_real
  let e : Fin r ≃o S := S.orderIsoOfFin rfl
  have hk_bound : ∀ j : Fin r, 2 * p * (j.1 + 1) ≤ (e j).1 := by
    intro j
    rcases j with ⟨j, hj⟩
    induction j with
    | zero =>
      have hmem := Nat.mem_primeFactors.1 (e ⟨0, hj⟩).2
      obtain ⟨k, hk1, hqeq⟩ := odd_prime_dvd_mersenne_mod hp hp2 hmem.1 hmem.2.1
      nlinarith
    | succ j ih =>
      have hprev := ih (Nat.lt_of_succ_lt hj)
      have hlt : (e ⟨j, Nat.lt_of_succ_lt hj⟩).1 < (e ⟨j + 1, hj⟩).1 :=
        e.strictMono (by exact Nat.lt_succ_self j)
      have hmem1 := Nat.mem_primeFactors.1 (e ⟨j, Nat.lt_of_succ_lt hj⟩).2
      have hmem2 := Nat.mem_primeFactors.1 (e ⟨j + 1, hj⟩).2
      obtain ⟨k1, _, hq1⟩ := odd_prime_dvd_mersenne_mod hp hp2 hmem1.1 hmem1.2.1
      obtain ⟨k2, _, hq2⟩ := odd_prime_dvd_mersenne_mod hp hp2 hmem2.1 hmem2.2.1
      have hk12 : k1 < k2 := by nlinarith
      have hkj : j + 1 ≤ k1 := by nlinarith
      nlinarith
  have hprod_le : (2 * p) ^ r * r.factorial ≤ 2 ^ p := by
    have h1 : (2 * p) ^ r * r.factorial = ∏ j : Fin r, (2 * p * (j.1 + 1)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      rw [Fin.prod_univ_eq_prod_range (fun k => k + 1) r, Finset.prod_range_add_one_eq_factorial]
    have h2 : ∏ j : Fin r, (2 * p * (j.1 + 1)) ≤ ∏ j : Fin r, (e j).1 :=
      Finset.prod_le_prod' fun j _ => hk_bound j
    have h3 : ∏ j : Fin r, (e j).1 = ∏ q ∈ S, q := by
      rw [← Finset.prod_attach S (fun q => q)]
      exact Equiv.prod_comp e.toEquiv (fun x : S => x.1)
    have h4 : ∏ q ∈ S, q ≤ 2 ^ p - 1 := prod_primeFactors_le hpos.ne' S (Finset.Subset.refl _)
    omega
  have hstirling : ((r : ℝ) / Real.exp 1) ^ r ≤ (r.factorial : ℝ) := by
    have hexp := Real.pow_div_factorial_le_exp (r : ℝ) (Nat.cast_nonneg r) r
    have hfac_pos : (0 : ℝ) < r.factorial := by positivity
    have hexp_pos : (0 : ℝ) < Real.exp (r : ℝ) := Real.exp_pos _
    rw [div_pow, ← Real.exp_nat_mul, mul_one, div_le_iff₀ hexp_pos]
    rw [div_le_iff₀ hfac_pos] at hexp
    linarith
  have hcomb : ((2 * (p : ℝ) * (r : ℝ)) / Real.exp 1) ^ r ≤ (2 : ℝ) ^ p := by
    have hmul : ((2 * (p : ℝ) * (r : ℝ)) / Real.exp 1) ^ r =
        (2 * (p : ℝ)) ^ r * ((r : ℝ) / Real.exp 1) ^ r := by
      rw [← mul_pow]
      congr 1
      ring
    rw [hmul]
    calc (2 * (p : ℝ)) ^ r * ((r : ℝ) / Real.exp 1) ^ r
        ≤ (2 * (p : ℝ)) ^ r * (r.factorial : ℝ) := by
          exact mul_le_mul_of_nonneg_left hstirling (by positivity)
      _ ≤ (2 : ℝ) ^ p := by exact_mod_cast hprod_le
  have hlog_comb := Real.log_le_log (by positivity) hcomb
  simp only [Real.log_pow] at hlog_comb
  have hbase_ge : (2 * c / Real.exp 1) * ((p : ℝ) ^ 2 / Real.log (p : ℝ)) ≤
      2 * (p : ℝ) * (r : ℝ) / Real.exp 1 := by
    have h1 : c * (p : ℝ) / Real.log (p : ℝ) ≤ (r : ℝ) := le_of_lt hgt
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * (p : ℝ) / Real.exp 1 by positivity)
    linarith [show (2 * (p : ℝ) / Real.exp 1) * (c * (p : ℝ) / Real.log (p : ℝ)) =
        (2 * c / Real.exp 1) * ((p : ℝ) ^ 2 / Real.log (p : ℝ)) by ring,
      show (2 * (p : ℝ) / Real.exp 1) * (r : ℝ) = 2 * (p : ℝ) * (r : ℝ) / Real.exp 1 by ring]
  have hlog_base : Real.log ((2 * c / Real.exp 1) * ((p : ℝ) ^ 2 / Real.log (p : ℝ))) ≤
      Real.log (2 * (p : ℝ) * (r : ℝ) / Real.exp 1) :=
    Real.log_le_log (by positivity) hbase_ge
  have hlog_expand : Real.log ((2 * c / Real.exp 1) * ((p : ℝ) ^ 2 / Real.log (p : ℝ))) =
      Real.log (2 * c / Real.exp 1) + 2 * Real.log (p : ℝ) - Real.log (Real.log (p : ℝ)) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (ne_of_gt hlogp_pos), Real.log_pow]
    push_cast
    ring
  have hllp' : Real.log (Real.log (p : ℝ)) < (δ / 2) * Real.log (p : ℝ) :=
    (div_lt_iff₀ hlogp_pos).1 hllp
  have hconstp' : |Real.log (2 * c / Real.exp 1)| < (δ / 2) * Real.log (p : ℝ) :=
    (div_lt_iff₀ hlogp_pos).1 hconstp
  have hneg : -((δ / 2) * Real.log (p : ℝ)) < Real.log (2 * c / Real.exp 1) := by
    linarith [(abs_lt.1 hconstp').1]
  have hlog_lb : (2 - δ) * Real.log (p : ℝ) < Real.log (2 * (p : ℝ) * (r : ℝ) / Real.exp 1) := by
    linarith
  have h2d_pos : 0 < (2 - δ) * Real.log (p : ℝ) := by
    have : 0 < 2 - δ := by linarith
    positivity
  have hprod_gt : c * (2 - δ) * (p : ℝ) < (r : ℝ) * Real.log (2 * (p : ℝ) * (r : ℝ) / Real.exp 1) := by
    have h1 : (c * (p : ℝ) / Real.log (p : ℝ)) * ((2 - δ) * Real.log (p : ℝ)) <
        (r : ℝ) * Real.log (2 * (p : ℝ) * (r : ℝ) / Real.exp 1) :=
      mul_lt_mul'' hgt hlog_lb (by positivity) (by positivity)
    have h2 : (c * (p : ℝ) / Real.log (p : ℝ)) * ((2 - δ) * Real.log (p : ℝ)) =
        c * (2 - δ) * (p : ℝ) := by
      field_simp [ne_of_gt hlogp_pos]
    linarith
  have hc_delta : Real.log 2 < c * (2 - δ) := by
    have hcalc : c * (2 - δ) = c + Real.log 2 / 2 := by
      unfold δ
      field_simp [ne_of_gt hc_pos]
      ring
    linarith
  have hp_pos : (0 : ℝ) < p := by positivity
  have : (p : ℝ) * Real.log 2 < c * (2 - δ) * (p : ℝ) := by nlinarith
  linarith

/-! ### Part 3: General bounds for all `n` (prime and composite) via LTE and threshold splitting -/

private theorem pow_mod_sq_of_dvd {q u : ℕ} (hq : q ∣ u) :
    ∀ j : ℕ, q ^ 2 ∣ (1 + u) ^ j - (1 + j * u) ∧ 1 + j * u ≤ (1 + u) ^ j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rcases ih with ⟨hdvd, hle⟩
    rcases hdvd with ⟨c, hc⟩
    have heq : (1 + u) ^ j = 1 + j * u + q ^ 2 * c := by omega
    have hmul : (1 + u) ^ (j + 1) = (1 + (j + 1) * u) + (j * u ^ 2 + q ^ 2 * c * (1 + u)) := by
      rw [pow_succ, heq]
      ring
    have hle' : 1 + (j + 1) * u ≤ (1 + u) ^ (j + 1) := by omega
    refine ⟨?_, hle'⟩
    have hsub : (1 + u) ^ (j + 1) - (1 + (j + 1) * u) = j * u ^ 2 + q ^ 2 * c * (1 + u) := by
      omega
    rw [hsub]
    refine dvd_add ?_ ?_
    · rcases hq with ⟨t, rfl⟩
      exact ⟨j * t ^ 2, by ring⟩
    · exact ⟨c * (1 + u), by ring⟩

private theorem lte_step_prime {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (ha : 2 ≤ a)
    (hdvd : q ∣ a - 1) :
    padicValNat q (a ^ q - 1) ≤ padicValNat q (a - 1) + 1 := by
  have _ : Fact q.Prime := ⟨hq⟩
  have hgeom : a ^ q - 1 = (a - 1) * ∑ j ∈ Finset.range q, a ^ j := by
    zify [Nat.one_le_pow q a (by omega), (by omega : 1 ≤ a)]
    rw [mul_comm, geom_sum_mul]
  have hSpos : 0 < ∑ j ∈ Finset.range q, a ^ j := by
    have h0 : 0 ∈ Finset.range q := Finset.mem_range.2 hq.pos
    have := Finset.single_le_sum (f := fun j => a ^ j) (fun _ _ => Nat.zero_le _) h0
    simp only [pow_zero] at this
    omega
  rw [hgeom, padicValNat.mul (by omega) hSpos.ne']
  have hS_le : padicValNat q (∑ j ∈ Finset.range q, a ^ j) ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ padicValNat q (∑ j ∈ Finset.range q, a ^ j) := by omega
    have hq2_dvd : q ^ 2 ∣ ∑ j ∈ Finset.range q, a ^ j := by
      have hfull := pow_padicValNat_dvd (p := q) (n := ∑ j ∈ Finset.range q, a ^ j)
      exact dvd_trans (pow_dvd_pow q h2) hfull
    set u := a - 1
    have hau : a = 1 + u := by omega
    have hterm : ∀ j : ℕ, ∃ c : ℕ, a ^ j = 1 + j * u + q ^ 2 * c := by
      intro j
      obtain ⟨⟨c, hc⟩, hle⟩ := pow_mod_sq_of_dvd hdvd j
      refine ⟨c, ?_⟩
      rw [hau]
      omega
    have hsum_congr : q ^ 2 ∣ (∑ j ∈ Finset.range q, a ^ j) -
        (∑ j ∈ Finset.range q, (1 + j * u)) := by
      have hle_sum : ∑ j ∈ Finset.range q, (1 + j * u) ≤ ∑ j ∈ Finset.range q, a ^ j := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [hau]
        exact (pow_mod_sq_of_dvd hdvd j).2
      have hsub_sum : (∑ j ∈ Finset.range q, a ^ j) - (∑ j ∈ Finset.range q, (1 + j * u)) =
          ∑ j ∈ Finset.range q, (a ^ j - (1 + j * u)) := by
        have hadd : (∑ j ∈ Finset.range q, (a ^ j - (1 + j * u))) +
            (∑ j ∈ Finset.range q, (1 + j * u)) = ∑ j ∈ Finset.range q, a ^ j := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hau]
          exact Nat.sub_add_cancel (pow_mod_sq_of_dvd hdvd j).2
        omega
      rw [hsub_sum]
      refine Finset.dvd_sum fun j _ => ?_
      rw [hau]
      exact (pow_mod_sq_of_dvd hdvd j).1
    have hsum_eval : ∑ j ∈ Finset.range q, (1 + j * u) = q + (q * (q - 1) / 2) * u := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
        ← Finset.sum_mul, Finset.sum_range_id]
    have hlin_dvd : q ^ 2 ∣ (q * (q - 1) / 2) * u := by
      have hodd : Odd q := hq.odd_of_ne_two hq2
      rcases hodd with ⟨t, rfl⟩
      rcases hdvd with ⟨s, hs⟩
      have hhalf : (2 * t + 1) * (2 * t + 1 - 1) / 2 = (2 * t + 1) * t := by
        rw [Nat.add_sub_cancel, show (2 * t + 1) * (2 * t) = ((2 * t + 1) * t) * 2 by ring,
          Nat.mul_div_cancel _ (by decide)]
      rw [hhalf, hs]
      exact ⟨t * s, by ring⟩
    have hq2_lin : q ^ 2 ∣ ∑ j ∈ Finset.range q, (1 + j * u) := by
      have hle_sum : ∑ j ∈ Finset.range q, (1 + j * u) ≤ ∑ j ∈ Finset.range q, a ^ j := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [hau]
        exact (pow_mod_sq_of_dvd hdvd j).2
      have hsub_eq : (∑ j ∈ Finset.range q, a ^ j) -
          ((∑ j ∈ Finset.range q, a ^ j) - (∑ j ∈ Finset.range q, (1 + j * u))) =
          ∑ j ∈ Finset.range q, (1 + j * u) := by omega
      rw [← hsub_eq]
      exact Nat.dvd_sub hq2_dvd hsum_congr
    rw [hsum_eval] at hq2_lin
    have hq2_q : q ^ 2 ∣ q := (Nat.dvd_add_left hlin_dvd).1 hq2_lin
    have := Nat.le_of_dvd hq.pos hq2_q
    have := hq.two_le
    nlinarith
  omega

private theorem lte_upper {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ∀ m : ℕ, 1 ≤ m → ∀ a : ℕ, 2 ≤ a → q ∣ a - 1 →
      padicValNat q (a ^ m - 1) ≤ padicValNat q (a - 1) + padicValNat q m := by
  have _ : Fact q.Prime := ⟨hq⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm a ha hdvd
    by_cases hqm : q ∣ m
    · rcases hqm with ⟨m', rfl⟩
      have hm'1 : 1 ≤ m' := by
        by_contra h0
        have : m' = 0 := by omega
        subst this; omega
      have hm'lt : m' < q * m' := by
        have := hq.two_le; nlinarith
      have haq2 : 2 ≤ a ^ q := by
        calc 2 ≤ a := ha
          _ = a ^ 1 := (pow_one a).symm
          _ ≤ a ^ q := Nat.pow_le_pow_right (by omega) hq.one_le
      have hqaq : q ∣ a ^ q - 1 := by
        have hgeom : a ^ q - 1 = (a - 1) * ∑ j ∈ Finset.range q, a ^ j := by
          zify [Nat.one_le_pow q a (by omega), (by omega : 1 ≤ a)]
          rw [mul_comm, geom_sum_mul]
        rw [hgeom]
        exact dvd_mul_of_dvd_left hdvd _
      have hstep := lte_step_prime hq hq2 ha hdvd
      have hind := ih m' hm'lt hm'1 (a ^ q) haq2 hqaq
      rw [← pow_mul] at hind
      rw [padicValNat.mul hq.ne_zero (by omega), padicValNat.self hq.one_lt]
      omega
    · have hgeom : a ^ m - 1 = (a - 1) * ∑ j ∈ Finset.range m, a ^ j := by
        zify [Nat.one_le_pow m a (by omega), (by omega : 1 ≤ a)]
        rw [mul_comm, geom_sum_mul]
      have hSpos : 0 < ∑ j ∈ Finset.range m, a ^ j := by
        have h0 : 0 ∈ Finset.range m := Finset.mem_range.2 (by omega)
        have := Finset.single_le_sum (f := fun j => a ^ j) (fun _ _ => Nat.zero_le _) h0
        simp only [pow_zero] at this
        omega
      have hnot : ¬ (q ∣ ∑ j ∈ Finset.range m, a ^ j) := by
        intro hqS
        have hmod : ((∑ j ∈ Finset.range m, a ^ j : ℕ) : ZMod q) = (m : ZMod q) := by
          push_cast
          have ha1 : (a : ZMod q) = 1 := by
            have h0 := (ZMod.natCast_eq_zero_iff (a - 1) q).2 hdvd
            rw [Nat.cast_sub (by omega)] at h0
            push_cast at h0
            exact sub_eq_zero.1 h0
          simp [ha1]
        have h0 := (ZMod.natCast_eq_zero_iff _ q).2 hqS
        rw [hmod] at h0
        exact hqm ((ZMod.natCast_eq_zero_iff m q).1 h0)
      rw [hgeom, padicValNat.mul (by omega) hSpos.ne',
        padicValNat.eq_zero_of_not_dvd hnot, add_zero]
      exact Nat.le_add_right _ _

private theorem mersenne_factorization_le_add {n q : ℕ} (hn : 1 ≤ n)
    (hq : q.Prime) (hdvd : q ∣ 2 ^ n - 1) :
    (2 ^ n - 1).factorization q ≤ q + n.factorization q := by
  have _ : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact two_not_dvd_mersenne hn hdvd
  have h1 : (2 : ZMod q) ^ n = 1 := by
    have h0 := (ZMod.natCast_eq_zero_iff _ q).2 hdvd
    rw [Nat.cast_sub (Nat.one_le_pow n 2 (by decide))] at h0
    push_cast at h0
    exact sub_eq_zero.1 h0
  set d := orderOf (2 : ZMod q)
  have hd_dvd_n : d ∣ n := orderOf_dvd_of_pow_eq_one h1
  have h2ne : (2 : ZMod q) ≠ 0 := by
    rintro h
    rw [h, zero_pow (by omega : n ≠ 0)] at h1
    exact zero_ne_one h1
  have hd_dvd_qsub : d ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one h2ne
  have hd_pos : 1 ≤ d := by
    have := Nat.pos_of_dvd_of_pos hd_dvd_n (by omega)
    omega
  have hd_lt_q : d < q := by
    have := Nat.le_of_dvd (by have := hq.two_le; omega) hd_dvd_qsub
    have := hq.two_le; omega
  have hqd : q ∣ 2 ^ d - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow d 2 (by decide))]
    push_cast
    rw [pow_orderOf_eq_one, sub_self]
  rcases hd_dvd_n with ⟨m, hm⟩
  have hm1 : 1 ≤ m := by
    by_contra h0
    have : m = 0 := by omega
    subst this; omega
  have h2d2 : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd_pos
  have hlte := lte_upper hq hq2 m hm1 (2 ^ d) h2d2 hqd
  rw [← pow_mul, ← hm] at hlte
  have hbase_lt : padicValNat q (2 ^ d - 1) ≤ q := by
    have hpow : 2 ^ padicValNat q (2 ^ d - 1) < 2 ^ q := by
      have h1' : 2 ^ padicValNat q (2 ^ d - 1) ≤ q ^ padicValNat q (2 ^ d - 1) :=
        Nat.pow_le_pow_left hq.two_le _
      have h2' : q ^ padicValNat q (2 ^ d - 1) ≤ 2 ^ d - 1 :=
        Nat.le_of_dvd (two_pow_sub_one_pos hd_pos) pow_padicValNat_dvd
      have h3' : 2 ^ d < 2 ^ q := Nat.pow_lt_pow_right (by decide) hd_lt_q
      omega
    exact le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 hpow)
  have hm_le_n : padicValNat q m ≤ padicValNat q n := by
    rw [hm, padicValNat.mul (by omega) (by omega)]
    exact Nat.le_add_left _ _
  rw [Nat.factorization_def _ hq, Nat.factorization_def _ hq]
  omega

private theorem cardFactors_le_log_div_log_two {n : ℕ} (hn : 1 ≤ n) :
    ((ArithmeticFunction.cardFactors n : ℕ) : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  have hpow : 2 ^ ArithmeticFunction.cardFactors n ≤ n := by
    have h := List.pow_card_le_prod n.primeFactorsList 2 fun q hq =>
      (Nat.prime_of_mem_primeFactorsList hq).two_le
    rw [Nat.prod_primeFactorsList (by omega : n ≠ 0), ← ArithmeticFunction.cardFactors_apply] at h
    exact h
  have hlog := Real.log_le_log (by positivity) (by exact_mod_cast hpow : (2 : ℝ) ^ ArithmeticFunction.cardFactors n ≤ n)
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2 hlog

private theorem sum_factorization_gt_bound {n : ℕ} (hn : 1 ≤ n) {X : ℝ} (hX : 1 < X) :
    ((∑ q ∈ (2 ^ n - 1).primeFactors.filter (fun q : ℕ => X < (q : ℝ)),
      (2 ^ n - 1).factorization q : ℕ) : ℝ) ≤
      (n : ℝ) * Real.log 2 / Real.log X := by
  have hpos : 0 < 2 ^ n - 1 := two_pow_sub_one_pos hn
  set S : Finset ℕ := (2 ^ n - 1).primeFactors.filter (fun q : ℕ => X < (q : ℝ))
  set k : ℕ := ∑ q ∈ S, (2 ^ n - 1).factorization q
  have hpow : X ^ k ≤ (2 : ℝ) ^ n := by
    have h1 : X ^ k = ∏ q ∈ S, X ^ ((2 ^ n - 1).factorization q) :=
      (Finset.prod_pow_eq_pow_sum S (fun q => (2 ^ n - 1).factorization q) X).symm
    have h2 : ∏ q ∈ S, X ^ ((2 ^ n - 1).factorization q) ≤
        ∏ q ∈ S, ((q : ℝ) ^ ((2 ^ n - 1).factorization q)) := by
      refine Finset.prod_le_prod (fun _ _ => by positivity) fun q hq => ?_
      have hqX : X ≤ (q : ℝ) := le_of_lt (Finset.mem_filter.1 hq).2
      exact pow_le_pow_left₀ (by linarith) hqX _
    have h3 : (∏ q ∈ S, q ^ ((2 ^ n - 1).factorization q) : ℕ) ≤ 2 ^ n :=
      le_trans (prod_factorization_le hpos.ne' S (Finset.filter_subset _ _)) (Nat.sub_le _ _)
    rw [h1]
    calc ∏ q ∈ S, X ^ ((2 ^ n - 1).factorization q)
        ≤ ∏ q ∈ S, (q : ℝ) ^ ((2 ^ n - 1).factorization q) := h2
      _ = ((∏ q ∈ S, q ^ ((2 ^ n - 1).factorization q) : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (2 : ℝ) ^ n := by exact_mod_cast h3
  have hlog := Real.log_le_log (by positivity) hpow
  simp only [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos hX)).2 hlog

private theorem card_filter_le_of_le (S : Finset ℕ) (X : ℝ) (hX : 0 ≤ X) :
    ((S.filter (fun q : ℕ => (q : ℝ) ≤ X)).card : ℝ) ≤ X + 1 := by
  have hsub : S.filter (fun q : ℕ => (q : ℝ) ≤ X) ⊆ Finset.range (Nat.floor X + 1) := by
    intro q hq
    rw [Finset.mem_range]
    have hqX : (q : ℝ) ≤ X := (Finset.mem_filter.1 hq).2
    have := Nat.le_floor hqX
    omega
  have hcard : (S.filter (fun q : ℕ => (q : ℝ) ≤ X)).card ≤ Nat.floor X + 1 := by
    simpa using Finset.card_le_card hsub
  have hfl : (Nat.floor X : ℝ) ≤ X := Nat.floor_le hX
  have : ((S.filter (fun q : ℕ => (q : ℝ) ≤ X)).card : ℝ) ≤ (Nat.floor X : ℝ) + 1 := by
    exact_mod_cast hcard
  linarith

private theorem part3_large1 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      16 ≤ n ∧
      (1 : ℝ) < Real.log (n : ℝ) ∧
      2 < (n : ℝ) / (Real.log (n : ℝ)) ^ 3 ∧
      ((∑ q ∈ (2 ^ n - 1).primeFactors.filter (fun q : ℕ => (n : ℝ) / (Real.log (n : ℝ)) ^ 3 < (q : ℝ)),
        (2 ^ n - 1).factorization q : ℕ) : ℝ) ≤
        (Real.log 2 + ε / 2) * (n : ℝ) / Real.log (n : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set η : ℝ := ε / (2 * (Real.log 2 + ε))
  have hη_pos : 0 < η := by positivity
  have hη_lt : η < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hll3 : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) < η / 3 :=
    tendsto_log_log_div_log.eventually (Iio_mem_nhds (by linarith))
  have hlog3 : ∀ᶠ n : ℕ in Filter.atTop, (Real.log (n : ℝ)) ^ 3 < (n : ℝ) / 2 := by
    have ht : Filter.Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 3 / (n : ℝ))
        Filter.atTop (nhds 0) := by
      have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
      exact (by simpa using h : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ 3 / x)
        Filter.atTop (nhds 0)).comp tendsto_natCast_atTop_atTop
    filter_upwards [Filter.eventually_ge_atTop 2,
      ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hlt
    have hn_pos : (0 : ℝ) < n := by positivity
    have := (div_lt_iff₀ hn_pos).1 hlt
    linarith
  filter_upwards [Filter.eventually_ge_atTop 16, hll3, hlog3] with n hn16 hll3n hlog3n
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
    have h16 : Real.exp 1 < (n : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (16 : ℝ) ≤ n := by exact_mod_cast hn16
      linarith
    have := Real.log_lt_log (Real.exp_pos 1) h16
    rwa [Real.log_exp] at this
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  set X1 : ℝ := (n : ℝ) / (Real.log (n : ℝ)) ^ 3
  have hX1_gt2 : 2 < X1 := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hX1_gt1 : 1 < X1 := by linarith
  refine ⟨hn16, hlogn_gt1, hX1_gt2, ?_⟩
  have hlogX1_eq : Real.log X1 = Real.log (n : ℝ) - 3 * Real.log (Real.log (n : ℝ)) := by
    rw [Real.log_div (ne_of_gt hn_pos) (by positivity), Real.log_pow]
    push_cast
    ring
  have hll3' : 3 * Real.log (Real.log (n : ℝ)) < η * Real.log (n : ℝ) := by
    have := (div_lt_iff₀ hlogn_pos).1 hll3n
    linarith
  have hlogX1_lb : (1 - η) * Real.log (n : ℝ) < Real.log X1 := by linarith
  have h1mη_pos : 0 < 1 - η := by linarith
  have hsum := sum_factorization_gt_bound hn1 hX1_gt1
  have hdiv_le : (n : ℝ) * Real.log 2 / Real.log X1 ≤
      (n : ℝ) * Real.log 2 / ((1 - η) * Real.log (n : ℝ)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (le_of_lt hlogX1_lb)
  have hconst_le : Real.log 2 / (1 - η) ≤ Real.log 2 + ε / 2 := by
    rw [div_le_iff₀ h1mη_pos]
    have hη_eq : η * (Real.log 2 + ε) = ε / 2 := by
      unfold η
      field_simp [show (Real.log 2 + ε) ≠ 0 by positivity]
    nlinarith
  have hrew : (n : ℝ) * Real.log 2 / ((1 - η) * Real.log (n : ℝ)) =
      (Real.log 2 / (1 - η)) * ((n : ℝ) / Real.log (n : ℝ)) := by
    field_simp [ne_of_gt h1mη_pos, ne_of_gt hlogn_pos]
  have hfin : (Real.log 2 / (1 - η)) * ((n : ℝ) / Real.log (n : ℝ)) ≤
      (Real.log 2 + ε / 2) * ((n : ℝ) / Real.log (n : ℝ)) :=
    mul_le_mul_of_nonneg_right hconst_le (by positivity)
  have hrhs : (Real.log 2 + ε / 2) * ((n : ℝ) / Real.log (n : ℝ)) =
      (Real.log 2 + ε / 2) * (n : ℝ) / Real.log (n : ℝ) := by ring
  linarith only [hsum, hdiv_le, hrew, hfin, hrhs]

private theorem part3_divisors {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((2 ^ n - 1).divisors.card : ℝ) ≤
        (2 : ℝ) ^ ((Real.log 2 + ε) * (n : ℝ) / Real.log n) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinv_d : ∀ᶠ n : ℕ in Filter.atTop,
      (1 : ℝ) / Real.log (n : ℝ) < ε * Real.log 2 / 8 :=
    tendsto_inv_log.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [part3_large1 hε, hinv_d] with n hmain hinv_dn
  rcases hmain with ⟨hn16, hlogn_gt1, hX1_gt2, hlarge1⟩
  have hn1 : 1 ≤ n := by omega
  have hpos : 0 < 2 ^ n - 1 := two_pow_sub_one_pos hn1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  set X1 : ℝ := (n : ℝ) / (Real.log (n : ℝ)) ^ 3
  set S_lo : Finset ℕ := (2 ^ n - 1).primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ X1)
  set S_hi : Finset ℕ := (2 ^ n - 1).primeFactors.filter (fun q : ℕ => X1 < (q : ℝ))
  have hdisj : Disjoint S_lo S_hi := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    have a1 := (Finset.mem_filter.1 h1).2
    have a2 := (Finset.mem_filter.1 h2).2
    linarith
  have hunion : S_lo ∪ S_hi = (2 ^ n - 1).primeFactors := by
    ext q
    simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hle : (q : ℝ) ≤ X1
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, lt_of_not_ge hle⟩
  have hd_split : (2 ^ n - 1).divisors.card =
      (∏ q ∈ S_lo, ((2 ^ n - 1).factorization q + 1)) *
      (∏ q ∈ S_hi, ((2 ^ n - 1).factorization q + 1)) := by
    rw [divisors_card_eq_prod_factorization hpos.ne', ← hunion, Finset.prod_union hdisj]
  have hlo_le : ∏ q ∈ S_lo, ((2 ^ n - 1).factorization q + 1) ≤ n ^ S_lo.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod' fun q hq => ?_
    have hmem := Nat.mem_primeFactors.1 (Finset.mem_filter.1 hq).1
    have hpow : 2 ^ (2 ^ n - 1).factorization q < 2 ^ n := by
      have h1 : 2 ^ (2 ^ n - 1).factorization q ≤ q ^ (2 ^ n - 1).factorization q :=
        Nat.pow_le_pow_left hmem.1.two_le _
      have h2 : q ^ (2 ^ n - 1).factorization q ≤ 2 ^ n - 1 :=
        Nat.le_of_dvd hpos (Nat.ordProj_dvd _ _)
      omega
    have hlt : (2 ^ n - 1).factorization q < n :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 hpow
    omega
  have hhi_le : ∏ q ∈ S_hi, ((2 ^ n - 1).factorization q + 1) ≤
      2 ^ (∑ q ∈ S_hi, (2 ^ n - 1).factorization q) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod' fun q _ => Nat.lt_two_pow_self
  have hreal_prod : ((2 ^ n - 1).divisors.card : ℝ) ≤
      (n : ℝ) ^ S_lo.card * (2 : ℝ) ^ (∑ q ∈ S_hi, (2 ^ n - 1).factorization q) := by
    have hnat : (2 ^ n - 1).divisors.card ≤
        n ^ S_lo.card * 2 ^ (∑ q ∈ S_hi, (2 ^ n - 1).factorization q) := by
      rw [hd_split]
      exact Nat.mul_le_mul hlo_le hhi_le
    exact_mod_cast hnat
  have hcard_lo : (S_lo.card : ℝ) ≤ 2 * X1 := by
    have := card_filter_le_of_le (2 ^ n - 1).primeFactors X1 (by linarith)
    linarith only [this, hX1_gt2]
  have hlog_lo : (S_lo.card : ℝ) * Real.log (n : ℝ) ≤
      (ε / 2) * Real.log 2 * (n : ℝ) / Real.log (n : ℝ) := by
    have h1 : (S_lo.card : ℝ) * Real.log (n : ℝ) ≤ (2 * X1) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right hcard_lo (le_of_lt hlogn_pos)
    have h2 : (2 * X1) * Real.log (n : ℝ) =
        (2 * (1 / Real.log (n : ℝ))) * ((n : ℝ) / Real.log (n : ℝ)) := by
      unfold X1
      field_simp [ne_of_gt hlogn_pos]
    have hprod_pos : 0 < ε * Real.log 2 := mul_pos hε hlog2_pos
    have h3 : 2 * (1 / Real.log (n : ℝ)) ≤ (ε / 2) * Real.log 2 := by
      linarith only [hinv_dn, hprod_pos]
    have h4 : (2 * (1 / Real.log (n : ℝ))) * ((n : ℝ) / Real.log (n : ℝ)) ≤
        ((ε / 2) * Real.log 2) * ((n : ℝ) / Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    have h5 : ((ε / 2) * Real.log 2) * ((n : ℝ) / Real.log (n : ℝ)) =
        (ε / 2) * Real.log 2 * (n : ℝ) / Real.log (n : ℝ) := by ring
    linarith only [h1, h2, h4, h5]
  have hd_pos : (0 : ℝ) < (2 ^ n - 1).divisors.card := by
    have : 1 ∈ (2 ^ n - 1).divisors := Nat.mem_divisors.2 ⟨one_dvd _, hpos.ne'⟩
    have : 0 < (2 ^ n - 1).divisors.card := Finset.card_pos.2 ⟨1, this⟩
    exact_mod_cast this
  rw [← Real.log_le_log_iff hd_pos (by positivity), Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have hlog_prod := Real.log_le_log hd_pos hreal_prod
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog_prod
  have hhi_log : ((∑ q ∈ S_hi, (2 ^ n - 1).factorization q : ℕ) : ℝ) * Real.log 2 ≤
      ((Real.log 2 + ε / 2) * (n : ℝ) / Real.log (n : ℝ)) * Real.log 2 :=
    mul_le_mul_of_nonneg_right hlarge1 (le_of_lt hlog2_pos)
  have halg : ((Real.log 2 + ε / 2) * (n : ℝ) / Real.log (n : ℝ)) * Real.log 2 +
      (ε / 2) * Real.log 2 * (n : ℝ) / Real.log (n : ℝ) =
      (Real.log 2 + ε) * (n : ℝ) / Real.log (n : ℝ) * Real.log 2 := by ring
  linarith only [hlog_prod, hlog_lo, hhi_log, halg]

private theorem part3_primeFactors {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((2 ^ n - 1).primeFactors.card : ℝ) ≤
        (Real.log 2 + ε) * (n : ℝ) / Real.log n := by
  have hinv_small : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) / Real.log (n : ℝ) < ε / 8 :=
    tendsto_inv_log.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [part3_large1 hε, hinv_small] with n hmain hinv1
  rcases hmain with ⟨hn16, hlogn_gt1, hX1_gt2, hlarge1⟩
  have hn1 : 1 ≤ n := by omega
  have hpos : 0 < 2 ^ n - 1 := two_pow_sub_one_pos hn1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  set X1 : ℝ := (n : ℝ) / (Real.log (n : ℝ)) ^ 3
  set S_lo : Finset ℕ := (2 ^ n - 1).primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ X1)
  set S_hi : Finset ℕ := (2 ^ n - 1).primeFactors.filter (fun q : ℕ => X1 < (q : ℝ))
  have hcard_eq : (2 ^ n - 1).primeFactors.card = S_lo.card + S_hi.card := by
    have hdisj : Disjoint S_lo S_hi := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      have a1 := (Finset.mem_filter.1 h1).2
      have a2 := (Finset.mem_filter.1 h2).2
      linarith
    have hunion : S_lo ∪ S_hi = (2 ^ n - 1).primeFactors := by
      ext q
      simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hle : (q : ℝ) ≤ X1
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, lt_of_not_ge hle⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hhi_card_le : S_hi.card ≤ ∑ q ∈ S_hi, (2 ^ n - 1).factorization q := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun q hq => ?_
    have hmem := Nat.mem_primeFactors.1 (Finset.mem_filter.1 hq).1
    exact Nat.Prime.factorization_pos_of_dvd hmem.1 hpos.ne' hmem.2.1
  have hlo_card : (S_lo.card : ℝ) ≤ (ε / 2) * (n : ℝ) / Real.log (n : ℝ) := by
    have h1 : (S_lo.card : ℝ) ≤ 2 * X1 := by
      have := card_filter_le_of_le (2 ^ n - 1).primeFactors X1 (by linarith)
      linarith only [this, hX1_gt2]
    have h2 : 2 * X1 = (2 * (1 / Real.log (n : ℝ)) ^ 2) * ((n : ℝ) / Real.log (n : ℝ)) := by
      unfold X1
      field_simp [ne_of_gt hlogn_pos]
    have hinv_lt1 : (1 : ℝ) / Real.log (n : ℝ) < 1 := by
      rw [div_lt_one hlogn_pos]
      exact hlogn_gt1
    have hsq_le : 2 * (1 / Real.log (n : ℝ)) ^ 2 ≤ ε / 2 := by
      have hpos_inv : (0 : ℝ) < 1 / Real.log (n : ℝ) := by positivity
      nlinarith only [hinv1, hinv_lt1, hpos_inv, hε]
    have h3 := mul_le_mul_of_nonneg_right hsq_le (show (0 : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) by positivity)
    have h4 : (ε / 2) * ((n : ℝ) / Real.log (n : ℝ)) = (ε / 2) * (n : ℝ) / Real.log (n : ℝ) := by ring
    linarith only [h1, h2, h3, h4]
  have hhi_real : (S_hi.card : ℝ) ≤ (Real.log 2 + ε / 2) * (n : ℝ) / Real.log (n : ℝ) :=
    le_trans (by exact_mod_cast hhi_card_le) hlarge1
  have hcast : ((2 ^ n - 1).primeFactors.card : ℝ) = (S_lo.card : ℝ) + (S_hi.card : ℝ) := by
    exact_mod_cast hcard_eq
  have halg : (ε / 2) * (n : ℝ) / Real.log (n : ℝ) +
      (Real.log 2 + ε / 2) * (n : ℝ) / Real.log (n : ℝ) =
      (Real.log 2 + ε) * (n : ℝ) / Real.log (n : ℝ) := by ring
  linarith only [hcast, hlo_card, hhi_real, halg]

private theorem part3_cardFactors {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((ArithmeticFunction.cardFactors (2 ^ n - 1) : ℕ) : ℝ) ≤
        (2 * Real.log 2 + ε) * (n : ℝ) / Real.log n := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set η2 : ℝ := ε / (4 * (2 * Real.log 2 + ε))
  have hη2_pos : 0 < η2 := by positivity
  have hη2_lt : η2 < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hll2 : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) < η2 :=
    tendsto_log_log_div_log.eventually (Iio_mem_nhds hη2_pos)
  have hinv_small : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) / Real.log (n : ℝ) < ε / 8 :=
    tendsto_inv_log.eventually (Iio_mem_nhds (by positivity))
  have hlogsq : ∀ᶠ n : ℕ in Filter.atTop,
      (Real.log (n : ℝ)) ^ 2 / (n : ℝ) < min (ε * Real.log 2 / 8) (1 / 16) :=
    tendsto_log_sq_div_self.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [Filter.eventually_ge_atTop 16, hll2, hinv_small, hlogsq] with
      n hn16 hll2n hinv1 hlogsqn
  have hn1 : 1 ≤ n := by omega
  have hpos : 0 < 2 ^ n - 1 := two_pow_sub_one_pos hn1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
    have h16 : Real.exp 1 < (n : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (16 : ℝ) ≤ n := by exact_mod_cast hn16
      linarith
    have := Real.log_lt_log (Real.exp_pos 1) h16
    rwa [Real.log_exp] at this
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  set X2 : ℝ := Real.sqrt (n : ℝ) / Real.log (n : ℝ)
  have hlogsq_lt : (Real.log (n : ℝ)) ^ 2 / (n : ℝ) < 1 / 16 :=
    lt_of_lt_of_le hlogsqn (min_le_right _ _)
  have hX2_gt4 : 4 < X2 := by
    have h1 : 16 * (Real.log (n : ℝ)) ^ 2 < (n : ℝ) := by
      have := (div_lt_iff₀ hn_pos).1 hlogsq_lt
      linarith
    have h2 : 4 * Real.log (n : ℝ) < Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 4 * Real.log (n : ℝ) by positivity)]
      apply Real.sqrt_lt_sqrt (by positivity)
      nlinarith
    exact (lt_div_iff₀ hlogn_pos).2 h2
  have hX2_gt1 : 1 < X2 := by linarith
  have hlogX2_eq : Real.log X2 = (1 / 2) * Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) := by
    rw [Real.log_div (ne_of_gt (Real.sqrt_pos.2 hn_pos)) (ne_of_gt hlogn_pos),
      Real.log_sqrt (le_of_lt hn_pos)]
    ring
  have hlogX2_lb : (1 / 2 - η2) * Real.log (n : ℝ) < Real.log X2 := by
    have h1 : Real.log (Real.log (n : ℝ)) < η2 * Real.log (n : ℝ) :=
      (div_lt_iff₀ hlogn_pos).1 hll2n
    linarith only [hlogX2_eq, h1]
  have hhalf_pos : 0 < 1 / 2 - η2 := by linarith only [hη2_lt]
  set S_lo2 : Finset ℕ := (2 ^ n - 1).primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ X2)
  set S_hi2 : Finset ℕ := (2 ^ n - 1).primeFactors.filter (fun q : ℕ => X2 < (q : ℝ))
  have hdisj2 : Disjoint S_lo2 S_hi2 := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    have a1 := (Finset.mem_filter.1 h1).2
    have a2 := (Finset.mem_filter.1 h2).2
    linarith
  have hunion2 : S_lo2 ∪ S_hi2 = (2 ^ n - 1).primeFactors := by
    ext q
    simp only [S_lo2, S_hi2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hle : (q : ℝ) ≤ X2
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, lt_of_not_ge hle⟩
  have hsplit2 : ArithmeticFunction.cardFactors (2 ^ n - 1) =
      (∑ q ∈ S_lo2, (2 ^ n - 1).factorization q) +
      (∑ q ∈ S_hi2, (2 ^ n - 1).factorization q) := by
    rw [cardFactors_eq_sum_factorization, ← hunion2, Finset.sum_union hdisj2]
  have hhi2_bound : ((∑ q ∈ S_hi2, (2 ^ n - 1).factorization q : ℕ) : ℝ) ≤
      (2 * Real.log 2 + ε / 2) * (n : ℝ) / Real.log (n : ℝ) := by
    have hsum := sum_factorization_gt_bound hn1 hX2_gt1
    have hdiv_le : (n : ℝ) * Real.log 2 / Real.log X2 ≤
        (n : ℝ) * Real.log 2 / ((1 / 2 - η2) * Real.log (n : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (le_of_lt hlogX2_lb)
    have hconst_le : Real.log 2 / (1 / 2 - η2) ≤ 2 * Real.log 2 + ε / 2 := by
      rw [div_le_iff₀ hhalf_pos]
      have hη2_eq : η2 * (2 * Real.log 2 + ε) = ε / 4 := by
        unfold η2
        field_simp [show (2 * Real.log 2 + ε) ≠ 0 by positivity]
      nlinarith only [hη2_eq, hη2_pos, hε]
    have hrew : (n : ℝ) * Real.log 2 / ((1 / 2 - η2) * Real.log (n : ℝ)) =
        (Real.log 2 / (1 / 2 - η2)) * ((n : ℝ) / Real.log (n : ℝ)) := by
      field_simp [ne_of_gt hhalf_pos, ne_of_gt hlogn_pos]
    have hfin : (Real.log 2 / (1 / 2 - η2)) * ((n : ℝ) / Real.log (n : ℝ)) ≤
        (2 * Real.log 2 + ε / 2) * ((n : ℝ) / Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hconst_le (by positivity)
    have hrhs : (2 * Real.log 2 + ε / 2) * ((n : ℝ) / Real.log (n : ℝ)) =
        (2 * Real.log 2 + ε / 2) * (n : ℝ) / Real.log (n : ℝ) := by ring
    linarith only [hsum, hdiv_le, hrew, hfin, hrhs]
  have hlo2_nat : ∑ q ∈ S_lo2, (2 ^ n - 1).factorization q ≤
      (∑ q ∈ S_lo2, q) + ArithmeticFunction.cardFactors n := by
    have h1 : ∑ q ∈ S_lo2, (2 ^ n - 1).factorization q ≤
        ∑ q ∈ S_lo2, (q + n.factorization q) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hmem := Nat.mem_primeFactors.1 (Finset.mem_filter.1 hq).1
      exact mersenne_factorization_le_add hn1 hmem.1 hmem.2.1
    rw [Finset.sum_add_distrib] at h1
    have h2 : ∑ q ∈ S_lo2, n.factorization q ≤ ArithmeticFunction.cardFactors n := by
      rw [cardFactors_eq_sum_factorization]
      calc ∑ q ∈ S_lo2, n.factorization q
          ≤ ∑ q ∈ S_lo2 ∪ n.primeFactors, n.factorization q :=
            Finset.sum_le_sum_of_subset Finset.subset_union_left
        _ = ∑ q ∈ n.primeFactors, n.factorization q := by
            symm
            refine Finset.sum_subset Finset.subset_union_right fun q _ hq => ?_
            exact Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization])
    omega
  have hsum_q_le : ((∑ q ∈ S_lo2, q : ℕ) : ℝ) ≤ (ε / 4) * (n : ℝ) / Real.log (n : ℝ) := by
    have h1 : ((∑ q ∈ S_lo2, q : ℕ) : ℝ) ≤ (S_lo2.card : ℝ) * X2 := by
      rw [Nat.cast_sum]
      calc ∑ q ∈ S_lo2, (q : ℝ)
          ≤ ∑ _q ∈ S_lo2, X2 := Finset.sum_le_sum fun q hq => (Finset.mem_filter.1 hq).2
        _ = (S_lo2.card : ℝ) * X2 := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_lo2 : (S_lo2.card : ℝ) ≤ 2 * X2 := by
      have := card_filter_le_of_le (2 ^ n - 1).primeFactors X2 (by linarith)
      linarith only [this, hX2_gt4]
    have h2 : ((∑ q ∈ S_lo2, q : ℕ) : ℝ) ≤ 2 * X2 ^ 2 := by
      have hX2_pos : 0 < X2 := by linarith only [hX2_gt4]
      nlinarith only [h1, hcard_lo2, hX2_pos]
    have hX2sq : 2 * X2 ^ 2 = (2 * (1 / Real.log (n : ℝ))) * ((n : ℝ) / Real.log (n : ℝ)) := by
      unfold X2
      rw [div_pow, Real.sq_sqrt (le_of_lt hn_pos)]
      field_simp [ne_of_gt hlogn_pos]
    have h3 : (2 * (1 / Real.log (n : ℝ))) * ((n : ℝ) / Real.log (n : ℝ)) ≤
        (ε / 4) * ((n : ℝ) / Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hinv1]) (by positivity)
    have h4 : (ε / 4) * ((n : ℝ) / Real.log (n : ℝ)) =
        (ε / 4) * (n : ℝ) / Real.log (n : ℝ) := by ring
    linarith only [h2, hX2sq, h3, h4]
  have hcf_n_le : ((ArithmeticFunction.cardFactors n : ℕ) : ℝ) ≤
      (ε / 4) * (n : ℝ) / Real.log (n : ℝ) := by
    have h1 := cardFactors_le_log_div_log_two hn1
    have h2 : (Real.log (n : ℝ)) ^ 2 / (n : ℝ) < ε * Real.log 2 / 8 :=
      lt_of_lt_of_le hlogsqn (min_le_left _ _)
    have h3 : Real.log (n : ℝ) / Real.log 2 =
        ((Real.log (n : ℝ)) ^ 2 / (n : ℝ) / Real.log 2) * ((n : ℝ) / Real.log (n : ℝ)) := by
      field_simp [ne_of_gt hn_pos, ne_of_gt hlogn_pos, ne_of_gt hlog2_pos]
    have h4 : (Real.log (n : ℝ)) ^ 2 / (n : ℝ) / Real.log 2 ≤ ε / 4 := by
      rw [div_le_iff₀ hlog2_pos]
      have hprod_pos : 0 < ε * Real.log 2 := mul_pos hε hlog2_pos
      linarith only [h2, hprod_pos]
    have h5 := mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) by positivity)
    have h6 : (ε / 4) * ((n : ℝ) / Real.log (n : ℝ)) =
        (ε / 4) * (n : ℝ) / Real.log (n : ℝ) := by ring
    linarith only [h1, h3, h5, h6]
  have hcast_split : ((ArithmeticFunction.cardFactors (2 ^ n - 1) : ℕ) : ℝ) =
      ((∑ q ∈ S_lo2, (2 ^ n - 1).factorization q : ℕ) : ℝ) +
      ((∑ q ∈ S_hi2, (2 ^ n - 1).factorization q : ℕ) : ℝ) := by
    exact_mod_cast hsplit2
  have hcast_lo2 : ((∑ q ∈ S_lo2, (2 ^ n - 1).factorization q : ℕ) : ℝ) ≤
      ((∑ q ∈ S_lo2, q : ℕ) : ℝ) + ((ArithmeticFunction.cardFactors n : ℕ) : ℝ) := by
    exact_mod_cast hlo2_nat
  have halg : (ε / 4) * (n : ℝ) / Real.log (n : ℝ) + (ε / 4) * (n : ℝ) / Real.log (n : ℝ) +
      (2 * Real.log 2 + ε / 2) * (n : ℝ) / Real.log (n : ℝ) =
      (2 * Real.log 2 + ε) * (n : ℝ) / Real.log (n : ℝ) := by ring
  linarith only [hcast_split, hcast_lo2, hsum_q_le, hcf_n_le, hhi2_bound, halg]

private theorem part3 :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      ((2 ^ n - 1).divisors.card : ℝ) ≤
        (2 : ℝ) ^ ((Real.log 2 + ε) * (n : ℝ) / Real.log n) ∧
      ((2 ^ n - 1).primeFactors.card : ℝ) ≤
        (Real.log 2 + ε) * (n : ℝ) / Real.log n ∧
      ((ArithmeticFunction.cardFactors (2 ^ n - 1) : ℕ) : ℝ) ≤
        (2 * Real.log 2 + ε) * (n : ℝ) / Real.log n := by
  intro ε hε
  filter_upwards [part3_divisors hε, part3_primeFactors hε, part3_cardFactors hε] with n h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-! ### Part 4: Infinite sequence of composite exponents `n = 6^k` (`k ≥ 2`) -/

private theorem not_prime_six_pow {k : ℕ} (hk : 2 ≤ k) : ¬ (6 ^ k).Prime := by
  intro hp
  have hdvd : 6 ∣ 6 ^ k := dvd_pow_self 6 (by omega)
  rcases (Nat.dvd_prime hp).1 hdvd with h1 | h2
  · omega
  · have hlt : 6 < 6 ^ k := by
      calc 6 = 6 ^ 1 := (pow_one 6).symm
        _ < 6 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
    omega

private theorem exists_primitive_prime_2_3 {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hne : ¬ (i = 1 ∧ j = 1)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ (2 ^ i * 3 ^ j) - 1 ∧
      orderOf (2 : ZMod q) = 2 ^ i * 3 ^ j := by
  set t : ℕ := 2 ^ (i - 1) * 3 ^ (j - 1) with ht_def
  have ht2 : 2 ≤ t := by
    rw [ht_def]
    by_cases hi1 : i = 1
    · have hj2 : 2 ≤ j := by omega
      have h3 : 3 ≤ 3 ^ (j - 1) := by
        calc 3 = 3 ^ 1 := (pow_one 3).symm
          _ ≤ 3 ^ (j - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 1 ≤ 2 ^ (i - 1) := Nat.one_le_pow _ 2 (by decide)
      nlinarith
    · have hi2 : 2 ≤ i := by omega
      have h2 : 2 ≤ 2 ^ (i - 1) := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 1 ≤ 3 ^ (j - 1) := Nat.one_le_pow _ 3 (by decide)
      nlinarith
  set x : ℕ := 2 ^ t with hx_def
  have hx4 : 4 ≤ x := by
    rw [hx_def]
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht2
  set M : ℕ := x ^ 2 - x + 1 with hM_def
  have hM13 : 13 ≤ M := by
    rw [hM_def]
    have : x + 12 ≤ x ^ 2 := by nlinarith
    omega
  have h6t : 2 ^ i * 3 ^ j = 6 * t := by
    rw [ht_def]
    have h2 : 2 ^ i = 2 * 2 ^ (i - 1) := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ, mul_comm]
    have h3 : 3 ^ j = 3 * 3 ^ (j - 1) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ, mul_comm]
    rw [h2, h3]
    ring
  have hM_dvd_cube : M ∣ x ^ 3 + 1 := by
    refine ⟨x + 1, ?_⟩
    rw [hM_def]
    zify [(by nlinarith : x ≤ x ^ 2)]
    ring
  have hcube_dvd : x ^ 3 + 1 ∣ 2 ^ (2 ^ i * 3 ^ j) - 1 := by
    have hpow6 : 2 ^ (2 ^ i * 3 ^ j) = (x ^ 3) ^ 2 := by
      rw [h6t, hx_def, ← pow_mul, ← pow_mul]
      congr 1; ring
    rw [hpow6]
    refine ⟨x ^ 3 - 1, ?_⟩
    have hx3 : 1 ≤ x ^ 3 := Nat.one_le_pow 3 x (by omega)
    have hx6 : 1 ≤ (x ^ 3) ^ 2 := Nat.one_le_pow 2 (x ^ 3) hx3
    zify [hx3, hx6]
    ring
  have hM_dvd : M ∣ 2 ^ (2 ^ i * 3 ^ j) - 1 := dvd_trans hM_dvd_cube hcube_dvd
  have hnot9 : ¬ (9 ∣ M) := by
    intro h9
    have hx_le : x ≤ x ^ 2 := by nlinarith
    have h9z : (9 : ℤ) ∣ ((x : ℤ) ^ 2 - x + 1) := by
      have : ((M : ℕ) : ℤ) = (x : ℤ) ^ 2 - x + 1 := by
        rw [hM_def]; zify [hx_le]
      rw [← this]
      exact_mod_cast h9
    rcases h9z with ⟨c, hc⟩
    have hrem := Int.mul_ediv_add_emod (x : ℤ) 9
    set q9 : ℤ := (x : ℤ) / 9
    set r : ℤ := (x : ℤ) % 9
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by decide)
    have hr9 : r < 9 := Int.emod_lt_of_pos _ (by decide)
    have hr_dvd : (9 : ℤ) ∣ r ^ 2 - r + 1 := by
      have hdiff : (x : ℤ) ^ 2 - x + 1 - (r ^ 2 - r + 1) =
          9 * q9 * (9 * q9 + 2 * r - 1) := by
        have hx_eq : (x : ℤ) = r + 9 * q9 := by linarith
        rw [hx_eq]; ring
      refine ⟨c - q9 * (9 * q9 + 2 * r - 1), ?_⟩
      linarith
    interval_cases r <;> omega
  set g := Nat.gcd 3 M
  have hg_le : g ≤ 3 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left 3 M)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left M (by decide)
  set N' := M / g
  have hN'_gt1 : 1 < N' := by
    have hmul : g * N' = M := Nat.mul_div_cancel' (Nat.gcd_dvd_right 3 M)
    nlinarith
  have h3_ndvd_N' : ¬ (3 ∣ N') := by
    intro h3
    by_cases h3M : 3 ∣ M
    · have hg3 : g = 3 := Nat.gcd_eq_left h3M
      have h9 : 9 ∣ M := by
        have hmul : 3 * N' = M := by
          rw [← hg3]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_right 3 M)
        rcases h3 with ⟨u, hu⟩
        exact ⟨u, by omega⟩
      exact hnot9 h9
    · have hg1 : g = 1 := by
        rcases (Nat.dvd_prime Nat.prime_three).1 (Nat.gcd_dvd_left 3 M) with h1 | h3'
        · exact h1
        · exact absurd (h3' ▸ Nat.gcd_dvd_right 3 M) h3M
      have hM_eq : N' = M := by simp [N', hg1]
      exact h3M (hM_eq ▸ h3)
  obtain ⟨q, hq, hqN'⟩ := Nat.exists_prime_and_dvd hN'_gt1.ne'
  have hqM : q ∣ M := dvd_trans hqN' (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right 3 M))
  have hq_dvd : q ∣ 2 ^ (2 ^ i * 3 ^ j) - 1 := dvd_trans hqM hM_dvd
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact two_not_dvd_mersenne (by rw [h6t]; omega) hq_dvd
  have hq3 : q ≠ 3 := by
    rintro rfl
    exact h3_ndvd_N' hqN'
  refine ⟨q, hq, hq_dvd, ?_⟩
  have _ : Fact q.Prime := ⟨hq⟩
  have hpow1 : (2 : ZMod q) ^ (2 ^ i * 3 ^ j) = 1 := by
    have h0 := (ZMod.natCast_eq_zero_iff _ q).2 hq_dvd
    rw [Nat.cast_sub (Nat.one_le_pow _ 2 (by decide))] at h0
    push_cast at h0
    exact sub_eq_zero.1 h0
  set d := orderOf (2 : ZMod q)
  have hd_dvd : d ∣ 2 ^ i * 3 ^ j := orderOf_dvd_of_pow_eq_one hpow1
  have hM_mod : ((x : ZMod q) ^ 2 - (x : ZMod q) + 1) = 0 := by
    have h0 := (ZMod.natCast_eq_zero_iff M q).2 hqM
    have hx_le : x ≤ x ^ 2 := by nlinarith
    rw [hM_def, Nat.cast_add, Nat.cast_sub hx_le, Nat.cast_pow, Nat.cast_one] at h0
    exact h0
  have hcube_mod : (x : ZMod q) ^ 3 = -1 := by
    have : (x : ZMod q) ^ 3 + 1 = ((x : ZMod q) + 1) * ((x : ZMod q) ^ 2 - (x : ZMod q) + 1) := by
      ring
    rw [hM_mod, mul_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  by_contra hne_d
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by positivity)
  have hdiv_or : d ∣ 3 * t ∨ d ∣ 2 * t := by
    rcases hd_dvd with ⟨c, hc⟩
    have hc1 : 1 < c := by
      by_contra hle
      have hc_eq : c = 1 := by
        have hc_pos : 0 < c := by
          by_contra hc0
          have : c = 0 := by omega
          subst this; simp at hc
        omega
      subst hc_eq; rw [mul_one] at hc; exact hne_d hc.symm
    obtain ⟨r, hr, hrc⟩ := Nat.exists_prime_and_dvd hc1.ne'
    have hr_dvd : r ∣ 2 ^ i * 3 ^ j := dvd_trans hrc ⟨d, by rw [hc, mul_comm]⟩
    rcases hr.dvd_mul.1 hr_dvd with hr2 | hr3
    · have hr_eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow hr2)
      subst hr_eq
      rcases hrc with ⟨u, rfl⟩
      left
      refine ⟨u, ?_⟩
      have : 2 * (3 * t) = 2 * (d * u) := by
        calc 2 * (3 * t) = 6 * t := by ring
          _ = 2 ^ i * 3 ^ j := h6t.symm
          _ = d * (2 * u) := hc
          _ = 2 * (d * u) := by ring
      omega
    · have hr_eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 (hr.dvd_of_dvd_pow hr3)
      subst hr_eq
      rcases hrc with ⟨u, rfl⟩
      right
      refine ⟨u, ?_⟩
      have : 3 * (2 * t) = 3 * (d * u) := by
        calc 3 * (2 * t) = 6 * t := by ring
          _ = 2 ^ i * 3 ^ j := h6t.symm
          _ = d * (3 * u) := hc
          _ = 3 * (d * u) := by ring
      omega
  rcases hdiv_or with h3t | h2t
  · have h1 : (2 : ZMod q) ^ (3 * t) = 1 := orderOf_dvd_iff_pow_eq_one.1 h3t
    have hx3 : (x : ZMod q) ^ 3 = 1 := by
      unfold x
      push_cast
      rw [← pow_mul, mul_comm t 3]
      exact h1
    rw [hcube_mod] at hx3
    have h2z : (2 : ZMod q) = 0 := by linear_combination -hx3
    have h2dvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).1 (by simpa using h2z)
    exact hq2 ((Nat.dvd_prime Nat.prime_two).1 h2dvd |>.resolve_left hq.ne_one)
  · have h1 : (2 : ZMod q) ^ (2 * t) = 1 := orderOf_dvd_iff_pow_eq_one.1 h2t
    have hx2 : (x : ZMod q) ^ 2 = 1 := by
      unfold x
      push_cast
      rw [← pow_mul, mul_comm t 2]
      exact h1
    have hfac : ((x : ZMod q) - 1) * ((x : ZMod q) + 1) = 0 := by linear_combination hx2
    rcases mul_eq_zero.1 hfac with hxm | hxp
    · have hx1 : (x : ZMod q) = 1 := sub_eq_zero.1 hxm
      rw [hx1] at hM_mod
      have h1z : ((1 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination hM_mod
      exact hq.ne_one (Nat.dvd_one.1 ((ZMod.natCast_eq_zero_iff 1 q).1 h1z))
    · have hx1 : (x : ZMod q) = -1 := eq_neg_of_add_eq_zero_left hxp
      rw [hx1] at hM_mod
      have h3z : ((3 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination hM_mod
      have h3dvd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).1 h3z
      exact hq3 ((Nat.dvd_prime Nat.prime_three).1 h3dvd |>.resolve_left hq.ne_one)

private theorem pow2_mul_pow3_inj {a1 b1 a2 b2 : ℕ}
    (h : 2 ^ a1 * 3 ^ b1 = 2 ^ a2 * 3 ^ b2) : a1 = a2 ∧ b1 = b2 := by
  have h2 : (2 ^ a1 * 3 ^ b1).factorization 2 = (2 ^ a2 * 3 ^ b2).factorization 2 := by rw [h]
  have h3 : (2 ^ a1 * 3 ^ b1).factorization 3 = (2 ^ a2 * 3 ^ b2).factorization 3 := by rw [h]
  rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)),
    Nat.factorization_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide))] at h2 h3
  simp only [Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
    Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (2 : ℕ) ≠ 3),
    Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 2), add_zero, zero_add] at h2 h3
  exact ⟨h2, h3⟩

private theorem part4 :
    ∀ k : ℕ, 2 ≤ k →
      ¬ (6 ^ k).Prime ∧
      k ^ 2 - 1 ≤ (2 ^ (6 ^ k) - 1).primeFactors.card ∧
      2 ^ (k ^ 2 - 1) ≤ (2 ^ (6 ^ k) - 1).divisors.card := by
  intro k hk
  have hpf : k ^ 2 - 1 ≤ (2 ^ (6 ^ k) - 1).primeFactors.card := by
    classical
    set I : Finset (ℕ × ℕ) := ((Finset.Icc 1 k) ×ˢ (Finset.Icc 1 k)).erase (1, 1)
    have hIcard : I.card = k ^ 2 - 1 := by
      have hmem : (1, 1) ∈ (Finset.Icc 1 k) ×ˢ (Finset.Icc 1 k) := by
        simp only [Finset.mem_product, Finset.mem_Icc]
        omega
      rw [Finset.card_erase_of_mem hmem, Finset.card_product, Nat.card_Icc]
      have : k + 1 - 1 = k := by omega
      rw [this, sq]
    have hex : ∀ p ∈ I, ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ (2 ^ p.1 * 3 ^ p.2) - 1 ∧
        orderOf (2 : ZMod q) = 2 ^ p.1 * 3 ^ p.2 := by
      intro p hp
      have hp1 := Finset.mem_erase.1 hp
      have hp2 := Finset.mem_product.1 hp1.2
      have hi := Finset.mem_Icc.1 hp2.1
      have hj := Finset.mem_Icc.1 hp2.2
      have hne : ¬ (p.1 = 1 ∧ p.2 = 1) := by
        intro h
        exact hp1.1 (Prod.ext h.1 h.2)
      exact exists_primitive_prime_2_3 hi.1 hj.1 hne
    let f : ℕ × ℕ → ℕ := fun p => if h : p ∈ I then (hex p h).choose else 0
    have hf_maps : Set.MapsTo f (I : Set (ℕ × ℕ)) ((2 ^ (6 ^ k) - 1).primeFactors : Set ℕ) := by
      intro p hp
      have hpI : p ∈ I := hp
      simp only [Finset.mem_coe, Nat.mem_primeFactors]
      have hspec := (hex p hpI).choose_spec
      have hf_eq : f p = (hex p hpI).choose := dif_pos hpI
      rw [hf_eq]
      have hp2 := Finset.mem_product.1 (Finset.mem_erase.1 hpI).2
      have hi := (Finset.mem_Icc.1 hp2.1).2
      have hj := (Finset.mem_Icc.1 hp2.2).2
      set d : ℕ := 2 ^ p.1 * 3 ^ p.2
      have hdvd_exp : d ∣ 6 ^ k := by
        rw [show (6 : ℕ) ^ k = 2 ^ k * 3 ^ k by rw [show (6 : ℕ) = 2 * 3 by rfl, mul_pow]]
        exact mul_dvd_mul (pow_dvd_pow 2 hi) (pow_dvd_pow 3 hj)
      have hdvd_mers : 2 ^ d - 1 ∣ 2 ^ (6 ^ k) - 1 := by
        rcases hdvd_exp with ⟨m, hm⟩
        conv_rhs => rw [hm, pow_mul]
        set a : ℕ := 2 ^ d
        have ha1 : 1 ≤ a := Nat.one_le_pow d 2 (by decide)
        have hgeom : a ^ m - 1 = (a - 1) * ∑ j ∈ Finset.range m, a ^ j := by
          zify [Nat.one_le_pow m a ha1, ha1]
          rw [mul_comm, geom_sum_mul]
        exact ⟨∑ j ∈ Finset.range m, a ^ j, hgeom⟩
      exact ⟨hspec.1, dvd_trans hspec.2.1 hdvd_mers,
        (two_pow_sub_one_pos (Nat.one_le_pow k 6 (by decide))).ne'⟩
    have hf_inj : Set.InjOn f (I : Set (ℕ × ℕ)) := by
      intro p1 hp1 p2 hp2 hfeq
      have hp1I : p1 ∈ I := hp1
      have hp2I : p2 ∈ I := hp2
      have h1 := (hex p1 hp1I).choose_spec
      have h2 := (hex p2 hp2I).choose_spec
      have hqeq : (hex p1 hp1I).choose = (hex p2 hp2I).choose := by
        have h1' : f p1 = (hex p1 hp1I).choose := dif_pos hp1I
        have h2' : f p2 = (hex p2 hp2I).choose := dif_pos hp2I
        rw [← h1', ← h2', hfeq]
      have hord_eq : 2 ^ p1.1 * 3 ^ p1.2 = 2 ^ p2.1 * 3 ^ p2.2 := by
        rw [← h1.2.2, ← h2.2.2, hqeq]
      have ⟨h1eq, h2eq⟩ := pow2_mul_pow3_inj hord_eq
      exact Prod.ext h1eq h2eq
    have hcard_le := Finset.card_le_card_of_injOn f hf_maps hf_inj
    rwa [hIcard] at hcard_le
  have hpos : 0 < 2 ^ (6 ^ k) - 1 := two_pow_sub_one_pos (Nat.one_le_pow k 6 (by decide))
  exact ⟨not_prime_six_pow hk, hpf,
    le_trans (Nat.pow_le_pow_right (by decide) hpf) (two_pow_primeFactors_le_divisors hpos.ne')⟩

end OMA.S_mo_484064_c2.Proof

theorem OMA.solution : type_of% @OMA.S_mo_484064_c2.main :=
  ⟨OMA.S_mo_484064_c2.Proof.part1,
   ⟨OMA.S_mo_484064_c2.Proof.part2a, OMA.S_mo_484064_c2.Proof.part2b⟩,
   OMA.S_mo_484064_c2.Proof.part3,
   OMA.S_mo_484064_c2.Proof.part4⟩
