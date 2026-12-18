import OMAStatements.S_mo_479067
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Analysis.Complex.ExponentialBounds

open scoped BigOperators

namespace OMA.P_mo_479067

/-! ### Part 1: Ramanujan level-ramification bounds -/

private lemma part1 (N : ℕ) (a_f a_ff : ℕ → ℝ)
    (h : ∀ p ∈ N.primeFactors, |a_f p| ≤ 2 ∧ |a_ff p| ≤ 4) :
    |∑ p ∈ N.primeFactors, (a_ff p - (a_f p) ^ 2) / (p : ℝ)| ≤
      8 * ∑ p ∈ N.primeFactors, (1 : ℝ) / (p : ℝ) ∧
    ∑ p ∈ N.primeFactors, (a_f p) ^ 2 / (p : ℝ) ≤
      4 * ∑ p ∈ N.primeFactors, (1 : ℝ) / (p : ℝ) := by
  constructor
  · rw [Finset.mul_sum]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p hp => ?_)
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_primeFactors hp)
    obtain ⟨hf, hff⟩ := h p hp
    have hsq : (a_f p) ^ 2 ≤ 4 := by nlinarith [abs_le.mp hf]
    rw [abs_div, abs_of_pos hp_pos]
    have hnum : |a_ff p - (a_f p) ^ 2| ≤ 8 := by
      calc |a_ff p - (a_f p) ^ 2| ≤ |a_ff p| + |(a_f p) ^ 2| := abs_sub _ _
        _ = |a_ff p| + (a_f p) ^ 2 := by rw [abs_of_nonneg (sq_nonneg (a_f p))]
        _ ≤ 4 + 4 := by linarith
        _ = 8 := by norm_num
    calc |a_ff p - (a_f p) ^ 2| / (p : ℝ) ≤ 8 / (p : ℝ) :=
          div_le_div_of_nonneg_right hnum hp_pos.le
      _ = 8 * (1 / (p : ℝ)) := by ring
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_primeFactors hp)
    obtain ⟨hf, _⟩ := h p hp
    have hsq : (a_f p) ^ 2 ≤ 4 := by nlinarith [abs_le.mp hf]
    calc (a_f p) ^ 2 / (p : ℝ) ≤ 4 / (p : ℝ) :=
          div_le_div_of_nonneg_right hsq hp_pos.le
      _ = 4 * (1 / (p : ℝ)) := by ring

/-! ### Part 2: Extremal prime-divisor rearrangement -/

private lemma nth_prime_zero : Nat.nth Nat.Prime 0 = 2 := by
  have hp0 : (Nat.nth Nat.Prime 0).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime 0
  have hle : Nat.nth Nat.Prime 0 ≤ 2 := by
    have hcnt : Nat.count Nat.Prime 2 = 0 := by decide
    rw [← hcnt]
    exact le_of_eq (Nat.nth_count Nat.prime_two)
  exact le_antisymm hle hp0.two_le

private lemma nth_prime_le_of_strictMono {m : ℕ} (f : Fin m → ℕ)
    (hf_prime : ∀ k, (f k).Prime) (hf_mono : StrictMono f) :
    ∀ k : Fin m, Nat.nth Nat.Prime k.val ≤ f k := by
  intro k
  obtain ⟨k, hk⟩ := k
  induction k with
  | zero =>
    rw [nth_prime_zero]
    exact (hf_prime ⟨0, hk⟩).two_le
  | succ k ih =>
    have hk' : k < m := Nat.lt_of_succ_lt hk
    have hlt : Nat.nth Nat.Prime k < f ⟨k + 1, hk⟩ :=
      lt_of_le_of_lt (ih hk') (hf_mono (Nat.lt_succ_self k))
    have hcount_le : k + 1 ≤ Nat.count Nat.Prime (f ⟨k + 1, hk⟩) := by
      have h0 : Nat.count Nat.Prime (Nat.nth Nat.Prime k) = k :=
        Nat.count_nth_of_infinite Nat.infinite_setOf_prime k
      have h1 : Nat.count Nat.Prime (Nat.nth Nat.Prime k + 1) = k + 1 := by
        rw [Nat.count_succ, if_pos (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime k), h0]
      have h2 := Nat.count_monotone Nat.Prime hlt
      exact le_trans h1.ge h2
    have hnth_le := Nat.nth_monotone Nat.infinite_setOf_prime hcount_le
    rwa [Nat.nth_count (hf_prime ⟨k + 1, hk⟩)] at hnth_le

private lemma part2 (N : ℕ) (hN : 1 ≤ N) :
    (∏ k ∈ Finset.range N.primeFactors.card, Nat.nth Nat.Prime k) ≤ N ∧
    ∑ p ∈ N.primeFactors, (1 : ℝ) / (p : ℝ) ≤
      ∑ k ∈ Finset.range N.primeFactors.card, (1 : ℝ) / (Nat.nth Nat.Prime k : ℝ) := by
  let m := N.primeFactors.card
  let e : Fin m ≃o N.primeFactors := N.primeFactors.orderIsoOfFin rfl
  let f : Fin m → ℕ := fun k => (e k).val
  have hf_prime : ∀ k, (f k).Prime := fun k => Nat.prime_of_mem_primeFactors (e k).2
  have hf_mono : StrictMono f := fun a b hab => e.strictMono hab
  have hle : ∀ k : Fin m, Nat.nth Nat.Prime k.val ≤ f k :=
    nth_prime_le_of_strictMono f hf_prime hf_mono
  constructor
  · have hprod_eq : ∏ p ∈ N.primeFactors, p = ∏ k : Fin m, f k := by
      rw [← Finset.prod_attach N.primeFactors]
      exact (Fintype.prod_equiv e.toEquiv (fun k => (e k).val) (fun x => x.val) (fun _ => rfl)).symm
    have hprod_le : ∏ k ∈ Finset.range m, Nat.nth Nat.Prime k ≤ ∏ p ∈ N.primeFactors, p := by
      rw [hprod_eq, ← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_le_prod' fun k _ => hle k
    exact le_trans hprod_le (Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N))
  · have hsum_eq : ∑ p ∈ N.primeFactors, (1 : ℝ) / (p : ℝ) = ∑ k : Fin m, (1 : ℝ) / (f k : ℝ) := by
      rw [← Finset.sum_attach N.primeFactors]
      exact (Fintype.sum_equiv e.toEquiv (fun k => (1 : ℝ) / ((e k).val : ℝ))
        (fun x => (1 : ℝ) / (x.val : ℝ)) (fun _ => rfl)).symm
    rw [hsum_eq, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_le_sum fun k _ => ?_
    have hpos : (0 : ℝ) < (Nat.nth Nat.Prime k.val : ℝ) :=
      Nat.cast_pos.mpr (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime k.val).pos
    exact one_div_le_one_div_of_le hpos (Nat.cast_le.mpr (hle k))

/-! ### Part 3: Explicit `log log N + 1 / log log N` upper bound for `N ≥ 8` -/

private lemma nth_prime_ge_two_mul_add_one : ∀ k : ℕ, 1 ≤ k → 2 * k + 1 ≤ Nat.nth Nat.Prime k
  | 0, h => by omega
  | 1, _ => by
    have h0 : Nat.nth Nat.Prime 0 = 2 := nth_prime_zero
    have hlt : 2 < Nat.nth Nat.Prime 1 := by
      rw [← h0]
      exact Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)
    omega
  | k + 2, _ => by
    have ih := nth_prime_ge_two_mul_add_one (k + 1) (by omega)
    have hlt : Nat.nth Nat.Prime (k + 1) < Nat.nth Nat.Prime (k + 2) :=
      Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)
    have hodd : Nat.nth Nat.Prime (k + 2) % 2 = 1 := by
      have hp := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime (k + 2)
      have hne2 : Nat.nth Nat.Prime (k + 2) ≠ 2 := by omega
      exact hp.eq_two_or_odd.resolve_left hne2
    omega

private lemma inv_odd_le_half_log_diff (k : ℕ) (hk : 1 ≤ k) :
    (1 : ℝ) / (2 * (k : ℝ) + 1) ≤
      (1 / 2 : ℝ) * (Real.log (2 * (k : ℝ) + 1) - Real.log (2 * (k : ℝ) - 1)) := by
  have h1 : (0 : ℝ) < 2 * (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    linarith
  have h2 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by linarith
  rw [← Real.log_div h2.ne' h1.ne']
  have hle : 1 - (2 * (k : ℝ) - 1) / (2 * (k : ℝ) + 1) ≤
      Real.log ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1)) := by
    have hx : (0 : ℝ) < (2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) := div_pos h2 h1
    have hinv := Real.one_sub_inv_le_log_of_pos hx
    rwa [inv_div] at hinv
  have halg : 1 - (2 * (k : ℝ) - 1) / (2 * (k : ℝ) + 1) = 2 / (2 * (k : ℝ) + 1) := by
    field_simp [h2.ne']
    ring
  rw [halg] at hle
  have h2div : 2 / (2 * (k : ℝ) + 1) = 2 * (1 / (2 * (k : ℝ) + 1)) := by ring
  linarith

private lemma sum_inv_nth_prime_le (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.range m, (1 : ℝ) / (Nat.nth Nat.Prime k : ℝ) ≤
      (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.log (2 * (m : ℝ) - 1) := by
  induction m with
  | zero => omega
  | succ n ih =>
    rcases n with _ | n
    · simp [nth_prime_zero]
      norm_num
    · rw [Finset.sum_range_succ]
      have ihn := ih (by omega)
      have hge : 2 * (n + 1) + 1 ≤ Nat.nth Nat.Prime (n + 1) :=
        nth_prime_ge_two_mul_add_one (n + 1) (by omega)
      have hterm : (1 : ℝ) / (Nat.nth Nat.Prime (n + 1) : ℝ) ≤
          (1 : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast hge
      have hlog := inv_odd_le_half_log_diff (n + 1) (by omega)
      push_cast at ihn hterm hlog ⊢
      have hring : (2 * ((n : ℝ) + 1 + 1) - 1) = 2 * ((n : ℝ) + 1) + 1 := by ring
      rw [hring]
      linarith

private lemma prod_nth_prime_ge_two_mul_three_pow (m : ℕ) (hm : 1 ≤ m) :
    2 * 3 ^ (m - 1) ≤ ∏ k ∈ Finset.range m, Nat.nth Nat.Prime k := by
  induction m with
  | zero => omega
  | succ n ih =>
    rcases n with _ | n
    · simp [nth_prime_zero]
    · rw [Finset.prod_range_succ]
      have ihn := ih (by omega)
      have h3 : 3 ≤ Nat.nth Nat.Prime (n + 1) := by
        have := nth_prime_ge_two_mul_add_one (n + 1) (by omega)
        omega
      calc 2 * 3 ^ (n + 1) = (2 * 3 ^ n) * 3 := by ring
        _ ≤ (∏ k ∈ Finset.range (n + 1), Nat.nth Nat.Prime k) * Nat.nth Nat.Prime (n + 1) :=
          Nat.mul_le_mul ihn h3

private lemma part3 (N : ℕ) (hN : 8 ≤ N) :
    ∑ p ∈ N.primeFactors, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log (N : ℝ)) + 1 / Real.log (Real.log (N : ℝ)) := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨hprod, hsum⟩ := part2 N hN1
  set m := N.primeFactors.card
  have hlogN_gt1 : (1 : ℝ) < Real.log (N : ℝ) := by
    have he : Real.exp 1 < (N : ℝ) := by
      have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have h2 : (8 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
      linarith
    rwa [← Real.exp_lt_exp, Real.exp_log (by positivity)]
  have hloglog_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlogN_gt1
  have hamgm : (2 : ℝ) ≤ Real.log (Real.log (N : ℝ)) + 1 / Real.log (Real.log (N : ℝ)) := by
    set x := Real.log (Real.log (N : ℝ))
    have hsq : 0 ≤ (x - 1) ^ 2 := sq_nonneg (x - 1)
    have hdiv : 0 ≤ (x - 1) ^ 2 / x := div_nonneg hsq hloglog_pos.le
    have heq : (x - 1) ^ 2 / x = x + 1 / x - 2 := by
      field_simp [hloglog_pos.ne']
      ring
    linarith
  by_cases hm6 : m < 6
  · have hle2 : ∑ k ∈ Finset.range m, (1 : ℝ) / (Nat.nth Nat.Prime k : ℝ) ≤ 2 := by
      rcases m with _ | m'
      · norm_num
      · have h1 := sum_inv_nth_prime_le (m' + 1) (by omega)
        have h2m : 2 * ((m' + 1 : ℕ) : ℝ) - 1 ≤ 9 := by
          have : m' + 1 ≤ 5 := by omega
          have : ((m' + 1 : ℕ) : ℝ) ≤ 5 := Nat.cast_le.mpr this
          linarith
        have hlog9 : Real.log (2 * ((m' + 1 : ℕ) : ℝ) - 1) ≤ 3 := by
          have hpos : (0 : ℝ) < 2 * ((m' + 1 : ℕ) : ℝ) - 1 := by
            have : (1 : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
            linarith
          have hle9 : Real.log (2 * ((m' + 1 : ℕ) : ℝ) - 1) ≤ Real.log 9 :=
            Real.log_le_log hpos h2m
          have h9e3 : (9 : ℝ) ≤ Real.exp 3 := by
            have he2 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
            have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
            rw [h3]
            nlinarith [sq_nonneg (Real.exp 1 - 2.7182818283)]
          have hlog9' : Real.log 9 ≤ 3 := by
            rwa [← Real.exp_le_exp, Real.exp_log (by norm_num)]
          linarith
        linarith
    linarith
  · push_neg at hm6
    have hm1 : 1 ≤ m := by omega
    have hN_ge : (2 * 3 ^ (m - 1) : ℕ) ≤ N :=
      le_trans (prod_nth_prime_ge_two_mul_three_pow m hm1) hprod
    have hlogN_ge_m : (m : ℝ) ≤ Real.log (N : ℝ) := by
      have hexp_le : Real.exp (m : ℝ) ≤ (2 * 3 ^ (m - 1) : ℝ) := by
        have he : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
        have hpow : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
          rw [← Real.exp_nat_mul, mul_one]
        rw [hpow]
        have hm_sub : m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
        have hbase : (Real.exp 1) ^ m ≤ (2.7182818286 : ℝ) ^ m :=
          pow_le_pow_left₀ (Real.exp_pos 1).le he m
        have hratio : (2.7182818286 : ℝ) ^ m ≤ 2 * (3 : ℝ) ^ (m - 1) := by
          have hm6' : m = (m - 6) + 6 := (Nat.sub_add_cancel hm6).symm
          rw [hm6', pow_add]
          have h6 : (2.7182818286 : ℝ) ^ 6 ≤ 2 * (3 : ℝ) ^ 5 := by norm_num
          have hrest : (2.7182818286 : ℝ) ^ (m - 6) ≤ (3 : ℝ) ^ (m - 6) :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) (m - 6)
          have hmul := mul_le_mul hrest h6 (by positivity) (by positivity)
          have hexp5 : (3 : ℝ) ^ (m - 6) * (2 * (3 : ℝ) ^ 5) = 2 * (3 : ℝ) ^ ((m - 6) + 6 - 1) := by
            have : (m - 6) + 6 - 1 = (m - 6) + 5 := by omega
            rw [this, pow_add]
            ring
          linarith
        exact le_trans hbase hratio
      have hN_geR : (2 * 3 ^ (m - 1) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
      have hexpN : Real.exp (m : ℝ) ≤ (N : ℝ) := le_trans hexp_le hN_geR
      rwa [← Real.exp_le_exp, Real.exp_log (by positivity)]
    have hloglog_ge : Real.log (m : ℝ) ≤ Real.log (Real.log (N : ℝ)) :=
      Real.log_le_log (by positivity) hlogN_ge_m
    have hsum_le := sum_inv_nth_prime_le m hm1
    have h2m_le : (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.log (2 * (m : ℝ) - 1) ≤ Real.log (m : ℝ) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by
        have : (6 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm6
        linarith
      have hlog_le : Real.log (2 * (m : ℝ) - 1) ≤ Real.log (2 * (m : ℝ)) :=
        Real.log_le_log h2m_pos (by linarith)
      rw [Real.log_mul (by norm_num) hm_pos.ne'] at hlog_le
      have hlog_m : 1 + Real.log 2 ≤ Real.log (m : ℝ) := by
        have h6 : (6 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm6
        have h2e : 2 * Real.exp 1 ≤ (6 : ℝ) := by
          have := Real.exp_one_lt_d9
          linarith
        have hexp : Real.exp (1 + Real.log 2) ≤ (m : ℝ) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
          linarith
        rwa [← Real.exp_le_exp, Real.exp_log hm_pos]
      linarith
    have hinv_pos : 0 < 1 / Real.log (Real.log (N : ℝ)) := by positivity
    linarith

end OMA.P_mo_479067

theorem OMA.solution : type_of% @OMA.S_mo_479067.main :=
  ⟨OMA.P_mo_479067.part1, OMA.P_mo_479067.part2, OMA.P_mo_479067.part3⟩
