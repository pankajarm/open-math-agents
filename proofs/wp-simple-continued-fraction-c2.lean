import OMAStatements.S_wp_simple_continued_fraction_c2
import Mathlib

namespace OMA_P_khinchinCF

open OMA.S_wp_simple_continued_fraction_c2 Filter Topology

noncomputable def kf (k : ℕ) : ℝ :=
  (1 + 1 / (((k : ℝ) + 1) * ((k : ℝ) + 3))) ^ Real.logb 2 ((k : ℝ) + 1)

theorem kf_pos (k : ℕ) : 0 < kf k := by
  unfold kf
  apply Real.rpow_pos_of_pos
  positivity

theorem log_kf (k : ℕ) : Real.log (kf k) =
    Real.logb 2 ((k : ℝ) + 1) * Real.log (1 + 1 / (((k : ℝ) + 1) * ((k : ℝ) + 3))) := by
  unfold kf
  rw [Real.log_rpow (by positivity)]

theorem logb_nonneg' (k : ℕ) : 0 ≤ Real.logb 2 ((k : ℝ) + 1) :=
  Real.logb_nonneg (by norm_num) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])

theorem log_kf_nonneg (k : ℕ) : 0 ≤ Real.log (kf k) := by
  rw [log_kf]
  apply mul_nonneg (logb_nonneg' k)
  apply Real.log_nonneg
  have : 0 ≤ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 3)) := by positivity
  linarith

theorem log_le_two_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * Real.sqrt y := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hy)
  rw [Real.log_sqrt hy.le] at h1
  linarith

theorem rpow_three_halves {y : ℝ} (hy : 0 < y) : y ^ ((3 : ℝ) / 2) = y * Real.sqrt y := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hy, Real.rpow_one,
    Real.sqrt_eq_rpow]

theorem log_kf_le (k : ℕ) :
    Real.log (kf k) ≤ (2 / Real.log 2) * (((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹ := by
  set y : ℝ := (k : ℝ) + 1 with hydef
  have hy : 0 < y := by positivity
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
  have hss : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy.le
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [log_kf, rpow_three_halves hy]
  have ht : 0 ≤ 1 / (y * ((k : ℝ) + 3)) := by positivity
  have hlog1 : Real.log (1 + 1 / (y * ((k : ℝ) + 3))) ≤ 1 / (y * y) := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (y * ((k : ℝ) + 3)) by linarith)
    have h2 : 1 / (y * ((k : ℝ) + 3)) ≤ 1 / (y * y) := by
      apply one_div_le_one_div_of_le (by positivity)
      apply mul_le_mul_of_nonneg_left _ hy.le
      rw [hydef]; linarith
    linarith
  have hlb : Real.logb 2 y ≤ 2 * Real.sqrt y / Real.log 2 := by
    rw [Real.logb]
    exact div_le_div_of_nonneg_right (log_le_two_sqrt hy) hl2.le
  calc Real.logb 2 y * Real.log (1 + 1 / (y * ((k : ℝ) + 3)))
      ≤ (2 * Real.sqrt y / Real.log 2) * (1 / (y * y)) :=
        mul_le_mul hlb hlog1 (Real.log_nonneg (by linarith)) (by positivity)
    _ = (2 / Real.log 2) * (Real.sqrt y / (y * y)) := by ring
    _ = (2 / Real.log 2) * (y * Real.sqrt y)⁻¹ := by
        congr 1
        rw [inv_eq_one_div, div_eq_div_iff (by positivity) (by positivity)]
        have e : Real.sqrt y * (y * Real.sqrt y) = y * (Real.sqrt y * Real.sqrt y) := by ring
        rw [e, hss]
        ring

theorem summable_log_kf : Summable fun k => Real.log (kf k) := by
  have h0 : Summable fun n : ℕ => ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ :=
    Real.summable_nat_rpow_inv.2 (by norm_num)
  have h1 : Summable fun n : ℕ => (((n : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹ := by
    have := (summable_nat_add_iff 1).2 h0
    simpa [Nat.cast_add, Nat.cast_one] using this
  exact Summable.of_nonneg_of_le log_kf_nonneg log_kf_le (h1.mul_left _)

theorem khinchin_eq : khinchin = Real.exp (∑' k, Real.log (kf k)) := by
  rw [Real.rexp_tsum_eq_tprod kf_pos summable_log_kf]
  rfl

theorem nat_le_logb (m r : ℕ) (h : 2 ^ m ≤ r) : (m : ℝ) ≤ Real.logb 2 r := by
  have hr : (0 : ℝ) < r := by
    have : 0 < r := lt_of_lt_of_le (Nat.pow_pos (by norm_num : 0 < 2)) h
    exact_mod_cast this
  rw [Real.le_logb_iff_rpow_le (by norm_num) hr, Real.rpow_natCast]
  exact_mod_cast h

noncomputable def cl (r : ℕ) : ℝ :=
  if r < 2 then 0 else if r < 4 then 1 else if r < 8 then 2 else if r < 16 then 3 else
    if r < 32 then 4 else if r < 64 then 5 else 6

theorem cl_le (r : ℕ) (hr : 1 ≤ r) : cl r ≤ Real.logb 2 r := by
  unfold cl
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hr)
  · simpa using nat_le_logb 1 r (by omega)
  · simpa using nat_le_logb 2 r (by omega)
  · simpa using nat_le_logb 3 r (by omega)
  · simpa using nat_le_logb 4 r (by omega)
  · simpa using nat_le_logb 5 r (by omega)
  · simpa using nat_le_logb 6 r (by omega)

theorem cl_nonneg (r : ℕ) : 0 ≤ cl r := by
  unfold cl
  split_ifs <;> norm_num

theorem log_kf_ge (k : ℕ) : cl (k + 1) / ((k : ℝ) + 2) ^ 2 ≤ Real.log (kf k) := by
  rw [log_kf]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlow : 1 / ((k : ℝ) + 2) ^ 2 ≤ Real.log (1 + 1 / (((k : ℝ) + 1) * ((k : ℝ) + 3))) := by
    have := Real.one_sub_inv_le_log_of_pos
      (show 0 < 1 + 1 / (((k : ℝ) + 1) * ((k : ℝ) + 3)) by positivity)
    have e : 1 - (1 + 1 / (((k : ℝ) + 1) * ((k : ℝ) + 3)))⁻¹ = 1 / ((k : ℝ) + 2) ^ 2 := by
      field_simp
      ring
    linarith
  have hc : cl (k + 1) ≤ Real.logb 2 ((k : ℝ) + 1) := by
    have := cl_le (k + 1) (by omega)
    simpa using this
  calc cl (k + 1) / ((k : ℝ) + 2) ^ 2 = cl (k + 1) * (1 / ((k : ℝ) + 2) ^ 2) := by ring
    _ ≤ Real.logb 2 ((k : ℝ) + 1) * Real.log (1 + 1 / (((k : ℝ) + 1) * ((k : ℝ) + 3))) :=
        mul_le_mul hc hlow (by positivity) (logb_nonneg' k)

theorem finite_sum_bound :
    (0.6931471808 : ℝ) < ∑ k ∈ Finset.range 63, cl (k + 1) / ((k : ℝ) + 2) ^ 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cl]
  norm_num

theorem two_lt_khinchin : 2 < khinchin := by
  rw [khinchin_eq]
  have hS : ∑ k ∈ Finset.range 63, Real.log (kf k) ≤ ∑' k, Real.log (kf k) :=
    summable_log_kf.sum_le_tsum _ (fun k _ => log_kf_nonneg k)
  have hF : ∑ k ∈ Finset.range 63, cl (k + 1) / ((k : ℝ) + 2) ^ 2 ≤
      ∑ k ∈ Finset.range 63, Real.log (kf k) :=
    Finset.sum_le_sum (fun k _ => log_kf_ge k)
  have h2 := Real.log_two_lt_d9
  have : Real.log 2 < ∑' k, Real.log (kf k) := by
    linarith [finite_sum_bound]
  calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    _ < _ := Real.exp_lt_exp.2 this

theorem cfTerm_nonneg (x : ℝ) (n : ℕ) : 0 ≤ cfTerm x n := by
  unfold cfTerm
  cases h : (GenContFract.of x).partDens.get? n with
  | none => simp
  | some b => simpa using (zero_le_one.trans (GenContFract.of_one_le_get?_partDen h))

theorem cfTerm_one_le {x : ℝ} (hx : Irrational x) (n : ℕ) : 1 ≤ cfTerm x n := by
  unfold cfTerm
  cases h : (GenContFract.of x).partDens.get? n with
  | none =>
    exfalso
    apply hx
    obtain ⟨q, hq⟩ := (GenContFract.terminates_iff_rat x).1
      ⟨n, GenContFract.terminatedAt_iff_partDen_none.2 h⟩
    exact ⟨q, hq.symm⟩
  | some b => simpa using GenContFract.of_one_le_get?_partDen h

theorem prod_nonneg' (x : ℝ) (n : ℕ) : 0 ≤ ∏ i ∈ Finset.range n, cfTerm x i :=
  Finset.prod_nonneg (fun i _ => cfTerm_nonneg x i)

theorem not_mean_of_le_two {x : ℝ} (hx : ∀ᶠ n in atTop, cfTerm x n ≤ 2) :
    ¬ HasKhinchinMean x := by
  intro hK
  obtain ⟨N, hN⟩ := eventually_atTop.1 hx
  set M : ℝ := max 1 (∏ i ∈ Finset.range N, cfTerm x i) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hprod : ∀ n ≥ N, ∏ i ∈ Finset.range n, cfTerm x i ≤ M * 2 ^ n := by
    intro n hn
    rw [← Finset.prod_range_mul_prod_Ico _ hn]
    have h1 : ∏ i ∈ Finset.Ico N n, cfTerm x i ≤ 2 ^ n := by
      calc ∏ i ∈ Finset.Ico N n, cfTerm x i ≤ ∏ _i ∈ Finset.Ico N n, (2 : ℝ) :=
            Finset.prod_le_prod (fun i _ => cfTerm_nonneg x i)
              (fun i hi => hN i (Finset.mem_Ico.1 hi).1)
        _ = 2 ^ (n - N) := by simp
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.sub_le n N)
    exact mul_le_mul (le_max_right _ _) h1
      (Finset.prod_nonneg (fun i _ => cfTerm_nonneg x i)) (by linarith)
  have hlim : Tendsto (fun n : ℕ => M ^ (1 / (n : ℝ)) * 2) atTop (𝓝 2) := by
    have h1 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ => M ^ (1 / (n : ℝ))) atTop (𝓝 (M ^ (0 : ℝ))) :=
      ((Real.continuousAt_const_rpow (by linarith : M ≠ 0)).tendsto).comp h1
    rw [Real.rpow_zero] at h2
    simpa using h2.mul_const 2
  have hle : ∀ᶠ n : ℕ in atTop,
      (∏ i ∈ Finset.range n, cfTerm x i) ^ (1 / (n : ℝ)) ≤ M ^ (1 / (n : ℝ)) * 2 := by
    refine eventually_atTop.2 ⟨max N 1, fun n hn => ?_⟩
    have hnN : N ≤ n := le_of_max_le_left hn
    have hn0 : n ≠ 0 := by have := le_of_max_le_right hn; omega
    calc (∏ i ∈ Finset.range n, cfTerm x i) ^ (1 / (n : ℝ))
        ≤ (M * 2 ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (prod_nonneg' x n) (hprod n hnN) (by positivity)
      _ = M ^ (1 / (n : ℝ)) * ((2 : ℝ) ^ n) ^ (1 / (n : ℝ)) :=
          Real.mul_rpow (by linarith) (by positivity)
      _ = M ^ (1 / (n : ℝ)) * 2 := by
          rw [one_div, Real.pow_rpow_inv_natCast (by norm_num) hn0]
  have := le_of_tendsto_of_tendsto hK hlim hle
  linarith [two_lt_khinchin]

theorem not_mean_of_tendsto {x : ℝ} (hx : Irrational x)
    (ht : Tendsto (cfTerm x) atTop atTop) : ¬ HasKhinchinMean x := by
  intro hK
  set B : ℝ := khinchin + 1 with hBdef
  have hB : 1 ≤ B := by linarith [two_lt_khinchin]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually_ge_atTop B)
  have hprod : ∀ n ≥ N, B ^ (n - N) ≤ ∏ i ∈ Finset.range n, cfTerm x i := by
    intro n hn
    rw [← Finset.prod_range_mul_prod_Ico _ hn]
    have h1 : 1 ≤ ∏ i ∈ Finset.range N, cfTerm x i := by
      have := Finset.prod_le_prod (s := Finset.range N) (f := fun _ => (1 : ℝ))
        (fun i _ => zero_le_one) (fun i _ => cfTerm_one_le hx i)
      simpa using this
    have h2 : B ^ (n - N) ≤ ∏ i ∈ Finset.Ico N n, cfTerm x i := by
      have := Finset.prod_le_prod (s := Finset.Ico N n) (f := fun _ => B)
        (fun i _ => by linarith) (fun i hi => hN i (Finset.mem_Ico.1 hi).1)
      simpa using this
    have h3 : 0 ≤ ∏ i ∈ Finset.Ico N n, cfTerm x i :=
      Finset.prod_nonneg (fun i _ => cfTerm_nonneg x i)
    calc B ^ (n - N) ≤ ∏ i ∈ Finset.Ico N n, cfTerm x i := h2
      _ ≤ _ := le_mul_of_one_le_left h3 h1
  have hlim : Tendsto (fun n : ℕ => B ^ (1 - (N : ℝ) / n)) atTop (𝓝 B) := by
    have h1 : Tendsto (fun n : ℕ => 1 - (N : ℝ) / n) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (N : ℝ))
    rw [sub_zero] at h1
    have h2 := ((Real.continuousAt_const_rpow (by linarith : B ≠ 0)).tendsto).comp h1
    rw [Real.rpow_one] at h2
    exact h2
  have hle : ∀ᶠ n : ℕ in atTop,
      B ^ (1 - (N : ℝ) / n) ≤ (∏ i ∈ Finset.range n, cfTerm x i) ^ (1 / (n : ℝ)) := by
    refine eventually_atTop.2 ⟨max N 1, fun n hn => ?_⟩
    have hnN : N ≤ n := le_of_max_le_left hn
    have hn0 : (n : ℝ) ≠ 0 := by
      have := le_of_max_le_right hn
      have : (1 : ℝ) ≤ n := by exact_mod_cast this
      linarith
    have e : 1 - (N : ℝ) / n = ((n - N : ℕ) : ℝ) * (1 / (n : ℝ)) := by
      rw [Nat.cast_sub hnN]
      field_simp
    calc B ^ (1 - (N : ℝ) / n) = (B ^ (n - N)) ^ (1 / (n : ℝ)) := by
          rw [e, Real.rpow_mul (by linarith), Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (hprod n hnN) (by positivity)
  have := le_of_tendsto_of_tendsto hlim hK hle
  linarith

end OMA_P_khinchinCF

theorem OMA.solution : type_of% @OMA.S_wp_simple_continued_fraction_c2.main := by
  refine ⟨OMA_P_khinchinCF.two_lt_khinchin, ?_⟩
  intro x hx h
  rcases h with h | h
  · exact OMA_P_khinchinCF.not_mean_of_le_two h
  · exact OMA_P_khinchinCF.not_mean_of_tendsto hx h
