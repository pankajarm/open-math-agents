import OMAStatements.S_mo_151489_c2
import Mathlib

open Set Filter Topology MeasureTheory

namespace PrimeGen

open OMA.S_mo_151489_c2

theorem chi_prime {n : ℕ} (h : n.Prime) : chi n = 1 := by simp [chi, h]
theorem chi_not {n : ℕ} (h : ¬ n.Prime) : chi n = 0 := by simp [chi, h]
theorem chi_nonneg (n : ℕ) : 0 ≤ chi n := by unfold chi; split_ifs <;> norm_num
theorem chi_le (n : ℕ) : chi n ≤ 1 := by unfold chi; split_ifs <;> norm_num

theorem sum_chi (n : ℕ) : ∑ i ∈ Finset.range (n + 1), chi i = (Nat.primeCounting n : ℝ) := by
  classical
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by unfold chi; split_ifs <;> rfl

theorem pi_succ (n : ℕ) : (Nat.primeCounting (n + 1) : ℝ) = Nat.primeCounting n + chi (n + 1) := by
  rw [← sum_chi, ← sum_chi, Finset.sum_range_succ]

theorem pi_le (n : ℕ) : (Nat.primeCounting n : ℝ) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pi_succ]; push_cast; linarith [chi_le (n + 1)]

theorem summ {x : ℝ} (hx : |x| < 1) : Summable fun n : ℕ => chi n * x ^ n := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg x) hx) fun n => ?_
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (chi_nonneg n)]
  exact mul_le_of_le_one_left (by positivity) (chi_le n)

theorem summ_iff (x : ℝ) : (Summable fun n : ℕ => chi n * x ^ n) ↔ |x| < 1 := by
  refine ⟨fun h => ?_, summ⟩
  by_contra hx
  push Not at hx
  have h1 := h.tendsto_atTop_zero.norm
  rw [norm_zero] at h1
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds (one_pos)))
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes N
  have := hN p hp
  rw [chi_prime hpp, one_mul, norm_pow, Real.norm_eq_abs] at this
  exact absurd (one_le_pow₀ hx) (not_le.2 this)

theorem summ_pi {x : ℝ} (hx : |x| < 1) :
    Summable fun n : ℕ => (Nat.primeCounting n : ℝ) * x ^ n := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one (r := |x|) (by simpa using hx)).summable
  refine Summable.of_norm_bounded h fun n => ?_
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (pi_le n) (by positivity)

theorem hasSum_pi {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => (Nat.primeCounting n : ℝ) * x ^ n) (f x / (1 - x)) := by
  have hs := summ_pi hx
  have h1 := hs.tsum_eq_zero_add
  have h2 := (summ hx).tsum_eq_zero_add
  have hs' := (summable_nat_add_iff 1).2 (summ hx)
  have e : ∀ n : ℕ, (Nat.primeCounting (n + 1) : ℝ) * x ^ (n + 1) =
      x * ((Nat.primeCounting n : ℝ) * x ^ n) + chi (n + 1) * x ^ (n + 1) := fun n => by
    rw [pi_succ]; ring
  simp_rw [e] at h1
  rw [(hs.mul_left x).tsum_add hs', tsum_mul_left] at h1
  have hx1 : 1 - x ≠ 0 := by have := (abs_lt.1 hx).2; linarith
  have : f x / (1 - x) = ∑' n : ℕ, (Nat.primeCounting n : ℝ) * x ^ n := by
    rw [div_eq_iff hx1]
    have h0 : chi 0 = 0 := chi_not Nat.not_prime_zero
    have hf : f x = ∑' n : ℕ, chi (n + 1) * x ^ (n + 1) := by
      rw [f, h2, h0]; ring
    rw [hf]
    simp only [Nat.primeCounting_zero, Nat.cast_zero, zero_mul, zero_add] at h1
    linarith
  rw [this]
  exact hs.hasSum

theorem lucia {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    ∫ t in Ioi (1 : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ) * x ^ t = f x / (-Real.log x) := by
  have hl : Real.log x < 0 := Real.log_neg h0 h1
  have hx : |x| < 1 := by rwa [abs_of_pos h0]
  let F : ℕ → ℝ → ℝ := fun n => (Ioi (n : ℝ)).indicator fun t => chi n * x ^ t
  have hpow : ∀ t : ℝ, x ^ t = Real.exp (Real.log x * t) := fun t => Real.rpow_def_of_pos h0 t
  have hint0 : ∀ c : ℝ, IntegrableOn (fun t : ℝ => x ^ t) (Ioi c) := fun c => by
    simp_rw [hpow]; exact integrableOn_exp_mul_Ioi hl c
  have hFint : ∀ n, Integrable (F n) (volume.restrict (Ioi 1)) := fun n => by
    refine Integrable.integrableOn ?_
    exact (integrable_indicator_iff measurableSet_Ioi).2 ((hint0 n).const_mul _)
  have hval : ∀ n, ∫ t in Ioi (1 : ℝ), F n t = chi n * x ^ n / (-Real.log x) := fun n => by
    by_cases hn : n.Prime
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.one_le
      rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.2 (Ioi_subset_Ioi hn1),
        integral_const_mul]
      simp_rw [hpow]
      rw [integral_exp_mul_Ioi hl, ← hpow, Real.rpow_natCast]
      field_simp
    · simp [F, chi_not hn]
  have hnonneg : ∀ n t, 0 ≤ F n t := fun n t =>
    indicator_nonneg (fun t _ => mul_nonneg (chi_nonneg n) (Real.rpow_nonneg h0.le t)) t
  have hsum : Summable fun n => ∫ t in Ioi (1 : ℝ), ‖F n t‖ := by
    have : (fun n => ∫ t in Ioi (1 : ℝ), ‖F n t‖) = fun n => chi n * x ^ n / (-Real.log x) := by
      funext n
      rw [← hval n]
      exact integral_congr_ae (Eventually.of_forall fun t => Real.norm_of_nonneg (hnonneg n t))
    rw [this]
    exact (summ hx).div_const _
  have key := (hasSum_integral_of_summable_integral_norm hFint hsum).tsum_eq
  simp_rw [hval] at key
  rw [tsum_div_const] at key
  rw [show f x = ∑' n : ℕ, chi n * x ^ n from rfl, key]
  have hae : ∀ᵐ t : ℝ ∂(volume.restrict (Ioi 1)), t ∉ range ((↑) : ℕ → ℝ) :=
    ae_restrict_of_ae ((countable_range _).ae_notMem _)
  refine integral_congr_ae ?_
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with t ht ht1
  have ht0 : (0 : ℝ) ≤ t := zero_le_one.trans (le_of_lt ht1)
  rw [tsum_eq_sum (s := Finset.range (⌊t⌋₊ + 1))]
  · rw [← sum_chi, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' : (n : ℝ) ≤ t := (Nat.le_floor_iff ht0).1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
    have : t ∈ Ioi (n : ℝ) := lt_of_le_of_ne hn' fun e => ht ⟨n, e⟩
    simp only [F]
    rw [indicator_of_mem this]
  · intro n hn
    refine indicator_of_notMem (fun h => hn ?_) _
    exact Finset.mem_range.2 (Nat.lt_succ_iff.2 ((Nat.le_floor_iff ht0).2 (le_of_lt h)))

theorem f_atTop : Tendsto f (𝓝[<] 1) atTop := by
  refine tendsto_atTop.2 fun K => ?_
  have hpi : Tendsto (fun n => (Nat.primeCounting n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting
  obtain ⟨N, hN⟩ := (hpi.eventually_gt_atTop K).exists
  have hc : Continuous fun x : ℝ => ∑ i ∈ Finset.range (N + 1), chi i * x ^ i := by fun_prop
  have h1 : ∀ᶠ x in 𝓝[<] (1 : ℝ), K < ∑ i ∈ Finset.range (N + 1), chi i * x ^ i := by
    refine nhdsWithin_le_nhds (hc.continuousAt.eventually (lt_mem_nhds ?_))
    simpa [sum_chi] using hN
  filter_upwards [h1, Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx hx01
  refine hx.le.trans ((summ ?_).sum_le_tsum _ fun i _ => mul_nonneg (chi_nonneg i) (pow_nonneg hx01.1.le i))
  rw [abs_of_pos hx01.1]; exact hx01.2

theorem pi_density {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (Nat.primeCounting n : ℝ) ≤ ε * n + C := by
  have h1 := (Chebyshev.eventually_primeCounting_le one_pos)
  have h2 : ∀ᶠ x : ℝ in atTop, (Real.log 4 + 1) / ε ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (tendsto_natCast_atTop_atTop.eventually (h1.and (h2.and (eventually_gt_atTop (1 : ℝ)))))
  refine ⟨N, by positivity, fun n => ?_⟩
  rcases le_total n N with h | h
  · have : (n : ℝ) ≤ N := by exact_mod_cast h
    have h3 : 0 ≤ ε * n := by positivity
    linarith [pi_le n]
  · obtain ⟨a, b, c⟩ := hN n h
    rw [Nat.floor_natCast] at a
    have hl : 0 < Real.log n := Real.log_pos c
    have : (Real.log 4 + 1) * n / Real.log n ≤ ε * n := by
      rw [div_le_iff₀ hl]
      rw [div_le_iff₀ hε] at b
      nlinarith
    have h3 : (0 : ℝ) ≤ N := by positivity
    linarith

theorem f_bound {x ε C : ℝ} (h0 : 0 < x) (h1 : x < 1)
    (hC : ∀ n : ℕ, (Nat.primeCounting n : ℝ) ≤ ε * n + C) :
    (1 - x) * f x ≤ ε * x + C * (1 - x) := by
  have hx' : |x| < 1 := by rwa [abs_of_pos h0]
  have hy : 1 - x ≠ 0 := by linarith
  have ha : HasSum (fun n : ℕ => (n : ℝ) * x ^ n) (x / (1 - x) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by simpa using hx')
  have hb : HasSum (fun n : ℕ => ε * ((n : ℝ) * x ^ n) + C * x ^ n)
      (ε * (x / (1 - x) ^ 2) + C * (1 - x)⁻¹) :=
    (ha.mul_left ε).add ((hasSum_geometric_of_lt_one h0.le h1).mul_left C)
  have hc : ∀ n : ℕ, (Nat.primeCounting n : ℝ) * x ^ n ≤ ε * ((n : ℝ) * x ^ n) + C * x ^ n :=
    fun n => by
      have := mul_le_mul_of_nonneg_right (hC n) (pow_nonneg h0.le n)
      linarith
  have hle := hasSum_le hc (hasSum_pi hx') hb
  have := mul_le_mul_of_nonneg_left hle (sq_nonneg (1 - x))
  have e1 : (1 - x) ^ 2 * (f x / (1 - x)) = (1 - x) * f x := by field_simp
  have e2 : (1 - x) ^ 2 * (ε * (x / (1 - x) ^ 2) + C * (1 - x)⁻¹) =
      ε * x + C * (1 - x) := by field_simp
  rwa [e1, e2] at this

theorem f_small : Tendsto (fun x => (1 - x) * f x) (𝓝[<] 1) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := pi_density (half_pos hε)
  have hc : ∀ᶠ x in 𝓝[<] (1 : ℝ), C * (1 - x) < ε / 2 := by
    have : ContinuousAt (fun x : ℝ => C * (1 - x)) 1 := by fun_prop
    exact nhdsWithin_le_nhds (this.eventually (gt_mem_nhds (by simpa using half_pos hε)))
  filter_upwards [hc, Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx hx01
  have hx' : |x| < 1 := by rw [abs_of_pos hx01.1]; exact hx01.2
  have hy : 0 < 1 - x := by linarith [hx01.2]
  have hf0 : 0 ≤ f x := tsum_nonneg fun i => mul_nonneg (chi_nonneg i) (pow_nonneg hx01.1.le i)
  have h2 := f_bound hx01.1 hx01.2 hC
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hy.le hf0)]
  nlinarith [hx01.2]

end PrimeGen

theorem OMA.solution : type_of% @OMA.S_mo_151489_c2.main :=
  ⟨PrimeGen.summ_iff, fun _ h => PrimeGen.hasSum_pi h, fun _ h0 h1 => PrimeGen.lucia h0 h1,
    PrimeGen.f_atTop, PrimeGen.f_small⟩
