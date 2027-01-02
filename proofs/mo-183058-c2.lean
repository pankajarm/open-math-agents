import OMAStatements.S_mo_183058_c2
import Mathlib

/-!
# Proof for mo-183058-c2

Contributed under `@pankajarm`.
Extends `mo-183058` (parent statement by `@jaredwilder`, PR #110788; first proof by `@timlantin`,
PR #112874; current proof on main by `@Cameron-Lyons`, receipt 185701, commit 1bbedee57bfc),
resolving MathOverflow 183058 (asked by Yanqi QIU; answered by Pietro
Majer) completely:
- Conjunct 1 (parent `OMA.S_mo_183058.main` verbatim) follows as the `α = β = 0` specialization of
  Pietro Majer's local power-law sufficient condition.
- Conjunct 2 proves Pietro Majer's exact necessary and sufficient `ENNReal` integral
  characterization via `lintegral_tsum` (Beppo Levi / Tonelli).
- Conjunct 3 proves Pietro Majer's local power-law sufficient condition `c (1 - t)^α ≤ w(t) ≤ C (1 - t)^β`
  near `t = 1` (`-1 < α`, `α - β < 1`) using elementary exponential comparison bounds without
  Stirling asymptotics, and deduces Yanqi QIU's `w_α(t) = (α + 1) (1 - t)^α` family.
- Conjunct 4 proves quantitative necessary conditions (support reaching `t = 1`, plus Cauchy-Schwarz
  square-summability of `1 - m_{2k+2} / m_{2k+1}`) and constructs the continuous strictly-positive-on-`[0, 1)`
  divergent probability density `Z⁻¹ * exp(-(1 - t)⁻¹)`.
-/

namespace OMA.P_mo_183058_c2

open OMA.S_mo_183058_c2 MeasureTheory Set Filter

/-! ## Section 1 - Basic moment positivity, numerator identity, and Conjunct 2 (Tonelli characterization) -/

private lemma moment_integrable {w : ℝ → ℝ} (hw_int : IntervalIntegrable w volume 0 1) (n : ℕ) :
    IntervalIntegrable (fun t : ℝ => t ^ n * w t) volume 0 1 :=
  hw_int.continuousOn_mul (continuous_pow n).continuousOn

private lemma intervalIntegrable_sub {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume 0 1) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable f volume a b :=
  hf.mono_set (by rw [Set.uIcc_of_le hab, Set.uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha hb)

private lemma moment_nonneg {w : ℝ → ℝ} (hw_nn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ w x) (n : ℕ) :
    0 ≤ moment w n := by
  unfold moment
  exact intervalIntegral.integral_nonneg zero_le_one fun x hx =>
    mul_nonneg (pow_nonneg hx.1 n) (hw_nn x hx)

private lemma moment_pos {w : ℝ → ℝ} (hw_nn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ w x)
    (hw_int : IntervalIntegrable w volume 0 1) (hw_one : (∫ x in (0 : ℝ)..1, w x) = 1) (n : ℕ) :
    0 < moment w n := by
  refine lt_of_le_of_ne (moment_nonneg hw_nn n) fun h0 => ?_
  have h0' : (∫ x in Ioo (0 : ℝ) 1, x ^ n * w x) = 0 := by
    rw [setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := volume)),
      ← intervalIntegral.integral_of_le zero_le_one]
    exact h0.symm
  have hint_Ioo : IntegrableOn (fun x : ℝ => x ^ n * w x) (Ioo 0 1) volume :=
    ((moment_integrable hw_int n).1).mono_set Ioo_subset_Ioc_self
  have hnn_ae : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x : ℝ => x ^ n * w x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact mul_nonneg (pow_nonneg hx.1.le n) (hw_nn x ⟨hx.1.le, hx.2.le⟩)
  have hae0 : (fun x : ℝ => x ^ n * w x) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn_ae hint_Ioo).mp h0'
  have hw0_ae : w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
    filter_upwards [hae0, ae_restrict_mem measurableSet_Ioo] with x hx hxmem
    have hpow : x ^ n ≠ 0 := (pow_pos hxmem.1 n).ne'
    exact (mul_eq_zero.mp hx).resolve_left hpow
  have hint_w : (∫ x in (0 : ℝ)..1, w x) = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      ← setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := volume)), integral_congr_ae hw0_ae]
    simp
  linarith

private lemma moment_num_eq {w : ℝ → ℝ} (hw_int : IntervalIntegrable w volume 0 1) (k : ℕ) :
    moment w (2 * k) - 2 * moment w (2 * k + 1) + moment w (2 * k + 2) =
      ∫ t in (0 : ℝ)..1, t ^ (2 * k) * (1 - t) ^ 2 * w t := by
  unfold moment
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (moment_integrable hw_int _)
      ((moment_integrable hw_int _).const_mul 2),
    ← intervalIntegral.integral_add
      ((moment_integrable hw_int _).sub ((moment_integrable hw_int _).const_mul 2))
      (moment_integrable hw_int _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

private lemma moment_num_nonneg {w : ℝ → ℝ} (hw_nn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ w x)
    (hw_int : IntervalIntegrable w volume 0 1) (k : ℕ) :
    0 ≤ moment w (2 * k) - 2 * moment w (2 * k + 1) + moment w (2 * k + 2) := by
  rw [moment_num_eq hw_int k]
  exact intervalIntegral.integral_nonneg zero_le_one fun t ht =>
    mul_nonneg (mul_nonneg (pow_nonneg ht.1 _) (sq_nonneg _)) (hw_nn t ht)

private lemma momentRatio_nonneg {w : ℝ → ℝ} (hw_nn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ w x)
    (hw_int : IntervalIntegrable w volume 0 1) (k : ℕ) :
    0 ≤ momentRatio w k :=
  div_nonneg (moment_num_nonneg hw_nn hw_int k) (moment_nonneg hw_nn (2 * k + 1))

private lemma part2 :
    ∀ (w : ℝ → ℝ),
      (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ w x) →
      IntervalIntegrable w volume 0 1 →
      (∫ x in (0 : ℝ)..1, w x) = 1 →
      (∑' k : ℕ, ENNReal.ofReal (momentRatio w k)) =
        (∫⁻ t in Ioo (0 : ℝ) 1,
          phiSeries w t * ENNReal.ofReal ((1 - t) ^ 2 * w t)) ∧
      (Summable (momentRatio w) ↔
        (∫⁻ t in Ioo (0 : ℝ) 1,
          phiSeries w t * ENNReal.ofReal ((1 - t) ^ 2 * w t)) < ⊤) := by
  intro w hw_nn hw_int hw_one
  have hterm : ∀ k : ℕ, ENNReal.ofReal (momentRatio w k) =
      ∫⁻ t in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (t ^ (2 * k) / moment w (2 * k + 1)) *
          ENNReal.ofReal ((1 - t) ^ 2 * w t) := by
    intro k
    have hm_pos : 0 < moment w (2 * k + 1) := moment_pos hw_nn hw_int hw_one (2 * k + 1)
    have hmr_eq : momentRatio w k =
        ∫ t in Ioo (0 : ℝ) 1,
          (t ^ (2 * k) / moment w (2 * k + 1)) * ((1 - t) ^ 2 * w t) := by
      rw [momentRatio, moment_num_eq hw_int k, ← intervalIntegral.integral_div,
        intervalIntegral.integral_of_le zero_le_one,
        ← setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := volume))]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      ring
    have hint_k : IntegrableOn
        (fun t : ℝ => (t ^ (2 * k) / moment w (2 * k + 1)) * ((1 - t) ^ 2 * w t))
        (Ioo 0 1) volume := by
      have hcont : Continuous (fun t : ℝ => (t ^ (2 * k) / moment w (2 * k + 1)) * (1 - t) ^ 2) := by
        fun_prop
      have h1 : IntervalIntegrable
          (fun t : ℝ => ((t ^ (2 * k) / moment w (2 * k + 1)) * (1 - t) ^ 2) * w t) volume 0 1 :=
        hw_int.continuousOn_mul hcont.continuousOn
      have hfun : (fun t : ℝ => (t ^ (2 * k) / moment w (2 * k + 1)) * ((1 - t) ^ 2 * w t)) =
          fun t => ((t ^ (2 * k) / moment w (2 * k + 1)) * (1 - t) ^ 2) * w t := by
        ext t; ring
      rw [hfun]
      exact h1.1.mono_set Ioo_subset_Ioc_self
    have hnn_k : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun t : ℝ => (t ^ (2 * k) / moment w (2 * k + 1)) * ((1 - t) ^ 2 * w t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact mul_nonneg (div_nonneg (pow_nonneg ht.1.le _) hm_pos.le)
        (mul_nonneg (sq_nonneg _) (hw_nn t ⟨ht.1.le, ht.2.le⟩))
    rw [hmr_eq, ofReal_integral_eq_lintegral_ofReal hint_k hnn_k]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact ENNReal.ofReal_mul (div_nonneg (pow_nonneg ht.1.le _) hm_pos.le)
  have hae_w : AEMeasurable w (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (hw_int.1.mono_set Ioo_subset_Ioc_self).aestronglyMeasurable.aemeasurable
  have htonelli : (∑' k : ℕ, ENNReal.ofReal (momentRatio w k)) =
      ∫⁻ t in Ioo (0 : ℝ) 1,
        phiSeries w t * ENNReal.ofReal ((1 - t) ^ 2 * w t) := by
    simp_rw [hterm]
    have hmeas : ∀ k : ℕ, AEMeasurable
        (fun t : ℝ => ENNReal.ofReal (t ^ (2 * k) / moment w (2 * k + 1)) *
          ENNReal.ofReal ((1 - t) ^ 2 * w t))
        (volume.restrict (Ioo (0 : ℝ) 1)) := fun k =>
      ((continuous_pow (2 * k) |>.div_const _).measurable.ennreal_ofReal.aemeasurable).mul
        ((((continuous_const.sub continuous_id).pow 2).measurable.aemeasurable.mul hae_w).ennreal_ofReal)
    rw [← lintegral_tsum hmeas]
    refine lintegral_congr fun t => ?_
    rw [phiSeries, ENNReal.tsum_mul_right]
  refine ⟨htonelli, ?_⟩
  rw [← htonelli]
  constructor
  · intro hsum
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => momentRatio_nonneg hw_nn hw_int k) hsum]
    exact ENNReal.ofReal_lt_top
  · intro hlt
    refine summable_of_sum_le (fun k => momentRatio_nonneg hw_nn hw_int k)
      (c := (∑' k : ℕ, ENNReal.ofReal (momentRatio w k)).toReal) fun s => ?_
    have h1 : ENNReal.ofReal (∑ k ∈ s, momentRatio w k) ≤
        ∑' k : ℕ, ENNReal.ofReal (momentRatio w k) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ => momentRatio_nonneg hw_nn hw_int k]
      exact ENNReal.sum_le_tsum s
    have h2 := ENNReal.toReal_mono hlt.ne h1
    rwa [ENNReal.toReal_ofReal
      (Finset.sum_nonneg fun k _ => momentRatio_nonneg hw_nn hw_int k)] at h2

/-! ## Section 2 - Conjunct 3 (Pietro Majer's power-law condition and Yanqi QIU's `(1 - t)^α` family) -/

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hexp : 1 + 2 * x ≤ Real.exp (2 * x) := by
    have h := Real.add_one_le_exp (2 * x)
    linarith
  have hprod : 1 ≤ (1 - x) * Real.exp (2 * x) := by
    have h1 : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left hexp (by linarith))
  have hpos : 0 < Real.exp (2 * x) := Real.exp_pos _
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀' hpos).mpr (by linarith)

private lemma one_sub_inv_pow_ge {N : ℕ} (hN : 2 ≤ N) :
    Real.exp (-2) ≤ (1 - 1 / (N : ℝ)) ^ N := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hx0 : 0 ≤ 1 / (N : ℝ) := by positivity
  have hx2 : 1 / (N : ℝ) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact one_div_le_one_div_of_le two_pos h2
  have hbase := exp_neg_two_mul_le_one_sub hx0 hx2
  have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hbase N
  have hexp_pow : (Real.exp (-2 * (1 / (N : ℝ)))) ^ N = Real.exp (-2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp [hNpos.ne']
  rwa [hexp_pow] at hpow

private lemma moment_power_lower {w : ℝ → ℝ} {δ c α : ℝ}
    (hw_nn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ w x)
    (hw_int : IntervalIntegrable w volume 0 1)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hc : 0 < c)
    (hlow : ∀ t ∈ Ico (1 - δ) 1, c * (1 - t) ^ α ≤ w t)
    {N : ℕ} (hN2 : 2 ≤ N) (hNδ : 1 / (N : ℝ) ≤ δ) :
    (c * Real.exp (-2) * min 1 ((2 : ℝ) ^ (-α)) / 2) * (N : ℝ) ^ (-(α + 1)) ≤ moment w N := by
  have hNpos : (0 : ℝ) < N := by positivity
  set a : ℝ := 1 - 1 / (N : ℝ)
  set b : ℝ := 1 - 1 / (2 * (N : ℝ))
  have ha0 : 0 ≤ a := by
    have h1 : 1 / (N : ℝ) ≤ 1 := by linarith [hδ.2]
    linarith
  have hab : a ≤ b := by
    have : 1 / (2 * (N : ℝ)) ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le hNpos (by linarith)
    linarith
  have hb1 : b ≤ 1 := by
    have : 0 ≤ 1 / (2 * (N : ℝ)) := by positivity
    linarith
  have hsub_int : ∫ t in a..b, t ^ N * w t ≤ moment w N := by
    unfold moment
    have hint0a : IntervalIntegrable (fun t : ℝ => t ^ N * w t) volume 0 a :=
      intervalIntegrable_sub (moment_integrable hw_int N) le_rfl ha0 (by linarith)
    have hintab : IntervalIntegrable (fun t : ℝ => t ^ N * w t) volume a b :=
      intervalIntegrable_sub (moment_integrable hw_int N) ha0 hab hb1
    have hintb1 : IntervalIntegrable (fun t : ℝ => t ^ N * w t) volume b 1 :=
      intervalIntegrable_sub (moment_integrable hw_int N) (by linarith) hb1 le_rfl
    have h0a_nn : 0 ≤ ∫ t in (0 : ℝ)..a, t ^ N * w t :=
      intervalIntegral.integral_nonneg ha0 fun t ht =>
        mul_nonneg (pow_nonneg ht.1 N) (hw_nn t ⟨ht.1, by linarith [ht.2]⟩)
    have hb1_nn : 0 ≤ ∫ t in b..1, t ^ N * w t :=
      intervalIntegral.integral_nonneg hb1 fun t ht =>
        mul_nonneg (pow_nonneg (by linarith [ht.1]) N) (hw_nn t ⟨by linarith [ht.1], ht.2⟩)
    have hsplit : (∫ t in (0 : ℝ)..1, t ^ N * w t) =
        (∫ t in (0 : ℝ)..a, t ^ N * w t) + (∫ t in a..b, t ^ N * w t) +
        (∫ t in b..1, t ^ N * w t) := by
      rw [intervalIntegral.integral_add_adjacent_intervals hint0a hintab,
        intervalIntegral.integral_add_adjacent_intervals (hint0a.trans hintab) hintb1]
    linarith
  have hconst_le : ∫ _t in a..b,
      (c * Real.exp (-2) * min 1 ((2 : ℝ) ^ (-α))) * (N : ℝ) ^ (-α) ≤
      ∫ t in a..b, t ^ N * w t := by
    refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
      (intervalIntegrable_sub (moment_integrable hw_int N) ha0 hab hb1) fun t ht => ?_
    have ht_mem : t ∈ Ico (1 - δ) 1 := ⟨by linarith [ht.1], by
      have : 0 < 1 / (2 * (N : ℝ)) := by positivity
      linarith [ht.2]⟩
    have ht_pow : Real.exp (-2) ≤ t ^ N :=
      (one_sub_inv_pow_ge hN2).trans (pow_le_pow_left₀ ha0 ht.1 N)
    have h1t_lo : 1 / (2 * (N : ℝ)) ≤ 1 - t := by linarith [ht.2]
    have h1t_hi : 1 - t ≤ 1 / (N : ℝ) := by linarith [ht.1]
    have h1t_pos : 0 < 1 - t := lt_of_lt_of_le (by positivity) h1t_lo
    have hrpow : min 1 ((2 : ℝ) ^ (-α)) * (N : ℝ) ^ (-α) ≤ (1 - t) ^ α := by
      by_cases hα : 0 ≤ α
      · have h1 : (1 / (2 * (N : ℝ))) ^ α ≤ (1 - t) ^ α :=
          Real.rpow_le_rpow (by positivity) h1t_lo hα
        have h2 : (1 / (2 * (N : ℝ))) ^ α = (2 : ℝ) ^ (-α) * (N : ℝ) ^ (-α) := by
          rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow (by positivity) (by positivity),
            mul_inv, ← Real.rpow_neg two_pos.le, ← Real.rpow_neg hNpos.le]
        rw [h2] at h1
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hNpos.le _)).trans h1
      · push Not at hα
        have h1 : (1 / (N : ℝ)) ^ α ≤ (1 - t) ^ α :=
          Real.rpow_le_rpow_of_nonpos h1t_pos h1t_hi hα.le
        have h2 : (1 / (N : ℝ)) ^ α = 1 * (N : ℝ) ^ (-α) := by
          rw [one_div, Real.inv_rpow hNpos.le, ← Real.rpow_neg hNpos.le, one_mul]
        rw [h2] at h1
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hNpos.le _)).trans h1
    have hwt : c * (min 1 ((2 : ℝ) ^ (-α)) * (N : ℝ) ^ (-α)) ≤ w t :=
      (mul_le_mul_of_nonneg_left hrpow hc.le).trans (hlow t ht_mem)
    have hprod := mul_le_mul ht_pow hwt
      (mul_nonneg hc.le (mul_nonneg (le_min zero_le_one (Real.rpow_nonneg two_pos.le _))
        (Real.rpow_nonneg hNpos.le _)))
      (pow_nonneg (by linarith [ht.1]) N)
    calc (c * Real.exp (-2) * min 1 ((2 : ℝ) ^ (-α))) * (N : ℝ) ^ (-α)
        = Real.exp (-2) * (c * (min 1 ((2 : ℝ) ^ (-α)) * (N : ℝ) ^ (-α))) := by ring
      _ ≤ t ^ N * w t := hprod
  have hba : b - a = 1 / (2 * (N : ℝ)) := by
    dsimp only [a, b]; field_simp [hNpos.ne']; ring
  rw [intervalIntegral.integral_const, smul_eq_mul, hba] at hconst_le
  have hrew : (1 / (2 * (N : ℝ))) * ((c * Real.exp (-2) * min 1 ((2 : ℝ) ^ (-α))) * (N : ℝ) ^ (-α)) =
      (c * Real.exp (-2) * min 1 ((2 : ℝ) ^ (-α)) / 2) * (N : ℝ) ^ (-(α + 1)) := by
    have hpow : (N : ℝ) ^ (-(α + 1)) = (N : ℝ) ^ (-α) * (N : ℝ)⁻¹ := by
      rw [show -(α + 1) = (-α) + (-1) by ring, Real.rpow_add hNpos, Real.rpow_neg_one]
    rw [hpow]
    field_simp [hNpos.ne']
  rw [hrew] at hconst_le
  exact hconst_le.trans hsub_int

private lemma exp_rpow_integral_bound {p A : ℝ} (hp : 0 < p) (hA : 0 < A) :
    (∫ u in (0 : ℝ)..1, Real.exp (-A * u) * u ^ p) ≤
      2 * (1 + (2 : ℝ) ^ ⌈p⌉₊ * ((⌈p⌉₊).factorial : ℝ)) * A ^ (-(p + 1)) := by
  set m : ℕ := ⌈p⌉₊
  have hpm : p ≤ (m : ℝ) := Nat.le_ceil p
  have hsub : (∫ u in (0 : ℝ)..1, Real.exp (-A * u) * u ^ p) =
      A ^ (-(p + 1)) * ∫ v in (0 : ℝ)..A, Real.exp (-v) * v ^ p := by
    have h1 := intervalIntegral.integral_comp_mul_left
      (f := fun v : ℝ => Real.exp (-v) * v ^ p) (a := 0) (b := 1) hA.ne'
    rw [mul_zero, mul_one, smul_eq_mul] at h1
    have h2 : (∫ u in (0 : ℝ)..1, Real.exp (-(A * u)) * (A * u) ^ p) =
        A ^ p * ∫ u in (0 : ℝ)..1, Real.exp (-A * u) * u ^ p := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      rw [Real.mul_rpow hA.le hu.1, neg_mul]
      ring
    rw [h2] at h1
    have hAp_pos : 0 < A ^ p := Real.rpow_pos_of_pos hA p
    have hAp1 : A ^ (-(p + 1)) = (A ^ p)⁻¹ * A⁻¹ := by
      rw [show -(p + 1) = -p + (-1) by ring, Real.rpow_add hA, Real.rpow_neg hA.le,
        Real.rpow_neg_one]
    rw [hAp1]
    calc (∫ u in (0 : ℝ)..1, Real.exp (-A * u) * u ^ p)
        = (A ^ p)⁻¹ * (A ^ p * ∫ u in (0 : ℝ)..1, Real.exp (-A * u) * u ^ p) := by
          field_simp [hAp_pos.ne']
      _ = (A ^ p)⁻¹ * (A⁻¹ * ∫ v in (0 : ℝ)..A, Real.exp (-v) * v ^ p) := by rw [h1]
      _ = (A ^ p)⁻¹ * A⁻¹ * ∫ v in (0 : ℝ)..A, Real.exp (-v) * v ^ p := by ring
  rw [hsub]
  set K : ℝ := 1 + (2 : ℝ) ^ m * (m.factorial : ℝ)
  have hpoint : ∀ v ∈ Icc (0 : ℝ) A, Real.exp (-v) * v ^ p ≤ K * Real.exp (-v / 2) := by
    intro v hv
    have hv0 : 0 ≤ v := hv.1
    by_cases hv1 : v ≤ 1
    · have hvp : v ^ p ≤ 1 := Real.rpow_le_one hv0 hv1 hp.le
      have hexp_le : Real.exp (-v) ≤ Real.exp (-v / 2) := Real.exp_le_exp.mpr (by linarith)
      have hK1 : 1 ≤ K := by dsimp only [K]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m * (m.factorial : ℝ) by positivity]
      calc Real.exp (-v) * v ^ p ≤ Real.exp (-v) * 1 :=
            mul_le_mul_of_nonneg_left hvp (Real.exp_pos _).le
        _ = 1 * Real.exp (-v) := by ring
        _ ≤ K * Real.exp (-v / 2) := mul_le_mul hK1 hexp_le (Real.exp_pos _).le (by positivity)
    · push Not at hv1
      have hvp : v ^ p ≤ v ^ m := by
        rw [← Real.rpow_natCast v m]
        exact Real.rpow_le_rpow_of_exponent_le hv1.le hpm
      have hfact : (v / 2) ^ m / (m.factorial : ℝ) ≤ Real.exp (v / 2) :=
        Real.pow_div_factorial_le_exp (v / 2) (by linarith) m
      have hfac_pos : (0 : ℝ) < m.factorial := by positivity
      have hvm : v ^ m ≤ (2 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp (v / 2) := by
        have h1 : (v / 2) ^ m ≤ (m.factorial : ℝ) * Real.exp (v / 2) := by
          rwa [div_le_iff₀ hfac_pos, mul_comm] at hfact
        rw [div_pow] at h1
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have h2 := (div_le_iff₀ h2pos).mp h1
        linarith
      have hK2 : (2 : ℝ) ^ m * (m.factorial : ℝ) ≤ K := by dsimp only [K]; linarith
      have hexp_split : Real.exp (-v) * Real.exp (v / 2) = Real.exp (-v / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-v) * v ^ p ≤ Real.exp (-v) * v ^ m :=
            mul_le_mul_of_nonneg_left hvp (Real.exp_pos _).le
        _ ≤ Real.exp (-v) * ((2 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp (v / 2)) :=
            mul_le_mul_of_nonneg_left hvm (Real.exp_pos _).le
        _ = ((2 : ℝ) ^ m * (m.factorial : ℝ)) * (Real.exp (-v) * Real.exp (v / 2)) := by ring
        _ = ((2 : ℝ) ^ m * (m.factorial : ℝ)) * Real.exp (-v / 2) := by rw [hexp_split]
        _ ≤ K * Real.exp (-v / 2) := mul_le_mul_of_nonneg_right hK2 (Real.exp_pos _).le
  have hint_lhs : IntervalIntegrable (fun v : ℝ => Real.exp (-v) * v ^ p) volume 0 A :=
    ((Real.continuous_exp.comp continuous_neg).mul (Real.continuous_rpow_const hp.le)).intervalIntegrable _ _
  have hint_rhs : IntervalIntegrable (fun v : ℝ => K * Real.exp (-v / 2)) volume 0 A :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_neg.div_const 2))).intervalIntegrable _ _
  have hint_le := intervalIntegral.integral_mono_on hA.le hint_lhs hint_rhs hpoint
  have hexp_int : (∫ v in (0 : ℝ)..A, K * Real.exp (-v / 2)) ≤ 2 * K := by
    have hftc : (∫ v in (0 : ℝ)..A, K * Real.exp (-v / 2)) =
        (-2 * K * Real.exp (-A / 2)) - (-2 * K * Real.exp (-0 / 2)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v => -2 * K * Real.exp (-v / 2))
        (fun v _ => ?_) hint_rhs
      have h1 : HasDerivAt (fun x : ℝ => -x / 2) (-1 / 2) v := by
        simpa using ((hasDerivAt_id v).neg).div_const 2
      have h2 := ((Real.hasDerivAt_exp (-v / 2)).comp v h1).const_mul (-2 * K)
      have hfn : (fun x : ℝ => -2 * K * (Real.exp ∘ fun y : ℝ => -y / 2) x) =
          fun x => -2 * K * Real.exp (-x / 2) := rfl
      have hval : -2 * K * (Real.exp (-v / 2) * (-1 / 2)) = K * Real.exp (-v / 2) := by ring
      rw [hfn, hval] at h2
      exact h2
    rw [hftc]
    have hKpos : 0 ≤ K := by dsimp only [K]; positivity
    have hpos : 0 ≤ 2 * K * Real.exp (-A / 2) := mul_nonneg (by linarith) (Real.exp_pos _).le
    simp only [neg_zero, zero_div, Real.exp_zero, mul_one]
    linarith
  have hfinal := hint_le.trans hexp_int
  calc A ^ (-(p + 1)) * ∫ v in (0 : ℝ)..A, Real.exp (-v) * v ^ p
      ≤ A ^ (-(p + 1)) * (2 * K) :=
        mul_le_mul_of_nonneg_left hfinal (Real.rpow_nonneg hA.le _)
    _ = 2 * K * A ^ (-(p + 1)) := by ring

private lemma part3a :
    ∀ (w : ℝ → ℝ) (δ c C α β : ℝ),
      (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ w x) →
      IntervalIntegrable w volume 0 1 →
      (∫ x in (0 : ℝ)..1, w x) = 1 →
      δ ∈ Ioo (0 : ℝ) 1 → 0 < c → 0 < C →
      -1 < α → α - β < 1 →
      (∀ t ∈ Ico (1 - δ) 1, c * (1 - t) ^ α ≤ w t ∧ w t ≤ C * (1 - t) ^ β) →
      Summable (momentRatio w) := by
  intro w δ c C α β hw_nn hw_int hw_one hδ hc hC hα hαβ hbound
  have hp : 0 < β + 2 := by linarith
  set cLow : ℝ := c * Real.exp (-2) * min 1 ((2 : ℝ) ^ (-α)) / 2
  have hcLow_pos : 0 < cLow := by
    dsimp only [cLow]
    have hmin : 0 < min 1 ((2 : ℝ) ^ (-α)) := lt_min zero_lt_one (Real.rpow_pos_of_pos two_pos _)
    have hexp : 0 < Real.exp (-2) := Real.exp_pos _
    positivity
  set M : ℝ := 2 * C * (1 + (2 : ℝ) ^ ⌈β + 2⌉₊ * ((⌈β + 2⌉₊).factorial : ℝ))
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (max (1 / δ) 1)
  have hK₀_ge1 : 1 ≤ K₀ := by
    have h1 : (1 : ℝ) < (K₀ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK₀
    have h2 : 1 < K₀ := by exact_mod_cast h1
    omega
  have hK₀_δ : ∀ k : ℕ, K₀ ≤ k → 1 / ((2 * k + 1 : ℕ) : ℝ) ≤ δ := by
    intro k hk
    have h1 : 1 / δ < (K₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK₀
    have h2 : (K₀ : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K₀ ≤ 2 * k + 1)
    have hlt : 1 / δ < ((2 * k + 1 : ℕ) : ℝ) := lt_of_lt_of_le h1 h2
    exact (div_le_iff₀ (by positivity)).mpr ((div_lt_iff₀ hδ.1).mp hlt |>.le.trans_eq (mul_comm _ _))
  rw [← summable_nat_add_iff K₀]
  set r : ℝ := (1 - δ) ^ 2
  have hr_nn : 0 ≤ r := sq_nonneg _
  have hr_lt : r < 1 := by nlinarith [hδ.1, hδ.2]
  set q : ℕ := ⌈α + 1⌉₊
  have hsum1 : Summable (fun k : ℕ =>
      (cLow⁻¹ * (3 : ℝ) ^ q) * (((k + K₀ : ℕ) : ℝ) ^ q * r ^ (k + K₀))) := by
    have hg : Summable (fun n : ℕ => (n : ℝ) ^ q * r ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one q (by rw [Real.norm_eq_abs, abs_of_nonneg hr_nn]; exact hr_lt)
    exact ((summable_nat_add_iff K₀).mpr hg).mul_left _
  have hsum2 : Summable (fun k : ℕ =>
      (cLow⁻¹ * M * (3 : ℝ) ^ (α + 1) * (2 : ℝ) ^ (-(β + 3))) *
        (((k + K₀ : ℕ) : ℝ) ^ (2 - (α - β)))⁻¹) := by
    have hp_sum : Summable (fun n : ℕ => ((n : ℝ) ^ (2 - (α - β)))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    exact ((summable_nat_add_iff K₀).mpr hp_sum).mul_left _
  refine Summable.of_nonneg_of_le (fun k => momentRatio_nonneg hw_nn hw_int (k + K₀))
    (fun k => ?_) (hsum1.add hsum2)
  set n : ℕ := k + K₀
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by positivity
  have hN2 : 2 ≤ 2 * n + 1 := by omega
  have hNpos : (0 : ℝ) < (2 * n + 1 : ℕ) := by positivity
  have hden : cLow * ((2 * n + 1 : ℕ) : ℝ) ^ (-(α + 1)) ≤ moment w (2 * n + 1) :=
    moment_power_lower hw_nn hw_int hδ hc (fun t ht => (hbound t ht).1) hN2 (hK₀_δ n (by omega))
  have hnum : moment w (2 * n) - 2 * moment w (2 * n + 1) + moment w (2 * n + 2) ≤
      r ^ n + M * (2 * (n : ℝ)) ^ (-(β + 3)) := by
    rw [moment_num_eq hw_int n]
    have hint_num : IntervalIntegrable (fun t : ℝ => t ^ (2 * n) * (1 - t) ^ 2 * w t) volume 0 1 :=
      hw_int.continuousOn_mul (by fun_prop : Continuous (fun t : ℝ => t ^ (2 * n) * (1 - t) ^ 2)).continuousOn
    have h1δ_mem : 1 - δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
    have hsplit : (∫ t in (0 : ℝ)..1, t ^ (2 * n) * (1 - t) ^ 2 * w t) =
        (∫ t in (0 : ℝ)..(1 - δ), t ^ (2 * n) * (1 - t) ^ 2 * w t) +
        (∫ t in (1 - δ)..1, t ^ (2 * n) * (1 - t) ^ 2 * w t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sub hint_num le_rfl h1δ_mem.1 h1δ_mem.2)
        (intervalIntegrable_sub hint_num h1δ_mem.1 h1δ_mem.2 le_rfl)).symm
    rw [hsplit]
    have hpart1 : (∫ t in (0 : ℝ)..(1 - δ), t ^ (2 * n) * (1 - t) ^ 2 * w t) ≤ r ^ n := by
      have hle1 : (∫ t in (0 : ℝ)..(1 - δ), t ^ (2 * n) * (1 - t) ^ 2 * w t) ≤
          ∫ t in (0 : ℝ)..(1 - δ), r ^ n * w t := by
        refine intervalIntegral.integral_mono_on h1δ_mem.1
          (intervalIntegrable_sub hint_num le_rfl h1δ_mem.1 h1δ_mem.2)
          ((intervalIntegrable_sub hw_int le_rfl h1δ_mem.1 h1δ_mem.2).const_mul _) fun t ht => ?_
        have ht1 : t ≤ 1 := by linarith [ht.2, hδ.1]
        have hsq1 : (1 - t) ^ 2 ≤ 1 := by nlinarith [ht.1, ht1]
        have hpow : t ^ (2 * n) ≤ r ^ n := by
          rw [pow_mul]
          exact pow_le_pow_left₀ (sq_nonneg t) (by nlinarith [ht.1, ht.2]) n
        have hmul1 : t ^ (2 * n) * (1 - t) ^ 2 ≤ r ^ n := by
          calc t ^ (2 * n) * (1 - t) ^ 2 ≤ r ^ n * 1 :=
                mul_le_mul hpow hsq1 (sq_nonneg _) (pow_nonneg hr_nn n)
            _ = r ^ n := mul_one _
        exact mul_le_mul_of_nonneg_right hmul1 (hw_nn t ⟨ht.1, ht1⟩)
      have hw_le1 : (∫ t in (0 : ℝ)..(1 - δ), w t) ≤ 1 := by
        have hsplitw : (∫ t in (0 : ℝ)..1, w t) =
            (∫ t in (0 : ℝ)..(1 - δ), w t) + (∫ t in (1 - δ)..1, w t) :=
          (intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_sub hw_int le_rfl h1δ_mem.1 h1δ_mem.2)
            (intervalIntegrable_sub hw_int h1δ_mem.1 h1δ_mem.2 le_rfl)).symm
        have htail_nn : 0 ≤ ∫ t in (1 - δ)..1, w t :=
          intervalIntegral.integral_nonneg h1δ_mem.2 fun t ht =>
            hw_nn t ⟨by linarith [ht.1, h1δ_mem.1], ht.2⟩
        linarith [hw_one]
      calc (∫ t in (0 : ℝ)..(1 - δ), t ^ (2 * n) * (1 - t) ^ 2 * w t)
          ≤ ∫ t in (0 : ℝ)..(1 - δ), r ^ n * w t := hle1
        _ = r ^ n * ∫ t in (0 : ℝ)..(1 - δ), w t := intervalIntegral.integral_const_mul _ _
        _ ≤ r ^ n * 1 := mul_le_mul_of_nonneg_left hw_le1 (pow_nonneg hr_nn n)
        _ = r ^ n := mul_one _
    have hpart2 : (∫ t in (1 - δ)..1, t ^ (2 * n) * (1 - t) ^ 2 * w t) ≤
        M * (2 * (n : ℝ)) ^ (-(β + 3)) := by
      have hcont_rhs : Continuous (fun t : ℝ => C * (Real.exp (-(2 * (n : ℝ)) * (1 - t)) * (1 - t) ^ (β + 2))) :=
        continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
          ((Real.continuous_rpow_const hp.le).comp (continuous_const.sub continuous_id)))
      have hle_ae : (∫ t in (1 - δ)..1, t ^ (2 * n) * (1 - t) ^ 2 * w t) ≤
          ∫ t in (1 - δ)..1, C * (Real.exp (-(2 * (n : ℝ)) * (1 - t)) * (1 - t) ^ (β + 2)) := by
        rw [intervalIntegral.integral_of_le h1δ_mem.2, intervalIntegral.integral_of_le h1δ_mem.2,
          ← setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := volume)),
          ← setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := volume))]
        refine setIntegral_mono_on
          ((intervalIntegrable_sub hint_num h1δ_mem.1 h1δ_mem.2 le_rfl).1.mono_set Ioo_subset_Ioc_self)
          ((hcont_rhs.intervalIntegrable (1 - δ) 1).1.mono_set Ioo_subset_Ioc_self)
          measurableSet_Ioo fun t ht => ?_
        have h1t_pos : 0 < 1 - t := by linarith [ht.2]
        have ht0 : 0 ≤ t := by linarith [ht.1, h1δ_mem.1]
        have hwt : w t ≤ C * (1 - t) ^ β := (hbound t ⟨ht.1.le, ht.2⟩).2
        have hpow_exp : t ^ (2 * n) ≤ Real.exp (-(2 * (n : ℝ)) * (1 - t)) := by
          have h1 : t ≤ Real.exp (-(1 - t)) := by
            have := Real.add_one_le_exp (-(1 - t)); linarith
          calc t ^ (2 * n) ≤ (Real.exp (-(1 - t))) ^ (2 * n) := pow_le_pow_left₀ ht0 h1 (2 * n)
            _ = Real.exp (((2 * n : ℕ) : ℝ) * -(1 - t)) := (Real.exp_nat_mul _ _).symm
            _ = Real.exp (-(2 * (n : ℝ)) * (1 - t)) := by push_cast; congr 1; ring
        have hrpow_mul : (1 - t) ^ 2 * (1 - t) ^ β = (1 - t) ^ (β + 2) := by
          rw [← Real.rpow_natCast (1 - t) 2, ← Real.rpow_add h1t_pos]
          congr 1; push_cast; ring
        calc t ^ (2 * n) * (1 - t) ^ 2 * w t
            ≤ Real.exp (-(2 * (n : ℝ)) * (1 - t)) * (1 - t) ^ 2 * (C * (1 - t) ^ β) := by
              have h1 := mul_le_mul_of_nonneg_right hpow_exp (sq_nonneg (1 - t))
              exact mul_le_mul h1 hwt (hw_nn t ⟨ht0, ht.2.le⟩)
                (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
          _ = C * (Real.exp (-(2 * (n : ℝ)) * (1 - t)) * ((1 - t) ^ 2 * (1 - t) ^ β)) := by ring
          _ = C * (Real.exp (-(2 * (n : ℝ)) * (1 - t)) * (1 - t) ^ (β + 2)) := by rw [hrpow_mul]
      have hcomp_sub : (∫ t in (1 - δ)..1,
          C * (Real.exp (-(2 * (n : ℝ)) * (1 - t)) * (1 - t) ^ (β + 2))) =
          C * ∫ u in (0 : ℝ)..δ, Real.exp (-(2 * (n : ℝ)) * u) * u ^ (β + 2) := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        have h := intervalIntegral.integral_comp_sub_left
          (fun u : ℝ => Real.exp (-(2 * (n : ℝ)) * u) * u ^ (β + 2)) 1 (a := 1 - δ) (b := 1)
        simpa [sub_sub_cancel] using h
      have hδ_le_1 : (∫ u in (0 : ℝ)..δ, Real.exp (-(2 * (n : ℝ)) * u) * u ^ (β + 2)) ≤
          ∫ u in (0 : ℝ)..1, Real.exp (-(2 * (n : ℝ)) * u) * u ^ (β + 2) := by
        have hcont_u : Continuous (fun u : ℝ => Real.exp (-(2 * (n : ℝ)) * u) * u ^ (β + 2)) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (Real.continuous_rpow_const hp.le)
        have hsp := intervalIntegral.integral_add_adjacent_intervals
          (hcont_u.intervalIntegrable (μ := volume) 0 δ)
          (hcont_u.intervalIntegrable (μ := volume) δ 1)
        have hrem : 0 ≤ ∫ u in δ..1, Real.exp (-(2 * (n : ℝ)) * u) * u ^ (β + 2) :=
          intervalIntegral.integral_nonneg hδ.2.le fun u hu =>
            mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith [hu.1, hδ.1]) _)
        linarith
      have hbd := exp_rpow_integral_bound hp (by positivity : 0 < 2 * (n : ℝ))
      calc (∫ t in (1 - δ)..1, t ^ (2 * n) * (1 - t) ^ 2 * w t)
          ≤ C * ∫ u in (0 : ℝ)..δ, Real.exp (-(2 * (n : ℝ)) * u) * u ^ (β + 2) := by
            rw [← hcomp_sub]; exact hle_ae
        _ ≤ C * ∫ u in (0 : ℝ)..1, Real.exp (-(2 * (n : ℝ)) * u) * u ^ (β + 2) :=
            mul_le_mul_of_nonneg_left hδ_le_1 hC.le
        _ ≤ C * (2 * (1 + (2 : ℝ) ^ ⌈β + 2⌉₊ * ((⌈β + 2⌉₊).factorial : ℝ)) *
              (2 * (n : ℝ)) ^ (-(β + 2 + 1))) :=
            mul_le_mul_of_nonneg_left hbd hC.le
        _ = M * (2 * (n : ℝ)) ^ (-(β + 3)) := by
            dsimp only [M]; rw [show -(β + 2 + 1) = -(β + 3) by ring]; ring
    linarith
  have hden_pos : 0 < cLow * ((2 * n + 1 : ℕ) : ℝ) ^ (-(α + 1)) :=
    mul_pos hcLow_pos (Real.rpow_pos_of_pos hNpos _)
  have hrat : momentRatio w n ≤
      (r ^ n + M * (2 * (n : ℝ)) ^ (-(β + 3))) / (cLow * ((2 * n + 1 : ℕ) : ℝ) ^ (-(α + 1))) :=
    div_le_div₀ (add_nonneg (pow_nonneg hr_nn n) (mul_nonneg hM_pos.le (Real.rpow_nonneg (by positivity) _)))
      hnum hden_pos hden
  have hN_le_3n : ((2 * n + 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    push_cast; linarith
  have hN_pow_le : ((2 * n + 1 : ℕ) : ℝ) ^ (α + 1) ≤ (3 : ℝ) ^ (α + 1) * (n : ℝ) ^ (α + 1) := by
    rw [← Real.mul_rpow (by positivity) hnpos.le]
    exact Real.rpow_le_rpow hNpos.le hN_le_3n (by linarith)
  have hN_pow_q : ((2 * n + 1 : ℕ) : ℝ) ^ (α + 1) ≤ (3 : ℝ) ^ q * (n : ℝ) ^ q := by
    have hge1 : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n + 1)
    have h1 : ((2 * n + 1 : ℕ) : ℝ) ^ (α + 1) ≤ ((2 * n + 1 : ℕ) : ℝ) ^ (q : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hge1 (Nat.le_ceil (α + 1))
    rw [Real.rpow_natCast] at h1
    calc ((2 * n + 1 : ℕ) : ℝ) ^ (α + 1) ≤ ((2 * n + 1 : ℕ) : ℝ) ^ q := h1
      _ ≤ (3 * (n : ℝ)) ^ q := pow_le_pow_left₀ hNpos.le hN_le_3n q
      _ = (3 : ℝ) ^ q * (n : ℝ) ^ q := mul_pow 3 (n : ℝ) q
  have hdiv_inv : (r ^ n + M * (2 * (n : ℝ)) ^ (-(β + 3))) /
        (cLow * ((2 * n + 1 : ℕ) : ℝ) ^ (-(α + 1))) =
      cLow⁻¹ * (((2 * n + 1 : ℕ) : ℝ) ^ (α + 1) * r ^ n) +
      cLow⁻¹ * M * (((2 * n + 1 : ℕ) : ℝ) ^ (α + 1) * (2 * (n : ℝ)) ^ (-(β + 3))) := by
    rw [Real.rpow_neg hNpos.le]
    have hne1 : cLow ≠ 0 := hcLow_pos.ne'
    have hne2 : ((2 * n + 1 : ℕ) : ℝ) ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
    field_simp [hne1, hne2]
  have hT1 : cLow⁻¹ * (((2 * n + 1 : ℕ) : ℝ) ^ (α + 1) * r ^ n) ≤
      (cLow⁻¹ * (3 : ℝ) ^ q) * ((n : ℝ) ^ q * r ^ n) := by
    have h1 := mul_le_mul_of_nonneg_right hN_pow_q (pow_nonneg hr_nn n)
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hcLow_pos.le)
    linarith
  have hT2 : cLow⁻¹ * M * (((2 * n + 1 : ℕ) : ℝ) ^ (α + 1) * (2 * (n : ℝ)) ^ (-(β + 3))) ≤
      (cLow⁻¹ * M * (3 : ℝ) ^ (α + 1) * (2 : ℝ) ^ (-(β + 3))) * ((n : ℝ) ^ (2 - (α - β)))⁻¹ := by
    have h2n : (2 * (n : ℝ)) ^ (-(β + 3)) = (2 : ℝ) ^ (-(β + 3)) * (n : ℝ) ^ (-(β + 3)) :=
      Real.mul_rpow two_pos.le hnpos.le
    have hcomb : (n : ℝ) ^ (α + 1) * (n : ℝ) ^ (-(β + 3)) = ((n : ℝ) ^ (2 - (α - β)))⁻¹ := by
      rw [← Real.rpow_add hnpos, ← Real.rpow_neg hnpos.le]
      congr 1; ring
    have h1 := mul_le_mul_of_nonneg_right hN_pow_le
      (Real.rpow_nonneg (mul_nonneg two_pos.le hnpos.le) (-(β + 3)))
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (inv_nonneg.mpr hcLow_pos.le) hM_pos.le)
    calc cLow⁻¹ * M * (((2 * n + 1 : ℕ) : ℝ) ^ (α + 1) * (2 * (n : ℝ)) ^ (-(β + 3)))
        ≤ cLow⁻¹ * M * ((3 : ℝ) ^ (α + 1) * (n : ℝ) ^ (α + 1) * (2 * (n : ℝ)) ^ (-(β + 3))) := h2
      _ = (cLow⁻¹ * M * (3 : ℝ) ^ (α + 1) * (2 : ℝ) ^ (-(β + 3))) *
            ((n : ℝ) ^ (α + 1) * (n : ℝ) ^ (-(β + 3))) := by rw [h2n]; ring
      _ = (cLow⁻¹ * M * (3 : ℝ) ^ (α + 1) * (2 : ℝ) ^ (-(β + 3))) *
            ((n : ℝ) ^ (2 - (α - β)))⁻¹ := by rw [hcomb]
  exact hrat.trans (by rw [hdiv_inv]; exact add_le_add hT1 hT2)

private lemma part1 :
    ∀ (w : ℝ → ℝ) (c C : ℝ), 0 < c →
      (∀ x ∈ Icc (0 : ℝ) 1, c ≤ w x ∧ w x ≤ C) →
      IntervalIntegrable w volume 0 1 →
      (∫ x in (0 : ℝ)..1, w x) = 1 →
      Summable (fun k : ℕ =>
        (moment w (2*k) - 2 * moment w (2*k+1) + moment w (2*k+2)) /
          moment w (2*k+1)) := by
  intro w c C hc hbound hw_int hw_one
  have hC : 0 < C := lt_of_lt_of_le hc ((hbound 0 (by simp)).1.trans (hbound 0 (by simp)).2)
  exact part3a w (1 / 2) c C 0 0
    (fun x hx => le_trans hc.le (hbound x hx).1) hw_int hw_one
    ⟨by norm_num, by norm_num⟩ hc hC (by norm_num) (by norm_num)
    (fun t ht => by
      simpa [Real.rpow_zero] using hbound t ⟨by linarith [ht.1], ht.2.le⟩)

private lemma part3b :
    ∀ α : ℝ, -1 < α →
      let w : ℝ → ℝ := fun t => (α + 1) * (1 - t) ^ α
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t) ∧
      IntervalIntegrable w volume 0 1 ∧
      (∫ t in (0 : ℝ)..1, w t) = 1 ∧
      Summable (momentRatio w) := by
  intro α hα
  dsimp only
  set w : ℝ → ℝ := fun t => (α + 1) * (1 - t) ^ α
  have hα1 : 0 < α + 1 := by linarith
  have hnn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t := fun t ht =>
    mul_nonneg hα1.le (Real.rpow_nonneg (by linarith [ht.2]) α)
  have hint_u : IntervalIntegrable (fun u : ℝ => u ^ α) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hα
  have hint_w : IntervalIntegrable w volume 0 1 := by
    have hcomp : IntervalIntegrable (fun t : ℝ => (1 - t) ^ α) volume 0 1 := by
      simpa using (hint_u.comp_sub_left 1).symm
    exact hcomp.const_mul (α + 1)
  have hone : (∫ t in (0 : ℝ)..1, w t) = 1 := by
    have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ α) 1 (a := 0) (b := 1)
    simp only [sub_self, sub_zero] at hsub
    have hrpow_int : (∫ u in (0 : ℝ)..1, u ^ α) = 1 / (α + 1) := by
      rw [integral_rpow (Or.inl hα)]
      simp [Real.zero_rpow hα1.ne', Real.one_rpow]
    calc (∫ t in (0 : ℝ)..1, (α + 1) * (1 - t) ^ α)
        = (α + 1) * ∫ t in (0 : ℝ)..1, (1 - t) ^ α := intervalIntegral.integral_const_mul _ _
      _ = (α + 1) * ∫ u in (0 : ℝ)..1, u ^ α := by rw [hsub]
      _ = (α + 1) * (1 / (α + 1)) := by rw [hrpow_int]
      _ = 1 := mul_one_div_cancel hα1.ne'
  have hsum : Summable (momentRatio w) :=
    part3a w (1 / 2) (α + 1) (α + 1) α α hnn hint_w hone
      ⟨by norm_num, by norm_num⟩ hα1 hα1 hα (by norm_num)
      (fun t _ => ⟨le_rfl, le_rfl⟩)
  exact ⟨hnn, hint_w, hone, hsum⟩

/-! ## Section 3 - Conjunct 4 (Necessary conditions and strictly positive divergent density) -/

private lemma part4a :
    ∀ (w : ℝ → ℝ),
      (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ w x) →
      IntervalIntegrable w volume 0 1 →
      (∫ x in (0 : ℝ)..1, w x) = 1 →
      Summable (momentRatio w) →
      (∀ δ ∈ Ioo (0 : ℝ) 1, 0 < ∫ t in (1 - δ)..1, w t) ∧
      Summable (fun k : ℕ => (1 - moment w (2 * k + 2) / moment w (2 * k + 1)) ^ 2) := by
  intro w hw_nn hw_int hw_one hsum
  constructor
  · intro δ hδ
    have h1δ_mem : 1 - δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
    have hnn_tail : 0 ≤ ∫ t in (1 - δ)..1, w t :=
      intervalIntegral.integral_nonneg h1δ_mem.2 fun t ht =>
        hw_nn t ⟨by linarith [ht.1, h1δ_mem.1], ht.2⟩
    refine lt_of_le_of_ne hnn_tail fun hzero => ?_
    have hint_tail : IntegrableOn w (Ioc (1 - δ) 1) volume :=
      (intervalIntegrable_sub hw_int h1δ_mem.1 h1δ_mem.2 le_rfl).1
    have hnn_ae : 0 ≤ᵐ[volume.restrict (Ioc (1 - δ) 1)] w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hw_nn t ⟨by linarith [ht.1, h1δ_mem.1], ht.2⟩
    have hw0_tail : w =ᵐ[volume.restrict (Ioc (1 - δ) 1)] 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae hnn_ae hint_tail).mp ?_
      rw [← intervalIntegral.integral_of_le h1δ_mem.2]
      exact hzero.symm
    have htail_pow : ∀ m : ℕ, (∫ t in (1 - δ)..1, t ^ m * w t) = 0 := by
      intro m
      rw [intervalIntegral.integral_of_le h1δ_mem.2]
      have hae : (fun t : ℝ => t ^ m * w t) =ᵐ[volume.restrict (Ioc (1 - δ) 1)] 0 := by
        filter_upwards [hw0_tail] with t ht
        simp [ht]
      rw [integral_congr_ae hae]
      simp
    have hge_delta2 : ∀ k : ℕ, δ ^ 2 ≤ momentRatio w k := by
      intro k
      have hm_pos : 0 < moment w (2 * k + 1) := moment_pos hw_nn hw_int hw_one (2 * k + 1)
      have hm_eq : moment w (2 * k + 1) = ∫ t in (0 : ℝ)..(1 - δ), t ^ (2 * k + 1) * w t := by
        unfold moment
        have hsp := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_sub (moment_integrable hw_int (2 * k + 1)) le_rfl h1δ_mem.1 h1δ_mem.2)
          (intervalIntegrable_sub (moment_integrable hw_int (2 * k + 1)) h1δ_mem.1 h1δ_mem.2 le_rfl)
        rw [htail_pow (2 * k + 1), add_zero] at hsp
        exact hsp.symm
      have hnum_ge : δ ^ 2 * moment w (2 * k + 1) ≤
          moment w (2 * k) - 2 * moment w (2 * k + 1) + moment w (2 * k + 2) := by
        rw [moment_num_eq hw_int k, hm_eq, ← intervalIntegral.integral_const_mul]
        have hint_num : IntervalIntegrable (fun t : ℝ => t ^ (2 * k) * (1 - t) ^ 2 * w t) volume 0 1 :=
          hw_int.continuousOn_mul (by fun_prop : Continuous (fun t : ℝ => t ^ (2 * k) * (1 - t) ^ 2)).continuousOn
        have hsp := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_sub hint_num le_rfl h1δ_mem.1 h1δ_mem.2)
          (intervalIntegrable_sub hint_num h1δ_mem.1 h1δ_mem.2 le_rfl)
        have hrem_nn : 0 ≤ ∫ t in (1 - δ)..1, t ^ (2 * k) * (1 - t) ^ 2 * w t :=
          intervalIntegral.integral_nonneg h1δ_mem.2 fun t ht =>
            mul_nonneg (mul_nonneg (pow_nonneg (by linarith [ht.1, h1δ_mem.1]) _) (sq_nonneg _))
              (hw_nn t ⟨by linarith [ht.1, h1δ_mem.1], ht.2⟩)
        have hmain_le : (∫ t in (0 : ℝ)..(1 - δ), δ ^ 2 * (t ^ (2 * k + 1) * w t)) ≤
            ∫ t in (0 : ℝ)..(1 - δ), t ^ (2 * k) * (1 - t) ^ 2 * w t := by
          refine intervalIntegral.integral_mono_on h1δ_mem.1
            ((intervalIntegrable_sub (moment_integrable hw_int (2 * k + 1)) le_rfl h1δ_mem.1 h1δ_mem.2).const_mul _)
            (intervalIntegrable_sub hint_num le_rfl h1δ_mem.1 h1δ_mem.2) fun t ht => ?_
          have ht1 : t ≤ 1 := by linarith [ht.2, hδ.1]
          have h1t : δ ≤ 1 - t := by linarith [ht.2]
          have hsq : δ ^ 2 ≤ (1 - t) ^ 2 := by nlinarith [hδ.1]
          have hpow : t ^ (2 * k + 1) ≤ t ^ (2 * k) := by
            rw [pow_succ]; nlinarith [pow_nonneg ht.1 (2 * k), ht.1, ht1]
          have h1 : δ ^ 2 * t ^ (2 * k + 1) ≤ t ^ (2 * k) * (1 - t) ^ 2 := by
            calc δ ^ 2 * t ^ (2 * k + 1) ≤ (1 - t) ^ 2 * t ^ (2 * k) :=
                  mul_le_mul hsq hpow (pow_nonneg ht.1 _) (sq_nonneg _)
              _ = t ^ (2 * k) * (1 - t) ^ 2 := mul_comm _ _
          have h2 := mul_le_mul_of_nonneg_right h1 (hw_nn t ⟨ht.1, ht1⟩)
          linarith
        linarith
      exact (le_div_iff₀ hm_pos).mpr hnum_ge
    have htend : Tendsto (momentRatio w) atTop (nhds 0) := hsum.tendsto_atTop_zero
    have hge0 : δ ^ 2 ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hge_delta2)
    nlinarith [hδ.1]
  · refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_) hsum
    have hm1 : 0 < moment w (2 * k + 1) := moment_pos hw_nn hw_int hw_one (2 * k + 1)
    have hm2 : 0 < moment w (2 * k + 2) := moment_pos hw_nn hw_int hw_one (2 * k + 2)
    have hm2_le : moment w (2 * k + 2) ≤ moment w (2 * k + 1) := by
      unfold moment
      refine intervalIntegral.integral_mono_on zero_le_one
        (moment_integrable hw_int (2 * k + 2)) (moment_integrable hw_int (2 * k + 1)) fun t ht => ?_
      have hpow : t ^ (2 * k + 2) ≤ t ^ (2 * k + 1) := by
        rw [pow_succ]; nlinarith [pow_nonneg ht.1 (2 * k + 1), ht.1, ht.2]
      exact mul_le_mul_of_nonneg_right hpow (hw_nn t ht)
    set A : ℝ := moment w (2 * k) - 2 * moment w (2 * k + 1) + moment w (2 * k + 2)
    set B : ℝ := moment w (2 * k + 1) - moment w (2 * k + 2)
    set C : ℝ := moment w (2 * k + 2)
    have hquad : ∀ lam : ℝ, 0 ≤ A - 2 * lam * B + lam ^ 2 * C := by
      intro lam
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, t ^ (2 * k) * ((1 - t) - lam * t) ^ 2 * w t :=
        intervalIntegral.integral_nonneg zero_le_one fun t ht =>
          mul_nonneg (mul_nonneg (pow_nonneg ht.1 _) (sq_nonneg _)) (hw_nn t ht)
      have hexp : (∫ t in (0 : ℝ)..1, t ^ (2 * k) * ((1 - t) - lam * t) ^ 2 * w t) =
          A - 2 * lam * B + lam ^ 2 * C := by
        have hrew : ∀ t : ℝ, t ^ (2 * k) * ((1 - t) - lam * t) ^ 2 * w t =
            (t ^ (2 * k) * (1 - t) ^ 2 * w t) -
            (2 * lam) * (t ^ (2 * k + 1) * w t - t ^ (2 * k + 2) * w t) +
            lam ^ 2 * (t ^ (2 * k + 2) * w t) := fun t => by ring
        simp_rw [hrew]
        have hintA : IntervalIntegrable (fun t : ℝ => t ^ (2 * k) * (1 - t) ^ 2 * w t) volume 0 1 :=
          hw_int.continuousOn_mul (by fun_prop : Continuous (fun t : ℝ => t ^ (2 * k) * (1 - t) ^ 2)).continuousOn
        have hintB : IntervalIntegrable
            (fun t : ℝ => (2 * lam) * (t ^ (2 * k + 1) * w t - t ^ (2 * k + 2) * w t)) volume 0 1 :=
          ((moment_integrable hw_int (2 * k + 1)).sub (moment_integrable hw_int (2 * k + 2))).const_mul (2 * lam)
        have hintC : IntervalIntegrable (fun t : ℝ => lam ^ 2 * (t ^ (2 * k + 2) * w t)) volume 0 1 :=
          (moment_integrable hw_int (2 * k + 2)).const_mul (lam ^ 2)
        rw [intervalIntegral.integral_add (hintA.sub hintB) hintC,
          intervalIntegral.integral_sub hintA hintB,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub (moment_integrable hw_int (2 * k + 1))
            (moment_integrable hw_int (2 * k + 2))]
        rw [← moment_num_eq hw_int k]
        rfl
      linarith
    have hcs := hquad (B / C)
    have hB2_le_AC : B ^ 2 ≤ A * C := by
      have h1 : A - 2 * (B / C) * B + (B / C) ^ 2 * C = (A * C - B ^ 2) / C := by
        field_simp [hm2.ne']; ring
      rw [h1] at hcs
      have h2 := (div_nonneg_iff.mp hcs).resolve_right (by intro h; linarith [h.2])
      linarith [h2.1]
    have hA_nn : 0 ≤ A := moment_num_nonneg hw_nn hw_int k
    have hB2_le : B ^ 2 ≤ A * moment w (2 * k + 1) :=
      hB2_le_AC.trans (mul_le_mul_of_nonneg_left hm2_le hA_nn)
    have hdef : 1 - moment w (2 * k + 2) / moment w (2 * k + 1) = B / moment w (2 * k + 1) := by
      dsimp only [B]; field_simp [hm1.ne']
    rw [hdef, div_pow, momentRatio]
    have hrew : A / moment w (2 * k + 1) = (A * moment w (2 * k + 1)) / (moment w (2 * k + 1)) ^ 2 := by
      field_simp [hm1.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_right hB2_le (sq_nonneg _)

/-- Unnormalized flat smooth weight `exp(-(1 - t)⁻¹)` on `(-∞, 1)` extended by `0` on `[1, ∞)`. -/
private noncomputable def flatW (t : ℝ) : ℝ :=
  if t < 1 then Real.exp (-(1 - t)⁻¹) else 0

private lemma flatW_continuous : Continuous flatW := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rcases lt_trichotomy t₀ 1 with hlt | rfl | hgt
  · have hev : flatW =ᶠ[nhds t₀] fun t => Real.exp (-(1 - t)⁻¹) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      exact if_pos ht
    refine ContinuousAt.congr ?_ hev.symm
    have hne : 1 - t₀ ≠ 0 := by linarith
    exact (Real.continuous_exp.continuousAt).comp
      (((continuous_const.sub continuous_id).continuousAt.inv₀ hne).neg)
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hinv : Tendsto (fun t : ℝ => (1 - t)⁻¹) (nhdsWithin 1 (Iio 1)) atTop := by
      have h1 : Tendsto (fun t : ℝ => 1 - t) (nhdsWithin 1 (Iio 1)) (nhdsWithin 0 (Ioi 0)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have h0 : Tendsto (fun t : ℝ => 1 - t) (nhds (1 : ℝ)) (nhds (1 - 1)) :=
            (continuous_const.sub continuous_id).continuousAt
          rw [sub_self] at h0
          exact h0.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
          exact sub_pos.mpr ht
      exact tendsto_inv_nhdsGT_zero.comp h1
    have hexp0 : Tendsto (fun t : ℝ => Real.exp (-(1 - t)⁻¹)) (nhdsWithin 1 (Iio 1)) (nhds 0) :=
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hinv))
    have hmem : (fun t : ℝ => Real.exp (-(1 - t)⁻¹)) ⁻¹' Metric.ball 0 ε ∈ nhdsWithin 1 (Iio 1) :=
      hexp0 (Metric.ball_mem_nhds 0 hε)
    rw [Metric.mem_nhdsWithin_iff] at hmem
    obtain ⟨δ, hδ_pos, hδ⟩ := hmem
    refine ⟨δ, hδ_pos, fun t ht => ?_⟩
    by_cases ht1 : t < 1
    · have h1 := hδ ⟨ht, ht1⟩
      simpa [flatW, ht1] using h1
    · simpa [flatW, ht1] using hε
  · have hev : flatW =ᶠ[nhds t₀] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with t (ht : 1 < t)
      exact if_neg (not_lt.mpr ht.le)
    exact continuousAt_const.congr hev.symm

private lemma part4b :
    ∃ w : ℝ → ℝ,
      ContinuousOn w (Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, 0 < w t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t) ∧
      IntervalIntegrable w volume 0 1 ∧
      (∫ t in (0 : ℝ)..1, w t) = 1 ∧
      ¬ Summable (momentRatio w) := by
  have hflat_nn : ∀ t : ℝ, 0 ≤ flatW t := fun t => by
    unfold flatW; split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hZ_pos : 0 < ∫ t in (0 : ℝ)..1, flatW t := by
    refine intervalIntegral.integral_pos zero_lt_one flatW_continuous.continuousOn
      (fun t _ => hflat_nn t) ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    simp [flatW, Real.exp_pos]
  set Z : ℝ := ∫ t in (0 : ℝ)..1, flatW t
  let w : ℝ → ℝ := fun t => Z⁻¹ * flatW t
  have hw_cont : Continuous w := continuous_const.mul flatW_continuous
  have hw_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < w t := fun t ht => by
    dsimp only [w, flatW]
    rw [if_pos ht.2]
    exact mul_pos (inv_pos.mpr hZ_pos) (Real.exp_pos _)
  have hw_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t := fun t _ =>
    mul_nonneg (inv_nonneg.mpr hZ_pos.le) (hflat_nn t)
  have hw_int : IntervalIntegrable w volume 0 1 := hw_cont.intervalIntegrable _ _
  have hw_one : (∫ t in (0 : ℝ)..1, w t) = 1 := by
    dsimp only [w]
    rw [intervalIntegral.integral_const_mul, inv_mul_cancel₀ hZ_pos.ne']
  refine ⟨w, hw_cont.continuousOn, hw_pos, hw_nn, hw_int, hw_one, fun hsum => ?_⟩
  have hlower : ∀ k : ℕ, 100 ≤ k → 1 / (200 * ((2 * k + 1 : ℕ) : ℝ)) ≤ momentRatio w k := by
    intro k hk
    set N : ℕ := 2 * k + 1
    have hN_ge : (201 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 201 ≤ N)
    have hN_pos : (0 : ℝ) < N := by linarith
    set R : ℝ := Real.sqrt (N : ℝ)
    have hR_ge : 14 ≤ R := by
      have h1 : (14 : ℝ) ^ 2 ≤ (N : ℝ) := by linarith
      calc (14 : ℝ) = Real.sqrt ((14 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt h1
    have hR_pos : 0 < R := by linarith
    have hR_sq : R ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
    set s : ℝ := 1 / (10 * R)
    have hs_pos : 0 < s := by positivity
    have hs_lt : s < 1 / 2 := by
      dsimp only [s]
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      linarith
    have h1s_mem : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have htail_le : (∫ t in (1 - s)..1, t ^ N * w t) ≤ Z⁻¹ * Real.exp (-10 * R) := by
      have h1 : (∫ t in (1 - s)..1, t ^ N * w t) ≤ ∫ _t in (1 - s)..1, Z⁻¹ * Real.exp (-10 * R) := by
        refine intervalIntegral.integral_mono_on h1s_mem.2
          (intervalIntegrable_sub (moment_integrable hw_int N) h1s_mem.1 h1s_mem.2 le_rfl)
          intervalIntegrable_const fun t ht => ?_
        have ht0 : 0 ≤ t := by linarith [ht.1, h1s_mem.1]
        have hpow_le : t ^ N ≤ 1 := pow_le_one₀ ht0 ht.2
        have hflat_le : flatW t ≤ Real.exp (-10 * R) := by
          unfold flatW
          split_ifs with ht1
          · refine Real.exp_le_exp.mpr ?_
            have h1t_pos : 0 < 1 - t := by linarith
            have h1t_le : 1 - t ≤ 1 / (10 * R) := by linarith [ht.1]
            have hinv_ge : 10 * R ≤ (1 - t)⁻¹ := by
              rw [le_inv_comm₀ (by positivity) h1t_pos]
              simpa [one_div] using h1t_le
            linarith
          · exact (Real.exp_pos _).le
        have hwt_le : w t ≤ Z⁻¹ * Real.exp (-10 * R) :=
          mul_le_mul_of_nonneg_left hflat_le (inv_nonneg.mpr hZ_pos.le)
        calc t ^ N * w t ≤ 1 * (Z⁻¹ * Real.exp (-10 * R)) :=
              mul_le_mul hpow_le hwt_le (hw_nn t ⟨ht0, ht.2⟩) zero_le_one
          _ = Z⁻¹ * Real.exp (-10 * R) := one_mul _
      rw [intervalIntegral.integral_const, smul_eq_mul, show 1 - (1 - s) = s by ring] at h1
      have hs1 : s ≤ 1 := by linarith
      calc (∫ t in (1 - s)..1, t ^ N * w t) ≤ s * (Z⁻¹ * Real.exp (-10 * R)) := h1
        _ ≤ 1 * (Z⁻¹ * Real.exp (-10 * R)) :=
            mul_le_mul_of_nonneg_right hs1 (mul_nonneg (inv_nonneg.mpr hZ_pos.le) (Real.exp_pos _).le)
        _ = Z⁻¹ * Real.exp (-10 * R) := one_mul _
    have hm_ge : Z⁻¹ * (1 / R) * Real.exp (-5 * R) ≤ moment w N := by
      set a : ℝ := 1 - 2 / R
      set b : ℝ := 1 - 1 / R
      have ha0 : 0 ≤ a := by
        dsimp only [a]
        have : 2 / R ≤ 1 := (div_le_one hR_pos).mpr (by linarith)
        linarith
      have hab : a ≤ b := by
        dsimp only [a, b]
        have : 1 / R ≤ 2 / R := div_le_div_of_nonneg_right (by norm_num) hR_pos.le
        linarith
      have hb1 : b < 1 := by
        dsimp only [b]; linarith [show (0 : ℝ) < 1 / R by positivity]
      have hsub_int : (∫ t in a..b, t ^ N * w t) ≤ moment w N := by
        unfold moment
        have hint0a := intervalIntegrable_sub (moment_integrable hw_int N) le_rfl ha0 (by linarith)
        have hintab := intervalIntegrable_sub (moment_integrable hw_int N) ha0 hab hb1.le
        have hintb1 := intervalIntegrable_sub (moment_integrable hw_int N) (by linarith) hb1.le le_rfl
        have h0a_nn : 0 ≤ ∫ t in (0 : ℝ)..a, t ^ N * w t :=
          intervalIntegral.integral_nonneg ha0 fun t ht =>
            mul_nonneg (pow_nonneg ht.1 N) (hw_nn t ⟨ht.1, by linarith [ht.2]⟩)
        have hb1_nn : 0 ≤ ∫ t in b..1, t ^ N * w t :=
          intervalIntegral.integral_nonneg hb1.le fun t ht =>
            mul_nonneg (pow_nonneg (by linarith [ht.1]) N) (hw_nn t ⟨by linarith [ht.1], ht.2⟩)
        have hsp : (∫ t in (0 : ℝ)..1, t ^ N * w t) =
            (∫ t in (0 : ℝ)..a, t ^ N * w t) + (∫ t in a..b, t ^ N * w t) +
            (∫ t in b..1, t ^ N * w t) := by
          rw [intervalIntegral.integral_add_adjacent_intervals hint0a hintab,
            intervalIntegral.integral_add_adjacent_intervals (hint0a.trans hintab) hintb1]
        linarith
      have hpt_ge : (∫ _t in a..b, Z⁻¹ * Real.exp (-5 * R)) ≤ ∫ t in a..b, t ^ N * w t := by
        refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
          (intervalIntegrable_sub (moment_integrable hw_int N) ha0 hab hb1.le) fun t ht => ?_
        have hx2 : 2 / R ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hR_pos two_pos]; linarith
        have hbase : Real.exp (-4 / R) ≤ t := by
          have h := exp_neg_two_mul_le_one_sub (by positivity : 0 ≤ 2 / R) hx2
          have hrew : -2 * (2 / R) = -4 / R := by ring
          rw [hrew] at h
          exact h.trans ht.1
        have hpow_ge : Real.exp (-4 * R) ≤ t ^ N := by
          have h1 := pow_le_pow_left₀ (Real.exp_pos _).le hbase N
          have hexp_n : (Real.exp (-4 / R)) ^ N = Real.exp (-4 * R) := by
            rw [← Real.exp_nat_mul]
            congr 1
            have : (N : ℝ) * (-4 / R) = -4 * (R ^ 2 / R) := by rw [hR_sq]; ring
            rw [this, sq, mul_div_cancel_right₀ R hR_pos.ne']
          rwa [hexp_n] at h1
        have hflat_ge : Real.exp (-R) ≤ flatW t := by
          have ht1 : t < 1 := lt_of_le_of_lt ht.2 hb1
          unfold flatW
          rw [if_pos ht1]
          refine Real.exp_le_exp.mpr ?_
          have h1t_ge : 1 / R ≤ 1 - t := by linarith [ht.2]
          have hinv_le : (1 - t)⁻¹ ≤ R := by
            rw [inv_le_comm₀ (by linarith) hR_pos]
            simpa [one_div] using h1t_ge
          linarith
        have hprod := mul_le_mul hpow_ge
          (mul_le_mul_of_nonneg_left hflat_ge (inv_nonneg.mpr hZ_pos.le))
          (mul_nonneg (inv_nonneg.mpr hZ_pos.le) (Real.exp_pos _).le)
          (pow_nonneg (by linarith [ht.1]) N)
        have hexp_mul : Real.exp (-4 * R) * Real.exp (-R) = Real.exp (-5 * R) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Z⁻¹ * Real.exp (-5 * R) = Real.exp (-4 * R) * (Z⁻¹ * Real.exp (-R)) := by
              rw [← hexp_mul]; ring
          _ ≤ t ^ N * w t := hprod
      have hba : b - a = 1 / R := by dsimp only [a, b]; ring
      rw [intervalIntegral.integral_const, smul_eq_mul, hba] at hpt_ge
      calc Z⁻¹ * (1 / R) * Real.exp (-5 * R)
          = (1 / R) * (Z⁻¹ * Real.exp (-5 * R)) := by ring
        _ ≤ ∫ t in a..b, t ^ N * w t := hpt_ge
        _ ≤ moment w N := hsub_int
    have htail_half : (∫ t in (1 - s)..1, t ^ N * w t) ≤ moment w N / 2 := by
      have hexp5 : 2 * R ≤ Real.exp (5 * R) := by
        have := Real.add_one_le_exp (5 * R); linarith
      have hrat_exp : Real.exp (-10 * R) ≤ (1 / R) * Real.exp (-5 * R) / 2 := by
        have h1 : Real.exp (-10 * R) * Real.exp (5 * R) = Real.exp (-5 * R) := by
          rw [← Real.exp_add]; congr 1; ring
        have h2 : 2 * R * Real.exp (-10 * R) ≤ Real.exp (-5 * R) := by
          calc 2 * R * Real.exp (-10 * R) ≤ Real.exp (5 * R) * Real.exp (-10 * R) :=
                mul_le_mul_of_nonneg_right hexp5 (Real.exp_pos _).le
            _ = Real.exp (-5 * R) := by rw [mul_comm, h1]
        have h3 : Real.exp (-10 * R) ≤ Real.exp (-5 * R) / (2 * R) :=
          (le_div_iff₀ (by positivity)).mpr (by linarith)
        calc Real.exp (-10 * R) ≤ Real.exp (-5 * R) / (2 * R) := h3
          _ = (1 / R) * Real.exp (-5 * R) / 2 := by field_simp [hR_pos.ne']
      calc (∫ t in (1 - s)..1, t ^ N * w t)
          ≤ Z⁻¹ * Real.exp (-10 * R) := htail_le
        _ ≤ Z⁻¹ * ((1 / R) * Real.exp (-5 * R) / 2) :=
            mul_le_mul_of_nonneg_left hrat_exp (inv_nonneg.mpr hZ_pos.le)
        _ = (Z⁻¹ * (1 / R) * Real.exp (-5 * R)) / 2 := by ring
        _ ≤ moment w N / 2 := by linarith
    have hbody_ge : moment w N / 2 ≤ ∫ t in (0 : ℝ)..(1 - s), t ^ N * w t := by
      have hsp : moment w N =
          (∫ t in (0 : ℝ)..(1 - s), t ^ N * w t) + (∫ t in (1 - s)..1, t ^ N * w t) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_sub (moment_integrable hw_int N) le_rfl h1s_mem.1 h1s_mem.2)
          (intervalIntegrable_sub (moment_integrable hw_int N) h1s_mem.1 h1s_mem.2 le_rfl)).symm
      linarith
    have hnum_ge : s ^ 2 * (moment w N / 2) ≤
        moment w (2 * k) - 2 * moment w (2 * k + 1) + moment w (2 * k + 2) := by
      rw [moment_num_eq hw_int k]
      have hint_num : IntervalIntegrable (fun t : ℝ => t ^ (2 * k) * (1 - t) ^ 2 * w t) volume 0 1 :=
        hw_int.continuousOn_mul (by fun_prop : Continuous (fun t : ℝ => t ^ (2 * k) * (1 - t) ^ 2)).continuousOn
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sub hint_num le_rfl h1s_mem.1 h1s_mem.2)
        (intervalIntegrable_sub hint_num h1s_mem.1 h1s_mem.2 le_rfl)
      have hrem_nn : 0 ≤ ∫ t in (1 - s)..1, t ^ (2 * k) * (1 - t) ^ 2 * w t :=
        intervalIntegral.integral_nonneg h1s_mem.2 fun t ht =>
          mul_nonneg (mul_nonneg (pow_nonneg (by linarith [ht.1, h1s_mem.1]) _) (sq_nonneg _))
            (hw_nn t ⟨by linarith [ht.1, h1s_mem.1], ht.2⟩)
      have hmain : s ^ 2 * (∫ t in (0 : ℝ)..(1 - s), t ^ N * w t) ≤
          ∫ t in (0 : ℝ)..(1 - s), t ^ (2 * k) * (1 - t) ^ 2 * w t := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on h1s_mem.1
          ((intervalIntegrable_sub (moment_integrable hw_int N) le_rfl h1s_mem.1 h1s_mem.2).const_mul _)
          (intervalIntegrable_sub hint_num le_rfl h1s_mem.1 h1s_mem.2) fun t ht => ?_
        have ht1 : t ≤ 1 := by linarith [ht.2, hs_pos]
        have hsq : s ^ 2 ≤ (1 - t) ^ 2 := by nlinarith [ht.2, hs_pos]
        have hpow : t ^ N ≤ t ^ (2 * k) := by
          dsimp only [N]; rw [pow_succ]; nlinarith [pow_nonneg ht.1 (2 * k), ht.1, ht1]
        have h1 : s ^ 2 * t ^ N ≤ t ^ (2 * k) * (1 - t) ^ 2 := by
          calc s ^ 2 * t ^ N ≤ (1 - t) ^ 2 * t ^ (2 * k) :=
                mul_le_mul hsq hpow (pow_nonneg ht.1 _) (sq_nonneg _)
            _ = t ^ (2 * k) * (1 - t) ^ 2 := mul_comm _ _
        have h2 := mul_le_mul_of_nonneg_right h1 (hw_nn t ⟨ht.1, ht1⟩)
        linarith
      calc s ^ 2 * (moment w N / 2) ≤ s ^ 2 * (∫ t in (0 : ℝ)..(1 - s), t ^ N * w t) :=
            mul_le_mul_of_nonneg_left hbody_ge (sq_nonneg s)
        _ ≤ ∫ t in (0 : ℝ)..(1 - s), t ^ (2 * k) * (1 - t) ^ 2 * w t := hmain
        _ ≤ ∫ t in (0 : ℝ)..1, t ^ (2 * k) * (1 - t) ^ 2 * w t := by linarith
    have hmN_pos : 0 < moment w N := moment_pos hw_nn hw_int hw_one N
    have hs2 : s ^ 2 / 2 = 1 / (200 * (N : ℝ)) := by
      dsimp only [s]
      rw [div_pow, one_pow, mul_pow, hR_sq]
      field_simp [hN_pos.ne']
      ring
    rw [← hs2]
    refine (le_div_iff₀ hmN_pos).mpr ?_
    calc s ^ 2 / 2 * moment w N = s ^ 2 * (moment w N / 2) := by ring
      _ ≤ moment w (2 * k) - 2 * moment w (2 * k + 1) + moment w (2 * k + 2) := hnum_ge
  have hsum_shift : Summable (fun k : ℕ => momentRatio w (k + 100)) :=
    (summable_nat_add_iff 100).mpr hsum
  have hsum_harm : Summable (fun k : ℕ => (1 / 600 : ℝ) * (1 / ((k + 100 : ℕ) : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hsum_shift
    refine le_trans ?_ (hlower (k + 100) (by omega))
    have hk100 : (1 : ℝ) ≤ ((k + 100 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 100)
    have hle3 : ((2 * (k + 100) + 1 : ℕ) : ℝ) ≤ 3 * ((k + 100 : ℕ) : ℝ) := by
      push_cast; linarith
    have hpos1 : (0 : ℝ) < 200 * ((2 * (k + 100) + 1 : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < 600 * ((k + 100 : ℕ) : ℝ) := by positivity
    calc (1 / 600 : ℝ) * (1 / ((k + 100 : ℕ) : ℝ))
        = 1 / (600 * ((k + 100 : ℕ) : ℝ)) := by ring
      _ ≤ 1 / (200 * ((2 * (k + 100) + 1 : ℕ) : ℝ)) :=
          one_div_le_one_div_of_le hpos1 (by linarith)
  have hharm : Summable (fun k : ℕ => 1 / (k : ℝ)) := by
    rw [← summable_nat_add_iff 100]
    have h := hsum_harm.mul_left 600
    simpa [mul_assoc] using h
  exact Real.not_summable_one_div_natCast hharm

end OMA.P_mo_183058_c2

theorem OMA.solution : type_of% @OMA.S_mo_183058_c2.main :=
  ⟨OMA.P_mo_183058_c2.part1, OMA.P_mo_183058_c2.part2,
    ⟨OMA.P_mo_183058_c2.part3a, OMA.P_mo_183058_c2.part3b⟩,
    ⟨OMA.P_mo_183058_c2.part4a, OMA.P_mo_183058_c2.part4b⟩⟩
