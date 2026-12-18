import OMAStatements.S_mo_333226
import Mathlib
-- Credit: @pankajarm
-- Karamata's argument (as in the MathOverflow question 333226): monomials, then polynomials,
-- then Weierstrass approximation.

namespace X229w1D
open Polynomial Filter Topology

/-- The weighted Abel mean. -/
noncomputable def Phi (a : ℕ → ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 - x) * ∑' i, a i * x ^ i * h (x ^ i)

theorem pow_mem_Icc {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (i : ℕ) : x ^ i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨pow_nonneg hx.1 i, pow_le_one₀ hx.1 hx.2.le⟩

theorem summ_of_bdd (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : ∀ x ∈ Set.Ico (0 : ℝ) 1, Summable (fun i => a i * x ^ i))
    (h : ℝ → ℝ) (M : ℝ) (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, |h t| ≤ M)
    (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) : Summable (fun i => a i * x ^ i * h (x ^ i)) := by
  refine Summable.of_norm_bounded ((hs x hx).mul_left M) (fun i => ?_)
  have h1 : 0 ≤ a i * x ^ i := mul_nonneg (ha i) (pow_nonneg hx.1 i)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
  have := hM _ (pow_mem_Icc hx i)
  nlinarith

theorem bdd_of_cont (h : ℝ → ℝ) (hc : ContinuousOn h (Set.Icc (0 : ℝ) 1)) :
    ∃ M, ∀ t ∈ Set.Icc (0 : ℝ) 1, |h t| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨M, fun t ht => by simpa [Real.norm_eq_abs] using hM t ht⟩

theorem ev_Ioo : ∀ᶠ x in nhdsWithin (1 : ℝ) (Set.Iio 1), x ∈ Set.Ioo (0 : ℝ) 1 :=
  Ioo_mem_nhdsLT (by norm_num)

theorem monomial_lim (a : ℕ → ℝ) (L : ℝ)
    (hL : Tendsto (fun x : ℝ => (1 - x) * ∑' i, a i * x ^ i) (nhdsWithin 1 (Set.Iio 1)) (nhds L))
    (k : ℕ) : Tendsto (Phi a (fun t => t ^ k)) (nhdsWithin 1 (Set.Iio 1)) (nhds (L / (k + 1))) := by
  have hy : Tendsto (fun x : ℝ => x ^ (k + 1)) (nhdsWithin 1 (Set.Iio 1))
      (nhdsWithin 1 (Set.Iio 1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · apply tendsto_nhdsWithin_of_tendsto_nhds
      exact (continuous_pow (k + 1)).tendsto' 1 1 (by simp)
    · filter_upwards [ev_Ioo] with x hx
      exact pow_lt_one₀ hx.1.le hx.2 (by omega)
  have hF := hL.comp hy
  have hG : Tendsto (fun x : ℝ => ∑ j ∈ Finset.range (k + 1), x ^ j) (nhdsWithin 1 (Set.Iio 1))
      (nhds ((k : ℝ) + 1)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    exact (continuous_finsetSum _ (fun j _ => continuous_pow j)).tendsto' 1 _ (by simp)
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  refine (hF.div hG hk).congr' ?_
  filter_upwards [ev_Ioo] with x hx
  simp only [Pi.div_apply, Function.comp_apply, Phi]
  have hpos : 0 < ∑ j ∈ Finset.range (k + 1), x ^ j := by
    rw [Finset.sum_range_succ']
    have : 0 ≤ ∑ j ∈ Finset.range k, x ^ (j + 1) :=
      Finset.sum_nonneg (fun j _ => pow_nonneg hx.1.le _)
    simp only [pow_zero]; linarith
  have hgeom := geom_sum_mul x (k + 1)
  have hsum : (∑' i, a i * (x ^ (k + 1)) ^ i) = ∑' i, a i * x ^ i * (x ^ i) ^ k := by
    congr 1; funext i
    rw [← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
    congr 2; ring
  rw [hsum, div_eq_iff hpos.ne']
  linear_combination (∑' i, a i * x ^ i * (x ^ i) ^ k) * hgeom

theorem poly_lim (a : ℕ → ℝ) (L : ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : ∀ x ∈ Set.Ico (0 : ℝ) 1, Summable (fun i => a i * x ^ i))
    (hL : Tendsto (fun x : ℝ => (1 - x) * ∑' i, a i * x ^ i) (nhdsWithin 1 (Set.Iio 1)) (nhds L))
    (p : ℝ[X]) : Tendsto (Phi a (fun t => p.eval t)) (nhdsWithin 1 (Set.Iio 1))
      (nhds (L * ∫ t in (0 : ℝ)..1, p.eval t)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hint : ∫ t in (0 : ℝ)..1, (p + q).eval t =
        (∫ t in (0 : ℝ)..1, p.eval t) + ∫ t in (0 : ℝ)..1, q.eval t := by
      simp only [eval_add]
      exact intervalIntegral.integral_add (p.continuous.intervalIntegrable 0 1)
        (q.continuous.intervalIntegrable 0 1)
    rw [hint, mul_add]
    refine (hp.add hq).congr' ?_
    filter_upwards [ev_Ioo] with x hx
    have hx' : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    obtain ⟨Mp, hMp⟩ := bdd_of_cont _ p.continuous.continuousOn
    obtain ⟨Mq, hMq⟩ := bdd_of_cont _ q.continuous.continuousOn
    have sp := summ_of_bdd a ha hs _ Mp hMp x hx'
    have sq := summ_of_bdd a ha hs _ Mq hMq x hx'
    simp only [Phi, eval_add, mul_add]
    rw [sp.tsum_add sq, mul_add]
  | monomial n c =>
    have hint : ∫ t in (0 : ℝ)..1, (monomial n c).eval t = c * (1 / (n + 1)) := by
      simp only [eval_monomial]
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp
    rw [hint]
    have hm := (monomial_lim a L hL n).const_mul c
    have he : Phi a (fun t => (monomial n c).eval t) = fun x => c * Phi a (fun t => t ^ n) x := by
      funext x
      simp only [Phi, eval_monomial]
      have : ∀ i, a i * x ^ i * (c * (x ^ i) ^ n) = c * (a i * x ^ i * (x ^ i) ^ n) :=
        fun i => by ring
      simp only [this]
      rw [tsum_mul_left]; ring
    rw [he]
    convert hm using 2
    ring

theorem karamata (a : ℕ → ℝ) (L : ℝ) (g : ℝ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : ∀ x ∈ Set.Ico (0 : ℝ) 1, Summable (fun i => a i * x ^ i))
    (hL : Tendsto (fun x : ℝ => (1 - x) * ∑' i, a i * x ^ i) (nhdsWithin 1 (Set.Iio 1)) (nhds L))
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    Tendsto (fun x : ℝ => (1 - x) * ∑' i, a i * x ^ i * g (x ^ i))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (L * ∫ t in (0 : ℝ)..1, g t)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set ε := δ / (2 * |L| + 3) with hε
  have hden : 0 < 2 * |L| + 3 := by positivity
  have hεpos : 0 < ε := div_pos hδ hden
  have hεδ : ε * (2 * |L| + 3) = δ := by rw [hε]; field_simp
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg ε hεpos
  have hlimp := poly_lim a L ha hs hL p
  rw [Metric.tendsto_nhds] at hlimp hL
  obtain ⟨Mg, hMg⟩ := bdd_of_cont g hg
  obtain ⟨Mp, hMp⟩ := bdd_of_cont _ p.continuous.continuousOn
  -- integral comparison
  have hint : |(∫ t in (0 : ℝ)..1, g t) - ∫ t in (0 : ℝ)..1, p.eval t| ≤ ε := by
    have hgi : IntervalIntegrable g MeasureTheory.volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one]; exact hg
    rw [← intervalIntegral.integral_sub hgi (p.continuous.intervalIntegrable 0 1)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := ε)
      (f := fun t => g t - p.eval t) (fun t ht => by
        rw [Set.uIoc_of_le zero_le_one] at ht
        have := hp t ⟨ht.1.le, ht.2⟩
        rw [Real.norm_eq_abs, abs_sub_comm]; exact this.le)
    simpa [Real.norm_eq_abs] using this
  filter_upwards [ev_Ioo, hL 1 one_pos, hlimp ε hεpos] with x hx hF hP
  have hx' : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  have sg := summ_of_bdd a ha hs g Mg hMg x hx'
  have sp := summ_of_bdd a ha hs _ Mp hMp x hx'
  have s0 := hs x hx'
  rw [Real.dist_eq] at hF hP ⊢
  simp only [Phi] at hP
  -- tail comparison
  have hdiff : |(∑' i, a i * x ^ i * g (x ^ i)) - ∑' i, a i * x ^ i * p.eval (x ^ i)| ≤
      ε * ∑' i, a i * x ^ i := by
    rw [← sg.tsum_sub sp, ← tsum_mul_left]
    have sd := sg.sub sp
    have se := s0.mul_left ε
    have hb : ∀ i, |a i * x ^ i * g (x ^ i) - a i * x ^ i * p.eval (x ^ i)| ≤ ε * (a i * x ^ i) := by
      intro i
      have h1 : 0 ≤ a i * x ^ i := mul_nonneg (ha i) (pow_nonneg hx.1.le i)
      have h2 := hp _ (pow_mem_Icc hx' i)
      rw [← mul_sub, abs_mul, abs_of_nonneg h1, abs_sub_comm, mul_comm]
      exact mul_le_mul_of_nonneg_right h2.le h1
    rw [abs_le]
    constructor
    · rw [← tsum_neg]
      exact se.neg.tsum_le_tsum (fun i => by linarith [(abs_le.mp (hb i)).1]) sd
    · exact sd.tsum_le_tsum (fun i => (abs_le.mp (hb i)).2) se
  have hFb : (1 - x) * ∑' i, a i * x ^ i ≤ |L| + 1 := by
    have := (abs_lt.mp hF).2; have := le_abs_self L; linarith
  have h1x : 0 < 1 - x := by linarith [hx.2]
  have hA : |(1 - x) * ∑' i, a i * x ^ i * g (x ^ i) - (1 - x) * ∑' i, a i * x ^ i * p.eval (x ^ i)|
      ≤ ε * (|L| + 1) := by
    rw [← mul_sub, abs_mul, abs_of_pos h1x]
    calc (1 - x) * |(∑' i, a i * x ^ i * g (x ^ i)) - ∑' i, a i * x ^ i * p.eval (x ^ i)|
        ≤ (1 - x) * (ε * ∑' i, a i * x ^ i) := mul_le_mul_of_nonneg_left hdiff h1x.le
      _ = ε * ((1 - x) * ∑' i, a i * x ^ i) := by ring
      _ ≤ ε * (|L| + 1) := mul_le_mul_of_nonneg_left hFb hεpos.le
  have hC : |L * (∫ t in (0 : ℝ)..1, p.eval t) - L * ∫ t in (0 : ℝ)..1, g t| ≤ |L| * ε := by
    rw [← mul_sub, abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hint (abs_nonneg L)
  calc |(1 - x) * ∑' i, a i * x ^ i * g (x ^ i) - L * ∫ t in (0 : ℝ)..1, g t|
      ≤ |(1 - x) * ∑' i, a i * x ^ i * g (x ^ i) - (1 - x) * ∑' i, a i * x ^ i * p.eval (x ^ i)|
        + |(1 - x) * ∑' i, a i * x ^ i * p.eval (x ^ i) - L * ∫ t in (0 : ℝ)..1, p.eval t|
        + |L * (∫ t in (0 : ℝ)..1, p.eval t) - L * ∫ t in (0 : ℝ)..1, g t| := by
        have := abs_sub_le ((1 - x) * ∑' i, a i * x ^ i * g (x ^ i))
          ((1 - x) * ∑' i, a i * x ^ i * p.eval (x ^ i)) (L * ∫ t in (0 : ℝ)..1, g t)
        have := abs_sub_le ((1 - x) * ∑' i, a i * x ^ i * p.eval (x ^ i))
          (L * ∫ t in (0 : ℝ)..1, p.eval t) (L * ∫ t in (0 : ℝ)..1, g t)
        linarith
    _ < ε * (|L| + 1) + ε + |L| * ε := by linarith
    _ ≤ δ := by rw [← hεδ]; nlinarith [abs_nonneg L]

end X229w1D

theorem OMA.solution : type_of% @OMA.S_mo_333226.main := X229w1D.karamata
