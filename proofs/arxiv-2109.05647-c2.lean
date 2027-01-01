import OMAStatements.S_arxiv_2109_05647_c2
import Mathlib

namespace KA2109
open OMA.S_arxiv_2109_05647_c2 MeasureTheory

/-- `|y|^(-a)` is integrable on a ball of `ℝᴺ` exactly when `a < N`. -/
lemma ball_iff {N : ℕ} (hN : 1 ≤ N) {ρ : ℝ} (hρ : 0 < ρ) (a : ℝ) :
    IntegrableOn (fun y : E N => ‖y‖ ^ (-a)) (Metric.ball 0 ρ) ↔ a < N := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have h1 : (Metric.ball (0 : E N) ρ).indicator (fun y => ‖y‖ ^ (-a)) =
      fun y => (Set.Iio ρ).indicator (fun r : ℝ => r ^ (-a)) ‖y‖ := by
    funext y
    by_cases h : ‖y‖ < ρ
    · rw [Set.indicator_of_mem (by simpa using h), Set.indicator_of_mem (show ‖y‖ ∈ Set.Iio ρ from h)]
    · rw [Set.indicator_of_notMem (by simpa using h),
        Set.indicator_of_notMem (show ‖y‖ ∉ Set.Iio ρ from h)]
  rw [← integrable_indicator_iff measurableSet_ball, h1,
    integrable_fun_norm_addHaar (volume : Measure (E N))
      (f := (Set.Iio ρ).indicator (fun r : ℝ => r ^ (-a)))]
  have h2 : Set.EqOn (fun y : ℝ => y ^ (Module.finrank ℝ (E N) - 1) •
      (Set.Iio ρ).indicator (fun r : ℝ => r ^ (-a)) y)
      ((Set.Iio ρ).indicator (fun r : ℝ => r ^ ((N : ℝ) - 1 - a))) (Set.Ioi 0) := by
    intro y hy
    have hy : 0 < y := hy
    by_cases h : y < ρ
    · simp only [Set.indicator_of_mem (show y ∈ Set.Iio ρ from h), finrank_euclideanSpace_fin,
        smul_eq_mul]
      rw [← Real.rpow_natCast, ← Real.rpow_add hy, Nat.cast_sub hN]
      congr 1; push_cast; ring
    · simp only [Set.indicator_of_notMem (show y ∉ Set.Iio ρ from h), smul_zero]
  rw [integrableOn_congr_fun h2 measurableSet_Ioi, IntegrableOn,
    integrable_indicator_iff measurableSet_Iio, IntegrableOn,
    Measure.restrict_restrict measurableSet_Iio, Set.inter_comm, Set.Ioi_inter_Iio, ← IntegrableOn,
    intervalIntegral.integrableOn_Ioo_rpow_iff hρ]
  constructor <;> intro h <;> linarith

lemma box_iff {k N : ℕ} (hN : 1 ≤ N) {ρ : ℝ} (hρ : 0 < ρ) (a : ℝ) :
    IntegrableOn (fun z : E k × E N => ‖z.2‖ ^ (-a)) (box k N ρ) ↔ a < N := by
  have hfin : IsFiniteMeasure ((volume : Measure (E k)).restrict (Metric.ball 0 ρ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hne : (volume : Measure (E k)).restrict (Metric.ball 0 ρ) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]
    exact (Metric.measure_ball_pos _ _ hρ).ne'
  rw [← ball_iff hN hρ a]
  unfold IntegrableOn box
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact Integrable.comp_snd_iff (f := fun y : E N => ‖y‖ ^ (-a)) hne

lemma not_int {k N : ℕ} (hN : 1 ≤ N) {ρ : ℝ} (hρ : 0 < ρ) {a c : ℝ} (hc : 0 < c) (ha : (N : ℝ) ≤ a)
    {g : E k × E N → ℝ} (hg : ∀ z ∈ box k N ρ, z.2 ≠ 0 → c * ‖z.2‖ ^ (-a) ≤ g z) :
    ¬ IntegrableOn g (box k N ρ) := by
  intro h
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine absurd ((box_iff (k := k) hN hρ a).mp ?_) (not_lt.mpr ha)
  have hm : Measurable (fun z : E k × E N => ‖z.2‖ ^ (-a)) := by fun_prop
  refine Integrable.mono' (h.norm.const_mul c⁻¹) hm.aestronglyMeasurable ?_
  have hb : MeasurableSet (box k N ρ) := measurableSet_ball.prod measurableSet_ball
  filter_upwards [ae_restrict_mem hb] with z hz
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  by_cases h0 : z.2 = 0
  · rw [h0, norm_zero, Real.zero_rpow (by linarith)]; positivity
  · rw [le_inv_mul_iff₀ hc]
    exact (hg z hz h0).trans (Real.le_norm_self _)

end KA2109

open KA2109 OMA.S_arxiv_2109_05647_c2 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_05647_c2.main := by
  intro k N s ρ hN hs hs1 hn hρ n p
  have hn' : 0 < n - 2 * s := by simp only [n]; linarith
  have hnk : n = k + N := by simp [n]
  have hp : 0 < p := div_pos (by linarith) hn'
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hmodel : ∀ z : E k × E N, model k N s z = ‖z.2‖ ^ (-((n - 2 * s) / 2)) := by
    intro z; unfold model; congr 1; ring
  have hpow : ∀ z : E k × E N, model k N s z ^ p = ‖z.2‖ ^ (-((n + 2 * s) / 2)) := by
    intro z
    rw [hmodel, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    simp only [p]; field_simp
  refine ⟨fun u c hc hu => ⟨fun x hx e he hint => ?_, fun hk => ?_, fun hk => ?_⟩, fun hk => ?_,
    fun hk => ?_⟩
  · set q := 2 / (n - 2 * s) with hq
    have hq0 : 0 < q := by positivity
    have key : IntegrableOn (fun r : ℝ => r ^ (-1 : ℝ)) (Set.Ioo 0 ρ) := by
      refine Integrable.mono' (hint.norm.const_mul (c ^ q)⁻¹)
        (by fun_prop : Measurable fun r : ℝ => r ^ (-1 : ℝ)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hr0 : 0 < r := hr.1
      have hnr : ‖r • e‖ = r := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hr0.le]
      have h1 := hu (x, r • e) ⟨hx, by simpa [hnr] using hr.2⟩
        (by intro h; simp only at h; rw [h, norm_zero] at hnr; linarith)
      rw [hmodel] at h1
      simp only [hnr] at h1
      have h2 := Real.rpow_le_rpow (by positivity) h1 hq0.le
      rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_mul hr0.le,
        show -((n - 2 * s) / 2) * q = -1 by rw [hq]; field_simp] at h2
      rw [Real.norm_of_nonneg (by positivity), le_inv_mul_iff₀ (by positivity)]
      exact h2.trans (Real.le_norm_self _)
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff hρ] at key
    linarith
  · refine not_int hN hρ (a := (n + 2 * s) / 2) (c := c ^ p) (by positivity) (by linarith)
      fun z hz h0 => ?_
    have h1 := hu z hz h0
    have hm : 0 ≤ model k N s z := by rw [hmodel]; positivity
    have h2 := Real.rpow_le_rpow (by positivity) h1 hp.le
    rwa [Real.mul_rpow hc.le hm, hpow] at h2
  · refine not_int hN hρ (a := (n - 2 * s) / 2) (c := c) hc (by linarith) fun z hz h0 => ?_
    have h1 := hu z hz h0
    rwa [hmodel] at h1
  · simp only [hpow]
    exact (box_iff hN hρ _).mpr (by linarith)
  · have : model k N s = fun z => ‖z.2‖ ^ (-((n - 2 * s) / 2)) := funext hmodel
    rw [this]
    exact (box_iff hN hρ _).mpr (by linarith)
