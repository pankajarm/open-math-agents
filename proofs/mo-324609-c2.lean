import OMAStatements.S_mo_324609_c2
import Mathlib

namespace Subord
open MeasureTheory Set OMA.S_mo_324609_c2

/-- The model integrand. -/
noncomputable def phi (a : ℝ) (N : ℕ) (t : ℝ) : ℝ := 1 / (t * √t) * Real.exp (-(a / t)) * (1 + (2 / √t) ^ N)

lemma phi_meas (a : ℝ) (N : ℕ) : Measurable (phi a N) := by unfold phi; fun_prop

lemma phi_pos (a : ℝ) (N : ℕ) {t : ℝ} (ht : 0 < t) : 0 < phi a N t := by unfold phi; positivity

lemma phi_int (a : ℝ) (ha : 0 < a) (N : ℕ) : IntegrableOn (phi a N) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine Measure.integrableOn_of_bounded (M := (1 + 2 ^ N) * ((N + 2).factorial / a ^ (N + 2))) (by simp)
      (phi_meas a N).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 := ht.1
    rw [Real.norm_of_nonneg (phi_pos a N ht0).le]
    have hs0 : 0 < √t := Real.sqrt_pos.2 ht0
    have hs1 : √t ≤ 1 := Real.sqrt_le_one.2 ht.2
    have hst : t ≤ √t := by nlinarith [Real.mul_self_sqrt ht0.le]
    have h1 : 1 / (t * √t) ≤ 1 / t ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (by rw [sq]; exact mul_le_mul_of_nonneg_left hst ht0.le)
    have h2 : 1 + (2 / √t) ^ N ≤ (1 + 2 ^ N) * (1 / t ^ N) := by
      have h3 : 1 ≤ 1 / t ^ N := (one_le_div (by positivity)).2 (pow_le_one₀ ht0.le ht.2)
      have h4 : (2 / √t) ^ N ≤ 2 ^ N * (1 / t ^ N) := by
        rw [div_pow, mul_one_div]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ ht0.le hst N)
      linarith
    have h5 : Real.exp (-(a / t)) ≤ (N + 2).factorial / a ^ (N + 2) * t ^ (N + 2) := by
      have h6 := Real.pow_div_factorial_le_exp (a / t) (by positivity) (N + 2)
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
      refine le_trans (le_of_eq ?_) h6
      rw [div_pow]; field_simp
    calc phi a N t ≤ 1 / t ^ 2 * ((N + 2).factorial / a ^ (N + 2) * t ^ (N + 2)) * ((1 + 2 ^ N) * (1 / t ^ N)) := by
          unfold phi
          exact mul_le_mul (mul_le_mul h1 h5 (Real.exp_pos _).le (by positivity)) h2 (by positivity) (by positivity)
      _ = _ := by field_simp; ring
  · have hg : IntegrableOn (fun t : ℝ => (1 + 2 ^ N) * t ^ (-(3 / 2) : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul _
    refine Integrable.mono' hg (phi_meas a N).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := one_pos.trans ht
    rw [Real.norm_of_nonneg (phi_pos a N ht0).le]
    have hs1 : 1 ≤ √t := Real.one_le_sqrt.2 (le_of_lt ht)
    have h1 : 1 / (t * √t) = t ^ (-(3 / 2) : ℝ) := by
      rw [Real.rpow_neg ht0.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht0, Real.rpow_one,
        ← Real.sqrt_eq_rpow, one_div]
    have h2 : (2 / √t) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by positivity) (div_le_self two_pos.le hs1) N
    have h3 : Real.exp (-(a / t)) ≤ 1 := Real.exp_le_one_iff.2 (by have := div_pos ha ht0; linarith)
    have h4 : 0 < t ^ (-(3 / 2) : ℝ) := Real.rpow_pos_of_pos ht0 _
    unfold phi
    rw [h1]
    calc _ ≤ t ^ (-(3 / 2) : ℝ) * 1 * (1 + 2 ^ N) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 h4.le) (by linarith) (by positivity) (by positivity)
      _ = _ := by ring

/-- The model integrand after scaling. -/
lemma phi_scale (a : ℝ) (N : ℕ) {R t : ℝ} (hR : 0 < R) (ht : 0 < t) :
    phi a N ((R ^ 2)⁻¹ * t) = R ^ 3 * (1 / (t * √t) * Real.exp (-(a * R ^ 2 / t)) * (1 + (2 * R / √t) ^ N)) := by
  have h1 : √((R ^ 2)⁻¹ * t) = √t / R := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq hR.le]; ring
  have h2 : 2 / (√t / R) = 2 * R / √t := by field_simp
  have h3 : a / ((R ^ 2)⁻¹ * t) = a * R ^ 2 / t := by field_simp
  have h4 : 1 / ((R ^ 2)⁻¹ * t * (√t / R)) = R ^ 3 * (1 / (t * √t)) := by field_simp
  rw [phi, h1, h2, h3, h4]; ring

section
variable {D c₁ c₂ a₁ a₂ : ℝ} {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {h : ℝ → X → X → ℝ}

lemma mono (H : Gaussian D c₁ c₂ a₁ a₂ μ h) (x : X) {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    μ.real (Metric.ball x r) ≤ μ.real (Metric.ball x R) := by
  refine measureReal_mono (Metric.ball_subset_ball hR) fun hT => ?_
  have := H.ball_pos x R (hr.trans_le hR)
  rw [measureReal_def, hT] at this
  simp at this

/-- Doubling gives polynomial growth of the volume. -/
lemma growth (H : Gaussian D c₁ c₂ a₁ a₂ μ h) {N : ℕ} (hN : D ≤ 2 ^ N) (x : X) {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    μ.real (Metric.ball x R) ≤ (2 * R / r) ^ N * μ.real (Metric.ball x r) := by
  have hD : 0 ≤ D := by
    have h1 := H.doubling x r hr
    have h2 := H.ball_pos x r hr
    have h3 := H.ball_pos x (2 * r) (by positivity)
    exact (pos_of_mul_pos_left (h3.trans_le h1) h2.le).le
  have hk : ∀ k : ℕ, μ.real (Metric.ball x (2 ^ k * r)) ≤ D ^ k * μ.real (Metric.ball x r) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := H.doubling x (2 ^ k * r) (by positivity)
      rw [show 2 * (2 ^ k * r) = 2 ^ (k + 1) * r by ring] at this
      refine this.trans ?_
      rw [pow_succ' D, mul_assoc]
      exact mul_le_mul_of_nonneg_left ih hD
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near ((one_le_div hr).2 hR) one_lt_two
  have hk3 : R ≤ 2 ^ (k + 1) * r := ((div_lt_iff₀ hr).1 hk2).le
  refine (mono H x (hr.trans_le hR) hk3).trans ((hk (k + 1)).trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ (H.ball_pos x r hr).le
  calc D ^ (k + 1) ≤ (2 ^ N) ^ (k + 1) := pow_le_pow_left₀ hD hN _
    _ = (2 ^ (k + 1)) ^ N := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ _ := by
      refine pow_le_pow_left₀ (by positivity) ?_ N
      rw [pow_succ', mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hk1 two_pos.le

lemma inv_vol (H : Gaussian D c₁ c₂ a₁ a₂ μ h) {N : ℕ} (hN : D ≤ 2 ^ N) (x : X) {R t : ℝ} (hR : 0 < R) (ht : 0 < t) :
    1 / μ.real (Metric.ball x √t) ≤ (1 + (2 * R / √t) ^ N) / μ.real (Metric.ball x R) := by
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  have hV := H.ball_pos x R hR
  have hv := H.ball_pos x √t hs
  rw [div_le_div_iff₀ hv hV, one_mul]
  have h0 : 0 ≤ (2 * R / √t) ^ N := by positivity
  rcases le_total √t R with h1 | h1
  · have := growth H hN x hs h1
    nlinarith
  · have := mono H x hR h1
    nlinarith [mul_nonneg h0 hv.le]

lemma dom (H : Gaussian D c₁ c₂ a₁ a₂ μ h) (hc₂ : 0 < c₂) {N : ℕ} (hN : D ≤ 2 ^ N) {a : ℝ} (h1 : a ≤ 1 / 4) (h2 : a ≤ a₂)
    {s : ℝ} (hs : 0 < s) (x y : X) {R : ℝ} (hR : 0 < R) (hR2 : R ^ 2 = s ^ 2 + dist x y ^ 2) {t : ℝ} (ht : 0 < t) :
    integrand h s x y t ≤
      s * c₂ / (2 * √Real.pi) / (μ.real (Metric.ball x R) * R ^ 3) * phi a N ((R ^ 2)⁻¹ * t) := by
  have hV := H.ball_pos x R hR
  have hpi : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  have hv := H.ball_pos x √t hst
  have he : Real.exp (-(s ^ 2 / (4 * t))) * Real.exp (-(a₂ * dist x y ^ 2 / t)) ≤ Real.exp (-(a * R ^ 2 / t)) := by
    rw [← Real.exp_add, Real.exp_le_exp, hR2]
    have e : s ^ 2 / (4 * t) + a₂ * dist x y ^ 2 / t - a * (s ^ 2 + dist x y ^ 2) / t =
        ((1 / 4 - a) * s ^ 2 + (a₂ - a) * dist x y ^ 2) / t := by field_simp; ring
    have : 0 ≤ ((1 / 4 - a) * s ^ 2 + (a₂ - a) * dist x y ^ 2) / t := by
      have := sub_nonneg.2 h1
      have := sub_nonneg.2 h2
      positivity
    linarith
  have hi := inv_vol H hN x hR ht
  rw [phi_scale a N hR ht]
  calc integrand h s x y t
      ≤ s / (2 * √Real.pi) * (1 / (t * √t)) * Real.exp (-(s ^ 2 / (4 * t))) *
          (c₂ / μ.real (Metric.ball x √t) * Real.exp (-(a₂ * dist x y ^ 2 / t))) :=
        mul_le_mul_of_nonneg_left (H.upper t x y ht) (by positivity)
    _ = s / (2 * √Real.pi) * (1 / (t * √t)) * c₂ * ((Real.exp (-(s ^ 2 / (4 * t))) * Real.exp (-(a₂ * dist x y ^ 2 / t))) *
          (1 / μ.real (Metric.ball x √t))) := by ring
    _ ≤ s / (2 * √Real.pi) * (1 / (t * √t)) * c₂ * (Real.exp (-(a * R ^ 2 / t)) *
          ((1 + (2 * R / √t) ^ N) / μ.real (Metric.ball x R))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul he hi (by positivity) (Real.exp_pos _).le) (by positivity)
    _ = _ := by field_simp

lemma nonneg (H : Gaussian D c₁ c₂ a₁ a₂ μ h) (hc₁ : 0 < c₁) {s : ℝ} (hs : 0 < s) (x y : X) {t : ℝ} (ht : 0 < t) :
    0 ≤ integrand h s x y t := by
  have hv := H.ball_pos x √t (Real.sqrt_pos.2 ht)
  have : 0 ≤ h t x y := le_trans (by positivity) (H.lower t x y ht)
  unfold integrand; positivity

lemma low (H : Gaussian D c₁ c₂ a₁ a₂ μ h) (hc₁ : 0 < c₁) {b : ℝ} (h1 : 1 / 4 ≤ b) (h2 : a₁ ≤ b)
    {s : ℝ} (hs : 0 < s) (x y : X) {R : ℝ} (hR : 0 < R) (hR2 : R ^ 2 = s ^ 2 + dist x y ^ 2) {t : ℝ}
    (ht : t ∈ Icc (R ^ 2 / 2) (R ^ 2)) :
    s / (2 * √Real.pi) * (1 / R ^ 3) * Real.exp (-(2 * b)) * (c₁ / μ.real (Metric.ball x R)) ≤ integrand h s x y t := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  have hst : 0 < √t := Real.sqrt_pos.2 ht0
  have hsR : √t ≤ R := Real.sqrt_le_iff.2 ⟨hR.le, ht.2⟩
  have hV := H.ball_pos x R hR
  have hv := H.ball_pos x √t hst
  have hm := mono H x hst hsR
  have he : Real.exp (-(2 * b)) ≤ Real.exp (-(s ^ 2 / (4 * t))) * Real.exp (-(a₁ * dist x y ^ 2 / t)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have e : 2 * b - (s ^ 2 / (4 * t) + a₁ * dist x y ^ 2 / t) =
        (b * (2 * t - R ^ 2) + ((b - 1 / 4) * s ^ 2 + (b - a₁) * dist x y ^ 2)) / t := by
      rw [hR2]; field_simp; ring
    have : 0 ≤ (b * (2 * t - R ^ 2) + ((b - 1 / 4) * s ^ 2 + (b - a₁) * dist x y ^ 2)) / t := by
      have := sub_nonneg.2 h1
      have := sub_nonneg.2 h2
      have : 0 ≤ 2 * t - R ^ 2 := by linarith [ht.1]
      have : 0 ≤ b := by linarith
      positivity
    linarith
  have h3 : 1 / R ^ 3 ≤ 1 / (t * √t) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc t * √t ≤ R ^ 2 * R := mul_le_mul ht.2 hsR hst.le (by positivity)
      _ = R ^ 3 := by ring
  have h4 : c₁ / μ.real (Metric.ball x R) ≤ c₁ / μ.real (Metric.ball x √t) :=
    div_le_div_of_nonneg_left hc₁.le hv hm
  calc s / (2 * √Real.pi) * (1 / R ^ 3) * Real.exp (-(2 * b)) * (c₁ / μ.real (Metric.ball x R))
      ≤ s / (2 * √Real.pi) * (1 / (t * √t)) * (Real.exp (-(s ^ 2 / (4 * t))) * Real.exp (-(a₁ * dist x y ^ 2 / t))) *
          (c₁ / μ.real (Metric.ball x √t)) := by gcongr
    _ = s / (2 * √Real.pi) * (1 / (t * √t)) * Real.exp (-(s ^ 2 / (4 * t))) *
          (c₁ / μ.real (Metric.ball x √t) * Real.exp (-(a₁ * dist x y ^ 2 / t))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (H.lower t x y ht0) (by positivity)

end

lemma real_line : Gaussian 2 (1 / √Real.pi) (1 / √Real.pi) (1 / 4) (1 / 4) (volume : Measure ℝ)
      (fun t x y => 1 / √(4 * Real.pi * t) * Real.exp (-(dist x y ^ 2 / (4 * t)))) := by
  have hb : ∀ x r : ℝ, 0 < r → (volume : Measure ℝ).real (Metric.ball x r) = 2 * r := fun x r hr => by
    rw [measureReal_def, Real.volume_ball, ENNReal.toReal_ofReal (by positivity)]
  have key : ∀ t x y : ℝ, 0 < t → 1 / √Real.pi / (volume : Measure ℝ).real (Metric.ball x √t) *
      Real.exp (-(1 / 4 * dist x y ^ 2 / t)) = 1 / √(4 * Real.pi * t) * Real.exp (-(dist x y ^ 2 / (4 * t))) := by
    intro t x y ht
    rw [hb x _ (Real.sqrt_pos.2 ht), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq two_pos.le]
    congr 1
    · field_simp
    · congr 2; field_simp
  refine ⟨fun x r hr => by rw [hb x r hr]; positivity, fun x r hr => ?_, fun x y => by fun_prop,
    fun t x y ht => (key t x y ht).le, fun t x y ht => (key t x y ht).ge⟩
  rw [hb x r hr, hb x _ (by positivity)]

end Subord

open Subord MeasureTheory Set OMA.S_mo_324609_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_324609_c2.main := by
  refine ⟨fun D c₁ c₂ a₁ a₂ hc₁ hc₂ ha₁ ha₂ => ?_, real_line⟩
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt D one_lt_two
  set a := min (1 / 4) a₂ with ha
  set b := max (1 / 4) a₁ with hb
  have ha0 : 0 < a := lt_min (by norm_num) ha₂
  have hpi : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hJ : 0 ≤ ∫ t in Ioi (0 : ℝ), phi a N t := setIntegral_nonneg measurableSet_Ioi fun t ht => (phi_pos a N ht).le
  refine ⟨c₁ * Real.exp (-(2 * b)) / (4 * √Real.pi), c₂ / (2 * √Real.pi) * ((∫ t in Ioi (0 : ℝ), phi a N t) + 1),
    by positivity, by positivity, ?_⟩
  intro X _ _ μ h H s x y hs
  set R := √(s ^ 2 + dist x y ^ 2) with hRdef
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hR2 : R ^ 2 = s ^ 2 + dist x y ^ 2 := Real.sq_sqrt (by positivity)
  have hV := H.ball_pos x R hR
  set K := s * c₂ / (2 * √Real.pi) / (μ.real (Metric.ball x R) * R ^ 3) with hK
  have hg : IntegrableOn (fun t => K * phi a N ((R ^ 2)⁻¹ * t)) (Ioi 0) := by
    refine Integrable.const_mul ?_ K
    have := (integrableOn_Ioi_comp_mul_left_iff (phi a N) 0 (show 0 < (R ^ 2)⁻¹ by positivity)).2
      (by rw [mul_zero]; exact phi_int a ha0 N)
    exact this
  have hmeas : Measurable (integrand h s x y) := by
    have := H.measurable x y
    unfold integrand
    fun_prop
  have hint : IntegrableOn (integrand h s x y) (Ioi 0) := by
    refine Integrable.mono' hg hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (nonneg H hc₁ hs x y ht)]
    exact dom H hc₂ hN.le (min_le_left _ _) (min_le_right _ _) hs x y hR hR2 ht
  refine ⟨hint, ?_, ?_⟩
  · have hsub : Icc (R ^ 2 / 2) (R ^ 2) ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le (by positivity) ht.1
    have h1 : ∫ t in Icc (R ^ 2 / 2) (R ^ 2), integrand h s x y t ≤ poisson h s x y :=
      setIntegral_mono_set hint (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using nonneg H hc₁ hs x y ht)
        (LE.le.eventuallyLE hsub)
    refine le_trans ?_ h1
    have h2 := setIntegral_mono_on (μ := volume) (integrableOn_const (C := s / (2 * √Real.pi) * (1 / R ^ 3) *
      Real.exp (-(2 * b)) * (c₁ / μ.real (Metric.ball x R))) measure_Icc_lt_top.ne) (hint.mono_set hsub) measurableSet_Icc
      (fun t ht => low H hc₁ (le_max_left _ _) (le_max_right _ _) hs x y hR hR2 ht)
    refine le_trans (le_of_eq ?_) h2
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by nlinarith [sq_nonneg R]), smul_eq_mul]
    field_simp
    ring
  · have h1 : poisson h s x y ≤ ∫ t in Ioi (0 : ℝ), K * phi a N ((R ^ 2)⁻¹ * t) :=
      setIntegral_mono_on hint hg measurableSet_Ioi fun t ht =>
        dom H hc₂ hN.le (min_le_left _ _) (min_le_right _ _) hs x y hR hR2 ht
    refine h1.trans ?_
    rw [integral_const_mul, integral_comp_mul_left_Ioi (phi a N) 0 (show 0 < (R ^ 2)⁻¹ by positivity), mul_zero, inv_inv,
      smul_eq_mul]
    set J := ∫ t in Ioi (0 : ℝ), phi a N t
    have : c₂ / (2 * √Real.pi) * (J + 1) * (s / (R * μ.real (Metric.ball x R))) =
        K * (R ^ 2 * J) + K * R ^ 2 := by rw [hK]; field_simp
    rw [this]
    have : 0 ≤ K * R ^ 2 := by positivity
    linarith
