import OMAStatements.S_mo_206067_c2
import Mathlib

namespace C2_206067
open MeasureTheory Filter Topology Real OMA.S_mo_206067_c2

/-! ### Concentration of the Gaussian at a one-sided Lebesgue point -/

lemma gauss_pt (t z ε c H : ℝ) (ht : 0 < t) (hz : 0 ≤ z) (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (hH : H ≤ ε * z + c * z ^ 3) :
    H * (z / (2 * t) * exp (-z ^ 2 / (4 * t))) ≤
      (4 * ε + 64 * c * t) * exp (-(1 / (8 * t)) * z ^ 2) := by
  set s := z ^ 2 / (8 * t) with hs
  have s0 : 0 ≤ s := by positivity
  have e1 : exp (-z ^ 2 / (4 * t)) = exp (-s) * exp (-s) := by
    rw [← exp_add]; congr 1; rw [hs]; field_simp; ring
  have e2 : exp (-(1 / (8 * t)) * z ^ 2) = exp (-s) := by
    congr 1; rw [hs]; field_simp
  have q := quadratic_le_exp_of_nonneg s0
  have ee : exp s * exp (-s) = 1 := by rw [← exp_add]; simp
  have E0 := exp_pos (-s)
  have b1 : s * exp (-s) ≤ 1 := by rw [← ee]; nlinarith [sq_nonneg s]
  have b2 : s ^ 2 * exp (-s) ≤ 2 := by nlinarith [sq_nonneg s]
  have p1 : ε * z * (z / (2 * t)) = ε * 4 * s := by rw [hs]; field_simp; ring
  have p2 : c * z ^ 3 * (z / (2 * t)) = c * (32 * t) * s ^ 2 := by rw [hs]; field_simp; ring
  have h1 : H * (z / (2 * t)) ≤ ε * 4 * s + c * (32 * t) * s ^ 2 := by
    have := mul_le_mul_of_nonneg_right hH (show 0 ≤ z / (2 * t) by positivity)
    linarith
  rw [e1, e2]
  calc H * (z / (2 * t) * (exp (-s) * exp (-s)))
      = H * (z / (2 * t)) * exp (-s) * exp (-s) := by ring
    _ ≤ (ε * 4 * s + c * (32 * t) * s ^ 2) * exp (-s) * exp (-s) := by gcongr
    _ = (ε * 4 * (s * exp (-s)) + c * (32 * t) * (s ^ 2 * exp (-s))) * exp (-s) := by ring
    _ ≤ (ε * 4 * 1 + c * (32 * t) * 2) * exp (-s) := by gcongr
    _ = _ := by ring

lemma gauss_bound (h : ℝ → ℝ) (hi : IntervalIntegrable h volume 0 1) (t ε c : ℝ) (ht : 0 < t)
    (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (hH : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∫ y in (0 : ℝ)..z, h y ≤ ε * z + c * z ^ 3) :
    ∫ z in (0 : ℝ)..1, exp (-z ^ 2 / (4 * t)) * h z ≤
      exp (-1 / (4 * t)) * (∫ y in (0 : ℝ)..1, h y) +
        (4 * ε + 64 * c * t) * sqrt (π * (8 * t)) := by
  set H : ℝ → ℝ := fun z => ∫ y in (0 : ℝ)..z, h y with hHdef
  have Hac : AbsolutelyContinuousOnInterval H 0 1 :=
    hi.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc
  have Ed : ∀ z, HasDerivAt (fun z : ℝ => exp (-z ^ 2 / (4 * t)))
      (-(z / (2 * t) * exp (-z ^ 2 / (4 * t)))) z := by
    intro z
    have := (((hasDerivAt_pow 2 z).fun_neg).div_const (4 * t)).exp
    convert! this using 1
    push_cast
    field_simp
    ring
  have Eac : AbsolutelyContinuousOnInterval (fun z : ℝ => exp (-z ^ 2 / (4 * t))) 0 1 :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have parts := AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub Hac Eac
  have H0 : H 0 = 0 := by simp [hHdef]
  have Hc : ContinuousOn H (Set.uIcc 0 1) := Hac.continuousOn
  have i1 : IntervalIntegrable (fun z => exp (-z ^ 2 / (4 * t)) * h z) volume 0 1 :=
    hi.continuousOn_mul (by fun_prop)
  have i2 : IntervalIntegrable (fun z => H z * (z / (2 * t) * exp (-z ^ 2 / (4 * t)))) volume 0 1 :=
    (Hc.mul (by fun_prop)).intervalIntegrable
  have e1 : ∫ z in (0 : ℝ)..1, (deriv H z * exp (-z ^ 2 / (4 * t)) +
      H z * deriv (fun z : ℝ => exp (-z ^ 2 / (4 * t))) z) =
      ∫ z in (0 : ℝ)..1, (exp (-z ^ 2 / (4 * t)) * h z -
        H z * (z / (2 * t) * exp (-z ^ 2 / (4 * t)))) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hi.ae_hasDerivAt_integral] with z hz hz'
    have := (hz (Set.uIoc_subset_uIcc hz') 0 Set.left_mem_uIcc).deriv
    rw [(Ed z).deriv, this]
    ring
  rw [e1, intervalIntegral.integral_sub i1 i2, H0] at parts
  have b : ∫ z in (0 : ℝ)..1, H z * (z / (2 * t) * exp (-z ^ 2 / (4 * t))) ≤
      (4 * ε + 64 * c * t) * sqrt (π * (8 * t)) := by
    have hb : 0 < 1 / (8 * t) := by positivity
    calc _ ≤ ∫ z in (0 : ℝ)..1, (4 * ε + 64 * c * t) * exp (-(1 / (8 * t)) * z ^ 2) := by
          refine intervalIntegral.integral_mono_on zero_le_one i2
            (Continuous.intervalIntegrable (by fun_prop) _ _) fun z hz => ?_
          exact gauss_pt t z ε c (H z) ht hz.1 hε hc (hH z hz)
      _ = (4 * ε + 64 * c * t) * ∫ z in (0 : ℝ)..1, exp (-(1 / (8 * t)) * z ^ 2) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (4 * ε + 64 * c * t) * ∫ z, exp (-(1 / (8 * t)) * z ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [intervalIntegral.integral_of_le zero_le_one]
          exact setIntegral_le_integral (integrable_exp_neg_mul_sq hb)
            (ae_of_all _ fun z => (exp_pos _).le)
      _ = _ := by rw [integral_gaussian]; congr 2; field_simp
  have e2 : (fun z : ℝ => exp (-z ^ 2 / (4 * t))) 1 = exp (-1 / (4 * t)) := by norm_num
  simp only [zero_mul, sub_zero] at parts
  have e3 : exp (-(1 : ℝ) ^ 2 / (4 * t)) = exp (-1 / (4 * t)) := by norm_num
  rw [e3] at parts
  have e4 : H 1 = ∫ y in (0 : ℝ)..1, h y := rfl
  rw [← e4]
  linarith

lemma exp_small (d t : ℝ) (hd : 0 < d) (ht : 0 < t) :
    1 / sqrt t * exp (-d ^ 2 / (4 * t)) ≤ 4 / d ^ 2 * sqrt t := by
  have st : 0 < sqrt t := sqrt_pos.mpr ht
  have tt : sqrt t * sqrt t = t := mul_self_sqrt ht.le
  have h1 : exp (-d ^ 2 / (4 * t)) ≤ 4 * t / d ^ 2 := by
    have hx : 0 < d ^ 2 / (4 * t) := by positivity
    have := add_one_le_exp (d ^ 2 / (4 * t))
    rw [show -d ^ 2 / (4 * t) = -(d ^ 2 / (4 * t)) by ring, exp_neg,
      show 4 * t / d ^ 2 = (d ^ 2 / (4 * t))⁻¹ by rw [inv_div]]
    exact inv_anti₀ hx (by linarith)
  calc _ ≤ 1 / sqrt t * (4 * t / d ^ 2) := by gcongr
    _ = _ := by rw [← tt]; field_simp; simp

lemma conc (h : ℝ → ℝ) (h0 : ∀ z, 0 ≤ h z) (hi : IntervalIntegrable h volume 0 1)
    (hl : Tendsto (fun r : ℝ => r⁻¹ * ∫ y in (0 : ℝ)..r, h y) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t : ℝ => 1 / sqrt t * ∫ z in (0 : ℝ)..1, exp (-z ^ 2 / (4 * t)) * h z)
      (𝓝[>] 0) (𝓝 0) := by
  set M := ∫ y in (0 : ℝ)..1, h y with hM
  have M0 : 0 ≤ M := intervalIntegral.integral_nonneg zero_le_one fun y _ => h0 y
  rw [tendsto_order]
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  refine ⟨fun a ha => ?_, fun η hη => ?_⟩
  · filter_upwards [pos] with t ht
    refine lt_of_lt_of_le ha (mul_nonneg (by positivity) ?_)
    exact intervalIntegral.integral_nonneg zero_le_one fun y _ => mul_nonneg (exp_pos _).le (h0 y)
  · set K := sqrt (π * 8) with hK
    have K0 : 0 < K := by positivity
    set ε := η / (8 * K) with hεd
    have ε0 : 0 < ε := by positivity
    obtain ⟨δ, δ0, hδ⟩ : ∃ δ > 0, ∀ r, 0 < r → r < δ → r⁻¹ * ∫ y in (0 : ℝ)..r, h y < ε := by
      have := hl.eventually (gt_mem_nhds ε0)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at this
      obtain ⟨δ, δ0, hδ⟩ := this
      exact ⟨δ, δ0, fun r r0 hr => hδ (by rwa [dist_zero_right, norm_eq_abs, abs_of_pos r0]) r0⟩
    set c := M / δ ^ 3 with hc
    have c0 : 0 ≤ c := by positivity
    have hH : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∫ y in (0 : ℝ)..z, h y ≤ ε * z + c * z ^ 3 := by
      intro z hz
      rcases eq_or_lt_of_le hz.1 with rfl | hz0
      · simp
      rcases lt_or_ge z δ with h1 | h1
      · have h2 := (hδ z hz0 h1).le
        rw [inv_mul_le_iff₀ hz0] at h2
        have : 0 ≤ c * z ^ 3 := by positivity
        linarith
      · have h2 : ∫ y in (0 : ℝ)..z, h y ≤ M :=
          intervalIntegral.integral_mono_interval le_rfl hz0.le hz.2 (ae_of_all _ h0) hi
        have h3 : M ≤ c * z ^ 3 := by
          rw [hc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ δ0.le h1 3) M0
        have : 0 ≤ ε * z := by positivity
        linarith
    have lim : Tendsto (fun t : ℝ => 4 * sqrt t * M + (4 * ε + 64 * c * t) * K) (𝓝[>] 0)
        (𝓝 (4 * sqrt 0 * M + (4 * ε + 64 * c * 0) * K)) :=
      ((by fun_prop : Continuous fun t : ℝ => 4 * sqrt t * M + (4 * ε + 64 * c * t) * K).tendsto
        0).mono_left nhdsWithin_le_nhds
    have val : 4 * sqrt 0 * M + (4 * ε + 64 * c * 0) * K = η / 2 := by
      rw [sqrt_zero, hεd]; field_simp; ring
    rw [val] at lim
    filter_upwards [pos, lim.eventually (gt_mem_nhds (half_lt_self hη))] with t ht hlt
    refine lt_of_le_of_lt ?_ hlt
    have b := gauss_bound h hi t ε c ht ε0.le c0 hH
    have st : 0 < sqrt t := sqrt_pos.mpr ht
    have b1 := exp_small 1 t one_pos ht
    norm_num at b1
    have sK : sqrt (π * (8 * t)) = K * sqrt t := by
      rw [hK, ← sqrt_mul (by positivity)]; congr 1; ring
    rw [sK] at b
    calc _ ≤ 1 / sqrt t * (exp (-1 / (4 * t)) * M + (4 * ε + 64 * c * t) * (K * sqrt t)) := by
          gcongr
      _ = ((sqrt t)⁻¹ * exp (-1 / (4 * t))) * M + (4 * ε + 64 * c * t) * K := by field_simp
      _ ≤ _ := by gcongr

/-! ### The theta kernel -/

noncomputable def Th (t z : ℝ) : ℝ := HurwitzZeta.cosKernel ((z / 2 : ℝ) : UnitAddCircle) (π * t)

lemma th_sum {t : ℝ} (ht : 0 < t) (z : ℝ) :
    HasSum (fun n : ℕ => 2 * cos (π * (n + 1) * z) * exp (-(π * (n + 1)) ^ 2 * t)) (Th t z - 1) := by
  have := HurwitzZeta.hasSum_nat_cosKernel₀ (z / 2) (mul_pos pi_pos ht)
  have e : (fun n : ℕ => 2 * cos (π * (n + 1) * z) * exp (-(π * (n + 1)) ^ 2 * t)) =
      fun n : ℕ => 2 * cos (2 * π * (z / 2) * (n + 1)) * exp (-π * (n + 1) ^ 2 * (π * t)) := by
    ext n
    rw [show 2 * π * (z / 2) * (n + 1) = π * (n + 1) * z by ring,
      show -π * (n + 1 : ℝ) ^ 2 * (π * t) = -(π * (n + 1)) ^ 2 * t by ring]
  rw [e]
  exact this

lemma th_per (t z : ℝ) : Th t (z - 2) = Th t z := by
  unfold Th
  rw [show (z - 2) / 2 = z / 2 - 1 by ring]
  congr 1
  rw [AddCircle.coe_sub]
  simp

lemma e_summable {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => 2 * exp (-(π * (n + 1)) ^ 2 * t)) := by
  simpa using (th_sum ht 0).summable

lemma th_cont {t : ℝ} (ht : 0 < t) : Continuous (Th t) := by
  have : Th t = fun z => (∑' n : ℕ, 2 * cos (π * (n + 1) * z) * exp (-(π * (n + 1)) ^ 2 * t)) + 1 := by
    ext z
    rw [(th_sum ht z).tsum_eq]; ring
  rw [this]
  refine (continuous_tsum (fun n => by fun_prop) (e_summable ht) fun n z => ?_).add continuous_const
  rw [norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_two]
  have := abs_cos_le_one (π * (n + 1) * z)
  have := exp_pos (-(π * (n + 1 : ℝ)) ^ 2 * t)
  nlinarith

lemma th_gauss {t : ℝ} (ht : 0 < t) (z : ℝ) :
    Th t z = 1 / sqrt (π * t) * HurwitzZeta.evenKernel ((z / 2 : ℝ) : UnitAddCircle) (1 / (π * t)) := by
  have h := HurwitzZeta.evenKernel_functional_equation ((z / 2 : ℝ) : UnitAddCircle) (1 / (π * t))
  have hp : 0 < π * t := mul_pos pi_pos ht
  rw [h, one_div_one_div, ← sqrt_eq_rpow, sqrt_div zero_le_one, sqrt_one, Th]
  have : sqrt (π * t) ≠ 0 := (sqrt_pos.mpr hp).ne'
  field_simp

noncomputable def C0 : ℝ := exp (1 / 2) * HurwitzZeta.evenKernel ((0 : ℝ) : UnitAddCircle) (1 / (2 * π))

lemma C0_nonneg : 0 ≤ C0 := by
  have h := HurwitzZeta.hasSum_int_evenKernel 0 (t := 1 / (2 * π)) (by positivity)
  exact mul_nonneg (exp_pos _).le (h.nonneg fun n => (exp_pos _).le)

lemma th_nonneg {t : ℝ} (ht : 0 < t) (z : ℝ) : 0 ≤ Th t z := by
  rw [th_gauss ht]
  have h := HurwitzZeta.hasSum_int_evenKernel (z / 2) (t := 1 / (π * t)) (by positivity)
  exact mul_nonneg (by positivity) (h.nonneg fun n => (exp_pos _).le)

lemma th_bound {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (z : ℝ) (hz : |z| ≤ 1) :
    Th t z ≤ C0 * (1 / sqrt t * exp (-z ^ 2 / (4 * t))) := by
  have h := HurwitzZeta.hasSum_int_evenKernel (z / 2) (t := 1 / (π * t)) (by positivity)
  have h0 := (HurwitzZeta.hasSum_int_evenKernel 0 (t := 1 / (2 * π)) (by positivity)).mul_left
    (exp (-z ^ 2 / (4 * t)) * exp (1 / 2))
  have key : HurwitzZeta.evenKernel ((z / 2 : ℝ) : UnitAddCircle) (1 / (π * t)) ≤
      exp (-z ^ 2 / (4 * t)) * C0 := by
    rw [C0, ← mul_assoc]
    refine hasSum_le (fun n => ?_) h h0
    rw [← exp_add, ← exp_add]
    apply exp_le_exp.mpr
    have e1 : -π * ((n : ℝ) + z / 2) ^ 2 * (1 / (π * t)) = -z ^ 2 / (4 * t) - (n ^ 2 + n * z) / t := by
      have := pi_pos.ne'
      field_simp; ring
    have e2 : -π * ((n : ℝ) + 0) ^ 2 * (1 / (2 * π)) = -(n ^ 2 / 2) := by
      have := pi_pos.ne'
      field_simp; ring
    rw [e1, e2]
    have a1 : -|(n : ℝ)| ≤ n * z := by
      have h1 : |(n : ℝ) * z| ≤ |(n : ℝ)| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hz
      linarith [neg_abs_le ((n : ℝ) * z)]
    have a2 : (n : ℝ) ^ 2 = |(n : ℝ)| ^ 2 := (sq_abs _).symm
    have a3 : 0 ≤ (n : ℝ) ^ 2 + n * z := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
        nlinarith
    have a4 : (n : ℝ) ^ 2 + n * z ≤ ((n : ℝ) ^ 2 + n * z) / t := by
      rw [le_div_iff₀ ht]; nlinarith
    nlinarith [sq_nonneg (|(n : ℝ)| - 1)]
  rw [th_gauss ht]
  have s1 : 1 / sqrt (π * t) ≤ 1 / sqrt t := by
    apply one_div_le_one_div_of_le (sqrt_pos.mpr ht)
    apply sqrt_le_sqrt
    nlinarith [pi_gt_three]
  have : 0 ≤ exp (-z ^ 2 / (4 * t)) * C0 := mul_nonneg (exp_pos _).le C0_nonneg
  calc _ ≤ 1 / sqrt (π * t) * (exp (-z ^ 2 / (4 * t)) * C0) := by gcongr
    _ ≤ 1 / sqrt t * (exp (-z ^ 2 / (4 * t)) * C0) := by gcongr
    _ = _ := by ring

/-! ### The semigroups as integral operators -/

lemma expand (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 1) {t : ℝ} (ht : 0 < t)
    (φ : ℝ → ℝ) (hφ : Continuous φ) :
    HasSum (fun n : ℕ => ∫ y in (0 : ℝ)..1,
      f y * (2 * cos (π * (n + 1) * φ y) * exp (-(π * (n + 1)) ^ 2 * t)))
      (∫ y in (0 : ℝ)..1, f y * (Th t (φ y) - 1)) := by
  have i : ∀ n : ℕ, IntervalIntegrable (fun y =>
      f y * (2 * cos (π * (n + 1) * φ y) * exp (-(π * (n + 1)) ^ 2 * t))) volume 0 1 := fun n =>
    hf.mul_continuousOn (by fun_prop)
  have h := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Set.Ioc 0 1))
    (F := fun (n : ℕ) y => f y * (2 * cos (π * (n + 1) * φ y) * exp (-(π * (n + 1)) ^ 2 * t)))
    (fun n => (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (i n)) (by
      refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
        (fun n => ?_) ((e_summable ht).mul_left (∫ y in Set.Ioc (0 : ℝ) 1, |f y|))
      rw [← integral_mul_const]
      have f1 : IntegrableOn f (Set.Ioc 0 1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hf
      refine integral_mono ((intervalIntegrable_iff_integrableOn_Ioc_of_le
        zero_le_one).mp (i n)).norm (f1.abs.mul_const _) fun y => ?_
      simp only [norm_mul, norm_eq_abs, abs_of_pos (exp_pos _), abs_two]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have := abs_cos_le_one (π * (n + 1) * φ y)
      have := exp_pos (-(π * (n + 1 : ℝ)) ^ 2 * t)
      nlinarith)
  simp only [intervalIntegral.integral_of_le zero_le_one]
  convert! h using 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [tsum_mul_left, (th_sum ht (φ y)).tsum_eq]

lemma pm (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 1) {t : ℝ} (ht : 0 < t)
    (φ : ℝ → ℝ) (hφ : Continuous φ) :
    ∫ y in (0 : ℝ)..1, f y * (Th t (φ y) - 1) =
      (∫ y in (0 : ℝ)..1, f y * Th t (φ y)) - ∫ y in (0 : ℝ)..1, f y := by
  have i : IntervalIntegrable (fun y => f y * Th t (φ y)) volume 0 1 :=
    hf.mul_continuousOn ((th_cont ht).comp hφ).continuousOn
  rw [← intervalIntegral.integral_sub i hf]
  congr 1; ext y; ring

lemma heatD_eq (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 1) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatD f t x = (1 / 2) * ((∫ y in (0 : ℝ)..1, f y * Th t (x - y)) -
      ∫ y in (0 : ℝ)..1, f y * Th t (x + y)) := by
  have h1 := expand f hf ht (fun y => x - y) (by fun_prop)
  have h2 := expand f hf ht (fun y => x + y) (by fun_prop)
  have h3 := (h1.sub h2).mul_left (1 / 2)
  rw [pm f hf ht _ (by fun_prop), pm f hf ht _ (by fun_prop), sub_sub_sub_cancel_right] at h3
  rw [← h3.tsum_eq, heatD]
  congr 1
  ext n
  rw [← intervalIntegral.integral_sub (hf.mul_continuousOn (by fun_prop))
    (hf.mul_continuousOn (by fun_prop)), ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
  congr 1; ext y
  rw [mul_sub (π * (n + 1 : ℝ)), mul_add (π * (n + 1 : ℝ)) x y, cos_sub, cos_add]
  ring

lemma heatN_eq (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 1) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatN f t x = (1 / 2) * ((∫ y in (0 : ℝ)..1, f y * Th t (x - y)) +
      ∫ y in (0 : ℝ)..1, f y * Th t (x + y)) := by
  have h1 := expand f hf ht (fun y => x - y) (by fun_prop)
  have h2 := expand f hf ht (fun y => x + y) (by fun_prop)
  have h3 := (h1.add h2).mul_left (1 / 2)
  rw [pm f hf ht _ (by fun_prop), pm f hf ht _ (by fun_prop)] at h3
  have h4 : ∑' n : ℕ, 2 * exp (-(π * (n + 1)) ^ 2 * t) *
      (∫ y in (0 : ℝ)..1, f y * cos (π * (n + 1) * y)) * cos (π * (n + 1) * x) =
      1 / 2 * (((∫ y in (0 : ℝ)..1, f y * Th t (x - y)) - ∫ y in (0 : ℝ)..1, f y) +
        ((∫ y in (0 : ℝ)..1, f y * Th t (x + y)) - ∫ y in (0 : ℝ)..1, f y)) := by
    rw [← h3.tsum_eq]
    congr 1
    ext n
    rw [← intervalIntegral.integral_add (hf.mul_continuousOn (by fun_prop))
      (hf.mul_continuousOn (by fun_prop)), ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
    congr 1; ext y
    rw [mul_sub (π * (n + 1 : ℝ)), mul_add (π * (n + 1 : ℝ)) x y, cos_sub, cos_add]
    ring
  rw [heatN, h4]
  ring

lemma mass {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∫ y in (0 : ℝ)..1, Th t (x - y)) + ∫ y in (0 : ℝ)..1, Th t (x + y) = 2 := by
  have h := heatN_eq (fun _ => 1) (by simp) ht x
  have h0 : ∀ n : ℕ, ∫ y in (0 : ℝ)..1, (1 : ℝ) * cos (π * (n + 1) * y) = 0 := by
    intro n
    have hc : π * (n + 1 : ℝ) ≠ 0 := by positivity
    simp only [one_mul]
    rw [intervalIntegral.integral_comp_mul_left (fun y => cos y) hc, integral_cos]
    have : sin (π * (n + 1 : ℝ) * 1) = 0 := by
      have := sin_nat_mul_pi (n + 1)
      push_cast at this
      rw [← this]; congr 1; ring
    rw [this]; simp
  simp only [heatN, h0] at h
  simp only [mul_zero, zero_mul, tsum_zero, one_mul, intervalIntegral.integral_const] at h
  generalize (∫ y in (0 : ℝ)..1, Th t (x - y)) = I1 at h ⊢
  generalize (∫ y in (0 : ℝ)..1, Th t (x + y)) = I2 at h ⊢
  norm_num at h
  linarith

/-! ### Limits -/

lemma refl_small (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 1) (x : ℝ)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun t => ∫ y in (0 : ℝ)..1, f y * Th t (x + y)) (𝓝[>] 0) (𝓝 0) := by
  set d := min x (1 - x) with hd
  have d0 : 0 < d := lt_min hx.1 (by linarith [hx.2])
  have lim : Tendsto (fun t : ℝ => (∫ y in (0 : ℝ)..1, |f y|) * (C0 * (4 / d ^ 2 * sqrt t)))
      (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun t : ℝ => (∫ y in (0 : ℝ)..1, |f y|) * (C0 * (4 / d ^ 2 * sqrt t)) := by
      fun_prop
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  have bd : ∀ y ∈ Set.Icc (0 : ℝ) 1, Th t (x + y) ≤ C0 * (4 / d ^ 2 * sqrt t) := by
    intro y hy
    have go : ∀ w : ℝ, |w| ≤ 1 → d ≤ |w| → Th t w ≤ C0 * (4 / d ^ 2 * sqrt t) := by
      intro w w1 w2
      refine (th_bound ht.1 ht.2 w w1).trans (mul_le_mul_of_nonneg_left ?_ C0_nonneg)
      refine le_trans ?_ (exp_small d t d0 ht.1)
      have : d ^ 2 ≤ w ^ 2 := by rw [← sq_abs w]; exact pow_le_pow_left₀ d0.le w2 2
      have t0 := ht.1
      gcongr
    rcases le_total (x + y) 1 with h | h
    · have p : 0 ≤ x + y := by linarith [hx.1, hy.1]
      refine go _ (by rwa [abs_of_nonneg p]) ?_
      rw [abs_of_nonneg p]
      exact (min_le_left _ _).trans (by linarith [hy.1])
    · rw [← th_per]
      have p : x + y - 2 ≤ 0 := by linarith [hx.2, hy.2]
      refine go _ (by rw [abs_of_nonpos p]; linarith) ?_
      rw [abs_of_nonpos p]
      exact (min_le_right _ _).trans (by linarith [hy.2])
  have i1 : IntervalIntegrable (fun y => f y * Th t (x + y)) volume 0 1 :=
    hf.mul_continuousOn ((th_cont ht.1).comp (by fun_prop)).continuousOn
  rw [norm_eq_abs, ← intervalIntegral.integral_mul_const]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  refine intervalIntegral.integral_mono_on zero_le_one i1.abs (hf.abs.mul_const _) fun y hy => ?_
  rw [abs_mul, abs_of_nonneg (th_nonneg ht.1 _)]
  exact mul_le_mul_of_nonneg_left (bd y hy) (abs_nonneg _)

lemma lebesgue (g : ℝ → ℝ) (hg : LocallyIntegrable g volume) :
    ∀ᵐ x : ℝ, Tendsto (fun r : ℝ => r⁻¹ * ∫ z in (0 : ℝ)..r, |g (x + z) - g x|) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r : ℝ => r⁻¹ * ∫ z in (0 : ℝ)..r, |g (x - z) - g x|) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [(IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_average_norm_sub hg]
    with x hx
  constructor
  · have l : Tendsto (fun r : ℝ => x + r) (𝓝[>] 0) (𝓝[>] x) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Tendsto (fun r : ℝ => x + r) (𝓝 0) (𝓝 (x + 0)) :=
          (continuous_const.add continuous_id).tendsto _
        rw [add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        simpa using hr
    refine ((hx.comp (Real.tendsto_Icc_vitaliFamily_right x)).comp l).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    simp only [Function.comp_apply]
    rw [setAverage_eq, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_add_left (fun y => |g y - g x|) x, add_zero]
    simp [Measure.real, hr'.le]
  · have l : Tendsto (fun r : ℝ => x - r) (𝓝[>] 0) (𝓝[<] x) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Tendsto (fun r : ℝ => x - r) (𝓝 0) (𝓝 (x - 0)) :=
          (continuous_const.sub continuous_id).tendsto _
        rw [sub_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        simpa using hr
    refine ((hx.comp (Real.tendsto_Icc_vitaliFamily_left x)).comp l).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    simp only [Function.comp_apply]
    rw [setAverage_eq, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_sub_left (fun y => |g y - g x|) x, sub_zero]
    simp [Measure.real, hr'.le]

lemma diff_small (f g : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 1) (hg : Integrable g)
    (hfg : ∀ y ∈ Set.Ioc (0 : ℝ) 1, g y = f y) (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (h1 : Tendsto (fun r : ℝ => r⁻¹ * ∫ z in (0 : ℝ)..r, |g (x + z) - g x|) (𝓝[>] 0) (𝓝 0))
    (h2 : Tendsto (fun r : ℝ => r⁻¹ * ∫ z in (0 : ℝ)..r, |g (x - z) - g x|) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => ∫ y in (0 : ℝ)..1, (f y - f x) * Th t (x - y)) (𝓝[>] 0) (𝓝 0) := by
  have j1 : ∀ a b, IntervalIntegrable (fun z => |g (x + z) - g x|) volume a b := fun a b =>
    ((hg.comp_add_left x).intervalIntegrable.sub intervalIntegrable_const).abs
  have j2 : ∀ a b, IntervalIntegrable (fun z => |g (x - z) - g x|) volume a b := fun a b =>
    ((hg.comp_sub_left x).intervalIntegrable.sub intervalIntegrable_const).abs
  have c1 := conc _ (fun z => abs_nonneg _) (j1 0 1) h1
  have c2 := conc _ (fun z => abs_nonneg _) (j2 0 1) h2
  have lim := (c2.add c1).const_mul C0
  rw [add_zero, mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  have t0 := ht.1
  have hgx : g x = f x := hfg x ⟨hx.1, hx.2.le⟩
  have i1 : IntervalIntegrable (fun y => (f y - f x) * Th t (x - y)) volume 0 1 :=
    (hf.sub intervalIntegrable_const).mul_continuousOn
      ((th_cont ht.1).comp (by fun_prop)).continuousOn
  have k : ∀ a b, IntervalIntegrable (fun y => exp (-(x - y) ^ 2 / (4 * t)) * |g y - g x|)
      volume a b := fun a b =>
    (hg.intervalIntegrable.sub intervalIntegrable_const).abs.continuousOn_mul (by fun_prop)
  have s1 : |∫ y in (0 : ℝ)..1, (f y - f x) * Th t (x - y)| ≤
      ∫ y in (0 : ℝ)..1, C0 * (1 / sqrt t) * (exp (-(x - y) ^ 2 / (4 * t)) * |g y - g x|) := by
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one i1.abs
      ((k 0 1).const_mul _) fun y hy => ?_
    rw [abs_mul, abs_of_nonneg (th_nonneg ht.1 _), hgx, hfg y ⟨hy.1, hy.2.le⟩]
    have := th_bound ht.1 ht.2 (x - y)
      (abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩)
    have := mul_le_mul_of_nonneg_left this (abs_nonneg (f y - f x))
    linarith
  have s2 : ∫ y in (0 : ℝ)..1, exp (-(x - y) ^ 2 / (4 * t)) * |g y - g x| ≤
      ∫ y in (x - 1)..(x + 1), exp (-(x - y) ^ 2 / (4 * t)) * |g y - g x| :=
    intervalIntegral.integral_mono_interval (by linarith [hx.2]) zero_le_one (by linarith [hx.1])
      (ae_of_all _ fun y => mul_nonneg (exp_pos _).le (abs_nonneg _)) (k _ _)
  have s3 : ∫ y in (x - 1)..(x + 1), exp (-(x - y) ^ 2 / (4 * t)) * |g y - g x| =
      (∫ z in (0 : ℝ)..1, exp (-z ^ 2 / (4 * t)) * |g (x - z) - g x|) +
      ∫ z in (0 : ℝ)..1, exp (-z ^ 2 / (4 * t)) * |g (x + z) - g x| := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (k (x - 1) x) (k x (x + 1))]
    congr 1
    · have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
        (fun y => exp (-(x - y) ^ 2 / (4 * t)) * |g y - g x|) x
      rw [sub_zero] at this
      rw [← this]
      simp
    · have := intervalIntegral.integral_comp_add_left (a := 0) (b := 1)
        (fun y => exp (-(x - y) ^ 2 / (4 * t)) * |g y - g x|) x
      rw [add_zero] at this
      rw [← this]
      simp
  rw [norm_eq_abs]
  rw [intervalIntegral.integral_const_mul] at s1
  have n0 : 0 ≤ C0 * (1 / sqrt t) := mul_nonneg C0_nonneg (by positivity)
  have := mul_le_mul_of_nonneg_left (s2.trans s3.le) n0
  linarith

lemma final (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 1) :
    ∀ᵐ x : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 →
        Tendsto (fun t => heatD f t x) (𝓝[>] 0) (𝓝 (f x)) ∧
        Tendsto (fun t => heatN f t x) (𝓝[>] 0) (𝓝 (f x)) := by
  have hg : Integrable ((Set.Ioc (0 : ℝ) 1).indicator f) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hf)
  filter_upwards [lebesgue _ hg.locallyIntegrable] with x hx hx01
  have d := diff_small f _ hf hg (fun y hy => Set.indicator_of_mem hy f) x hx01 hx.1 hx.2
  have r := refl_small f hf x hx01
  have r1 := refl_small (fun _ => 1) (by simp) x hx01
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have P : Tendsto (fun t => (1 / 2) * ∫ y in (0 : ℝ)..1, f y * Th t (x - y)) (𝓝[>] 0)
      (𝓝 (f x)) := by
    have h := (d.add ((tendsto_const_nhds (x := (2 : ℝ))).sub r1 |>.const_mul (f x))).const_mul (1 / 2)
    have e : 1 / 2 * (0 + f x * (2 - 0)) = f x := by ring
    rw [e] at h
    refine h.congr' ?_
    filter_upwards [pos] with t ht
    have m := mass ht x
    have cT : Continuous fun y => Th t (x - y) := (th_cont ht).comp (by fun_prop)
    have i1 : IntervalIntegrable (fun y => f y * Th t (x - y)) volume 0 1 :=
      hf.mul_continuousOn cT.continuousOn
    have i2 : IntervalIntegrable (fun y => f x * Th t (x - y)) volume 0 1 :=
      (cT.intervalIntegrable _ _).const_mul _
    have e1 : ∫ y in (0 : ℝ)..1, (f y - f x) * Th t (x - y) =
        (∫ y in (0 : ℝ)..1, f y * Th t (x - y)) - f x * ∫ y in (0 : ℝ)..1, Th t (x - y) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i1 i2]
      congr 1; ext y; ring
    simp only [one_mul]
    rw [e1]
    linear_combination (-(1 / 2) * f x) * m
  constructor
  · have h := P.sub (r.const_mul (1 / 2))
    rw [mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [pos] with t ht
    rw [heatD_eq f hf ht]; ring
  · have h := P.add (r.const_mul (1 / 2))
    rw [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [pos] with t ht
    rw [heatN_eq f hf ht]; ring

end C2_206067

theorem OMA.solution : type_of% @OMA.S_mo_206067_c2.main := C2_206067.final
