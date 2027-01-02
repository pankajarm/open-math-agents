import OMAStatements.S_mo_307830_c2
import Mathlib

namespace W30F
open OMA.S_mo_307830_c2 MeasureTheory Filter Set Topology ENNReal

/-- The indicator of `[1,2]`. -/
noncomputable def f0 : ℝ → ℝ := indicator (Icc 1 2) 1

lemma int_kernel {a b z : ℝ} (h : z ∉ uIcc a b) : ∫ t in a..b, 1 / (t - z) = Real.log ((b - z) / (a - z)) := by
  have h1 := intervalIntegral.integral_comp_sub_right (fun t : ℝ => t⁻¹) z (a := a) (b := b)
  simp only [one_div]
  rw [h1, integral_inv]
  intro h0
  apply h
  rw [mem_uIcc] at h0 ⊢
  rcases h0 with h0 | h0
  · left; constructor <;> linarith [h0.1, h0.2]
  · right; constructor <;> linarith [h0.1, h0.2]

lemma trunc_eq (z ε : ℝ) : trunc f0 z ε = ∫ t in Icc (1 : ℝ) 2 ∩ {t | ε < |t - z|}, 1 / (t - z) := by
  unfold trunc
  have : (fun ξ => f0 ξ / (ξ - z)) = indicator (Icc 1 2) (fun t => 1 / (t - z)) := by
    funext t
    by_cases h : t ∈ Icc (1 : ℝ) 2
    · simp [f0, h]
    · simp [f0, h]
  rw [this, setIntegral_indicator measurableSet_Icc, inter_comm]

/-- Off `[1,2]` the truncation is eventually the full integral. -/
lemma trunc_out {z : ℝ} (hz : z ∉ Icc (1 : ℝ) 2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), trunc f0 z ε = Real.log ((2 - z) / (1 - z)) := by
  have hd : ∃ δ > 0, ∀ t ∈ Icc (1 : ℝ) 2, δ ≤ |t - z| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hz
    rcases hz with h | h
    · exact ⟨1 - z, by linarith, fun t ht => (by linarith [ht.1] : 1 - z ≤ t - z).trans (le_abs_self _)⟩
    · exact ⟨z - 2, by linarith, fun t ht => by rw [abs_sub_comm]; exact (by linarith [ht.2] : z - 2 ≤ z - t).trans (le_abs_self _)⟩
  obtain ⟨δ, hδ, h⟩ := hd
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have e : Icc (1 : ℝ) 2 ∩ {t | ε < |t - z|} = Icc 1 2 := inter_eq_left.2 fun t ht => hε.2.trans_le (h t ht)
  rw [trunc_eq, e, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num), int_kernel]
  rwa [uIcc_of_le (by norm_num)]

/-- Inside `(1,2)` the two singular pieces cancel. -/
lemma trunc_in {z : ℝ} (hz : z ∈ Ioo (1 : ℝ) 2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), trunc f0 z ε = Real.log ((2 - z) / (1 - z)) := by
  filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.2 hz.1) (sub_pos.2 hz.2))] with ε hε
  have h0 := hε.1
  have h1 : ε < z - 1 := hε.2.trans_le (min_le_left _ _)
  have h2 : ε < 2 - z := hε.2.trans_le (min_le_right _ _)
  have e : Icc (1 : ℝ) 2 ∩ {t | ε < |t - z|} = Ico 1 (z - ε) ∪ Ioc (z + ε) 2 := by
    ext t
    simp only [mem_inter_iff, mem_Icc, mem_ofPred_eq, lt_abs, mem_union, mem_Ico, mem_Ioc]
    constructor
    · rintro ⟨⟨a, b⟩, c | c⟩
      · right; constructor <;> linarith
      · left; constructor <;> linarith
    · rintro (⟨a, b⟩ | ⟨a, b⟩)
      · exact ⟨⟨a, by linarith⟩, Or.inr (by linarith)⟩
      · exact ⟨⟨by linarith, b⟩, Or.inl (by linarith)⟩
  have z1 : z ∉ uIcc 1 (z - ε) := by rw [uIcc_of_le (by linarith)]; intro h; linarith [h.2]
  have z2 : z ∉ uIcc (z + ε) 2 := by rw [uIcc_of_le (by linarith)]; intro h; linarith [h.1]
  have c1 : ContinuousOn (fun t => 1 / (t - z)) (uIcc 1 (z - ε)) :=
    continuousOn_const.div (by fun_prop) fun t ht h => z1 (by rw [sub_eq_zero.1 h] at ht; exact ht)
  have c2 : ContinuousOn (fun t => 1 / (t - z)) (uIcc (z + ε) 2) :=
    continuousOn_const.div (by fun_prop) fun t ht h => z2 (by rw [sub_eq_zero.1 h] at ht; exact ht)
  have i1 : IntegrableOn (fun t => 1 / (t - z)) (Ico 1 (z - ε)) := by
    rw [uIcc_of_le (by linarith)] at c1
    exact (c1.integrableOn_Icc).mono_set Ico_subset_Icc_self
  have i2 : IntegrableOn (fun t => 1 / (t - z)) (Ioc (z + ε) 2) := by
    rw [uIcc_of_le (by linarith)] at c2
    exact (c2.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hdis : Disjoint (Ico 1 (z - ε)) (Ioc (z + ε) 2) := by
    rw [Set.disjoint_left]; intro t a b; linarith [a.2, b.1]
  rw [trunc_eq, e, setIntegral_union hdis measurableSet_Ioc i1 i2, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le (by linarith),
    int_kernel z1, int_kernel z2, ← Real.log_mul]
  · rw [← Real.log_neg_eq_log ((2 - z) / (1 - z))]
    congr 1
    have a1 : 1 - z ≠ 0 := by linarith [hz.1]
    have a3 : z - ε - z = -ε := by ring
    have a4 : z + ε - z = ε := by ring
    have a5 := h0.ne'
    rw [a3, a4]
    field_simp
  · exact div_ne_zero (by linarith) (by linarith [hz.1])
  · exact div_ne_zero (by linarith [hz.2]) (by simpa using h0.ne')

lemma isCT : IsCauchyTransform f0 (fun z => Real.log ((2 - z) / (1 - z))) := by
  have h : ∀ᵐ z : ℝ ∂volume, z ∉ ({1, 2} : Set ℝ) := (Set.toFinite _).countable.ae_notMem volume
  filter_upwards [h] with z hz
  refine tendsto_const_nhds.congr' ?_
  by_cases h1 : z ∈ Icc (1 : ℝ) 2
  · have h2 : z ∈ Ioo (1 : ℝ) 2 := by
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hz
      exact ⟨lt_of_le_of_ne h1.1 (Ne.symm hz.1), lt_of_le_of_ne h1.2 hz.2⟩
    filter_upwards [trunc_in h2] with ε h using h.symm
  · filter_upwards [trunc_out h1] with ε h using h.symm

/-- Lower bounds for the transform. -/
lemma low_near {z : ℝ} (h0 : 0 < z) (h1 : z < 1 / 2) : 1 / 2 ≤ |Real.log ((2 - z) / (1 - z))| := by
  refine le_trans ?_ (le_abs_self _)
  have h2 := Real.one_sub_inv_le_log_of_pos (show 0 < (2 - z) / (1 - z) by apply div_pos <;> linarith)
  refine le_trans ?_ h2
  rw [inv_div, one_sub_div (by linarith), div_le_div_iff₀ (by norm_num) (by linarith)]
  linarith

lemma low_far {z : ℝ} (h : 2 < z) : 1 / z ≤ |Real.log ((2 - z) / (1 - z))| := by
  refine le_trans ?_ (neg_le_abs _)
  have h1 : (2 - z) / (1 - z) = (z - 2) / (z - 1) := by rw [← neg_div_neg_eq]; congr 1 <;> ring
  have h2 := Real.log_le_sub_one_of_pos (show 0 < (z - 2) / (z - 1) by apply div_pos <;> linarith)
  rw [h1]
  have h3 : (z - 2) / (z - 1) - 1 = - (1 / (z - 1)) := by
    rw [div_sub_one (by linarith)]; rw [← neg_div]; congr 1; ring
  rw [h3] at h2
  have h4 : 1 / z ≤ 1 / (z - 1) := one_div_le_one_div_of_le (by linarith) (by linarith)
  linarith

/-- Comparison of powers on a dyadic interval. -/
lemma dyadic {R x β : ℝ} (hR : 0 < R) (h1 : R < x) (h2 : x < 2 * R) : 2 ^ (-|β|) * R ^ β ≤ x ^ β := by
  have hx : 0 < x := hR.trans h1
  have e : x ^ β = (x / R) ^ β * R ^ β := by
    rw [← Real.mul_rpow (by positivity) hR.le, div_mul_cancel₀ _ hR.ne']
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have q1 : 1 ≤ x / R := by rw [le_div_iff₀ hR]; linarith
  have q2 : x / R ≤ 2 := by rw [div_le_iff₀ hR]; linarith
  rcases le_total 0 β with hβ | hβ
  · calc (2 : ℝ) ^ (-|β|) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
      _ ≤ _ := Real.one_le_rpow q1 hβ
  · rw [abs_of_nonpos hβ, neg_neg]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) q2 hβ

/-- A pointwise lower bound on a dyadic interval gives a lower bound for the norm. -/
lemma norm_ge {p l α k R e : ℝ} (hp : 1 ≤ p) (hl : 0 ≤ l) (hR : 0 < R) (hk : 0 ≤ k) {g : ℝ → ℝ}
    (hg : ∀ᵐ x ∂volume, x ∈ Ioo R (2 * R) → k * R ^ (e - 1 + l) ≤ |g x| ^ p * |x| ^ α) :
    ENNReal.ofReal (k * R ^ e) ^ (1 / p) ≤ morreyNorm p l α g := by
  unfold morreyNorm
  refine le_trans ?_ (le_iSup_of_le (3 * R / 2) (le_iSup_of_le (R / 2) (le_iSup_of_le (half_pos hR) le_rfl)))
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hb : Metric.ball (3 * R / 2) (R / 2) = Ioo R (2 * R) := by
    rw [Real.ball_eq_Ioo]; congr 1 <;> ring
  rw [hb]
  have h1 : ENNReal.ofReal (k * R ^ (e - 1 + l)) * ENNReal.ofReal R ≤
      ∫⁻ x in Ioo R (2 * R), ENNReal.ofReal (|g x| ^ p * |x| ^ α) := by
    calc _ = ∫⁻ _ in Ioo R (2 * R), ENNReal.ofReal (k * R ^ (e - 1 + l)) := by
          rw [setLIntegral_const, Real.volume_Ioo]; congr 2; ring
      _ ≤ _ := by
          refine setLIntegral_mono_ae' measurableSet_Ioo ?_
          filter_upwards [hg] with x hx hxR using ENNReal.ofReal_le_ofReal (hx hxR)
  refine le_trans ?_ (mul_le_mul_right h1 _)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : R ^ (-l) ≤ (R / 2) ^ (-l) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have h3 : k * R ^ e = R ^ (-l) * (k * R ^ (e - 1 + l) * R) := by
    have : R ^ e = R ^ (-l) * (R ^ (e - 1 + l) * R ^ (1 : ℝ)) := by
      rw [← Real.rpow_add hR, ← Real.rpow_add hR]; congr 1; ring
    rw [this, Real.rpow_one]; ring
  rw [h3]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

lemma top_of {M : ℝ≥0∞} {p k : ℝ} (hp : 1 ≤ p) (hk : 0 < k) {ι : Type} {F : Filter ι} [F.NeBot] {v : ι → ℝ}
    (hv : Tendsto v F atTop) (h : ∀ᶠ i in F, ENNReal.ofReal (k * v i) ^ (1 / p) ≤ M) : M = ∞ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  have h1 := (hv.const_mul_atTop hk).eventually_ge_atTop ((r : ℝ) ^ p)
  obtain ⟨i, hi, hi'⟩ := (h1.and h).exists
  refine le_trans ?_ hi'
  have hp0 : 0 < p := by linarith
  have e : (r : ℝ≥0∞) = ((r : ℝ≥0∞) ^ p) ^ (1 / p) := by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  rw [e]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg r.coe_nonneg hp0.le]
  exact ENNReal.ofReal_le_ofReal hi

lemma norm_top {p l α : ℝ} (hp : 1 ≤ p) (hl : 0 ≤ l) (hα : α < l - 1 ∨ l + p - 1 < α) :
    morreyNorm p l α (fun z => Real.log ((2 - z) / (1 - z))) = ∞ := by
  have hp0 : 0 < p := by linarith
  rcases hα with hα | hα
  · refine top_of (F := 𝓝[>] (0 : ℝ)) (v := fun R => R ^ (α + 1 - l)) (k := (1 / 2) ^ p * 2 ^ (-|α|)) hp
      (by positivity) (tendsto_rpow_neg_nhdsGT_zero (by linarith)) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with R hR
    refine norm_ge hp hl hR.1 (by positivity) (Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 < x := hR.1.trans hx.1
    have e : α + 1 - l - 1 + l = α := by ring
    rw [e, mul_assoc, abs_of_pos hx0]
    refine mul_le_mul (Real.rpow_le_rpow (by norm_num) (low_near hx0 (by linarith [hx.2, hR.2])) hp0.le)
      (dyadic hR.1 hx.1 hx.2) (by have := hR.1; positivity) (by positivity)
  · refine top_of (F := atTop) (v := fun R : ℝ => R ^ (α - p + 1 - l)) (k := 2 ^ (-|α - p|)) hp
      (by positivity) (tendsto_rpow_atTop (by linarith)) ?_
    filter_upwards [eventually_gt_atTop 2] with R hR
    have hR0 : 0 < R := by linarith
    refine norm_ge hp hl hR0 (by positivity) (Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 < x := hR0.trans hx.1
    have e : α - p + 1 - l - 1 + l = α - p := by ring
    rw [e, abs_of_pos hx0]
    refine (dyadic hR0 hx.1 hx.2).trans ?_
    have e2 : x ^ (α - p) = (1 / x) ^ p * x ^ α := by
      rw [Real.rpow_sub hx0, one_div, Real.inv_rpow hx0.le]; field_simp
    rw [e2]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (low_far (by linarith [hx.1])) hp0.le) (by positivity)

lemma norm_fin {p l : ℝ} (α : ℝ) (hp : 1 ≤ p) (hl : 0 ≤ l) (hl1 : l ≤ 1) : morreyNorm p l α f0 < ∞ := by
  have hp0 : 0 < p := by linarith
  have hM : ∀ x, |f0 x| ^ p * |x| ^ α ≤ indicator (Icc 1 2) (fun _ => (2 : ℝ) ^ |α|) x := by
    intro x
    by_cases h : x ∈ Icc (1 : ℝ) 2
    · have hx0 : 0 < x := by linarith [h.1]
      simp only [f0, indicator_of_mem h, Pi.one_apply, abs_one, Real.one_rpow, one_mul, abs_of_pos hx0]
      exact (Real.rpow_le_rpow_of_exponent_le h.1 (le_abs_self α)).trans
        (Real.rpow_le_rpow hx0.le h.2 (abs_nonneg α))
    · simp [f0, indicator_of_notMem h, Real.zero_rpow hp0.ne']
  refine lt_of_le_of_lt (b := ENNReal.ofReal (2 * 2 ^ |α|) ^ (1 / p)) ?_
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
  unfold morreyNorm
  refine iSup_le fun a => iSup_le fun r => iSup_le fun hr => ENNReal.rpow_le_rpow ?_ (by positivity)
  have h1 : ∫⁻ x in Metric.ball a r, ENNReal.ofReal (|f0 x| ^ p * |x| ^ α) ≤
      ENNReal.ofReal (2 ^ |α|) * volume (Icc (1 : ℝ) 2 ∩ Metric.ball a r) := by
    calc _ ≤ ∫⁻ x in Metric.ball a r, indicator (Icc 1 2) (fun _ => ENNReal.ofReal (2 ^ |α|)) x := by
          refine lintegral_mono fun x => (ENNReal.ofReal_le_ofReal (hM x)).trans_eq ?_
          by_cases h : x ∈ Icc (1 : ℝ) 2 <;> simp [h]
      _ = _ := by
          rw [lintegral_indicator_const measurableSet_Icc, Measure.restrict_apply measurableSet_Icc]
  refine (mul_le_mul_right h1 _).trans ?_
  have h2 : volume (Icc (1 : ℝ) 2 ∩ Metric.ball a r) ≤ ENNReal.ofReal (min 1 (2 * r)) := by
    rw [ENNReal.ofReal_min]
    refine le_min ((measure_mono inter_subset_left).trans_eq ?_) ((measure_mono inter_subset_right).trans_eq ?_)
    · rw [Real.volume_Icc]; norm_num
    · rw [Real.volume_ball]
  refine (mul_le_mul_right (mul_le_mul_right h2 _) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : r ^ (-l) * min 1 (2 * r) ≤ 2 := by
    rcases le_total 1 r with h | h
    · have a1 : r ^ (-l) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h (by linarith)
      have a2 : 0 ≤ r ^ (-l) := by positivity
      have a3 : min 1 (2 * r) ≤ 1 := min_le_left _ _
      have a4 : 0 ≤ min 1 (2 * r) := by positivity
      nlinarith
    · have a1 : r ^ (-l) ≤ r ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr h (by linarith)
      calc r ^ (-l) * min 1 (2 * r) ≤ r ^ (-1 : ℝ) * (2 * r) :=
            mul_le_mul a1 (min_le_right _ _) (by positivity) (by positivity)
        _ = 2 := by rw [Real.rpow_neg_one]; field_simp
  calc _ = (r ^ (-l) * min 1 (2 * r)) * 2 ^ |α| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)

lemma norm_congr {p l α : ℝ} {g h : ℝ → ℝ} (e : g =ᵐ[volume] h) : morreyNorm p l α g = morreyNorm p l α h := by
  unfold morreyNorm
  have : ∀ a r : ℝ, ∫⁻ x in Metric.ball a r, ENNReal.ofReal (|g x| ^ p * |x| ^ α) =
      ∫⁻ x in Metric.ball a r, ENNReal.ofReal (|h x| ^ p * |x| ^ α) := fun a r =>
    lintegral_congr_ae ((ae_restrict_of_ae e).mono fun x hx => by simp only [hx])
  simp only [this]

end W30F

open OMA.S_mo_307830_c2 W30F in
theorem OMA.solution : type_of% @OMA.S_mo_307830_c2.main := by
  intro p l α hp hl hl1 hα
  refine ⟨norm_fin α hp hl hl1, ⟨_, isCT⟩, fun g hg => ?_⟩
  rw [← norm_top hp hl hα]
  refine norm_congr ?_
  have h2 := isCT
  unfold IsCauchyTransform at hg h2
  filter_upwards [hg, h2] with x h1 h2
  exact tendsto_nhds_unique h1 h2
