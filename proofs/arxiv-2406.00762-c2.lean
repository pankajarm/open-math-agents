import OMAStatements.S_arxiv_2406_00762_c2
import Mathlib

namespace HeatMeanW17

open OMA.S_arxiv_2406_00762_c2 Filter MeasureTheory Set
open scoped Topology Interval

lemma norm_exp_I (r x : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ) * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp

lemma integral_mode (k : ℤ) (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..1, Complex.exp (Complex.I * (mode k : ℂ) * (x : ℂ)) = 0 := by
  have hc : Complex.I * (mode k : ℂ) ≠ 0 := by
    refine mul_ne_zero Complex.I_ne_zero ?_
    simp only [mode, ne_eq, Complex.ofReal_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero,
      Real.pi_ne_zero, Int.cast_eq_zero, or_self, false_or]
    exact hk
  rw [integral_exp_mul_complex hc]
  have : Complex.exp (Complex.I * (mode k : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_int_mul_two_pi_mul_I k]; congr 1; simp [mode]; ring
  rw [this]; simp

/-- The mean of a summable Fourier series is bounded by its sup norm. -/
lemma mean_le (a : Data) (ha : AbsolutelySummable a) (M : ℝ)
    (hM : ∀ x, ‖reconstruct a x‖ ≤ M) : ‖a 0‖ ≤ M := by
  have hs : HasSum (fun k => ∫ x in (0 : ℝ)..1,
      a k * Complex.exp (Complex.I * (mode k : ℂ) * (x : ℂ)))
      (∫ x in (0 : ℝ)..1, reconstruct a x) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => ‖a k‖)
      (fun k => (by fun_prop : Continuous fun x : ℝ =>
        a k * Complex.exp (Complex.I * (mode k : ℂ) * (x : ℂ))).aestronglyMeasurable)
      (fun k => ae_of_all _ fun x _ => by rw [norm_mul, norm_exp_I, mul_one])
      (ae_of_all _ fun _ _ => ha) intervalIntegrable_const (ae_of_all _ fun x _ => ?_)
    exact (Summable.of_norm_bounded ha (fun k => by rw [norm_mul, norm_exp_I, mul_one])).hasSum
  have hs2 : HasSum (fun k => ∫ x in (0 : ℝ)..1,
      a k * Complex.exp (Complex.I * (mode k : ℂ) * (x : ℂ))) (a 0) := by
    have := hasSum_single (f := fun k => ∫ x in (0 : ℝ)..1,
      a k * Complex.exp (Complex.I * (mode k : ℂ) * (x : ℂ))) 0 (fun k hk => by
        rw [intervalIntegral.integral_const_mul, integral_mode k hk, mul_zero])
    simpa [mode] using this
  rw [← hs.unique hs2]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := reconstruct a) (C := M) (fun x _ => hM x)
  simpa using this

lemma sq_summable (a : Data) (ha : AbsolutelySummable a) : Summable fun j => ‖a j‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) (ha.mul_left (∑' i, ‖a i‖))
  rw [sq]
  exact mul_le_mul_of_nonneg_right (ha.le_tsum j (fun _ _ => norm_nonneg _)) (norm_nonneg _)

lemma sq_diff (a b : Data) (ha : AbsolutelySummable a) (hb : AbsolutelySummable b) :
    |(∑' j, ‖a j‖ ^ 2) - ∑' j, ‖b j‖ ^ 2| ≤
      ((∑' j, ‖a j - b j‖) + 2 * ∑' j, ‖b j‖) * ∑' j, ‖a j - b j‖ := by
  have hd : Summable fun j => ‖a j - b j‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => norm_sub_le _ _) (ha.add hb)
  set D := ∑' j, ‖a j - b j‖
  set B := ∑' j, ‖b j‖
  have hpt : ∀ j, |‖a j‖ ^ 2 - ‖b j‖ ^ 2| ≤ (D + 2 * B) * ‖a j - b j‖ := by
    intro j
    have h1 : |‖a j‖ - ‖b j‖| ≤ ‖a j - b j‖ := abs_norm_sub_norm_le _ _
    have h2 : ‖a j - b j‖ ≤ D := hd.le_tsum j (fun _ _ => norm_nonneg _)
    have h3 : ‖b j‖ ≤ B := hb.le_tsum j (fun _ _ => norm_nonneg _)
    have h4 : ‖a j‖ ≤ ‖a j - b j‖ + ‖b j‖ := by
      have := norm_add_le (a j - b j) (b j); simpa using this
    have e : ‖a j‖ ^ 2 - ‖b j‖ ^ 2 = (‖a j‖ - ‖b j‖) * (‖a j‖ + ‖b j‖) := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖a j‖ + ‖b j‖)]
    have h5 : ‖a j‖ + ‖b j‖ ≤ D + 2 * B := by linarith
    calc |‖a j‖ - ‖b j‖| * (‖a j‖ + ‖b j‖) ≤ ‖a j - b j‖ * (D + 2 * B) :=
          mul_le_mul h1 h5 (by positivity) (norm_nonneg _)
      _ = (D + 2 * B) * ‖a j - b j‖ := by ring
  rw [← (sq_summable a ha).tsum_sub (sq_summable b hb)]
  have hs : Summable fun j => (D + 2 * B) * ‖a j - b j‖ := hd.mul_left _
  have habs : Summable fun j => |‖a j‖ ^ 2 - ‖b j‖ ^ 2| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt hs
  calc |∑' j, (‖a j‖ ^ 2 - ‖b j‖ ^ 2)| ≤ ∑' j, |‖a j‖ ^ 2 - ‖b j‖ ^ 2| := by
        have := norm_tsum_le_tsum_norm (f := fun j => ‖a j‖ ^ 2 - ‖b j‖ ^ 2) (by simpa using habs)
        simpa using this
    _ ≤ ∑' j, (D + 2 * B) * ‖a j - b j‖ := habs.tsum_le_tsum hpt hs
    _ = (D + 2 * B) * D := by rw [tsum_mul_left]

lemma quad_zero (a : Data) (ha : RealData a) :
    quadratic a 0 = ((∑' j, ‖a j‖ ^ 2 : ℝ) : ℂ) := by
  unfold quadratic
  rw [Complex.ofReal_tsum]
  congr 1; funext j
  rw [zero_sub, ha j, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

end HeatMeanW17

open HeatMeanW17 OMA.S_arxiv_2406_00762_c2 Filter MeasureTheory Set Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2406_00762_c2.main := by
  intro u₀ hR₀ _ hW hne
  obtain ⟨u, ⟨hsum, hcont, hduh⟩, hreal, C, c, hC, hc, hbd⟩ := hW
  set q : ℝ → ℝ := fun s => ∑' j, ‖u s j‖ ^ 2 with hq
  have him : (u₀ 0).im = 0 := by
    have := hR₀ 0
    simp only [neg_zero] at this
    exact Complex.conj_eq_iff_im.1 this.symm
  refine ⟨him, ?_⟩
  have h0 : ∀ k, u 0 k = u₀ k := by
    intro k; have := hduh 0 le_rfl k; simpa [linear] using this
  have hmean : ∀ t ≥ 0, u t 0 = u₀ 0 + ((∫ s in (0 : ℝ)..t, q s : ℝ) : ℂ) := by
    intro t ht
    rw [hduh t ht 0, ← intervalIntegral.integral_ofReal]
    have hl : ∀ τ, linear 1 τ 0 = 1 := fun τ => by simp [linear, mode]
    rw [hl, one_mul]
    congr 1
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [Set.uIcc_of_le ht] at hs
    simp only [hl, one_mul]
    exact quad_zero _ (hreal s hs.1)
  have hqnn : ∀ s, 0 ≤ q s := fun s => tsum_nonneg fun _ => by positivity
  -- continuity of q on [0, ∞)
  have hqc : ∀ t ≥ 0, ContinuousWithinAt q (Ici 0) t := by
    intro t ht
    have hD := hcont t ht
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun s => ((∑' k, ‖u s k - u t k‖) + 2 * ∑' k, ‖u t k‖) *
        ∑' k, ‖u s k - u t k‖) (𝓝[Ici 0] t) (𝓝 ((0 + 2 * ∑' k, ‖u t k‖) * 0)) :=
      (hD.add tendsto_const_nhds).mul hD
    rw [mul_zero] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
    rw [norm_norm, Real.norm_eq_abs]
    exact sq_diff (u s) (u t) (hsum s hs) (hsum t ht)
  have hqon : ContinuousOn q (Ici 0) := fun x hx => hqc x hx
  have hqi : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable q volume a b := by
    intro a b ha hab
    refine (hqon.mono ?_).intervalIntegrable
    rw [uIcc_of_le hab]
    exact fun x hx => le_trans ha hx.1
  by_contra hneg
  push Not at hneg
  have hlim : Tendsto (fun T : ℝ => C * Real.exp (-c * T)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => -c * T) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hc)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C
  have hI : ∀ t ≥ 0, ∫ s in (0 : ℝ)..t, q s = 0 := by
    intro t ht
    refine le_antisymm ?_ (intervalIntegral.integral_nonneg ht (fun s _ => hqnn s))
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop t] with T hT
    have hT0 : 0 ≤ T := ht.trans hT
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hqi 0 t le_rfl ht)
      (hqi t T ht hT)
    have hnn : 0 ≤ ∫ s in t..T, q s := intervalIntegral.integral_nonneg hT (fun s _ => hqnn s)
    have hre : (u T 0).re = (u₀ 0).re + ∫ s in (0 : ℝ)..T, q s := by
      rw [hmean T hT0]; simp
    have hle : (u T 0).re ≤ C * Real.exp (-c * T) :=
      (Complex.re_le_norm _).trans (mean_le (u T) (hsum T hT0) _ (hbd T hT0))
    linarith
  have hq0 : q 0 = 0 := by
    by_contra hq0
    have hpos : 0 < q 0 := lt_of_le_of_ne (hqnn 0) (Ne.symm hq0)
    have hev : ∀ᶠ s in 𝓝[Ici 0] (0 : ℝ), 0 < q s :=
      (hqc 0 le_rfl).eventually (eventually_gt_nhds hpos)
    obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
    have hδ' : (0 : ℝ) < δ := hδ
    have := intervalIntegral.intervalIntegral_pos_of_pos_on (hqi 0 δ le_rfl hδ'.le)
      (fun x hx => hsub ⟨hx.1.le, hx.2⟩) hδ'
    rw [hI δ hδ'.le] at this
    exact lt_irrefl _ this
  have h := (sq_summable (u 0) (hsum 0 le_rfl)).hasSum
  have hq0' : (∑' j, ‖u 0 j‖ ^ 2) = 0 := hq0
  rw [hq0'] at h
  have hz := (hasSum_zero_iff_of_nonneg (fun j => by positivity)).1 h
  apply hne
  funext j
  have := congrFun hz j
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff,
    norm_eq_zero] at this
  rw [← h0 j]
  exact this
