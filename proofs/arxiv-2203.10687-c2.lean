import OMAStatements.S_arxiv_2203_10687_c2
import Mathlib

open OMA.S_arxiv_2203_10687_c2 MeasureTheory Filter Topology Real Set

namespace FatB

/-- one comparison step: enlarge the window from `h` to `h'` -/
lemma step {g k : ℝ → ℝ} {h h' d Q : ℝ} (hh : 0 < h) (hhh : h ≤ h') (hd : 0 < d) (hQ : 0 ≤ Q)
    (hg : IntegrableOn g (Icc (-h') h')) (hg0 : ∀ x, 0 ≤ g x) (hk : Continuous k)
    (hk0 : ∀ x, 0 ≤ k x) (hkb : ∀ x ∈ Icc (-h') h', k x * (d ^ 2 + x ^ 2) ≤ Q * d) :
    ∫ x in Icc (-h') h', k x * g x ≤
      (∫ x in Icc (-h) h, k x * g x) + Q * d / h ^ 2 * ∫ x in Icc (-h') h', g x := by
  have hsub : Icc (-h) h ⊆ Icc (-h') h' := Icc_subset_Icc (by linarith) hhh
  have i1 : IntegrableOn (fun x => k x * g x) (Icc (-h') h') :=
    hg.continuousOn_mul hk.continuousOn isCompact_Icc
  have i2 : IntegrableOn ((Icc (-h) h).indicator fun x => k x * g x) (Icc (-h') h') :=
    i1.indicator measurableSet_Icc
  have i3 : IntegrableOn (fun x => Q * d / h ^ 2 * g x) (Icc (-h') h') := hg.const_mul _
  have e : ∫ x in Icc (-h) h, k x * g x =
      ∫ x in Icc (-h') h', (Icc (-h) h).indicator (fun x => k x * g x) x := by
    rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub]
  rw [e, ← integral_const_mul, ← integral_add i2 i3]
  apply setIntegral_mono_on i1 (i2.add i3) measurableSet_Icc
  intro x hx
  rw [Pi.add_apply]
  by_cases hxh : x ∈ Icc (-h) h
  · rw [indicator_of_mem hxh]
    have : 0 ≤ Q * d / h ^ 2 * g x := mul_nonneg (by positivity) (hg0 x)
    linarith
  · rw [indicator_of_notMem hxh, zero_add]
    apply mul_le_mul_of_nonneg_right _ (hg0 x)
    have hx2 : h ^ 2 ≤ x ^ 2 := by
      have : h ≤ |x| := by
        by_contra hcon
        push Not at hcon
        rw [abs_lt] at hcon
        exact hxh ⟨hcon.1.le, hcon.2.le⟩
      rw [← sq_abs x]
      exact pow_le_pow_left₀ hh.le this 2
    rw [le_div_iff₀ (by positivity)]
    have := hkb x hx
    have h3 : k x * h ^ 2 ≤ k x * (d ^ 2 + x ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (hk0 x)
    linarith

lemma dyadic {g k : ℝ → ℝ} {d δ ε Q : ℝ} (hd : 0 < d) (hdδ : d ≤ δ) (hδ : δ ≤ π) (hQ : 0 ≤ Q)
    (hg : IntegrableOn g (Icc (-π) π)) (hg0 : ∀ x, 0 ≤ g x) (hk : Continuous k)
    (hk0 : ∀ x, 0 ≤ k x) (hkb : ∀ x ∈ Icc (-π) π, k x * (d ^ 2 + x ^ 2) ≤ Q * d)
    (hε : ∀ h, 0 < h → h ≤ δ → ∫ x in Icc (-h) h, g x ≤ ε * h) :
    ∫ x in Icc (-π) π, k x * g x ≤ Q * (5 * ε + 4 * d * (∫ x in Icc (-π) π, g x) / δ ^ 2) := by
  have hδ0 : 0 < δ := by linarith
  have hε0 : 0 ≤ ε := by
    have h1 := hε δ hδ0 le_rfl
    have h2 : 0 ≤ ∫ x in Icc (-δ) δ, g x := integral_nonneg fun x => hg0 x
    by_contra hcon
    push Not at hcon
    nlinarith
  have hsub : ∀ h, h ≤ δ → Icc (-h) h ⊆ Icc (-π) π := fun h hh =>
    Icc_subset_Icc (by linarith) (by linarith)
  have key : ∀ n : ℕ, 2 ^ n * d ≤ δ →
      ∫ x in Icc (-(2 ^ n * d)) (2 ^ n * d), k x * g x ≤ Q * ε * (5 - 4 / 2 ^ n) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [pow_zero, one_mul, div_one]
      have i := hg.mono_set (hsub d hdδ)
      calc ∫ x in Icc (-d) d, k x * g x ≤ ∫ x in Icc (-d) d, Q / d * g x := by
            apply setIntegral_mono_on (i.continuousOn_mul hk.continuousOn isCompact_Icc)
              (i.const_mul _) measurableSet_Icc
            intro x hx
            apply mul_le_mul_of_nonneg_right _ (hg0 x)
            rw [le_div_iff₀ hd]
            have h1 := hkb x (hsub d hdδ hx)
            have h2 : k x * d * d ≤ Q * d := by nlinarith [mul_nonneg (hk0 x) (sq_nonneg x)]
            exact le_of_mul_le_mul_right h2 hd
        _ = Q / d * ∫ x in Icc (-d) d, g x := integral_const_mul _ _
        _ ≤ Q / d * (ε * d) := by gcongr; exact hε d hd hdδ
        _ = Q * ε * (5 - 4) := by field_simp; ring
    | succ n ih =>
      intro hn
      have hp : (0:ℝ) < 2 ^ n := by positivity
      have h1 : 2 ^ n * d ≤ 2 ^ (n + 1) * d := by rw [pow_succ]; nlinarith
      have h2 := ih (h1.trans hn)
      have i := hg.mono_set (hsub _ hn)
      have h3 := step (by positivity) h1 hd hQ i hg0 hk hk0 (fun x hx => hkb x (hsub _ hn hx))
      have h4 := hε _ (by positivity : 0 < 2 ^ (n + 1) * d) hn
      have h5 : Q * d / (2 ^ n * d) ^ 2 * ∫ x in Icc (-(2 ^ (n + 1) * d)) (2 ^ (n + 1) * d), g x ≤
          Q * d / (2 ^ n * d) ^ 2 * (ε * (2 ^ (n + 1) * d)) := by gcongr
      have h6 : Q * d / (2 ^ n * d) ^ 2 * (ε * (2 ^ (n + 1) * d)) + Q * ε * (5 - 4 / 2 ^ n) =
          Q * ε * (5 - 4 / 2 ^ (n + 1)) := by
        rw [pow_succ]; field_simp; ring
      linarith
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := δ / d) (y := (2:ℝ))
    (by rw [le_div_iff₀ hd]; linarith) (by norm_num)
  rw [le_div_iff₀ hd] at hn1
  rw [div_lt_iff₀ hd] at hn2
  have hp : (0:ℝ) < 2 ^ n := by positivity
  have h1 := key n hn1
  have h2 := step (by positivity) (hn1.trans hδ) hd hQ hg hg0 hk hk0 hkb
  have hM : 0 ≤ ∫ x in Icc (-π) π, g x := integral_nonneg fun x => hg0 x
  have h3 : Q * d / (2 ^ n * d) ^ 2 ≤ Q * d * 4 / δ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : δ ^ 2 ≤ 4 * (2 ^ n * d) ^ 2 := by
      have : δ ≤ 2 * (2 ^ n * d) := by rw [pow_succ] at hn2; linarith
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ Q * d)]
  have h4 := mul_le_mul_of_nonneg_right h3 hM
  have h5 : Q * ε * (5 - 4 / 2 ^ n) ≤ Q * ε * 5 := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : (0:ℝ) < 4 / 2 ^ n := by positivity
    linarith
  calc _ ≤ Q * ε * 5 + Q * d * 4 / δ ^ 2 * ∫ x in Icc (-π) π, g x := by linarith
    _ = _ := by ring

/-- the Poisson kernel in the angle variable -/
noncomputable def P (w : ℂ) (θ : ℝ) : ℝ := (1 - ‖w‖ ^ 2) / ‖bdry θ - w‖ ^ 2

lemma bdry_cont : Continuous bdry := continuous_circleMap 0 1
lemma bdry_norm (θ : ℝ) : ‖bdry θ‖ = 1 := by simp [bdry]
lemma bdry_per : Function.Periodic bdry (2 * π) := periodic_circleMap 0 1

lemma bdry_sub {w : ℂ} (_hw : ‖w‖ < 1) (θ : ℝ) : 1 - ‖w‖ ≤ ‖bdry θ - w‖ := by
  have := norm_sub_norm_le (bdry θ) w
  rw [bdry_norm] at this; exact this

lemma P_cont {w : ℂ} (hw : ‖w‖ < 1) : Continuous (P w) := by
  unfold P
  apply Continuous.div continuous_const ((bdry_cont.sub continuous_const).norm.pow 2)
  intro θ
  have := bdry_sub hw θ
  have h0 : 0 < ‖bdry θ - w‖ := by linarith
  exact pow_ne_zero 2 h0.ne'

lemma P_nonneg {w : ℂ} (hw : ‖w‖ < 1) (θ : ℝ) : 0 ≤ P w θ := by
  unfold P
  apply div_nonneg _ (sq_nonneg _)
  nlinarith [norm_nonneg w]

/-- Poisson formula on the circle of radius `r`, in angle form -/
lemma poisson_r {u : ℂ → ℝ} (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball 0 1)) {w : ℂ}
    (hw : ‖w‖ < 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ θ in (0:ℝ)..2 * π, P w θ * u (r * bdry θ) = 2 * π * u (r * w) := by
  have hball : Metric.closedBall (0:ℂ) r ⊆ Metric.ball 0 1 := Metric.closedBall_subset_ball hr1
  have hw' : (r * w : ℂ) ∈ Metric.ball (0:ℂ) r := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, norm_of_nonneg hr0.le]
    nlinarith
  have h := InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul (hu.mono hball) hw'
  rw [circleAverage] at h
  rw [← h, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  have e : circleMap 0 r θ = r * bdry θ := by simp [bdry, circleMap]
  simp only [Pi.smul_apply', smul_eq_mul]
  rw [e]
  congr 1
  unfold P poissonKernel
  simp only [sub_zero]
  rw [← mul_sub, norm_mul, norm_mul, norm_mul, Complex.norm_real, norm_of_nonneg hr0.le, bdry_norm]
  field_simp

lemma rep {u f : ℂ → ℝ} (h : HasL1Boundary u f) {w : ℂ} (hw : ‖w‖ < 1) :
    ∫ θ in (0:ℝ)..2 * π, P w θ * f (bdry θ) = 2 * π * u w := by
  obtain ⟨hu, hf, hlim⟩ := h
  have hpi := pi_pos
  have hwb : w ∈ Metric.ball (0:ℂ) 1 := by simpa using hw
  have hcu : ContinuousOn u (Metric.ball 0 1) := hu.contDiffOn.continuousOn
  have hcw : ContinuousAt u w := hcu.continuousAt (Metric.isOpen_ball.mem_nhds hwb)
  have hL : Tendsto (fun r : ℝ => 2 * π * u (r * w)) (𝓝[<] 1) (𝓝 (2 * π * u w)) := by
    apply Tendsto.const_mul
    have h1 : Tendsto (fun r : ℝ => (r * w : ℂ)) (𝓝[<] 1) (𝓝 w) := by
      have : Continuous fun r : ℝ => (r * w : ℂ) := by fun_prop
      have h2 := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
      simpa using h2
    exact hcw.tendsto.comp h1
  set B := (1 - ‖w‖ ^ 2) / (1 - ‖w‖) ^ 2 with hB
  have hPB : ∀ θ, P w θ ≤ B := by
    intro θ
    have h1 := bdry_sub hw θ
    have h2 : 0 < 1 - ‖w‖ := by linarith
    unfold P
    apply div_le_div_of_nonneg_left _ (by positivity) (pow_le_pow_left₀ h2.le h1 2)
    nlinarith [norm_nonneg w]
  have hP := P_cont hw
  have hR : Tendsto (fun r : ℝ => 2 * π * u (r * w)) (𝓝[<] 1)
      (𝓝 (∫ θ in (0:ℝ)..2 * π, P w θ * f (bdry θ))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hz : Tendsto (fun r : ℝ => B * ∫ θ in (0:ℝ)..2 * π, |u (r * bdry θ) - f (bdry θ)|)
        (𝓝[<] 1) (𝓝 0) := by simpa using hlim.const_mul B
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
    have hev : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT one_pos
    filter_upwards [hev] with r hr
    have hcr : Continuous fun θ => u (r * bdry θ) := by
      have hc1 : Continuous fun θ => (r * bdry θ : ℂ) := continuous_const.mul bdry_cont
      apply hcu.comp_continuous hc1
      intro θ
      rw [mem_ball_zero_iff, norm_mul, bdry_norm, Complex.norm_real, norm_of_nonneg hr.1.le]
      linarith [hr.2]
    have i1 : IntervalIntegrable (fun θ => P w θ * u (r * bdry θ)) volume 0 (2 * π) :=
      (hP.mul hcr).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun θ => P w θ * f (bdry θ)) volume 0 (2 * π) :=
      hf.continuousOn_mul hP.continuousOn
    have i3 : IntervalIntegrable (fun θ => |u (r * bdry θ) - f (bdry θ)|) volume 0 (2 * π) :=
      ((hcr.intervalIntegrable _ _).sub hf).abs
    rw [← poisson_r hu hw hr.1 hr.2, ← intervalIntegral.integral_sub i1 i2,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.norm_integral_le_of_norm_le (by positivity) _ (i3.const_mul B)
    apply Eventually.of_forall
    intro θ _
    rw [← mul_sub, norm_mul, norm_of_nonneg (P_nonneg hw θ), norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hPB θ) (abs_nonneg _)
  exact tendsto_nhds_unique hR hL

lemma int_P {w : ℂ} (hw : ‖w‖ < 1) : ∫ θ in (0:ℝ)..2 * π, P w θ = 2 * π := by
  have h : HasL1Boundary (fun _ => 1) (fun _ => 1) := by
    refine ⟨?_, by simp, by simp⟩
    intro x _
    exact InnerProductSpace.harmonicAt_const 1
  have := rep h hw
  simpa using this

lemma F_int {u f : ℂ → ℝ} (h : HasL1Boundary u f) (a b : ℝ) :
    IntervalIntegrable (fun θ => f (bdry θ)) volume a b := by
  have hp : Function.Periodic (fun θ => f (bdry θ)) (2 * π) := fun θ => by
    simp only [bdry_per θ]
  exact hp.intervalIntegrable₀ (by positivity) h.2.1 a b

/-- centred representation of `u - c` -/
lemma rep_c {u f : ℂ → ℝ} (h : HasL1Boundary u f) {w : ℂ} (hw : ‖w‖ < 1) (c θ : ℝ) :
    2 * π * (u w - c) = ∫ φ in -π..π, P w (θ + φ) * (f (bdry (θ + φ)) - c) := by
  have hP := P_cont hw
  have i1 : IntervalIntegrable (fun θ => P w θ * f (bdry θ)) volume 0 (2 * π) :=
    (F_int h _ _).continuousOn_mul hP.continuousOn
  have i2 : IntervalIntegrable (fun θ => P w θ * c) volume 0 (2 * π) :=
    (hP.mul continuous_const).intervalIntegrable _ _
  have e1 : 2 * π * (u w - c) = ∫ θ in (0:ℝ)..2 * π, P w θ * (f (bdry θ) - c) := by
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub i1 i2, rep h hw, intervalIntegral.integral_mul_const, int_P hw]
  rw [e1, intervalIntegral.integral_comp_add_left (fun θ => P w θ * (f (bdry θ) - c))]
  have hp : Function.Periodic (fun θ => P w θ * (f (bdry θ) - c)) (2 * π) := fun θ => by
    simp only [P, bdry_per θ]
  have := hp.intervalIntegral_add_eq 0 (θ + -π)
  rw [zero_add, show θ + -π + 2 * π = θ + π by ring] at this
  exact this

lemma stolz_bound {z w : ℂ} {a : ℝ} (hz : ‖z‖ = 1) (ha : 0 ≤ a) (ha1 : a < 1) (hw : w ∈ stolz z a) :
    ‖w - z‖ * (1 - a) ≤ (1 + a) * (1 - ‖w‖) := by
  rcases ha.eq_or_lt with rfl | ha0
  · have : w = z := by simpa [stolz] using hw
    rw [this, hz]; simp
  · unfold stolz at hw
    rw [singleton_union, convexHull_insert ⟨0, by simpa using ha0⟩, (convex_ball _ _).convexHull_eq,
      mem_convexJoin] at hw
    obtain ⟨z', hz', v, hv, hs⟩ := hw
    rw [mem_singleton_iff] at hz'
    subst hz'
    obtain ⟨s, t, hs0, ht0, hst, rfl⟩ := hs
    rw [mem_ball_zero_iff] at hv
    have hs1 : s = 1 - t := by linarith
    subst hs1
    have e : (1 - t) • z' + t • v - z' = t • (v - z') := by rw [sub_smul, smul_sub, one_smul]; abel
    rw [e, norm_smul, norm_of_nonneg ht0]
    have h1 : ‖v - z'‖ ≤ 1 + a := by
      have := norm_sub_le v z'; rw [hz] at this; linarith
    have h2 : ‖(1 - t) • z' + t • v‖ ≤ (1 - t) + t * a := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_of_nonneg hs0, norm_of_nonneg ht0, hz, mul_one]
      gcongr
    have h3 : t * ‖v - z'‖ * (1 - a) ≤ t * (1 + a) * (1 - a) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      exact mul_le_mul_of_nonneg_left h1 ht0
    nlinarith

lemma kernel_bound {w : ℂ} {a θ φ : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hw : ‖w‖ < 1)
    (hs : w ∈ stolz (bdry θ) a) (hφ : φ ∈ Icc (-π) π) :
    P w (θ + φ) * ((1 - ‖w‖) ^ 2 + φ ^ 2) ≤ 2 * (1 + (π / (1 - a)) ^ 2) * (1 - ‖w‖) := by
  have hpi := pi_pos
  set d := 1 - ‖w‖ with hd
  have hd0 : 0 < d := by linarith
  have h1a : 0 < 1 - a := by linarith
  set D := ‖bdry (θ + φ) - w‖ with hD
  have h1 : d ≤ D := bdry_sub hw _
  have hD0 : 0 < D := by linarith
  have h2 := stolz_bound (bdry_norm θ) ha ha1 hs
  have h3 : 2 / π * |φ| ≤ ‖bdry (θ + φ) - bdry θ‖ := by
    have e : bdry (θ + φ) - bdry θ = bdry θ * (Complex.exp (Complex.I * φ) - 1) := by
      simp only [bdry, circleMap, zero_add, Complex.ofReal_one, one_mul, mul_sub, mul_one]
      rw [← Complex.exp_add]; push_cast; ring_nf
    rw [e, norm_mul, bdry_norm, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul,
      norm_eq_abs, norm_eq_abs, abs_two]
    have h4 : |φ / 2| ≤ π / 2 := by
      rw [abs_div, abs_two]; have := abs_le.mpr hφ; linarith
    have h5 := mul_abs_le_abs_sin h4
    rw [abs_div, abs_two] at h5
    linarith
  have h4 : ‖bdry (θ + φ) - bdry θ‖ ≤ D + ‖w - bdry θ‖ := by
    have := norm_add_le (bdry (θ + φ) - w) (w - bdry θ)
    simpa using this
  have h5 : |φ| ≤ π / (1 - a) * D := by
    have h6 : ‖w - bdry θ‖ * (1 - a) ≤ (1 + a) * D := h2.trans (by gcongr)
    have h7 : 2 / π * |φ| * (1 - a) ≤ 2 * D := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ h1a]
    have h8 : 2 / π * |φ| * (1 - a) = 2 * (|φ| * (1 - a)) / π := by ring
    rw [h8, div_le_iff₀ hpi] at h7
    linarith
  have h6 : φ ^ 2 ≤ (π / (1 - a)) ^ 2 * D ^ 2 := by
    rw [← mul_pow, ← sq_abs φ]; exact pow_le_pow_left₀ (abs_nonneg _) h5 2
  have h7 : d ^ 2 + φ ^ 2 ≤ (1 + (π / (1 - a)) ^ 2) * D ^ 2 := by nlinarith
  have h8 : 1 - ‖w‖ ^ 2 ≤ 2 * d := by rw [hd]; nlinarith [norm_nonneg w]
  have h9 : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  unfold P
  rw [← hD, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc (1 - ‖w‖ ^ 2) * (d ^ 2 + φ ^ 2) ≤ 2 * d * ((1 + (π / (1 - a)) ^ 2) * D ^ 2) :=
        mul_le_mul h8 h7 (by positivity) (by positivity)
    _ = _ := by ring

lemma rate {u f : ℂ → ℝ} (hu : HasL1Boundary u f) {θ c ε δ a : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π)
    (ha : 0 ≤ a) (ha1 : a < 1)
    (hε : ∀ h, 0 < h → h ≤ δ → ∫ φ in -h..h, |f (bdry (θ + φ)) - c| ≤ ε * h) {w : ℂ}
    (hs : w ∈ stolz (bdry θ) a) (hw : ‖w‖ < 1) (hwδ : ‖w - bdry θ‖ ≤ δ) :
    |u w - c| ≤ (1 + (π / (1 - a)) ^ 2) / π *
          (5 * ε + 4 * ‖w - bdry θ‖ * (∫ φ in -π..π, |f (bdry (θ + φ)) - c|) / δ ^ 2) := by
  have hpi := pi_pos
  set g : ℝ → ℝ := fun φ => |f (bdry (θ + φ)) - c| with hg
  have hdz : 1 - ‖w‖ ≤ ‖w - bdry θ‖ := by rw [norm_sub_rev]; exact bdry_sub hw θ
  have hFi : ∀ a b, IntervalIntegrable g volume a b := by
    intro a b
    have h1 := (F_int hu (θ + a) (θ + b)).comp_add_left θ
    simp only [add_sub_cancel_left] at h1
    exact (h1.sub intervalIntegrable_const).abs
  have conv : ∀ h, 0 ≤ h → ∀ G : ℝ → ℝ, ∫ x in -h..h, G x = ∫ x in Icc (-h) h, G x := by
    intro h hh G
    rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
  have hgi : IntegrableOn g (Icc (-π) π) := by
    have := hFi (-π) π
    rwa [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)] at this
  have hkc : Continuous fun φ => P w (θ + φ) := (P_cont hw).comp (by fun_prop)
  have h1 := dyadic (g := g) (k := fun φ => P w (θ + φ)) (d := 1 - ‖w‖) (δ := δ) (ε := ε)
    (Q := 2 * (1 + (π / (1 - a)) ^ 2)) (by linarith) (hdz.trans hwδ) hδ (by positivity) hgi
    (fun x => abs_nonneg _) hkc (fun x => P_nonneg hw _)
    (fun x hx => kernel_bound ha ha1 hw hs hx)
    (fun h h0 hh => by rw [← conv h h0.le]; exact hε h h0 hh)
  rw [← conv π hpi.le] at h1
  rw [← conv π hpi.le] at h1
  have h2 : |2 * π * (u w - c)| ≤ ∫ φ in -π..π, P w (θ + φ) * g φ := by
    rw [rep_c hu hw c θ]
    have := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (by linarith : -π ≤ π)
      (f := fun φ => P w (θ + φ) * (f (bdry (θ + φ)) - c))
    refine this.trans (le_of_eq ?_)
    apply intervalIntegral.integral_congr
    intro φ _
    simp only [abs_mul, abs_of_nonneg (P_nonneg hw _), hg]
  have hM : 0 ≤ ∫ φ in -π..π, g φ :=
    intervalIntegral.integral_nonneg (by linarith) fun x _ => abs_nonneg _
  rw [abs_mul, abs_of_pos (by positivity)] at h2
  have h3 : 5 * ε + 4 * (1 - ‖w‖) * (∫ φ in -π..π, g φ) / δ ^ 2 ≤
      5 * ε + 4 * ‖w - bdry θ‖ * (∫ φ in -π..π, g φ) / δ ^ 2 := by gcongr
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * (1 + (π / (1 - a)) ^ 2))
  have h5 := (h2.trans h1).trans h4
  rw [div_mul_eq_mul_div, le_div_iff₀ hpi]
  linarith

lemma ae_limit {u f : ℂ → ℝ} (hu : HasL1Boundary u f) :
    ∀ᵐ θ : ℝ, ∀ a, 0 ≤ a → a < 1 →
      Tendsto u (𝓝[stolz (bdry θ) a ∩ Metric.ball 0 1] (bdry θ)) (𝓝 (f (bdry θ))) := by
  have hpi := pi_pos
  have hloc : LocallyIntegrable (fun θ => f (bdry θ)) volume := by
    intro x
    refine ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
    have := F_int hu (x - 1) (x + 1)
    rwa [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)] at this
  filter_upwards [(Besicovitch.vitaliFamily (volume : Measure ℝ)).ae_tendsto_average_norm_sub hloc]
    with θ hθ
  intro a ha ha1
  have h1 := hθ.comp (Besicovitch.tendsto_filterAt volume θ)
  set c := f (bdry θ) with hc
  set K := (1 + (π / (1 - a)) ^ 2) / π with hK
  have hK0 : 0 < K := by positivity
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  set ε := η / (20 * K) with hε
  have hε0 : 0 < ε := by positivity
  have h2 := h1.eventually (gt_mem_nhds hε0)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h2
  obtain ⟨δ₁, hδ1, h2⟩ := h2
  set δ := min (δ₁ / 2) π with hδ
  have hδ0 : 0 < δ := by positivity
  have hδπ : δ ≤ π := min_le_right _ _
  have hε' : ∀ h, 0 < h → h ≤ δ → ∫ φ in -h..h, |f (bdry (θ + φ)) - c| ≤ 2 * ε * h := by
    intro h h0 hh
    have hlt : dist h 0 < δ₁ := by
      rw [dist_zero_right, norm_of_nonneg h0.le]
      have := min_le_left (δ₁ / 2) π
      linarith
    have h3 := h2 hlt h0
    simp only [Function.comp_apply] at h3
    rw [Real.closedBall_eq_Icc, setAverage_eq, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul, show θ + h - (θ - h) = 2 * h by ring,
      inv_mul_lt_iff₀ (by linarith)] at h3
    rw [intervalIntegral.integral_comp_add_left (fun x => |f (bdry x) - c|),
      intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    simp only [norm_eq_abs, ← sub_eq_add_neg] at h3 ⊢
    linarith
  set M := ∫ φ in -π..π, |f (bdry (θ + φ)) - c| with hM
  have hM0 : 0 ≤ M := intervalIntegral.integral_nonneg (by linarith) fun x _ => abs_nonneg _
  refine ⟨min δ (η * δ ^ 2 / (8 * K * (M + 1))), by positivity, ?_⟩
  intro w hw hdist
  rw [dist_eq_norm] at hdist ⊢
  have hw1 : ‖w‖ < 1 := by simpa using hw.2
  have hd1 := hdist.trans_le (min_le_left _ _)
  have hd2 := hdist.trans_le (min_le_right _ _)
  have h3 := rate hu hδ0 hδπ ha ha1 hε' hw.1 hw1 hd1.le
  rw [norm_eq_abs]
  refine h3.trans_lt ?_
  rw [← hK, ← hM]
  rw [lt_div_iff₀ (by positivity)] at hd2
  have h4 : K * (5 * (2 * ε)) = η / 2 := by rw [hε]; field_simp; norm_num
  have h5 : K * (4 * ‖w - bdry θ‖ * M / δ ^ 2) < η / 2 := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    have := norm_nonneg (w - bdry θ)
    nlinarith [mul_nonneg hK0.le this]
  rw [mul_add, h4]; linarith

end FatB

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10687_c2.main := fun _ _ hu =>
  ⟨fun _ _ _ _ _ h1 h2 h3 h4 h5 _ h6 h7 h8 => FatB.rate hu h1 h2 h3 h4 h5 h6 h7 h8, FatB.ae_limit hu⟩
