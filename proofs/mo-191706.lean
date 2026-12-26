import OMAStatements.S_mo_191706

namespace MO191706Proof

open Set Filter MeasureTheory Topology
open OMA.S_mo_191706

-- ============================================================
-- Part 0: Small ContDiff ℝ smooth helpers
-- ============================================================

lemma contDiff_deriv_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ smooth f) :
    ContDiff ℝ smooth (deriv f) := by
  have h1 : ContDiff ℝ (smooth + 1) f := by
    have heq : smooth + 1 = smooth := by simp [smooth]
    rwa [heq]
  exact h1.deriv'

lemma contDiff_iteratedDeriv_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ smooth f) (n : ℕ) :
    ContDiff ℝ smooth (iteratedDeriv n f) := by
  induction n with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact contDiff_deriv_smooth ih

lemma contDiff_smooth_of_hasDerivAt {f f' : ℝ → ℝ}
    (hd : ∀ r, HasDerivAt f (f' r) r) (hf' : ContDiff ℝ smooth f') :
    ContDiff ℝ smooth f := by
  have hderiv : deriv f = f' := funext fun r => (hd r).deriv
  rw [show smooth = ((⊤ : ℕ∞) : WithTop ℕ∞) from rfl, contDiff_infty]
  intro n
  cases n with
  | zero =>
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun r => (hd r).continuousAt
  | succ k =>
    have hcast : (((k + 1 : ℕ) : WithTop ℕ∞)) = (k : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [hcast, contDiff_succ_iff_deriv]
    refine ⟨fun r => (hd r).differentiableAt, ?_, ?_⟩
    · simp
    · rw [hderiv]
      exact hf'.of_le (WithTop.coe_le_coe.mpr le_top)

-- ============================================================
-- Part 1: bump, kernel0, kernel, width
-- ============================================================

lemma bump_eq_expNegInvGlue : bump = expNegInvGlue := by
  funext t
  unfold bump expNegInvGlue
  by_cases h : t ≤ 0
  · rw [if_pos h, if_neg (not_lt.mpr h)]
  · rw [if_neg h, if_pos (lt_of_not_ge h)]
    congr 1
    ring

lemma contDiff_bump : ContDiff ℝ smooth bump := by
  rw [bump_eq_expNegInvGlue]
  exact expNegInvGlue.contDiff

lemma bump_nonneg (t : ℝ) : 0 ≤ bump t := by
  unfold bump
  split_ifs
  · exact le_of_lt (Real.exp_pos _)
  · exact le_rfl

lemma bump_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < bump t := by
  unfold bump
  rw [if_pos ht]
  exact Real.exp_pos _

lemma bump_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : bump t = 0 := by
  unfold bump
  rw [if_neg (not_lt.mpr ht)]

lemma contDiff_kernel0 : ContDiff ℝ smooth kernel0 :=
  (contDiff_bump.comp (contDiff_id.sub contDiff_const)).mul
    (contDiff_bump.comp (contDiff_const.sub contDiff_id))

lemma kernel0_nonneg (t : ℝ) : 0 ≤ kernel0 t :=
  mul_nonneg (bump_nonneg _) (bump_nonneg _)

lemma kernel0_eq_zero_of_not_mem {t : ℝ} (ht : t ∉ Ioo (1 / 4 : ℝ) (3 / 4)) :
    kernel0 t = 0 := by
  unfold kernel0
  simp only [mem_Ioo, not_and_or, not_lt] at ht
  rcases ht with h | h
  · rw [bump_eq_zero_of_nonpos (t := t - 1 / 4) (by linarith), zero_mul]
  · rw [bump_eq_zero_of_nonpos (t := 3 / 4 - t) (by linarith), mul_zero]

lemma hasCompactSupport_kernel0 : HasCompactSupport kernel0 := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 3 / 4)) ?_
  intro t ht
  by_contra h
  exact ht (kernel0_eq_zero_of_not_mem (fun h' => h ⟨le_of_lt h'.1, le_of_lt h'.2⟩))

lemma integrable_kernel0 : Integrable kernel0 :=
  contDiff_kernel0.continuous.integrable_of_hasCompactSupport hasCompactSupport_kernel0

lemma integral_kernel0_pos : 0 < ∫ s, kernel0 s := by
  refine integral_pos_of_integrable_nonneg_nonzero (x := (1 / 2 : ℝ)) contDiff_kernel0.continuous
    integrable_kernel0 kernel0_nonneg ?_
  have hpos : 0 < kernel0 (1 / 2 : ℝ) := by
    unfold kernel0
    exact mul_pos (bump_pos_of_pos (by norm_num)) (bump_pos_of_pos (by norm_num))
  exact ne_of_gt hpos

lemma contDiff_kernel : ContDiff ℝ smooth kernel :=
  contDiff_kernel0.div_const _

lemma kernel_nonneg (t : ℝ) : 0 ≤ kernel t :=
  div_nonneg (kernel0_nonneg t) (le_of_lt integral_kernel0_pos)

lemma kernel_eq_zero_of_not_mem {t : ℝ} (ht : t ∉ Ioo (1 / 4 : ℝ) (3 / 4)) :
    kernel t = 0 := by
  unfold kernel
  rw [kernel0_eq_zero_of_not_mem ht, zero_div]

lemma hasCompactSupport_kernel : HasCompactSupport kernel := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 3 / 4)) ?_
  intro t ht
  by_contra h
  exact ht (kernel_eq_zero_of_not_mem (fun h' => h ⟨le_of_lt h'.1, le_of_lt h'.2⟩))

lemma integrable_kernel : Integrable kernel :=
  contDiff_kernel.continuous.integrable_of_hasCompactSupport hasCompactSupport_kernel

lemma integral_kernel : ∫ t, kernel t = 1 := by
  unfold kernel
  rw [integral_div, div_self (ne_of_gt integral_kernel0_pos)]

lemma iteratedDeriv_kernel_eq_zero_of_not_mem (n : ℕ) {t : ℝ}
    (ht : t ∉ Icc (1 / 4 : ℝ) (3 / 4)) : iteratedDeriv n kernel t = 0 := by
  have hcompl : (Icc (1 / 4 : ℝ) (3 / 4))ᶜ ∈ 𝓝 t :=
    isClosed_Icc.isOpen_compl.mem_nhds ht
  have hev : kernel =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
    filter_upwards [hcompl] with s hs
    exact kernel_eq_zero_of_not_mem (fun h => hs ⟨le_of_lt h.1, le_of_lt h.2⟩)
  rw [hev.iteratedDeriv_eq n]
  cases n with
  | zero => simp [iteratedDeriv_zero]
  | succ k => simp [iteratedDeriv_const]

lemma hasCompactSupport_iteratedDeriv_kernel (n : ℕ) :
    HasCompactSupport (iteratedDeriv n kernel) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 3 / 4)) ?_
  intro t ht
  by_contra h
  exact ht (iteratedDeriv_kernel_eq_zero_of_not_mem n h)

lemma contDiff_iteratedDeriv_kernel (n : ℕ) : ContDiff ℝ smooth (iteratedDeriv n kernel) :=
  contDiff_iteratedDeriv_smooth contDiff_kernel n

lemma integrable_abs_deriv_kernel : Integrable (fun t => |deriv kernel t|) := by
  have h1 : ContDiff ℝ smooth (deriv kernel) := contDiff_deriv_smooth contDiff_kernel
  have h2 : HasCompactSupport (fun t => |deriv kernel t|) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 3 / 4)) ?_
    intro t ht
    by_contra h
    have hz : deriv kernel t = 0 := by
      simpa [iteratedDeriv_one] using iteratedDeriv_kernel_eq_zero_of_not_mem 1 h
    exact ht (by simp [hz])
  exact h1.continuous.abs.integrable_of_hasCompactSupport h2

lemma integrable_abs_deriv2_kernel : Integrable (fun t => |deriv (deriv kernel) t|) := by
  have h1 : ContDiff ℝ smooth (deriv (deriv kernel)) :=
    contDiff_deriv_smooth (contDiff_deriv_smooth contDiff_kernel)
  have h2 : HasCompactSupport (fun t => |deriv (deriv kernel) t|) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 3 / 4)) ?_
    intro t ht
    by_contra h
    have hz : deriv (deriv kernel) t = 0 := by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using
        iteratedDeriv_kernel_eq_zero_of_not_mem 2 h
    exact ht (by simp [hz])
  exact h1.continuous.abs.integrable_of_hasCompactSupport h2

lemma one_le_width : (1 : ℝ) ≤ width := by
  unfold width
  have h1 : 0 ≤ ∫ t, |deriv kernel t| := integral_nonneg (fun _ => abs_nonneg _)
  have h2 : 0 ≤ ∫ t, |deriv (deriv kernel) t| := integral_nonneg (fun _ => abs_nonneg _)
  linarith

lemma width_pos : 0 < width := lt_of_lt_of_le zero_lt_one one_le_width

lemma deriv_kernel_l1_div_width :
    (∫ t, |deriv kernel t|) / width ≤ 1 / 100 := by
  rw [div_le_div_iff₀ width_pos (by norm_num : (0 : ℝ) < 100)]
  unfold width
  have h2 : 0 ≤ ∫ t, |deriv (deriv kernel) t| := integral_nonneg (fun _ => abs_nonneg _)
  linarith

lemma deriv2_kernel_l1_div_width_sq :
    (∫ t, |deriv (deriv kernel) t|) / width ^ 2 ≤ 1 / 100 := by
  have hw1 : (1 : ℝ) ≤ width := one_le_width
  have hw : width ≤ width ^ 2 := by nlinarith
  have h2 : 0 ≤ ∫ t, |deriv (deriv kernel) t| := integral_nonneg (fun _ => abs_nonneg _)
  have hstep : (∫ t, |deriv (deriv kernel) t|) / width ^ 2 ≤
      (∫ t, |deriv (deriv kernel) t|) / width :=
    div_le_div_of_nonneg_left h2 width_pos hw
  refine le_trans hstep ?_
  rw [div_le_div_iff₀ width_pos (by norm_num : (0 : ℝ) < 100)]
  unfold width
  have h1 : 0 ≤ ∫ t, |deriv kernel t| := integral_nonneg (fun _ => abs_nonneg _)
  linarith

-- ============================================================
-- Part 2: Smoothness, derivatives, bounds, and integrability of b = scale H
-- ============================================================

noncomputable def invEnv (H : ℝ → ℝ) (u : ℝ) : ℝ := (H (max u 0))⁻¹

lemma invEnv_measurable {H : ℝ → ℝ} (hH : MonotoneOn H (Ici 0)) :
    Measurable (invEnv H) := by
  have hm : Monotone (fun u : ℝ => H (max u 0)) := fun x y hxy =>
    hH (mem_Ici.mpr (le_max_right x 0)) (mem_Ici.mpr (le_max_right y 0)) (max_le_max_right 0 hxy)
  exact hm.measurable.inv

lemma invEnv_pos {H : ℝ → ℝ} (hH1 : ∀ r ≥ 0, 1 ≤ H r) (u : ℝ) : 0 < invEnv H u :=
  inv_pos.mpr (lt_of_lt_of_le zero_lt_one (hH1 _ (le_max_right u 0)))

lemma invEnv_le_one {H : ℝ → ℝ} (hH1 : ∀ r ≥ 0, 1 ≤ H r) (u : ℝ) : invEnv H u ≤ 1 :=
  inv_le_one_of_one_le₀ (hH1 _ (le_max_right u 0))

noncomputable def bPos (H : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ u, kernel ((r - u) / width) / width * invEnv H u

lemma scale_eq_bPos_of_nonneg {H : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    scale H r = bPos H r := by
  unfold scale bPos invEnv
  rw [abs_of_nonneg hr]
  have hsub := MeasureTheory.integral_sub_left_eq_self
    (fun t => kernel (t / width) / width / H (max (r - t) 0)) volume r
  rw [← hsub]
  congr 1
  funext u
  rw [sub_sub_cancel, div_eq_mul_inv]

lemma scale_even (H : ℝ → ℝ) (r : ℝ) : scale H (-r) = scale H r := by
  unfold scale
  simp only [abs_neg]

lemma integral_kernel_scaled : ∫ t, kernel (t / width) / width = 1 := by
  rw [integral_div, Measure.integral_comp_div, smul_eq_mul,
    abs_of_pos width_pos, integral_kernel, mul_one, div_self (ne_of_gt width_pos)]

lemma scale_eq_const_near_zero {H : ℝ → ℝ} {r : ℝ} (hr : |r| < width / 4) :
    scale H r = (H 0)⁻¹ := by
  unfold scale
  have heq : (fun t => kernel (t / width) / width / H (max (|r| - t) 0)) =
      (fun t => (kernel (t / width) / width) / H 0) := by
    funext t
    by_cases ht : t / width ∈ Ioo (1 / 4 : ℝ) (3 / 4)
    · have ht' : width / 4 < t := by
        have := ht.1
        rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) width_pos] at this
        linarith
      have hmax : max (|r| - t) 0 = 0 := max_eq_right (by linarith)
      rw [hmax]
    · rw [kernel_eq_zero_of_not_mem ht, zero_div, zero_div, zero_div]
  rw [heq, integral_div, integral_kernel_scaled, one_div]

lemma iteratedDeriv_kernel_bounded (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |iteratedDeriv n kernel t| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 3 / 4)).exists_bound_of_continuousOn
    (contDiff_iteratedDeriv_kernel n).continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (1 / 4 : ℝ) (3 / 4)
  · exact le_trans (by simpa [Real.norm_eq_abs] using hC t ht) (le_max_left _ _)
  · rw [iteratedDeriv_kernel_eq_zero_of_not_mem n ht, abs_zero]
    exact le_max_right _ _

lemma hasDerivAt_conv_iteratedDeriv {H : ℝ → ℝ} (hH : MonotoneOn H (Ici 0))
    (hH1 : ∀ r ≥ 0, 1 ≤ H r) (n : ℕ) (r₀ : ℝ) :
    HasDerivAt
      (fun r => ∫ u, (iteratedDeriv n kernel ((r - u) / width) / width ^ (n + 1)) * invEnv H u)
      (∫ u, (iteratedDeriv (n + 1) kernel ((r₀ - u) / width) / width ^ (n + 2)) * invEnv H u)
      r₀ := by
  let F : ℝ → ℝ → ℝ := fun r u =>
    (iteratedDeriv n kernel ((r - u) / width) / width ^ (n + 1)) * invEnv H u
  let F' : ℝ → ℝ → ℝ := fun r u =>
    (iteratedDeriv (n + 1) kernel ((r - u) / width) / width ^ (n + 2)) * invEnv H u
  obtain ⟨C, hC0, hC⟩ := iteratedDeriv_kernel_bounded (n + 1)
  let C' := C / width ^ (n + 2)
  let K : Set ℝ := Icc (r₀ - 1 - width) (r₀ + 1)
  let bound : ℝ → ℝ := Set.indicator K (fun _ => C')
  have hmeas_inv : Measurable (invEnv H) := invEnv_measurable hH
  have hF_meas : ∀ᶠ r in 𝓝 r₀, AEStronglyMeasurable (F r) volume := by
    refine Filter.Eventually.of_forall fun r => ?_
    have hc : Continuous (fun u => iteratedDeriv n kernel ((r - u) / width) / width ^ (n + 1)) :=
      ((contDiff_iteratedDeriv_kernel n).continuous.comp
        ((continuous_const.sub continuous_id).div_const _)).div_const _
    exact (hc.measurable.mul hmeas_inv).aestronglyMeasurable
  have hF_int : Integrable (F r₀) volume := by
    obtain ⟨M, hM0, hM⟩ := iteratedDeriv_kernel_bounded n
    have hint_ind : Integrable (Set.indicator (Icc (r₀ - width) r₀) (fun _ => M / width ^ (n + 1))) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    refine hint_ind.mono' (hF_meas.self_of_nhds) (Filter.Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ Icc (r₀ - width) r₀
    · rw [Set.indicator_of_mem hu]
      simp only [F, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos width_pos]
      have h1 : |invEnv H u| ≤ 1 := by
        rw [abs_of_pos (invEnv_pos hH1 u)]
        exact invEnv_le_one hH1 u
      calc |iteratedDeriv n kernel ((r₀ - u) / width)| / width ^ (n + 1) * |invEnv H u|
          ≤ (M / width ^ (n + 1)) * 1 := by
            refine mul_le_mul ?_ h1 (abs_nonneg _) (div_nonneg hM0 (pow_nonneg (le_of_lt width_pos) _))
            exact div_le_div_of_nonneg_right (hM _) (pow_nonneg (le_of_lt width_pos) _)
        _ = M / width ^ (n + 1) := mul_one _
    · rw [Set.indicator_of_notMem hu]
      have hnot : (r₀ - u) / width ∉ Icc (1 / 4 : ℝ) (3 / 4) := by
        intro hm
        apply hu
        have hw : 0 < width := width_pos
        have hlo : width / 4 ≤ r₀ - u := by
          have := hm.1
          rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hw] at this
          linarith
        have hhi : r₀ - u ≤ 3 * width / 4 := by
          have := hm.2
          rw [div_le_div_iff₀ hw (by norm_num : (0 : ℝ) < 4)] at this
          linarith
        exact ⟨by linarith, by linarith⟩
      simp [F, iteratedDeriv_kernel_eq_zero_of_not_mem n hnot]
  have hF'_meas : AEStronglyMeasurable (F' r₀) volume := by
    have hc : Continuous (fun u => iteratedDeriv (n + 1) kernel ((r₀ - u) / width) / width ^ (n + 2)) :=
      ((contDiff_iteratedDeriv_kernel (n + 1)).continuous.comp
        ((continuous_const.sub continuous_id).div_const _)).div_const _
    exact (hc.measurable.mul hmeas_inv).aestronglyMeasurable
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hbound : ∀ᵐ u ∂volume, ∀ r ∈ Metric.ball r₀ 1, ‖F' r u‖ ≤ bound u := by
    refine Filter.Eventually.of_forall fun u r hr => ?_
    rw [Metric.mem_ball, Real.dist_eq] at hr
    dsimp only [bound]
    by_cases hu : u ∈ K
    · rw [Set.indicator_of_mem hu]
      simp only [F', Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos width_pos]
      have h1 : |invEnv H u| ≤ 1 := by
        rw [abs_of_pos (invEnv_pos hH1 u)]
        exact invEnv_le_one hH1 u
      calc |iteratedDeriv (n + 1) kernel ((r - u) / width)| / width ^ (n + 2) * |invEnv H u|
          ≤ C / width ^ (n + 2) * 1 := by
            refine mul_le_mul ?_ h1 (abs_nonneg _) (div_nonneg hC0 (pow_nonneg (le_of_lt width_pos) _))
            exact div_le_div_of_nonneg_right (hC _) (pow_nonneg (le_of_lt width_pos) _)
        _ = C' := mul_one _
    · rw [Set.indicator_of_notMem hu]
      have hnot : (r - u) / width ∉ Icc (1 / 4 : ℝ) (3 / 4) := by
        intro hm
        apply hu
        have hw : 0 < width := width_pos
        have hlo : width / 4 ≤ r - u := by
          have := hm.1
          rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hw] at this
          linarith
        have hhi : r - u ≤ 3 * width / 4 := by
          have := hm.2
          rw [div_le_div_iff₀ hw (by norm_num : (0 : ℝ) < 4)] at this
          linarith
        have hr1 : r₀ - 1 < r := by linarith [(abs_lt.mp hr).1]
        have hr2 : r < r₀ + 1 := by linarith [(abs_lt.mp hr).2]
        exact ⟨by linarith, by linarith⟩
      simp [F', iteratedDeriv_kernel_eq_zero_of_not_mem (n + 1) hnot]
  have hderiv : ∀ᵐ u ∂volume, ∀ r ∈ Metric.ball r₀ 1, HasDerivAt (fun r => F r u) (F' r u) r := by
    refine Filter.Eventually.of_forall fun u r _ => ?_
    have hd1 : HasDerivAt (fun x => (x - u) / width) (1 / width) r := by
      simpa using ((hasDerivAt_id r).sub_const u).div_const width
    have hd2 : HasDerivAt (iteratedDeriv n kernel) (iteratedDeriv (n + 1) kernel ((r - u) / width))
        ((r - u) / width) := by
      rw [iteratedDeriv_succ]
      exact ((contDiff_iteratedDeriv_kernel n).differentiable (by simp)).differentiableAt.hasDerivAt
    have hd3 := hd2.comp r hd1
    have hd4 := (hd3.div_const (width ^ (n + 1))).mul_const (invEnv H u)
    have hval : (iteratedDeriv (n + 1) kernel ((r - u) / width) * (1 / width)) / width ^ (n + 1) * invEnv H u =
        F' r u := by
      simp only [F']
      have hw : width ≠ 0 := ne_of_gt width_pos
      field_simp [hw]
      ring
    rwa [hval] at hd4
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds r₀ zero_lt_one)
    hF_meas hF_int hF'_meas hbound hbound_int hderiv).2

lemma iteratedDeriv_bPos {H : ℝ → ℝ} (hH : MonotoneOn H (Ici 0))
    (hH1 : ∀ r ≥ 0, 1 ≤ H r) (n : ℕ) :
    iteratedDeriv n (bPos H) =
      fun r => ∫ u, (iteratedDeriv n kernel ((r - u) / width) / width ^ (n + 1)) * invEnv H u := by
  induction n with
  | zero =>
    funext r
    simp [bPos, iteratedDeriv_zero]
  | succ k ih =>
    funext r
    rw [iteratedDeriv_succ, ih]
    exact (hasDerivAt_conv_iteratedDeriv hH hH1 k r).deriv

lemma contDiff_bPos {H : ℝ → ℝ} (hH : MonotoneOn H (Ici 0))
    (hH1 : ∀ r ≥ 0, 1 ≤ H r) : ContDiff ℝ smooth (bPos H) := by
  rw [show smooth = ((⊤ : ℕ∞) : WithTop ℕ∞) from rfl, contDiff_infty]
  intro n
  rw [show ((n : ℕ) : WithTop ℕ∞) = (n : ℕ∞) from rfl, contDiff_iff_iteratedDeriv]
  refine ⟨fun k _ => ?_, fun m _ => ?_⟩
  · rw [iteratedDeriv_bPos hH hH1 k]
    exact continuous_iff_continuousAt.mpr fun r => (hasDerivAt_conv_iteratedDeriv hH hH1 k r).continuousAt
  · intro r
    rw [iteratedDeriv_bPos hH hH1 m]
    exact (hasDerivAt_conv_iteratedDeriv hH hH1 m r).differentiableAt

lemma contDiff_scale {H : ℝ → ℝ} (hH : MonotoneOn H (Ici 0))
    (hH1 : ∀ r ≥ 0, 1 ≤ H r) : ContDiff ℝ smooth (scale H) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  by_cases hr0 : 0 < r
  · have hev : scale H =ᶠ[𝓝 r] bPos H := by
      filter_upwards [isOpen_Ioi.mem_nhds hr0] with s hs
      exact scale_eq_bPos_of_nonneg (le_of_lt hs)
    exact ((contDiff_bPos hH hH1).contDiffAt).congr_of_eventuallyEq hev
  · by_cases hr1 : r < 0
    · have hev : scale H =ᶠ[𝓝 r] (fun s => bPos H (-s)) := by
        filter_upwards [isOpen_Iio.mem_nhds hr1] with s hs
        have hs' : s < 0 := hs
        rw [← scale_even H s, scale_eq_bPos_of_nonneg (by linarith)]
      exact (((contDiff_bPos hH hH1).comp contDiff_neg).contDiffAt).congr_of_eventuallyEq hev
    · have hreq : r = 0 := by linarith
      subst hreq
      have hev : scale H =ᶠ[𝓝 (0 : ℝ)] (fun _ => (H 0)⁻¹) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by linarith [width_pos] : (0 : ℝ) < width / 4)]
          with s hs
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
        exact scale_eq_const_near_zero hs
      exact contDiffAt_const.congr_of_eventuallyEq hev

lemma scale_bounds {H : ℝ → ℝ} (hH : MonotoneOn H (Ici 0))
    (hH1 : ∀ r ≥ 0, 1 ≤ H r) (r : ℝ) :
    0 < scale H r ∧ (H |r|)⁻¹ ≤ scale H r ∧ scale H r ≤ 1 := by
  have hHpos : 0 < H |r| := lt_of_lt_of_le zero_lt_one (hH1 _ (abs_nonneg r))
  have hker_int : Integrable (fun t => kernel (t / width) / width) :=
    (integrable_kernel.comp_div (ne_of_gt width_pos)).div_const width
  have hint_g : Integrable (fun t => kernel (t / width) / width / H (max (|r| - t) 0)) := by
    have hmeas : AEStronglyMeasurable (fun t => kernel (t / width) / width / H (max (|r| - t) 0)) volume := by
      have hc : Continuous (fun t => kernel (t / width) / width) :=
        (contDiff_kernel.continuous.comp (continuous_id.div_const _)).div_const _
      have hm : Measurable (fun t => invEnv H (|r| - t)) :=
        (invEnv_measurable hH).comp (measurable_const.sub measurable_id)
      have heq : (fun t => kernel (t / width) / width / H (max (|r| - t) 0)) =
          (fun t => (kernel (t / width) / width) * invEnv H (|r| - t)) := by
        funext t; simp [invEnv, div_eq_mul_inv]
      rw [heq]
      exact (hc.measurable.mul hm).aestronglyMeasurable
    refine hker_int.mono' hmeas (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (div_nonneg (kernel_nonneg _) (le_of_lt width_pos))
      (le_of_lt (lt_of_lt_of_le zero_lt_one (hH1 _ (le_max_right _ 0)))))]
    rw [div_eq_mul_inv]
    calc kernel (t / width) / width * (H (max (|r| - t) 0))⁻¹
        ≤ kernel (t / width) / width * 1 :=
          mul_le_mul_of_nonneg_left (invEnv_le_one hH1 _) (div_nonneg (kernel_nonneg _) (le_of_lt width_pos))
      _ = kernel (t / width) / width := mul_one _
  have hlo : (H |r|)⁻¹ ≤ scale H r := by
    calc (H |r|)⁻¹ = (H |r|)⁻¹ * 1 := (mul_one _).symm
      _ = (H |r|)⁻¹ * ∫ t, kernel (t / width) / width := by rw [integral_kernel_scaled]
      _ = ∫ t, (H |r|)⁻¹ * (kernel (t / width) / width) := (integral_const_mul _ _).symm
      _ ≤ ∫ t, kernel (t / width) / width / H (max (|r| - t) 0) := by
          refine integral_mono (hker_int.const_mul _) hint_g fun t => ?_
          by_cases ht : t / width ∈ Ioo (1 / 4 : ℝ) (3 / 4)
          · have htpos : 0 < t := by
              have := ht.1
              have : 0 < t / width := lt_trans (by norm_num) this
              exact (div_pos_iff_of_pos_right width_pos).mp this
            have hle : max (|r| - t) 0 ≤ |r| := max_le (by linarith) (abs_nonneg r)
            have hHle : H (max (|r| - t) 0) ≤ H |r| :=
              hH (mem_Ici.mpr (le_max_right _ 0)) (mem_Ici.mpr (abs_nonneg r)) hle
            have hinv : (H |r|)⁻¹ ≤ (H (max (|r| - t) 0))⁻¹ :=
              inv_anti₀ (lt_of_lt_of_le zero_lt_one (hH1 _ (le_max_right _ 0))) hHle
            rw [div_eq_mul_inv (a := kernel (t / width) / width), mul_comm (kernel (t / width) / width)]
            exact mul_le_mul_of_nonneg_right hinv (div_nonneg (kernel_nonneg _) (le_of_lt width_pos))
          · rw [kernel_eq_zero_of_not_mem ht, zero_div, mul_zero, zero_div]
  have hhi : scale H r ≤ 1 := by
    calc scale H r ≤ ∫ t, kernel (t / width) / width := by
          refine integral_mono hint_g hker_int fun t => ?_
          rw [div_eq_mul_inv]
          calc kernel (t / width) / width * (H (max (|r| - t) 0))⁻¹
              ≤ kernel (t / width) / width * 1 :=
                mul_le_mul_of_nonneg_left (invEnv_le_one hH1 _) (div_nonneg (kernel_nonneg _) (le_of_lt width_pos))
            _ = kernel (t / width) / width := mul_one _
      _ = 1 := integral_kernel_scaled
  exact ⟨lt_of_lt_of_le (inv_pos.mpr hHpos) hlo, hlo, hhi⟩

lemma scale_deriv_bounds {H : ℝ → ℝ} (hH : MonotoneOn H (Ici 0))
    (hH1 : ∀ r ≥ 0, 1 ≤ H r) (r : ℝ) :
    |deriv (scale H) r| ≤ 1 / 100 ∧ |deriv (deriv (scale H)) r| ≤ 1 / 100 := by
  have hpos_case : ∀ x : ℝ, 0 < x →
      |deriv (scale H) x| ≤ 1 / 100 ∧ |deriv (deriv (scale H)) x| ≤ 1 / 100 := by
    intro x hx
    have hev : scale H =ᶠ[𝓝 x] bPos H := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with s hs
      exact scale_eq_bPos_of_nonneg (le_of_lt hs)
    have hd1 : deriv (scale H) x = deriv (bPos H) x := hev.deriv_eq
    have hd2 : deriv (deriv (scale H)) x = deriv (deriv (bPos H)) x := by
      have := hev.iteratedDeriv_eq 2
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using this
    rw [hd1, hd2]
    have h1eq : deriv (bPos H) x =
        ∫ u, (deriv kernel ((x - u) / width) / width ^ 2) * invEnv H u := by
      simpa [iteratedDeriv_one] using congrFun (iteratedDeriv_bPos hH hH1 1) x
    have h2eq : deriv (deriv (bPos H)) x =
        ∫ u, (deriv (deriv kernel) ((x - u) / width) / width ^ 3) * invEnv H u := by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using congrFun (iteratedDeriv_bPos hH hH1 2) x
    constructor
    · rw [h1eq]
      have hdom : Integrable (fun u => |deriv kernel ((x - u) / width)| / width ^ 2) := by
        have h1 : Integrable (fun t => |deriv kernel (t / width)| / width ^ 2) :=
          (integrable_abs_deriv_kernel.comp_div (ne_of_gt width_pos)).div_const _
        simpa using h1.comp_sub_left x
      have hint_eq : ∫ u, |deriv kernel ((x - u) / width)| / width ^ 2 =
          (∫ t, |deriv kernel t|) / width := by
        rw [MeasureTheory.integral_sub_left_eq_self (fun t => |deriv kernel (t / width)| / width ^ 2) volume x,
          integral_div, Measure.integral_comp_div (fun t => |deriv kernel t|) width, smul_eq_mul,
          abs_of_pos width_pos]
        have hw : width ≠ 0 := ne_of_gt width_pos
        field_simp [hw]
      have hint_abs : Integrable (fun u => |(deriv kernel ((x - u) / width) / width ^ 2) * invEnv H u|) := by
        have hc : Continuous (fun u => deriv kernel ((x - u) / width) / width ^ 2) :=
          ((contDiff_deriv_smooth contDiff_kernel).continuous.comp
            ((continuous_const.sub continuous_id).div_const _)).div_const _
        refine hdom.mono' (hc.measurable.mul (invEnv_measurable hH)).abs.aestronglyMeasurable
          (Filter.Eventually.of_forall fun u => ?_)
        rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_div, abs_pow, abs_of_pos width_pos,
          abs_of_pos (invEnv_pos hH1 u)]
        exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (pow_nonneg (le_of_lt width_pos) _))
          (invEnv_le_one hH1 u)
      calc |∫ u, (deriv kernel ((x - u) / width) / width ^ 2) * invEnv H u|
          ≤ ∫ u, |(deriv kernel ((x - u) / width) / width ^ 2) * invEnv H u| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ u, |deriv kernel ((x - u) / width)| / width ^ 2 := by
            refine integral_mono hint_abs hdom fun u => ?_
            rw [abs_mul, abs_div, abs_pow, abs_of_pos width_pos, abs_of_pos (invEnv_pos hH1 u)]
            exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (pow_nonneg (le_of_lt width_pos) _))
              (invEnv_le_one hH1 u)
        _ = (∫ t, |deriv kernel t|) / width := hint_eq
        _ ≤ 1 / 100 := deriv_kernel_l1_div_width
    · rw [h2eq]
      have hdom : Integrable (fun u => |deriv (deriv kernel) ((x - u) / width)| / width ^ 3) := by
        have h1 : Integrable (fun t => |deriv (deriv kernel) (t / width)| / width ^ 3) :=
          (integrable_abs_deriv2_kernel.comp_div (ne_of_gt width_pos)).div_const _
        simpa using h1.comp_sub_left x
      have hint_eq : ∫ u, |deriv (deriv kernel) ((x - u) / width)| / width ^ 3 =
          (∫ t, |deriv (deriv kernel) t|) / width ^ 2 := by
        rw [MeasureTheory.integral_sub_left_eq_self
          (fun t => |deriv (deriv kernel) (t / width)| / width ^ 3) volume x,
          integral_div, Measure.integral_comp_div (fun t => |deriv (deriv kernel) t|) width, smul_eq_mul,
          abs_of_pos width_pos]
        have hw : width ≠ 0 := ne_of_gt width_pos
        field_simp [hw]
      have hint_abs : Integrable (fun u => |(deriv (deriv kernel) ((x - u) / width) / width ^ 3) * invEnv H u|) := by
        have hc : Continuous (fun u => deriv (deriv kernel) ((x - u) / width) / width ^ 3) :=
          ((contDiff_deriv_smooth (contDiff_deriv_smooth contDiff_kernel)).continuous.comp
            ((continuous_const.sub continuous_id).div_const _)).div_const _
        refine hdom.mono' (hc.measurable.mul (invEnv_measurable hH)).abs.aestronglyMeasurable
          (Filter.Eventually.of_forall fun u => ?_)
        rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_div, abs_pow, abs_of_pos width_pos,
          abs_of_pos (invEnv_pos hH1 u)]
        exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (pow_nonneg (le_of_lt width_pos) _))
          (invEnv_le_one hH1 u)
      calc |∫ u, (deriv (deriv kernel) ((x - u) / width) / width ^ 3) * invEnv H u|
          ≤ ∫ u, |(deriv (deriv kernel) ((x - u) / width) / width ^ 3) * invEnv H u| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ u, |deriv (deriv kernel) ((x - u) / width)| / width ^ 3 := by
            refine integral_mono hint_abs hdom fun u => ?_
            rw [abs_mul, abs_div, abs_pow, abs_of_pos width_pos, abs_of_pos (invEnv_pos hH1 u)]
            exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (pow_nonneg (le_of_lt width_pos) _))
              (invEnv_le_one hH1 u)
        _ = (∫ t, |deriv (deriv kernel) t|) / width ^ 2 := hint_eq
        _ ≤ 1 / 100 := deriv2_kernel_l1_div_width_sq
  by_cases hr0 : 0 < r
  · exact hpos_case r hr0
  · by_cases hr1 : r < 0
    · have hfun : ∀ s : ℝ, deriv (scale H) s = -deriv (scale H) (-s) := by
        intro s
        have hd := ((contDiff_scale hH hH1).differentiable (by simp)).differentiableAt (x := -s)
        have hcomp : HasDerivAt (fun t => scale H (-t)) (deriv (scale H) (-s) * -1) s :=
          hd.hasDerivAt.comp s (hasDerivAt_neg s)
        have heq : (fun t => scale H (-t)) = scale H := funext (scale_even H)
        rw [heq] at hcomp
        simpa using hcomp.deriv
      have h1 : deriv (scale H) r = -deriv (scale H) (-r) := hfun r
      have h2 : deriv (deriv (scale H)) r = deriv (deriv (scale H)) (-r) := by
        have hcd : ContDiff ℝ smooth (deriv (scale H)) :=
          contDiff_deriv_smooth (contDiff_scale hH hH1)
        have hd := (hcd.differentiable (by simp)).differentiableAt (x := -r)
        have hcomp : HasDerivAt (fun s => -deriv (scale H) (-s))
            (-(deriv (deriv (scale H)) (-r) * -1)) r :=
          (hd.hasDerivAt.comp r (hasDerivAt_neg r)).neg
        have heq : (fun s => -deriv (scale H) (-s)) = deriv (scale H) :=
          funext fun s => (hfun s).symm
        rw [heq] at hcomp
        simpa using hcomp.deriv
      rw [h1, abs_neg, h2]
      exact hpos_case (-r) (by linarith)
    · have hreq : r = 0 := by linarith
      subst hreq
      have hev : scale H =ᶠ[𝓝 (0 : ℝ)] (fun _ => (H 0)⁻¹) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by linarith [width_pos] : (0 : ℝ) < width / 4)]
          with s hs
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
        exact scale_eq_const_near_zero hs
      have hd1 : deriv (scale H) 0 = 0 := by rw [hev.deriv_eq, deriv_const]
      have hd2 : deriv (deriv (scale H)) 0 = 0 := by
        have := hev.iteratedDeriv_eq 2
        simpa [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_const] using this
      rw [hd1, hd2]
      norm_num

lemma integrable_scale {H : ℝ → ℝ} (hH : MonotoneOn H (Ici 0))
    (hH1 : ∀ r ≥ 0, 1 ≤ H r) (hHint : IntegrableOn (fun r => (H r)⁻¹) (Ici 0)) :
    Integrable (scale H) := by
  have hcont : Continuous (scale H) := (contDiff_scale hH hH1).continuous
  have htail : IntegrableOn (scale H) (Ici width) := by
    have hshift : IntegrableOn (fun r => (H (r - width))⁻¹) (Ici width) := by
      rw [← integrable_indicator_iff measurableSet_Ici] at hHint ⊢
      have hcomp := hHint.comp_sub_right width
      refine hcomp.congr (Filter.Eventually.of_forall fun r => ?_)
      by_cases hr : width ≤ r
      · have h0 : 0 ≤ r - width := by linarith
        simp [Set.indicator_of_mem (mem_Ici.mpr hr), Set.indicator_of_mem (mem_Ici.mpr h0)]
      · have h0 : ¬ 0 ≤ r - width := by linarith
        simp [Set.indicator_of_notMem (show r ∉ Ici width from hr),
          Set.indicator_of_notMem (show r - width ∉ Ici 0 from h0)]
    refine hshift.mono' hcont.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ici fun r hr => ?_)
    have hbpos : 0 < scale H r := (scale_bounds hH hH1 r).1
    rw [Real.norm_eq_abs, abs_of_pos hbpos]
    unfold scale
    rw [abs_of_nonneg (le_trans (le_of_lt width_pos) hr)]
    have hker_int : Integrable (fun t => kernel (t / width) / width) :=
      (integrable_kernel.comp_div (ne_of_gt width_pos)).div_const width
    have hint_g : Integrable (fun t => kernel (t / width) / width / H (max (r - t) 0)) := by
      have hmeas : AEStronglyMeasurable (fun t => kernel (t / width) / width / H (max (r - t) 0)) volume := by
        have hc : Continuous (fun t => kernel (t / width) / width) :=
          (contDiff_kernel.continuous.comp (continuous_id.div_const _)).div_const _
        have hm : Measurable (fun t => invEnv H (r - t)) :=
          (invEnv_measurable hH).comp (measurable_const.sub measurable_id)
        have heq : (fun t => kernel (t / width) / width / H (max (r - t) 0)) =
            (fun t => (kernel (t / width) / width) * invEnv H (r - t)) := by
          funext t; simp [invEnv, div_eq_mul_inv]
        rw [heq]
        exact (hc.measurable.mul hm).aestronglyMeasurable
      refine hker_int.mono' hmeas (Filter.Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (div_nonneg (kernel_nonneg _) (le_of_lt width_pos))
        (le_of_lt (lt_of_lt_of_le zero_lt_one (hH1 _ (le_max_right _ 0))))), div_eq_mul_inv]
      exact mul_le_of_le_one_right (div_nonneg (kernel_nonneg _) (le_of_lt width_pos)) (invEnv_le_one hH1 _)
    calc ∫ t, kernel (t / width) / width / H (max (r - t) 0)
        ≤ ∫ t, (H (r - width))⁻¹ * (kernel (t / width) / width) := by
          refine integral_mono hint_g (hker_int.const_mul _) fun t => ?_
          by_cases ht : t / width ∈ Ioo (1 / 4 : ℝ) (3 / 4)
          · have ht_le : t ≤ width := by
              have := ht.2
              have : t < 3 * width / 4 := by
                rw [div_lt_div_iff₀ width_pos (by norm_num : (0 : ℝ) < 4)] at this
                linarith
              linarith [width_pos]
            have hle : r - width ≤ max (r - t) 0 := le_trans (by linarith) (le_max_left _ _)
            have hHle : H (r - width) ≤ H (max (r - t) 0) :=
              hH (mem_Ici.mpr (by simp only [mem_Ici] at hr; linarith)) (mem_Ici.mpr (le_max_right _ 0)) hle
            have hinv : (H (max (r - t) 0))⁻¹ ≤ (H (r - width))⁻¹ :=
              inv_anti₀ (lt_of_lt_of_le zero_lt_one (hH1 _ (by simp only [mem_Ici] at hr; linarith))) hHle
            rw [div_eq_mul_inv (a := kernel (t / width) / width), mul_comm (kernel (t / width) / width)]
            exact mul_le_mul_of_nonneg_right hinv (div_nonneg (kernel_nonneg _) (le_of_lt width_pos))
          · rw [kernel_eq_zero_of_not_mem ht, zero_div, zero_div, mul_zero]
      _ = (H (r - width))⁻¹ * ∫ t, kernel (t / width) / width := integral_const_mul _ _
      _ = (H (r - width))⁻¹ := by rw [integral_kernel_scaled, mul_one]
  have hnonneg_part : IntegrableOn (scale H) (Ici 0) := by
    have hmid : IntegrableOn (scale H) (Icc 0 width) := hcont.integrableOn_Icc
    have hunion : Ici (0 : ℝ) = Icc 0 width ∪ Ici width := by
      ext r; simp only [mem_Ici, mem_union, mem_Icc]
      constructor
      · intro hr; by_cases h : r ≤ width
        · exact Or.inl ⟨hr, h⟩
        · exact Or.inr (le_of_not_ge h)
      · rintro (⟨hr, _⟩ | hr)
        · exact hr
        · exact le_trans (le_of_lt width_pos) hr
    rw [hunion]
    exact hmid.union htail
  have hneg_part : IntegrableOn (scale H) (Iic 0) := by
    rw [← integrable_indicator_iff measurableSet_Iic]
    rw [← integrable_indicator_iff measurableSet_Ici] at hnonneg_part
    have hcomp := hnonneg_part.comp_neg
    refine hcomp.congr (Filter.Eventually.of_forall fun r => ?_)
    by_cases hr : r ≤ 0
    · have h0 : 0 ≤ -r := by linarith
      simp [Set.indicator_of_mem (mem_Iic.mpr hr), Set.indicator_of_mem (mem_Ici.mpr h0), scale_even]
    · have h0 : ¬ 0 ≤ -r := by linarith
      simp [Set.indicator_of_notMem (show r ∉ Iic 0 from hr),
        Set.indicator_of_notMem (show -r ∉ Ici 0 from h0)]
  rw [← integrableOn_univ]
  have huniv : (univ : Set ℝ) = Iic 0 ∪ Ici 0 := by
    ext r; simp [le_total]
  rw [huniv]
  exact hneg_part.union hnonneg_part

-- ============================================================
-- Part 3: phase, radius a, height a, gaussianCurvature, surface
-- ============================================================

lemma hasDerivAt_phase {b : ℝ → ℝ} (hb_cont : Continuous b) (hb_pos : ∀ r, 0 < b r) (r : ℝ) :
    HasDerivAt (phase b) (b r)⁻¹ r := by
  unfold phase
  exact intervalIntegral.integral_hasDerivAt_right
    ((hb_cont.inv₀ (fun x => ne_of_gt (hb_pos x))).intervalIntegrable 0 r)
    ((hb_cont.inv₀ (fun x => ne_of_gt (hb_pos x))).stronglyMeasurableAtFilter volume (𝓝 r))
    ((hb_cont.inv₀ (fun x => ne_of_gt (hb_pos x))).continuousAt)

lemma contDiff_phase {b : ℝ → ℝ} (hb_cd : ContDiff ℝ smooth b) (hb_pos : ∀ r, 0 < b r) :
    ContDiff ℝ smooth (phase b) :=
  contDiff_smooth_of_hasDerivAt (hasDerivAt_phase hb_cd.continuous hb_pos)
    (hb_cd.inv fun r => ne_of_gt (hb_pos r))

lemma contDiff_radius {b : ℝ → ℝ} (hb_cd : ContDiff ℝ smooth b) (hb_pos : ∀ r, 0 < b r) :
    ContDiff ℝ smooth (radius b) := by
  unfold radius
  exact hb_cd.mul (contDiff_const.add (contDiff_const.mul
    (Real.contDiff_sin.comp (contDiff_phase hb_cd hb_pos))))

lemma radius_bounds {b : ℝ → ℝ} (hb_pos : ∀ r, 0 < b r) (r : ℝ) :
    (7 / 4 : ℝ) * b r ≤ radius b r ∧ radius b r ≤ (9 / 4 : ℝ) * b r := by
  unfold radius
  have hs1 : -1 ≤ Real.sin (phase b r) := Real.neg_one_le_sin _
  have hs2 : Real.sin (phase b r) ≤ 1 := Real.sin_le_one _
  have hbp := hb_pos r
  constructor <;> nlinarith

lemma radius_deriv_formula {b : ℝ → ℝ} (hb_cd : ContDiff ℝ smooth b) (hb_pos : ∀ r, 0 < b r) (r : ℝ) :
    deriv (radius b) r =
      deriv b r * (2 + (1 / 4 : ℝ) * Real.sin (phase b r)) +
        (1 / 4 : ℝ) * Real.cos (phase b r) := by
  have hd_b : HasDerivAt b (deriv b r) r :=
    (hb_cd.differentiable (by simp)).differentiableAt.hasDerivAt
  have hd_ph : HasDerivAt (phase b) (b r)⁻¹ r :=
    hasDerivAt_phase hb_cd.continuous hb_pos r
  have hd_sin : HasDerivAt (fun x => 2 + (1 / 4 : ℝ) * Real.sin (phase b x))
      ((1 / 4 : ℝ) * (Real.cos (phase b r) * (b r)⁻¹)) r := by
    have := (Real.hasDerivAt_sin (phase b r)).comp r hd_ph
    simpa [mul_assoc] using (this.const_mul (1 / 4 : ℝ)).const_add 2
  have hd : HasDerivAt (radius b)
      (deriv b r * (2 + (1 / 4 : ℝ) * Real.sin (phase b r)) +
        b r * ((1 / 4 : ℝ) * (Real.cos (phase b r) * (b r)⁻¹))) r :=
    hd_b.mul hd_sin
  rw [hd.deriv]
  have hbr : b r ≠ 0 := ne_of_gt (hb_pos r)
  field_simp [hbr]

lemma radius_deriv2_formula {b : ℝ → ℝ} (hb_cd : ContDiff ℝ smooth b) (hb_pos : ∀ r, 0 < b r) (r : ℝ) :
    deriv (deriv (radius b)) r =
      deriv (deriv b) r * (2 + (1 / 4 : ℝ) * Real.sin (phase b r)) +
        (1 / 4 : ℝ) * (deriv b r / b r) * Real.cos (phase b r) -
        (1 / 4 : ℝ) * Real.sin (phase b r) / b r := by
  have heq : deriv (radius b) = fun x =>
      deriv b x * (2 + (1 / 4 : ℝ) * Real.sin (phase b x)) +
        (1 / 4 : ℝ) * Real.cos (phase b x) :=
    funext (radius_deriv_formula hb_cd hb_pos)
  rw [heq]
  have hdb_cd : ContDiff ℝ smooth (deriv b) := contDiff_deriv_smooth hb_cd
  have hd_db : HasDerivAt (deriv b) (deriv (deriv b) r) r :=
    (hdb_cd.differentiable (by simp)).differentiableAt.hasDerivAt
  have hd_ph : HasDerivAt (phase b) (b r)⁻¹ r :=
    hasDerivAt_phase hb_cd.continuous hb_pos r
  have hd_sin : HasDerivAt (fun x => 2 + (1 / 4 : ℝ) * Real.sin (phase b x))
      ((1 / 4 : ℝ) * (Real.cos (phase b r) * (b r)⁻¹)) r := by
    have := (Real.hasDerivAt_sin (phase b r)).comp r hd_ph
    simpa [mul_assoc] using (this.const_mul (1 / 4 : ℝ)).const_add 2
  have hd_cos : HasDerivAt (fun x => (1 / 4 : ℝ) * Real.cos (phase b x))
      ((1 / 4 : ℝ) * (-Real.sin (phase b r) * (b r)⁻¹)) r := by
    have := (Real.hasDerivAt_cos (phase b r)).comp r hd_ph
    simpa [mul_assoc] using this.const_mul (1 / 4 : ℝ)
  have hd : HasDerivAt (fun x => deriv b x * (2 + (1 / 4 : ℝ) * Real.sin (phase b x)) +
        (1 / 4 : ℝ) * Real.cos (phase b x))
      (deriv (deriv b) r * (2 + (1 / 4 : ℝ) * Real.sin (phase b r)) +
        deriv b r * ((1 / 4 : ℝ) * (Real.cos (phase b r) * (b r)⁻¹)) +
        (1 / 4 : ℝ) * (-Real.sin (phase b r) * (b r)⁻¹)) r :=
    (hd_db.mul hd_sin).add hd_cos
  rw [hd.deriv]
  have hbr : b r ≠ 0 := ne_of_gt (hb_pos r)
  field_simp [hbr]
  ring

lemma radius_deriv_abs_lt_half {b : ℝ → ℝ} (hb_cd : ContDiff ℝ smooth b)
    (hb_pos : ∀ r, 0 < b r) (hb_d1 : ∀ r, |deriv b r| ≤ 1 / 100) (r : ℝ) :
    |deriv (radius b) r| < 1 / 2 := by
  rw [radius_deriv_formula hb_cd hb_pos r]
  have h1 : |2 + (1 / 4 : ℝ) * Real.sin (phase b r)| ≤ 9 / 4 := by
    rw [abs_le]
    have := Real.neg_one_le_sin (phase b r)
    have := Real.sin_le_one (phase b r)
    constructor <;> linarith
  have h2 : |Real.cos (phase b r)| ≤ 1 := Real.abs_cos_le_one _
  have h3 := hb_d1 r
  calc |deriv b r * (2 + (1 / 4 : ℝ) * Real.sin (phase b r)) + (1 / 4 : ℝ) * Real.cos (phase b r)|
      ≤ |deriv b r * (2 + (1 / 4 : ℝ) * Real.sin (phase b r))| + |(1 / 4 : ℝ) * Real.cos (phase b r)| :=
        abs_add_le _ _
    _ = |deriv b r| * |2 + (1 / 4 : ℝ) * Real.sin (phase b r)| + (1 / 4 : ℝ) * |Real.cos (phase b r)| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    _ ≤ (1 / 100) * (9 / 4) + (1 / 4) * 1 := by
        gcongr
    _ < 1 / 2 := by norm_num

lemma hasDerivAt_height {a : ℝ → ℝ} (ha_cd : ContDiff ℝ smooth a) (r : ℝ) :
    HasDerivAt (height a) (Real.sqrt (1 - (deriv a r) ^ 2)) r := by
  unfold height
  have hc : Continuous (fun t => Real.sqrt (1 - (deriv a t) ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub
      (((contDiff_deriv_smooth ha_cd).continuous).pow 2))
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 r) (hc.stronglyMeasurableAtFilter volume (𝓝 r)) hc.continuousAt

lemma contDiff_height {a : ℝ → ℝ} (ha_cd : ContDiff ℝ smooth a)
    (ha_d1 : ∀ r, |deriv a r| < 1 / 2) : ContDiff ℝ smooth (height a) := by
  refine contDiff_smooth_of_hasDerivAt (hasDerivAt_height ha_cd) ?_
  have hinner : ContDiff ℝ smooth (fun r => 1 - (deriv a r) ^ 2) :=
    contDiff_const.sub ((contDiff_deriv_smooth ha_cd).pow 2)
  refine hinner.sqrt fun r => ?_
  have h := ha_d1 r
  have hsq : (deriv a r) ^ 2 < 1 / 4 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (deriv a r)]
  linarith

lemma height_pythagoras {a : ℝ → ℝ} (ha_cd : ContDiff ℝ smooth a)
    (ha_d1 : ∀ r, |deriv a r| < 1 / 2) (r : ℝ) :
    (deriv a r) ^ 2 + (deriv (height a) r) ^ 2 = 1 := by
  rw [(hasDerivAt_height ha_cd r).deriv]
  have h := ha_d1 r
  have hsq : (deriv a r) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (deriv a r)]
  rw [Real.sq_sqrt (by linarith)]
  ring

lemma gaussianCurvature_bound {H : ℝ → ℝ} (hH : MonotoneOn H (Ici 0))
    (hH1 : ∀ r ≥ 0, 1 ≤ H r) (r : ℝ) :
    |gaussianCurvature (radius (scale H)) r| ≤ (H |r|) ^ 2 := by
  set b := scale H
  have hb_cd : ContDiff ℝ smooth b := contDiff_scale hH hH1
  have hb_pos : ∀ x, 0 < b x := fun x => (scale_bounds hH hH1 x).1
  have hb_le1 : b r ≤ 1 := (scale_bounds hH hH1 r).2.2
  have hb_lo : (H |r|)⁻¹ ≤ b r := (scale_bounds hH hH1 r).2.1
  have hdb1 : |deriv b r| ≤ 1 / 100 := (scale_deriv_bounds hH hH1 r).1
  have hdb2 : |deriv (deriv b) r| ≤ 1 / 100 := (scale_deriv_bounds hH hH1 r).2
  have har_lo : (7 / 4 : ℝ) * b r ≤ radius b r := (radius_bounds hb_pos r).1
  have har_pos : 0 < radius b r := lt_of_lt_of_le (by linarith [hb_pos r]) har_lo
  unfold gaussianCurvature
  rw [abs_div, abs_neg, abs_of_pos har_pos, radius_deriv2_formula hb_cd hb_pos r]
  have hs1 : |2 + (1 / 4 : ℝ) * Real.sin (phase b r)| ≤ 9 / 4 := by
    rw [abs_le]
    have := Real.neg_one_le_sin (phase b r)
    have := Real.sin_le_one (phase b r)
    constructor <;> linarith
  have hsin : |Real.sin (phase b r)| ≤ 1 := Real.abs_sin_le_one _
  have hcos : |Real.cos (phase b r)| ≤ 1 := Real.abs_cos_le_one _
  have hbr : 0 < b r := hb_pos r
  have hnum : |deriv (deriv b) r * (2 + (1 / 4 : ℝ) * Real.sin (phase b r)) +
      (1 / 4 : ℝ) * (deriv b r / b r) * Real.cos (phase b r) -
      (1 / 4 : ℝ) * Real.sin (phase b r) / b r| ≤ (7 / 4 : ℝ) / b r := by
    have htri1 : |deriv (deriv b) r * (2 + (1 / 4 : ℝ) * Real.sin (phase b r))| ≤ (9 / 400 : ℝ) := by
      rw [abs_mul]
      calc |deriv (deriv b) r| * |2 + (1 / 4 : ℝ) * Real.sin (phase b r)|
          ≤ (1 / 100) * (9 / 4) := by gcongr
        _ = 9 / 400 := by norm_num
    have htri2 : |(1 / 4 : ℝ) * (deriv b r / b r) * Real.cos (phase b r)| ≤ (1 / 400 : ℝ) / b r := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_div, abs_of_pos hbr]
      calc (1 / 4 : ℝ) * (|deriv b r| / b r) * |Real.cos (phase b r)|
          ≤ (1 / 4 : ℝ) * ((1 / 100) / b r) * 1 := by gcongr
        _ = (1 / 400 : ℝ) / b r := by ring
    have htri3 : |(1 / 4 : ℝ) * Real.sin (phase b r) / b r| ≤ (1 / 4 : ℝ) / b r := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_pos hbr]
      calc (1 / 4 : ℝ) * |Real.sin (phase b r)| / b r
          ≤ (1 / 4 : ℝ) * 1 / b r := by gcongr
        _ = (1 / 4 : ℝ) / b r := by ring
    have h9 : (9 / 400 : ℝ) ≤ (9 / 400 : ℝ) / b r := by
      rw [le_div_iff₀ hbr]
      nlinarith
    have hsum := abs_sub (deriv (deriv b) r * (2 + (1 / 4 : ℝ) * Real.sin (phase b r)) +
        (1 / 4 : ℝ) * (deriv b r / b r) * Real.cos (phase b r))
      ((1 / 4 : ℝ) * Real.sin (phase b r) / b r)
    have hsum2 := abs_add_le (deriv (deriv b) r * (2 + (1 / 4 : ℝ) * Real.sin (phase b r)))
      ((1 / 4 : ℝ) * (deriv b r / b r) * Real.cos (phase b r))
    have hcomb : (9 / 400 : ℝ) / b r + (1 / 400 : ℝ) / b r + (1 / 4 : ℝ) / b r ≤ (7 / 4 : ℝ) / b r := by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hbr)
    linarith
  have h1 : |deriv (deriv b) r * (2 + (1 / 4 : ℝ) * Real.sin (phase b r)) +
      (1 / 4 : ℝ) * (deriv b r / b r) * Real.cos (phase b r) -
      (1 / 4 : ℝ) * Real.sin (phase b r) / b r| / radius b r ≤ 1 / (b r) ^ 2 := by
    calc _ ≤ ((7 / 4 : ℝ) / b r) / ((7 / 4 : ℝ) * b r) :=
          div_le_div₀ (by positivity) hnum (by positivity) har_lo
      _ = 1 / (b r) ^ 2 := by
          have hbne : b r ≠ 0 := ne_of_gt hbr
          field_simp [hbne]
  have h2 : 1 / (b r) ^ 2 ≤ (H |r|) ^ 2 := by
    have hHpos : 0 < H |r| := lt_of_lt_of_le zero_lt_one (hH1 _ (abs_nonneg r))
    have hinv : (b r)⁻¹ ≤ H |r| := by
      rw [inv_le_comm₀ hbr hHpos]
      exact hb_lo
    rw [one_div, ← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt hbr)) hinv 2
  exact le_trans h1 h2

lemma integrable_radius {b : ℝ → ℝ} (hb_cd : ContDiff ℝ smooth b)
    (hb_pos : ∀ r, 0 < b r) (hb_int : Integrable b) : Integrable (radius b) := by
  refine (hb_int.const_mul (9 / 4 : ℝ)).mono' (contDiff_radius hb_cd hb_pos).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun r => ?_)
  have hr := radius_bounds hb_pos r
  rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le (by linarith [hb_pos r]) hr.1)]
  exact hr.2

lemma isClosedEmbedding_surface {a : ℝ → ℝ} (ha_cd : ContDiff ℝ smooth a)
    (ha_pos : ∀ r, 0 < a r) (ha_d1 : ∀ r, |deriv a r| < 1 / 2) :
    Topology.IsClosedEmbedding (surface a) := by
  have hh_cont : Continuous (height a) := (contDiff_height ha_cd ha_d1).continuous
  have ha_cont : Continuous a := ha_cd.continuous
  have hsurf_cont : Continuous (surface a) := by
    unfold surface
    exact (ha_cont.comp continuous_fst |>.mul (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).prodMk
      ((ha_cont.comp continuous_fst |>.mul (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).prodMk
        (hh_cont.comp continuous_fst))
  have hhd_ge : ∀ r : ℝ, (1 / 2 : ℝ) ≤ deriv (height a) r := by
    intro r
    rw [(hasDerivAt_height ha_cd r).deriv]
    have h := ha_d1 r
    have hsq : (deriv a r) ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (deriv a r)]
    have : (1 / 2 : ℝ) ^ 2 ≤ 1 - (deriv a r) ^ 2 := by linarith
    exact Real.le_sqrt_of_sq_le this
  have hgrowth : ∀ x y : ℝ, x ≤ y → (y - x) / 2 ≤ height a y - height a x := by
    intro x y hxy
    have hmono : Monotone (fun s => height a s - s / 2) :=
      monotone_of_deriv_nonneg
        (fun t => ((hasDerivAt_height ha_cd t).sub ((hasDerivAt_id t).div_const 2)).differentiableAt)
        fun t => by
          have hd' : HasDerivAt (fun s => height a s - s / 2)
              (Real.sqrt (1 - (deriv a t) ^ 2) - 1 / 2) t :=
            (hasDerivAt_height ha_cd t).sub ((hasDerivAt_id t).div_const 2)
          rw [hd'.deriv, ← (hasDerivAt_height ha_cd t).deriv]
          linarith [hhd_ge t]
    have := hmono hxy
    linarith
  have hh_strict : StrictMono (height a) := fun x y hxy => by
    have := hgrowth x y (le_of_lt hxy)
    linarith
  have hsurf_inj : Function.Injective (surface a) := by
    intro ⟨r₁, ⟨⟨x₁, y₁⟩, h₁⟩⟩ ⟨r₂, ⟨⟨x₂, y₂⟩, h₂⟩⟩ heq
    simp only [surface, Prod.mk.injEq] at heq
    have hr : r₁ = r₂ := hh_strict.injective heq.2.2
    subst hr
    have hane : a r₁ ≠ 0 := ne_of_gt (ha_pos r₁)
    have hx : x₁ = x₂ := mul_left_cancel₀ hane heq.1
    have hy : y₁ = y₂ := mul_left_cancel₀ hane heq.2.1
    subst hx; subst hy; rfl
  have hclosed : IsClosedMap (surface a) := by
    intro F hF
    rw [isClosed_iff_frequently]
    intro p hp
    rw [← mem_closure_iff_frequently, mem_closure_iff_seq_limit] at hp
    obtain ⟨y, hyF, hy_lim⟩ := hp
    choose q hqF hqy using hyF
    have h3_lim : Tendsto (fun n => height a (q n).1) atTop (𝓝 p.2.2) := by
      have := (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hy_lim
      refine this.congr fun n => ?_
      simp [← hqy n, surface]
    have hev : ∀ᶠ n in atTop, |height a (q n).1 - p.2.2| < 1 :=
      (tendsto_iff_norm_sub_tendsto_zero.mp h3_lim).eventually (gt_mem_nhds zero_lt_one)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    let R : ℝ := 2 * (|p.2.2| + 1 + |height a 0|) + 1
    have hq_bdd : ∀ n ≥ N, (q n).1 ∈ Icc (-R) R := by
      intro n hn
      have h1 : |height a (q n).1 - p.2.2| < 1 := hN n hn
      have h2 : |height a (q n).1 - height a 0| ≤ |p.2.2| + 1 + |height a 0| := by
        have := abs_le.mp (le_of_lt h1)
        have := le_abs_self p.2.2
        have := neg_le_abs p.2.2
        have := le_abs_self (height a 0)
        have := neg_le_abs (height a 0)
        rw [abs_le]; constructor <;> linarith
      have h3 : |(q n).1| / 2 ≤ |height a (q n).1 - height a 0| := by
        by_cases hsign : 0 ≤ (q n).1
        · rw [abs_of_nonneg hsign]
          have hg := hgrowth 0 (q n).1 hsign
          rw [abs_of_nonneg (by linarith)]
          linarith
        · have hneg : (q n).1 ≤ 0 := le_of_not_ge hsign
          rw [abs_of_nonpos hneg]
          have hg := hgrowth (q n).1 0 hneg
          rw [abs_of_nonpos (by linarith)]
          linarith
      have h4 : |(q n).1| ≤ R := by linarith
      exact abs_le.mp h4
    have hcomp_S1 : IsCompact (univ : Set UnitCircle) := by
      have hcl : IsClosed {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 = 1} :=
        isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
      have hbd : Bornology.IsBounded {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 = 1} := by
        rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
        refine ⟨1, fun q hq => ?_⟩
        simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff,
          Real.norm_eq_abs]
        have hq' : q.1 ^ 2 + q.2 ^ 2 = 1 := hq
        constructor <;> nlinarith [sq_abs q.1, sq_abs q.2, sq_nonneg q.1, sq_nonneg q.2]
      have hkc : IsCompact {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 = 1} :=
        Metric.isCompact_of_isClosed_isBounded hcl hbd
      exact isCompact_univ_iff.mpr (isCompact_iff_compactSpace.mp hkc)
    have hcomp : IsCompact (Icc (-R) R ×ˢ (univ : Set UnitCircle)) :=
      isCompact_Icc.prod hcomp_S1
    have hmem : ∀ n, q (n + N) ∈ Icc (-R) R ×ˢ (univ : Set UnitCircle) :=
      fun n => ⟨hq_bdd (n + N) (Nat.le_add_left N n), trivial⟩
    obtain ⟨q₀, _, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hmem
    have hq0_mem : q₀ ∈ F := hF.mem_of_tendsto hφ_lim (Filter.Eventually.of_forall fun n => hqF (φ n + N))
    have hsurf_lim : Tendsto (fun n => surface a (q (φ n + N))) atTop (𝓝 (surface a q₀)) :=
      hsurf_cont.continuousAt.tendsto.comp hφ_lim
    have hsurf_lim' : Tendsto (fun n => surface a (q (φ n + N))) atTop (𝓝 p) := by
      have hshift : Tendsto (fun n => φ n + N) atTop atTop :=
        Filter.tendsto_atTop.mpr fun b =>
          (Filter.tendsto_atTop.mp hφ_mono.tendsto_atTop b).mono fun n hn => le_trans hn (Nat.le_add_right _ _)
      exact (hy_lim.comp hshift).congr fun n => (hqy (φ n + N)).symm
    have hp_eq : surface a q₀ = p := tendsto_nhds_unique hsurf_lim hsurf_lim'
    exact ⟨q₀, hq0_mem, hp_eq⟩
  exact Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hsurf_cont hsurf_inj hclosed

-- ============================================================
-- Part 4: 1D L1 Sobolev bound & Conjunct #9 (L^p energy lower bound)
-- ============================================================

lemma l1_sobolev_bound {b : ℝ → ℝ} (hb_cd : ContDiff ℝ smooth b)
    (hb_pos : ∀ r, 0 < b r) (hb_d1 : ∀ r, |deriv b r| ≤ 1 / 100)
    {w : ℝ → ℝ} (hw_cd : ContDiff ℝ smooth w) {R : ℝ} (hR : 0 ≤ R)
    (hw_supp : ∀ r, R < |r| → w r = 0) :
    ∫ r, |deriv w r| ≤
      16 * (∫ r, |deriv (radius b) r| * |deriv w r|) +
      2 * (∫ r, radius b r * |deriv (deriv w) r|) := by
  set a := radius b
  set M : ℝ := R + 1
  have hM : 0 < M := by linarith
  have hw'_supp : ∀ r, R < |r| → deriv w r = 0 := by
    intro r hr
    have hev : w =ᶠ[𝓝 r] (fun _ => (0 : ℝ)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hr] with s hs
      exact hw_supp s hs
    rw [hev.deriv_eq, deriv_const]
  have hw''_supp : ∀ r, R < |r| → deriv (deriv w) r = 0 := by
    intro r hr
    have hev : deriv w =ᶠ[𝓝 r] (fun _ => (0 : ℝ)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hr] with s hs
      exact hw'_supp s hs
    rw [hev.deriv_eq, deriv_const]
  have hψ_cd : ContDiff ℝ smooth (fun r => Real.sin (phase b r) * Real.cos (phase b r)) :=
    (Real.contDiff_sin.comp (contDiff_phase hb_cd hb_pos)).mul
      (Real.contDiff_cos.comp (contDiff_phase hb_cd hb_pos))
  set ψ : ℝ → ℝ := fun r => Real.sin (phase b r) * Real.cos (phase b r)
  have hψ_deriv : ∀ r, HasDerivAt ψ ((2 * (Real.cos (phase b r)) ^ 2 - 1) / b r) r := by
    intro r
    have hph := hasDerivAt_phase hb_cd.continuous hb_pos r
    have h1 : HasDerivAt (fun x => Real.sin (phase b x)) (Real.cos (phase b r) * (b r)⁻¹) r :=
      (Real.hasDerivAt_sin (phase b r)).comp r hph
    have h2 : HasDerivAt (fun x => Real.cos (phase b x)) (-Real.sin (phase b r) * (b r)⁻¹) r :=
      (Real.hasDerivAt_cos (phase b r)).comp r hph
    have hmul : HasDerivAt ψ
        (Real.cos (phase b r) * (b r)⁻¹ * Real.cos (phase b r) +
          Real.sin (phase b r) * (-Real.sin (phase b r) * (b r)⁻¹)) r := h1.mul h2
    have heq : Real.cos (phase b r) * (b r)⁻¹ * Real.cos (phase b r) +
        Real.sin (phase b r) * (-Real.sin (phase b r) * (b r)⁻¹) =
        (2 * (Real.cos (phase b r)) ^ 2 - 1) / b r := by
      have hpy := Real.sin_sq_add_cos_sq (phase b r)
      have hbr : b r ≠ 0 := ne_of_gt (hb_pos r)
      field_simp [hbr]
      nlinarith
    rwa [heq] at hmul
  have hψ_abs : ∀ r, |ψ r| ≤ 1 / 2 := by
    intro r
    have h1 : |2 * (Real.sin (phase b r) * Real.cos (phase b r))| ≤ 1 := by
      rw [← mul_assoc, ← Real.sin_two_mul]
      exact Real.abs_sin_le_one _
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    linarith
  have hpointwise : ∀ r, (82 / 100 : ℝ) ≤ 8 * |deriv a r| - b r * deriv ψ r := by
    intro r
    have hcos_eq : (1 / 4 : ℝ) * Real.cos (phase b r) =
        deriv a r - deriv b r * (2 + (1 / 4 : ℝ) * Real.sin (phase b r)) := by
      have := radius_deriv_formula hb_cd hb_pos r
      linarith
    have h1 : |2 + (1 / 4 : ℝ) * Real.sin (phase b r)| ≤ 9 / 4 := by
      rw [abs_le]
      have := Real.neg_one_le_sin (phase b r)
      have := Real.sin_le_one (phase b r)
      constructor <;> linarith
    have hcos_le : (1 / 4 : ℝ) * |Real.cos (phase b r)| ≤ |deriv a r| + 9 / 400 := by
      have hsub := abs_sub (deriv a r) (deriv b r * (2 + (1 / 4 : ℝ) * Real.sin (phase b r)))
      have hmul : |deriv b r * (2 + (1 / 4 : ℝ) * Real.sin (phase b r))| ≤ 9 / 400 := by
        rw [abs_mul]
        calc |deriv b r| * |2 + (1 / 4 : ℝ) * Real.sin (phase b r)|
            ≤ (1 / 100) * (9 / 4) := by gcongr; exact hb_d1 r
          _ = 9 / 400 := by norm_num
      have hlhs : |(1 / 4 : ℝ) * Real.cos (phase b r)| = (1 / 4 : ℝ) * |Real.cos (phase b r)| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      rw [← hlhs, hcos_eq]
      linarith
    have hcos_sq : (Real.cos (phase b r)) ^ 2 ≤ |Real.cos (phase b r)| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (Real.cos (phase b r)), Real.abs_cos_le_one (phase b r)]
    have hψd : b r * deriv ψ r = 2 * (Real.cos (phase b r)) ^ 2 - 1 := by
      rw [(hψ_deriv r).deriv]
      have hbr : b r ≠ 0 := ne_of_gt (hb_pos r)
      field_simp [hbr]
    linarith
  -- Convert full-line integrals to interval integrals over [-M, M]
  have hint_eq : ∀ f : ℝ → ℝ, Continuous f → (∀ r, R < |r| → f r = 0) →
      (∫ r, f r) = ∫ r in (-M)..M, f r := by
    intro f hf hsupp
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hsub : Function.support f ⊆ Ioc (-M) M := by
      intro r hr
      by_contra hnot
      have hgt : R < |r| := by
        simp only [mem_Ioc, not_and_or, not_lt, not_le] at hnot
        rcases hnot with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact hr (hsupp r hgt)
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro r hr
    by_contra hne
    exact hr (hsub hne)
  have hw'_cont : Continuous (deriv w) := (contDiff_deriv_smooth hw_cd).continuous
  have hw''_cont : Continuous (deriv (deriv w)) := (contDiff_deriv_smooth (contDiff_deriv_smooth hw_cd)).continuous
  have ha_cont : Continuous a := (contDiff_radius hb_cd hb_pos).continuous
  have ha'_cont : Continuous (deriv a) := (contDiff_deriv_smooth (contDiff_radius hb_cd hb_pos)).continuous
  rw [hint_eq (fun r => |deriv w r|) hw'_cont.abs (fun r hr => by simp [hw'_supp r hr]),
    hint_eq (fun r => |deriv a r| * |deriv w r|) (ha'_cont.abs.mul hw'_cont.abs)
      (fun r hr => by simp [hw'_supp r hr]),
    hint_eq (fun r => a r * |deriv (deriv w) r|) (ha_cont.mul hw''_cont.abs)
      (fun r hr => by simp [hw''_supp r hr])]
  -- Prove via δ → 0+ using le_of_forall_pos_le_add!
  suffices hhalf : (1 / 2 : ℝ) * (∫ r in (-M)..M, |deriv w r|) ≤
      8 * (∫ r in (-M)..M, |deriv a r| * |deriv w r|) +
      (∫ r in (-M)..M, a r * |deriv (deriv w) r|) by linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ : ℝ := ε / (2 * M)
  have hδ : 0 < δ := div_pos hε (by linarith)
  let g : ℝ → ℝ := fun r => Real.sqrt ((deriv w r) ^ 2 + δ ^ 2) - δ
  have hg_nonneg : ∀ r, 0 ≤ g r := fun r => by
    dsimp only [g]
    have : δ ≤ Real.sqrt ((deriv w r) ^ 2 + δ ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    linarith
  have hg_le : ∀ r, g r ≤ |deriv w r| := fun r => by
    dsimp only [g]
    have hsq : (deriv w r) ^ 2 + δ ^ 2 ≤ (|deriv w r| + δ) ^ 2 := by
      rw [add_sq, sq_abs]
      nlinarith [abs_nonneg (deriv w r)]
    have hrt : Real.sqrt ((deriv w r) ^ 2 + δ ^ 2) ≤ |deriv w r| + δ :=
      Real.sqrt_le_iff.mpr ⟨by linarith [abs_nonneg (deriv w r)], hsq⟩
    linarith
  have hg_ge : ∀ r, |deriv w r| - δ ≤ g r := fun r => by
    dsimp only [g]
    have hsq : |deriv w r| ^ 2 ≤ (deriv w r) ^ 2 + δ ^ 2 := by
      rw [sq_abs]; nlinarith
    have hrt : |deriv w r| ≤ Real.sqrt ((deriv w r) ^ 2 + δ ^ 2) :=
      Real.le_sqrt_of_sq_le hsq
    linarith
  have hg_zero : ∀ r, R < |r| → g r = 0 := fun r hr => by
    dsimp only [g]
    rw [hw'_supp r hr, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (le_of_lt hδ), sub_self]
  have hg_deriv : ∀ r, HasDerivAt g
      ((deriv w r * deriv (deriv w) r) / Real.sqrt ((deriv w r) ^ 2 + δ ^ 2)) r := by
    intro r
    have hpos : (deriv w r) ^ 2 + δ ^ 2 ≠ 0 := by positivity
    have hd1 : HasDerivAt (fun x => (deriv w x) ^ 2 + δ ^ 2)
        (2 * deriv w r * deriv (deriv w) r) r := by
      have hdw : HasDerivAt (deriv w) (deriv (deriv w) r) r :=
        ((contDiff_deriv_smooth hw_cd).differentiable (by simp)).differentiableAt.hasDerivAt
      simpa [mul_assoc, mul_comm, mul_left_comm] using (hdw.pow 2).add_const (δ ^ 2)
    have hd2 : HasDerivAt (fun x => Real.sqrt ((deriv w x) ^ 2 + δ ^ 2))
        ((deriv w r * deriv (deriv w) r) / Real.sqrt ((deriv w r) ^ 2 + δ ^ 2)) r := by
      have hcomp : HasDerivAt (fun x => Real.sqrt ((deriv w x) ^ 2 + δ ^ 2))
          (1 / (2 * Real.sqrt ((deriv w r) ^ 2 + δ ^ 2)) * (2 * deriv w r * deriv (deriv w) r)) r :=
        (Real.hasDerivAt_sqrt hpos).comp r hd1
      have hval : 1 / (2 * Real.sqrt ((deriv w r) ^ 2 + δ ^ 2)) * (2 * deriv w r * deriv (deriv w) r) =
          (deriv w r * deriv (deriv w) r) / Real.sqrt ((deriv w r) ^ 2 + δ ^ 2) := by
        have hs : Real.sqrt ((deriv w r) ^ 2 + δ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        field_simp [hs]
      rwa [hval] at hcomp
    exact hd2.sub_const δ
  have hg_deriv_le : ∀ r, |deriv g r| ≤ |deriv (deriv w) r| := fun r => by
    rw [(hg_deriv r).deriv, abs_div, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    have hle : |deriv w r| ≤ Real.sqrt ((deriv w r) ^ 2 + δ ^ 2) :=
      Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith)
    have hpos : 0 < Real.sqrt ((deriv w r) ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_iff₀ hpos]
    calc |deriv w r| * |deriv (deriv w) r|
        ≤ Real.sqrt ((deriv w r) ^ 2 + δ ^ 2) * |deriv (deriv w) r| := by gcongr
      _ = |deriv (deriv w) r| * Real.sqrt ((deriv w r) ^ 2 + δ ^ 2) := mul_comm _ _
  have hg_cont : Continuous g :=
    (Real.continuous_sqrt.comp ((hw'_cont.pow 2).add continuous_const)).sub continuous_const
  have hg'_cont : Continuous (deriv g) := by
    have heq : deriv g = fun r => (deriv w r * deriv (deriv w) r) / Real.sqrt ((deriv w r) ^ 2 + δ ^ 2) :=
      funext fun r => (hg_deriv r).deriv
    rw [heq]
    exact (hw'_cont.mul hw''_cont).div
      (Real.continuous_sqrt.comp ((hw'_cont.pow 2).add continuous_const))
      (fun r => ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
  -- Integration by parts on [-M, M]: ∫ (b * g) * ψ' = - ∫ (b * g)' * ψ
  have hibp : ∫ r in (-M)..M, (b r * g r) * deriv ψ r =
      - ∫ r in (-M)..M, (deriv b r * g r + b r * deriv g r) * ψ r := by
    have hbg_d : ∀ r ∈ uIcc (-M) M, HasDerivAt (fun x => b x * g x)
        (deriv b r * g r + b r * deriv g r) r := fun r _ => by
      have hdb : HasDerivAt b (deriv b r) r :=
        (hb_cd.differentiable (by simp)).differentiableAt.hasDerivAt
      have hdg : HasDerivAt g (deriv g r) r := by
        rw [(hg_deriv r).deriv]; exact hg_deriv r
      exact hdb.mul hdg
    have hψ_d : ∀ r ∈ uIcc (-M) M, HasDerivAt ψ (deriv ψ r) r := fun r _ => by
      rw [(hψ_deriv r).deriv]; exact hψ_deriv r
    have hc1 : Continuous (fun r => deriv b r * g r + b r * deriv g r) :=
      ((contDiff_deriv_smooth hb_cd).continuous.mul hg_cont).add (hb_cd.continuous.mul hg'_cont)
    have hc2 : Continuous (deriv ψ) := (contDiff_deriv_smooth hψ_cd).continuous
    have hpart := intervalIntegral.integral_mul_deriv_eq_deriv_mul hbg_d hψ_d
      (hc1.intervalIntegrable (-M) M) (hc2.intervalIntegrable (-M) M)
    have hgM : g M = 0 := hg_zero M (by rw [abs_of_pos hM]; linarith)
    have hgmM : g (-M) = 0 := hg_zero (-M) (by rw [abs_neg, abs_of_pos hM]; linarith)
    simp only [hgM, hgmM, mul_zero, zero_mul, sub_self, zero_sub] at hpart
    exact hpart
  -- Integrate pointwise inequality (82/100) * g r ≤ 8 * |a'| * g r - (b * g) * ψ' over [-M, M]
  have hint_main : (82 / 100 : ℝ) * (∫ r in (-M)..M, g r) ≤
      8 * (∫ r in (-M)..M, |deriv a r| * g r) - ∫ r in (-M)..M, (b r * g r) * deriv ψ r := by
    have hle : ∫ r in (-M)..M, (82 / 100 : ℝ) * g r ≤
        ∫ r in (-M)..M, (8 * (|deriv a r| * g r) - (b r * g r) * deriv ψ r) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((continuous_const.mul hg_cont).intervalIntegrable _ _)
        (((continuous_const.mul (ha'_cont.abs.mul hg_cont)).sub
          ((hb_cd.continuous.mul hg_cont).mul (contDiff_deriv_smooth hψ_cd).continuous)).intervalIntegrable _ _)
        fun r _ => ?_
      have hp := hpointwise r
      have hgn := hg_nonneg r
      nlinarith
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (f := fun r => 8 * (|deriv a r| * g r)) (g := fun r => (b r * g r) * deriv ψ r)
      ((continuous_const.mul (ha'_cont.abs.mul hg_cont)).intervalIntegrable _ _)
      (((hb_cd.continuous.mul hg_cont).mul (contDiff_deriv_smooth hψ_cd).continuous).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul] at hle
    exact hle
  -- Bound the IBP term: - ∫ (b*g) * ψ' = ∫ (b'*g + b*g') * ψ ≤ (1/200) ∫ g + ∫ a * |w''|
  have hibp_bound : - ∫ r in (-M)..M, (b r * g r) * deriv ψ r ≤
      (1 / 200 : ℝ) * (∫ r in (-M)..M, g r) + ∫ r in (-M)..M, a r * |deriv (deriv w) r| := by
    rw [hibp, neg_neg]
    have hle : ∫ r in (-M)..M, (deriv b r * g r + b r * deriv g r) * ψ r ≤
        ∫ r in (-M)..M, ((1 / 200 : ℝ) * g r + a r * |deriv (deriv w) r|) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((((contDiff_deriv_smooth hb_cd).continuous.mul hg_cont).add
          (hb_cd.continuous.mul hg'_cont)).mul hψ_cd.continuous |>.intervalIntegrable _ _)
        (((continuous_const.mul hg_cont).add (ha_cont.mul hw''_cont.abs)).intervalIntegrable _ _)
        fun r _ => ?_
      have h1 : (deriv b r * g r + b r * deriv g r) * ψ r ≤
          |deriv b r * g r + b r * deriv g r| * |ψ r| := by
        rw [← abs_mul]; exact le_abs_self _
      have h2 : |deriv b r * g r + b r * deriv g r| ≤
          (1 / 100 : ℝ) * g r + b r * |deriv (deriv w) r| := by
        calc |deriv b r * g r + b r * deriv g r|
            ≤ |deriv b r * g r| + |b r * deriv g r| := abs_add_le _ _
          _ = |deriv b r| * g r + b r * |deriv g r| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (hg_nonneg r), abs_of_pos (hb_pos r)]
          _ ≤ (1 / 100) * g r + b r * |deriv (deriv w) r| :=
              add_le_add (mul_le_mul_of_nonneg_right (hb_d1 r) (hg_nonneg r))
                (mul_le_mul_of_nonneg_left (hg_deriv_le r) (le_of_lt (hb_pos r)))
      have h3 : (1 / 2 : ℝ) * (b r * |deriv (deriv w) r|) ≤ a r * |deriv (deriv w) r| := by
        have har := (radius_bounds hb_pos r).1
        have hbp := hb_pos r
        have hwa := abs_nonneg (deriv (deriv w) r)
        nlinarith
      have h4 : |deriv b r * g r + b r * deriv g r| * |ψ r| ≤
          ((1 / 100 : ℝ) * g r + b r * |deriv (deriv w) r|) * (1 / 2) :=
        mul_le_mul h2 (hψ_abs r) (abs_nonneg _)
          (add_nonneg (mul_nonneg (by norm_num) (hg_nonneg r)) (mul_nonneg (le_of_lt (hb_pos r)) (abs_nonneg _)))
      linarith
    rw [intervalIntegral.integral_add (f := fun r => (1 / 200 : ℝ) * g r)
      (g := fun r => a r * |deriv (deriv w) r|)
      ((continuous_const.mul hg_cont).intervalIntegrable _ _)
      ((ha_cont.mul hw''_cont.abs).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul] at hle
    exact hle
  -- Bound ∫ |a'| * g ≤ ∫ |a'| * |w'| and ∫ (|w'| - δ) ≤ ∫ g
  have ha'_g : ∫ r in (-M)..M, |deriv a r| * g r ≤ ∫ r in (-M)..M, |deriv a r| * |deriv w r| :=
    intervalIntegral.integral_mono_on (by linarith)
      ((ha'_cont.abs.mul hg_cont).intervalIntegrable _ _)
      ((ha'_cont.abs.mul hw'_cont.abs).intervalIntegrable _ _)
      fun r _ => mul_le_mul_of_nonneg_left (hg_le r) (abs_nonneg _)
  have hg_low : (∫ r in (-M)..M, |deriv w r|) - 2 * M * δ ≤ ∫ r in (-M)..M, g r := by
    have hsub_c : Continuous (fun r => |deriv w r| - δ) := hw'_cont.abs.sub continuous_const
    have hle := intervalIntegral.integral_mono_on (by linarith)
      (hsub_c.intervalIntegrable (μ := volume) (-M) M)
      (hg_cont.intervalIntegrable (μ := volume) (-M) M)
      (fun r _ => hg_ge r)
    rw [intervalIntegral.integral_sub (f := fun r => |deriv w r|) (g := fun _ => δ)
      (hw'_cont.abs.intervalIntegrable (μ := volume) (-M) M)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  have h2Mδ : 2 * M * δ = ε := by
    dsimp only [δ]
    have h2M : (2 * M : ℝ) ≠ 0 := by linarith
    field_simp [h2M]
  have hg_int_nonneg : 0 ≤ ∫ r in (-M)..M, g r :=
    intervalIntegral.integral_nonneg (by linarith) fun r _ => hg_nonneg r
  linarith

lemma sup_bound_of_l1 {w : ℝ → ℝ} (hw_cd : ContDiff ℝ smooth w)
    {R : ℝ} (hR : 0 ≤ R) (hw_supp : ∀ r, R < |r| → w r = 0) (r : ℝ) :
    |w r| ≤ ∫ t, |deriv w t| := by
  set M : ℝ := max (|r| + 1) (R + 1)
  have hM : R < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hr_le : -M ≤ r := by
    have := neg_le_abs r
    have := le_max_left (|r| + 1) (R + 1)
    linarith
  have hw_mM : w (-M) = 0 := hw_supp (-M) (by rw [abs_neg, abs_of_pos (by linarith)]; exact hM)
  have hftc : ∫ t in (-M)..r, deriv w t = w r - w (-M) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hw_cd.differentiable (by simp)).differentiableAt.hasDerivAt)
      ((contDiff_deriv_smooth hw_cd).continuous.intervalIntegrable _ _)
  rw [hw_mM, sub_zero] at hftc
  have h1 : |w r| ≤ ∫ t in (-M)..r, |deriv w t| := by
    rw [← hftc]
    exact intervalIntegral.abs_integral_le_integral_abs hr_le
  have h2 : ∫ t in (-M)..r, |deriv w t| ≤ ∫ t, |deriv w t| := by
    rw [intervalIntegral.integral_of_le hr_le]
    have hw'_supp : ∀ t, R < |t| → deriv w t = 0 := fun t ht => by
      have hev : w =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with s hs
        exact hw_supp s hs
      rw [hev.deriv_eq, deriv_const]
    have hcomp : HasCompactSupport (fun t => |deriv w t|) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun t ht => by
        by_contra hnot
        have hgt : R < |t| := by
          simp only [mem_Icc, not_and_or, not_le] at hnot
          rcases hnot with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact ht (by simp [hw'_supp t hgt])
    exact MeasureTheory.setIntegral_le_integral (μ := volume)
      ((contDiff_deriv_smooth hw_cd).continuous.abs.integrable_of_hasCompactSupport hcomp)
      (Filter.Eventually.of_forall fun _ => abs_nonneg _)
  exact le_trans h1 h2

lemma rpow_young_trick {x δ p : ℝ} (hx : 0 ≤ x) (hδ : 0 < δ) (hp : 1 ≤ p) :
    x ≤ δ + δ ^ (1 - p) * x ^ p := by
  by_cases h : x ≤ δ
  · have h2 : 0 ≤ δ ^ (1 - p) * x ^ p := mul_nonneg (Real.rpow_nonneg (le_of_lt hδ) _) (Real.rpow_nonneg hx _)
    linarith
  · push_neg at h
    have hxpos : 0 < x := lt_trans hδ h
    have hratio : 1 ≤ x / δ := (one_le_div hδ).mpr (le_of_lt h)
    have hpow : x / δ ≤ (x / δ) ^ p := by
      calc x / δ = (x / δ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (x / δ) ^ p := Real.rpow_le_rpow_of_exponent_le hratio hp
    rw [Real.div_rpow (le_of_lt hxpos) (le_of_lt hδ)] at hpow
    have hmul : x ≤ δ * (x ^ p / δ ^ p) := (div_le_iff₀ hδ).mp hpow |> fun h' => by
      simpa [mul_comm] using h'
    have heq : δ * (x ^ p / δ ^ p) = δ ^ (1 - p) * x ^ p := by
      rw [Real.rpow_sub hδ, Real.rpow_one]
      ring
    rw [heq] at hmul
    linarith

-- Helper: radial average of a CompactCylinderTest u and its derivatives
lemma hasDerivAt_radialAvg {u : CylinderCoordinates → ℝ} (hu : CompactCylinderTest u) (r : ℝ) :
    HasDerivAt (fun x => ∫ θ in (0 : ℝ)..(2 * Real.pi), u (x, θ))
      (∫ θ in (0 : ℝ)..(2 * Real.pi), dr u (r, θ)) r := by
  have hcd := hu.1
  have hbound : ∃ C : ℝ, ∀ x ∈ Metric.ball r 1, ∀ θ ∈ uIoc (0 : ℝ) (2 * Real.pi),
      ‖dr u (x, θ)‖ ≤ C := by
    have hcont : Continuous (dr u) := by
      unfold dr
      exact (hcd.continuous_fderiv (by simp)).clm_apply continuous_const
    have hcomp : IsCompact (Icc (r - 1) (r + 1) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨C, fun x hx θ hθ => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    rw [uIoc_of_le h2pi] at hθ
    exact hC (x, θ) ⟨⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hx).2]⟩,
      ⟨le_of_lt hθ.1, hθ.2⟩⟩
  obtain ⟨C, hC⟩ := hbound
  have hderiv : ∀ᵐ θ ∂volume, θ ∈ uIoc (0 : ℝ) (2 * Real.pi) →
      ∀ x ∈ Metric.ball r 1, HasDerivAt (fun y => u (y, θ)) (dr u (x, θ)) x := by
    refine Filter.Eventually.of_forall fun θ _ x _ => ?_
    have hf := (hcd.differentiable (by simp)).differentiableAt (x := (x, θ)).hasFDerivAt
    have hg : HasDerivAt (fun y : ℝ => (y, θ)) ((1 : ℝ), (0 : ℝ)) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x θ)
    simpa [Function.comp_def, dr] using hf.comp_hasDerivAt x hg
  have hcont_u : ∀ x, Continuous (fun θ => u (x, θ)) := fun x =>
    hcd.continuous.comp (continuous_const.prodMk continuous_id)
  have hcont_dr : Continuous (fun θ => dr u (r, θ)) :=
    ((hcd.continuous_fderiv (by simp)).clm_apply continuous_const).comp
      (continuous_const.prodMk continuous_id)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds r zero_lt_one)
    (Filter.Eventually.of_forall fun x => (hcont_u x).aestronglyMeasurable)
    ((hcont_u r).intervalIntegrable _ _)
    hcont_dr.aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ hθ x hx => hC x hx θ hθ)
    (intervalIntegrable_const)
    hderiv).2

lemma compactCylinderTest_dr {u : CylinderCoordinates → ℝ} (hu : CompactCylinderTest u) :
    CompactCylinderTest (dr u) := by
  obtain ⟨hcd, hper, R, hR, hsupp⟩ := hu
  refine ⟨?_, ?_, R, hR, ?_⟩
  · unfold dr
    have hfd : ContDiff ℝ smooth (fderiv ℝ u) := by
      have h1 : ContDiff ℝ (smooth + 1) u := by
        have heq : smooth + 1 = smooth := by simp [smooth]
        rwa [heq]
      exact h1.fderiv_right (WithTop.coe_le_coe.mpr le_top)
    exact hfd.clm_apply contDiff_const
  · intro r θ
    unfold dr
    have heq : (fun q : CylinderCoordinates => u (q.1, q.2 + 2 * Real.pi)) = u := by
      funext ⟨x, y⟩; exact hper x y
    have hf := (hcd.differentiable (by simp)).differentiableAt (x := (r, θ + 2 * Real.pi)).hasFDerivAt
    have htr : HasFDerivAt (fun q : CylinderCoordinates => (q.1, q.2 + 2 * Real.pi))
        (ContinuousLinearMap.id ℝ CylinderCoordinates) (r, θ) := by
      have h1 : HasFDerivAt (fun q : CylinderCoordinates => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (r, θ) :=
        hasFDerivAt_fst
      have h2 : HasFDerivAt (fun q : CylinderCoordinates => q.2 + 2 * Real.pi)
          (ContinuousLinearMap.snd ℝ ℝ ℝ) (r, θ) :=
        hasFDerivAt_snd.add_const (2 * Real.pi)
      have hprod := h1.prodMk h2
      have hlin : (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) =
          ContinuousLinearMap.id ℝ CylinderCoordinates := by
        ext ⟨x, y⟩ <;> simp
      rwa [hlin] at hprod
    have hcomp : HasFDerivAt (fun q : CylinderCoordinates => u (q.1, q.2 + 2 * Real.pi))
        ((fderiv ℝ u (r, θ + 2 * Real.pi)).comp (ContinuousLinearMap.id ℝ CylinderCoordinates)) (r, θ) :=
      hf.comp (r, θ) htr
    rw [heq] at hcomp
    have hfd_eq := hcomp.fderiv
    simpa [ContinuousLinearMap.comp_id] using congrArg (fun L => L (1, 0)) hfd_eq.symm
  · intro r θ hr
    unfold dr
    have hev : u =ᶠ[𝓝 (r, θ)] (fun _ => (0 : ℝ)) := by
      have hopen : IsOpen {q : CylinderCoordinates | R < |q.1|} :=
        isOpen_lt continuous_const (continuous_abs.comp continuous_fst)
      filter_upwards [hopen.mem_nhds hr] with q hq
      exact hsupp q.1 q.2 hq
    rw [hev.fderiv_eq, fderiv_const_apply]
    simp

lemma contDiff_radialAvg {u : CylinderCoordinates → ℝ} (hu : CompactCylinderTest u) :
    ContDiff ℝ smooth (fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), u (r, θ)) := by
  have hiter : ∀ n : ℕ, ∀ v : CylinderCoordinates → ℝ, CompactCylinderTest v →
      ContDiff ℝ (n : WithTop ℕ∞) (fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), v (r, θ)) := by
    intro n
    induction n with
    | zero =>
      intro v hv
      rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun r => (hasDerivAt_radialAvg hv r).continuousAt
    | succ k ih =>
      intro v hv
      have hcast : (((k + 1 : ℕ) : WithTop ℕ∞)) = (k : WithTop ℕ∞) + 1 := by push_cast; rfl
      rw [hcast, contDiff_succ_iff_deriv]
      refine ⟨fun r => (hasDerivAt_radialAvg hv r).differentiableAt, by simp, ?_⟩
      have hd : deriv (fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), v (r, θ)) =
          fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), dr v (r, θ) :=
        funext fun r => (hasDerivAt_radialAvg hv r).deriv
      rw [hd]
      exact ih (dr v) (compactCylinderTest_dr hv)
  rw [show smooth = ((⊤ : ℕ∞) : WithTop ℕ∞) from rfl, contDiff_infty]
  intro n
  exact hiter n u hu

lemma integral_dtheta_eq_zero {u : CylinderCoordinates → ℝ} (hu : CompactCylinderTest u) (r : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), dtheta u (r, θ) = 0 := by
  have hcd := hu.1
  have hd : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t => u (r, t)) (dtheta u (r, θ)) θ := fun θ _ => by
    have hf := (hcd.differentiable (by simp)).differentiableAt (x := (r, θ)).hasFDerivAt
    have hg : HasDerivAt (fun t : ℝ => (r, t)) ((0 : ℝ), (1 : ℝ)) θ :=
      (hasDerivAt_const θ r).prodMk (hasDerivAt_id θ)
    simpa [Function.comp_def, dtheta] using hf.comp_hasDerivAt θ hg
  have hcont : Continuous (fun θ => dtheta u (r, θ)) :=
    ((hcd.continuous_fderiv (by simp)).clm_apply continuous_const).comp
      (continuous_const.prodMk continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  have hper := hu.2.1 r 0
  rw [zero_add] at hper
  linarith

lemma compactCylinderTest_dtheta {u : CylinderCoordinates → ℝ} (hu : CompactCylinderTest u) :
    CompactCylinderTest (dtheta u) := by
  obtain ⟨hcd, hper, R, hR, hsupp⟩ := hu
  refine ⟨?_, ?_, R, hR, ?_⟩
  · unfold dtheta
    have h1 : ContDiff ℝ (smooth + 1) u := by
      have heq : smooth + 1 = smooth := by simp [smooth]
      rwa [heq]
    exact (h1.fderiv_right (WithTop.coe_le_coe.mpr le_top)).clm_apply contDiff_const
  · intro r θ
    unfold dtheta
    have heq : (fun q : CylinderCoordinates => u (q.1, q.2 + 2 * Real.pi)) = u := by
      funext ⟨x, y⟩; exact hper x y
    have hf := (hcd.differentiable (by simp)).differentiableAt (x := (r, θ + 2 * Real.pi)).hasFDerivAt
    have htr : HasFDerivAt (fun q : CylinderCoordinates => (q.1, q.2 + 2 * Real.pi))
        (ContinuousLinearMap.id ℝ CylinderCoordinates) (r, θ) := by
      have h1 : HasFDerivAt (fun q : CylinderCoordinates => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (r, θ) :=
        hasFDerivAt_fst
      have h2 : HasFDerivAt (fun q : CylinderCoordinates => q.2 + 2 * Real.pi)
          (ContinuousLinearMap.snd ℝ ℝ ℝ) (r, θ) :=
        hasFDerivAt_snd.add_const (2 * Real.pi)
      have hprod := h1.prodMk h2
      have hlin : (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) =
          ContinuousLinearMap.id ℝ CylinderCoordinates := by
        ext ⟨x, y⟩ <;> simp
      rwa [hlin] at hprod
    have hcomp : HasFDerivAt (fun q : CylinderCoordinates => u (q.1, q.2 + 2 * Real.pi))
        ((fderiv ℝ u (r, θ + 2 * Real.pi)).comp (ContinuousLinearMap.id ℝ CylinderCoordinates)) (r, θ) :=
      hf.comp (r, θ) htr
    rw [heq] at hcomp
    simpa [ContinuousLinearMap.comp_id] using congrArg (fun L => L (0, 1)) hcomp.fderiv.symm
  · intro r θ hr
    unfold dtheta
    have hev : u =ᶠ[𝓝 (r, θ)] (fun _ => (0 : ℝ)) := by
      have hopen : IsOpen {q : CylinderCoordinates | R < |q.1|} :=
        isOpen_lt continuous_const (continuous_abs.comp continuous_fst)
      filter_upwards [hopen.mem_nhds hr] with q hq
      exact hsupp q.1 q.2 hq
    rw [hev.fderiv_eq, fderiv_const_apply]
    simp

lemma smoothEnergy_lower_bound {b : ℝ → ℝ} (hb_cd : ContDiff ℝ smooth b)
    (hb_pos : ∀ r, 0 < b r) (hb_d1 : ∀ r, |deriv b r| ≤ 1 / 100)
    (hb_int : Integrable b) (p : ℝ) (hp : 1 ≤ p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : CylinderCoordinates → ℝ, CompactCylinderTest u →
      ε ≤ smoothEnergy (radius b) p (fun q => 1 - u q) := by
  set a := radius b
  have ha_cd : ContDiff ℝ smooth a := contDiff_radius hb_cd hb_pos
  have ha_pos : ∀ r, 0 < a r := fun r => lt_of_lt_of_le (by linarith [hb_pos r]) (radius_bounds hb_pos r).1
  have ha_int : Integrable a := integrable_radius hb_cd hb_pos hb_int
  have hA_pos : 0 < ∫ r, a r :=
    integral_pos_of_integrable_nonneg_nonzero (x := (0 : ℝ)) ha_cd.continuous ha_int
      (fun r => le_of_lt (ha_pos r)) (ne_of_gt (ha_pos 0))
  set A : ℝ := ∫ r, a r
  set c1 : ℝ := (2 * Real.pi * A) / max 1 (16 * A)
  have hc1_pos : 0 < c1 := div_pos (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  set δ : ℝ := c1 / (12 * Real.pi * A)
  have hδ_pos : 0 < δ := div_pos hc1_pos (by positivity)
  refine ⟨(c1 / 2) * δ ^ (p - 1), mul_pos (by linarith) (Real.rpow_pos_of_pos hδ_pos _), ?_⟩
  intro u hu
  have ⟨hcd_u, hper_u, R, hR, hsupp_u⟩ := hu
  set w : ℝ → ℝ := fun r => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), u (r, θ)
  have hw_cd : ContDiff ℝ smooth w := contDiff_const.mul (contDiff_radialAvg hu)
  have hw_supp : ∀ r, R < |r| → w r = 0 := fun r hr => by
    dsimp only [w]
    have heq : (fun θ => u (r, θ)) = fun _ => 0 := funext fun θ => hsupp_u r θ hr
    rw [heq, intervalIntegral.integral_zero, mul_zero]
  have hw_d1 : ∀ r, deriv w r = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), dr u (r, θ) := fun r =>
    ((hasDerivAt_radialAvg hu r).const_mul (2 * Real.pi)⁻¹).deriv
  have hw_d2 : ∀ r, deriv (deriv w) r = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), dr (dr u) (r, θ) := by
    intro r
    have heq : deriv w = fun x => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), dr u (x, θ) :=
      funext hw_d1
    rw [heq]
    exact ((hasDerivAt_radialAvg (compactCylinderTest_dr hu) r).const_mul (2 * Real.pi)⁻¹).deriv
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  -- Derivatives of v = 1 - u equal minus derivatives of u
  set v : CylinderCoordinates → ℝ := fun q => 1 - u q
  have hdrv : ∀ q, dr v q = -dr u q := fun q => by
    unfold dr
    have hf := (hcd_u.differentiable (by simp)).differentiableAt (x := q).hasFDerivAt
    have hv : HasFDerivAt v (-fderiv ℝ u q) q := by
      have h := (hasFDerivAt_const (1 : ℝ) q).sub hf
      rwa [zero_sub] at h
    rw [hv.fderiv]
    simp
  have hdthv : ∀ q, dtheta v q = -dtheta u q := fun q => by
    unfold dtheta
    have hf := (hcd_u.differentiable (by simp)).differentiableAt (x := q).hasFDerivAt
    have hv : HasFDerivAt v (-fderiv ℝ u q) q := by
      have h := (hasFDerivAt_const (1 : ℝ) q).sub hf
      rwa [zero_sub] at h
    rw [hv.fderiv]
    simp
  have hdr2v : ∀ q, dr (dr v) q = -dr (dr u) q := fun q => by
    have heq : dr v = fun x => -dr u x := funext hdrv
    rw [heq]
    have hf := ((compactCylinderTest_dr hu).1.differentiable (by simp)).differentiableAt (x := q).hasFDerivAt
    have hneg : HasFDerivAt (fun x => -dr u x) (-fderiv ℝ (dr u) q) q := hf.neg
    change (fderiv ℝ (fun x => -dr u x) q) (1, 0) = -(fderiv ℝ (dr u) q) (1, 0)
    rw [hneg.fderiv]
    simp
  have hdth2v : ∀ q, dtheta (dtheta v) q = -dtheta (dtheta u) q := fun q => by
    have heq : dtheta v = fun x => -dtheta u x := funext hdthv
    rw [heq]
    have hf := ((compactCylinderTest_dtheta hu).1.differentiable (by simp)).differentiableAt (x := q).hasFDerivAt
    have hneg : HasFDerivAt (fun x => -dtheta u x) (-fderiv ℝ (dtheta u) q) q := hf.neg
    change (fderiv ℝ (fun x => -dtheta u x) q) (0, 1) = -(fderiv ℝ (dtheta u) q) (0, 1)
    rw [hneg.fderiv]
    simp
  have hangv : ∀ q, angularHessian a v q = -angularHessian a u q := fun q => by
    unfold angularHessian
    rw [hdth2v q, hdrv q]
    ring
  -- Define the 3 L^1 energy pieces for v = 1 - u
  let F0 : ℝ → ℝ := fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), a r * |v (r, θ)|
  let Frr : ℝ → ℝ := fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), a r * |dr (dr v) (r, θ)|
  let Fang : ℝ → ℝ := fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), a r * |angularHessian a v (r, θ)|
  let Gtot : ℝ → ℝ := fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), a r *
    (|v (r, θ)| ^ p + |dr v (r, θ)| ^ p + |dtheta v (r, θ) / a r| ^ p +
      |dr (dr v) (r, θ)| ^ p + 2 * |mixedHessian a v (r, θ)| ^ p +
      |angularHessian a v (r, θ)| ^ p)
  -- Continuous & Integrable facts for F0, Frr, Fang, Gtot
  have hv_cd : ContDiff ℝ smooth v := contDiff_const.sub hcd_u
  have hdrv_cd : ContDiff ℝ smooth (dr v) := by
    have heq : dr v = fun q => -dr u q := funext hdrv
    rw [heq]; exact (compactCylinderTest_dr hu).1.neg
  have hdthv_cd : ContDiff ℝ smooth (dtheta v) := by
    have heq : dtheta v = fun q => -dtheta u q := funext hdthv
    rw [heq]; exact (compactCylinderTest_dtheta hu).1.neg
  have hdr2v_cd : ContDiff ℝ smooth (dr (dr v)) := by
    have heq : dr (dr v) = fun q => -dr (dr u) q := funext hdr2v
    rw [heq]; exact (compactCylinderTest_dr (compactCylinderTest_dr hu)).1.neg
  have hdth2v_cd : ContDiff ℝ smooth (dtheta (dtheta v)) := by
    have heq : dtheta (dtheta v) = fun q => -dtheta (dtheta u) q := funext hdth2v
    rw [heq]; exact (compactCylinderTest_dtheta (compactCylinderTest_dtheta hu)).1.neg
  have hangv_cont : Continuous (angularHessian a v) := by
    unfold angularHessian
    exact (hdth2v_cd.continuous.div ((ha_cd.continuous.comp continuous_fst).pow 2)
      (fun q => pow_ne_zero 2 (ne_of_gt (ha_pos q.1)))).add
      (((contDiff_deriv_smooth ha_cd).continuous.comp continuous_fst |>.div
        (ha_cd.continuous.comp continuous_fst) (fun q => ne_of_gt (ha_pos q.1))).mul hdrv_cd.continuous)
  have hmixv_cont : Continuous (mixedHessian a v) := by
    unfold mixedHessian
    have h1 : ContDiff ℝ smooth (dr (dtheta v)) := by
      unfold dr
      have hcd1 : ContDiff ℝ (smooth + 1) (dtheta v) := by
        have heq1 : smooth + 1 = smooth := by simp [smooth]
        rwa [heq1]
      exact (hcd1.fderiv_right (WithTop.coe_le_coe.mpr le_top)).clm_apply contDiff_const
    exact (h1.continuous.div (ha_cd.continuous.comp continuous_fst) (fun q => ne_of_gt (ha_pos q.1))).sub
      ((((contDiff_deriv_smooth ha_cd).continuous.comp continuous_fst).div
        ((ha_cd.continuous.comp continuous_fst).pow 2)
        (fun q => pow_ne_zero 2 (ne_of_gt (ha_pos q.1)))).mul hdthv_cd.continuous)
  -- Helper: continuity of r ↦ ∫ θ in 0..2π, Φ (r, θ) for continuous Φ
  have hcont_int : ∀ Φ : CylinderCoordinates → ℝ, Continuous Φ →
      Continuous (fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), Φ (r, θ)) := by
    intro Φ hΦ
    rw [continuous_iff_continuousAt]
    intro r₀
    have hcomp : IsCompact (Icc (r₀ - 1) (r₀ + 1) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hΦ.continuousOn
    refine intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun _ => max C 0)
      (Filter.Eventually.of_forall fun r => (hΦ.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ?_ intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ _ => (hΦ.comp (continuous_id.prodMk continuous_const)).continuousAt)
    filter_upwards [Metric.ball_mem_nhds r₀ zero_lt_one] with r hr
    refine Filter.Eventually.of_forall fun θ hθ => ?_
    rw [Metric.mem_ball, Real.dist_eq] at hr
    rw [uIoc_of_le (le_of_lt h2pi_pos)] at hθ
    exact le_trans (hC (r, θ) ⟨⟨by linarith [(abs_lt.mp hr).1], by linarith [(abs_lt.mp hr).2]⟩,
      ⟨le_of_lt hθ.1, hθ.2⟩⟩) (le_max_left _ _)
  -- Vanishing of any fderiv-based derivative for |r| > R
  have hzero_fderiv : ∀ (f : CylinderCoordinates → ℝ), (∀ r θ, R < |r| → f (r, θ) = 0) →
      ∀ (ξ : CylinderCoordinates) (r θ : ℝ), R < |r| → fderiv ℝ f (r, θ) ξ = 0 := by
    intro f hf ξ r θ hr
    have hev : f =ᶠ[𝓝 (r, θ)] (fun _ => (0 : ℝ)) := by
      have hopen : IsOpen {q : CylinderCoordinates | R < |q.1|} :=
        isOpen_lt continuous_const (continuous_abs.comp continuous_fst)
      filter_upwards [hopen.mem_nhds hr] with q hq
      exact hf q.1 q.2 hq
    rw [hev.fderiv_eq, fderiv_const_apply]; simp
  have hdru_zero : ∀ r θ, R < |r| → dr u (r, θ) = 0 := fun r θ hr =>
    hzero_fderiv u hsupp_u (1, 0) r θ hr
  have hdthu_zero : ∀ r θ, R < |r| → dtheta u (r, θ) = 0 := fun r θ hr =>
    hzero_fderiv u hsupp_u (0, 1) r θ hr
  have hdr2u_zero : ∀ r θ, R < |r| → dr (dr u) (r, θ) = 0 := fun r θ hr =>
    hzero_fderiv (dr u) hdru_zero (1, 0) r θ hr
  have hdth2u_zero : ∀ r θ, R < |r| → dtheta (dtheta u) (r, θ) = 0 := fun r θ hr =>
    hzero_fderiv (dtheta u) hdthu_zero (0, 1) r θ hr
  have hdrv_zero : ∀ r θ, R < |r| → dr v (r, θ) = 0 := fun r θ hr => by
    rw [hdrv, hdru_zero r θ hr, neg_zero]
  have hdthv_zero : ∀ r θ, R < |r| → dtheta v (r, θ) = 0 := fun r θ hr => by
    rw [hdthv, hdthu_zero r θ hr, neg_zero]
  have hdr2v_zero : ∀ r θ, R < |r| → dr (dr v) (r, θ) = 0 := fun r θ hr => by
    rw [hdr2v, hdr2u_zero r θ hr, neg_zero]
  have hdth2v_zero : ∀ r θ, R < |r| → dtheta (dtheta v) (r, θ) = 0 := fun r θ hr => by
    rw [hdth2v, hdth2u_zero r θ hr, neg_zero]
  have hdrdthv_zero : ∀ r θ, R < |r| → dr (dtheta v) (r, θ) = 0 := fun r θ hr =>
    hzero_fderiv (dtheta v) hdthv_zero (1, 0) r θ hr
  have hangv_zero : ∀ r θ, R < |r| → angularHessian a v (r, θ) = 0 := fun r θ hr => by
    unfold angularHessian
    rw [hdth2v_zero r θ hr, hdrv_zero r θ hr]; simp
  have hmixv_zero : ∀ r θ, R < |r| → mixedHessian a v (r, θ) = 0 := fun r θ hr => by
    unfold mixedHessian
    rw [hdrdthv_zero r θ hr, hdthv_zero r θ hr]; simp
  -- Integrability of F0, Frr, Fang, Gtot
  have hF0_cont : Continuous F0 := hcont_int (fun q => a q.1 * |v q|)
    ((ha_cd.continuous.comp continuous_fst).mul hv_cd.continuous.abs)
  have hFrr_cont : Continuous Frr := hcont_int (fun q => a q.1 * |dr (dr v) q|)
    ((ha_cd.continuous.comp continuous_fst).mul hdr2v_cd.continuous.abs)
  have hFang_cont : Continuous Fang := hcont_int (fun q => a q.1 * |angularHessian a v q|)
    ((ha_cd.continuous.comp continuous_fst).mul hangv_cont.abs)
  have hGtot_cont : Continuous Gtot := by
    have hp0 : 0 ≤ p := by linarith
    refine hcont_int (fun q => a q.1 *
      (|v q| ^ p + |dr v q| ^ p + |dtheta v q / a q.1| ^ p +
        |dr (dr v) q| ^ p + 2 * |mixedHessian a v q| ^ p +
        |angularHessian a v q| ^ p)) ((ha_cd.continuous.comp continuous_fst).mul ?_)
    have h1 : Continuous (fun q : CylinderCoordinates => |v q| ^ p) :=
      hv_cd.continuous.abs.rpow_const fun _ => Or.inr hp0
    have h2 : Continuous (fun q : CylinderCoordinates => |dr v q| ^ p) :=
      hdrv_cd.continuous.abs.rpow_const fun _ => Or.inr hp0
    have h3 : Continuous (fun q : CylinderCoordinates => |dtheta v q / a q.1| ^ p) :=
      (hdthv_cd.continuous.div (ha_cd.continuous.comp continuous_fst)
        (fun q => ne_of_gt (ha_pos q.1))).abs.rpow_const fun _ => Or.inr hp0
    have h4 : Continuous (fun q : CylinderCoordinates => |dr (dr v) q| ^ p) :=
      hdr2v_cd.continuous.abs.rpow_const fun _ => Or.inr hp0
    have h5 : Continuous (fun q : CylinderCoordinates => 2 * |mixedHessian a v q| ^ p) :=
      continuous_const.mul (hmixv_cont.abs.rpow_const fun _ => Or.inr hp0)
    have h6 : Continuous (fun q : CylinderCoordinates => |angularHessian a v q| ^ p) :=
      hangv_cont.abs.rpow_const fun _ => Or.inr hp0
    exact ((((h1.add h2).add h3).add h4).add h5).add h6
  have hFrr_int : Integrable Frr := by
    refine hFrr_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun r hr => ?_)
    by_contra hnot
    have hgt : R < |r| := by
      simp only [mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact hr (by dsimp only [Frr]; simp [hdr2v_zero r _ hgt])
  have hFang_int : Integrable Fang := by
    refine hFang_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun r hr => ?_)
    by_contra hnot
    have hgt : R < |r| := by
      simp only [mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact hr (by dsimp only [Fang]; simp [hangv_zero r _ hgt])
  have hF0_tail : ∀ r, R < |r| → F0 r = 2 * Real.pi * a r := fun r hr => by
    dsimp only [F0, v]
    have heq : (fun θ => a r * |1 - u (r, θ)|) = fun _ => a r := by
      funext θ; rw [hsupp_u r θ hr]; simp
    rw [heq, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hF0_int : Integrable F0 := by
    have hdiff : HasCompactSupport (fun r => F0 r - 2 * Real.pi * a r) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun r hr => by
        by_contra hnot
        have hgt : R < |r| := by
          simp only [mem_Icc, not_and_or, not_le] at hnot
          rcases hnot with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact hr (by simp [hF0_tail r hgt])
    have hint_diff : Integrable (fun r => F0 r - 2 * Real.pi * a r) :=
      (hF0_cont.sub (continuous_const.mul ha_cd.continuous)).integrable_of_hasCompactSupport hdiff
    exact (hint_diff.add (ha_int.const_mul (2 * Real.pi))).congr
      (Filter.Eventually.of_forall fun r => by simp)
  have hGtot_tail : ∀ r, R < |r| → Gtot r = 2 * Real.pi * a r := fun r hr => by
    dsimp only [Gtot]
    have hp0 : p ≠ 0 := by linarith
    have heq : (fun θ => a r * (|v (r, θ)| ^ p + |dr v (r, θ)| ^ p + |dtheta v (r, θ) / a r| ^ p +
        |dr (dr v) (r, θ)| ^ p + 2 * |mixedHessian a v (r, θ)| ^ p +
        |angularHessian a v (r, θ)| ^ p)) = fun _ => a r := by
      funext θ
      have hv1 : v (r, θ) = 1 := by simp [v, hsupp_u r θ hr]
      rw [hv1, hdrv_zero r θ hr, hdthv_zero r θ hr, hdr2v_zero r θ hr,
        hmixv_zero r θ hr, hangv_zero r θ hr]
      simp [Real.zero_rpow hp0]
    rw [heq, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hGtot_int : Integrable Gtot := by
    have hdiff : HasCompactSupport (fun r => Gtot r - 2 * Real.pi * a r) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun r hr => by
        by_contra hnot
        have hgt : R < |r| := by
          simp only [mem_Icc, not_and_or, not_le] at hnot
          rcases hnot with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact hr (by simp [hGtot_tail r hgt])
    have hint_diff : Integrable (fun r => Gtot r - 2 * Real.pi * a r) :=
      (hGtot_cont.sub (continuous_const.mul ha_cd.continuous)).integrable_of_hasCompactSupport hdiff
    exact (hint_diff.add (ha_int.const_mul (2 * Real.pi))).congr
      (Filter.Eventually.of_forall fun r => by simp)
  -- Pointwise bounds relating w to F0, Frr, Fang
  have hw_F0 : ∀ r, 2 * Real.pi * a r * |1 - w r| ≤ F0 r := by
    intro r
    have h1w : 1 - w r = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), v (r, θ) := by
      dsimp only [w, v]
      rw [intervalIntegral.integral_sub (f := fun _ => (1 : ℝ)) (g := fun θ => u (r, θ))
        intervalIntegrable_const
        ((hcd_u.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, mul_sub,
        inv_mul_cancel₀ (ne_of_gt h2pi_pos)]
    rw [h1w, abs_mul, abs_of_pos (inv_pos.mpr h2pi_pos)]
    have hsimp : 2 * Real.pi * a r * ((2 * Real.pi)⁻¹ * |∫ θ in (0 : ℝ)..(2 * Real.pi), v (r, θ)|) =
        a r * |∫ θ in (0 : ℝ)..(2 * Real.pi), v (r, θ)| := by
      have hne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt h2pi_pos
      field_simp [hne]
    rw [hsimp]
    dsimp only [F0]
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs (le_of_lt h2pi_pos))
      (le_of_lt (ha_pos r))
  have hw_Frr : ∀ r, 2 * Real.pi * (a r * |deriv (deriv w) r|) ≤ Frr r := by
    intro r
    rw [hw_d2 r, abs_mul, abs_of_pos (inv_pos.mpr h2pi_pos)]
    have hsimp : 2 * Real.pi * (a r * ((2 * Real.pi)⁻¹ * |∫ θ in (0 : ℝ)..(2 * Real.pi), dr (dr u) (r, θ)|)) =
        a r * |∫ θ in (0 : ℝ)..(2 * Real.pi), dr (dr u) (r, θ)| := by
      have hne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt h2pi_pos
      field_simp [hne]
    rw [hsimp]
    dsimp only [Frr]
    have heq : (fun θ => a r * |dr (dr v) (r, θ)|) = fun θ => a r * |dr (dr u) (r, θ)| := by
      funext θ; rw [hdr2v, abs_neg]
    rw [heq, intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs (le_of_lt h2pi_pos))
      (le_of_lt (ha_pos r))
  have hw_Fang : ∀ r, 2 * Real.pi * (|deriv a r| * |deriv w r|) ≤ Fang r := by
    intro r
    have hdt2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), dtheta (dtheta u) (r, θ) = 0 :=
      integral_dtheta_eq_zero (compactCylinderTest_dtheta hu) r
    have hint_ang : ∫ θ in (0 : ℝ)..(2 * Real.pi), a r * angularHessian a u (r, θ) =
        2 * Real.pi * (deriv a r * deriv w r) := by
      have hfun : (fun θ => a r * angularHessian a u (r, θ)) =
          fun θ => dtheta (dtheta u) (r, θ) / a r + deriv a r * dr u (r, θ) := by
        funext θ
        unfold angularHessian
        have hane : a r ≠ 0 := ne_of_gt (ha_pos r)
        field_simp [hane]
      rw [hfun, intervalIntegral.integral_add
        (f := fun θ => dtheta (dtheta u) (r, θ) / a r) (g := fun θ => deriv a r * dr u (r, θ))
        ((((compactCylinderTest_dtheta (compactCylinderTest_dtheta hu)).1.continuous.comp
          (continuous_const.prodMk continuous_id)).div_const _).intervalIntegrable _ _)
        ((continuous_const.mul ((compactCylinderTest_dr hu).1.continuous.comp
          (continuous_const.prodMk continuous_id))).intervalIntegrable _ _),
        intervalIntegral.integral_div, hdt2, zero_div, zero_add,
        intervalIntegral.integral_const_mul, hw_d1 r]
      have hne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt h2pi_pos
      field_simp [hne]
    have habs_eq : 2 * Real.pi * (|deriv a r| * |deriv w r|) =
        |∫ θ in (0 : ℝ)..(2 * Real.pi), a r * angularHessian a u (r, θ)| := by
      rw [hint_ang, abs_mul (2 * Real.pi), abs_mul (deriv a r), abs_of_pos h2pi_pos]
    rw [habs_eq]
    dsimp only [Fang]
    have heq : (fun θ => a r * |angularHessian a v (r, θ)|) =
        fun θ => |a r * angularHessian a u (r, θ)| := by
      funext θ; rw [hangv, abs_neg, abs_mul, abs_of_pos (ha_pos r)]
    rw [heq]
    exact intervalIntegral.abs_integral_le_integral_abs (le_of_lt h2pi_pos)
  -- Integrate the L^1 bounds over r ∈ ℝ
  have hI0 : ∫ r, 2 * Real.pi * a r * |1 - w r| ≤ ∫ r, F0 r := by
    have hcont : Continuous (fun r => 2 * Real.pi * a r * |1 - w r|) :=
      (continuous_const.mul ha_cd.continuous).mul (continuous_const.sub hw_cd.continuous).abs
    have hint : Integrable (fun r => 2 * Real.pi * a r * |1 - w r|) :=
      hF0_int.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun r => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (le_of_lt h2pi_pos) (le_of_lt (ha_pos r))) (abs_nonneg _))]
        exact hw_F0 r)
    exact integral_mono hint hF0_int hw_F0
  have hIrr : 2 * Real.pi * (∫ r, a r * |deriv (deriv w) r|) ≤ ∫ r, Frr r := by
    rw [← integral_const_mul]
    have hcont : Continuous (fun r => 2 * Real.pi * (a r * |deriv (deriv w) r|)) :=
      continuous_const.mul (ha_cd.continuous.mul (contDiff_deriv_smooth (contDiff_deriv_smooth hw_cd)).continuous.abs)
    have hint : Integrable (fun r => 2 * Real.pi * (a r * |deriv (deriv w) r|)) :=
      hFrr_int.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun r => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt h2pi_pos) (mul_nonneg (le_of_lt (ha_pos r)) (abs_nonneg _)))]
        exact hw_Frr r)
    exact integral_mono hint hFrr_int hw_Frr
  have hIang : 2 * Real.pi * (∫ r, |deriv a r| * |deriv w r|) ≤ ∫ r, Fang r := by
    rw [← integral_const_mul]
    have hcont : Continuous (fun r => 2 * Real.pi * (|deriv a r| * |deriv w r|)) :=
      continuous_const.mul ((contDiff_deriv_smooth ha_cd).continuous.abs.mul (contDiff_deriv_smooth hw_cd).continuous.abs)
    have hint : Integrable (fun r => 2 * Real.pi * (|deriv a r| * |deriv w r|)) :=
      hFang_int.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun r => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt h2pi_pos) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))]
        exact hw_Fang r)
    exact integral_mono hint hFang_int hw_Fang
  -- Combine via 1 ≤ |1 - w r| + |w r| and l1_sobolev_bound
  have hsob := l1_sobolev_bound hb_cd hb_pos hb_d1 hw_cd hR hw_supp
  have hw_unif : ∀ r, |w r| ≤ (2 * Real.pi)⁻¹ * (16 * (∫ t, Fang t) + 2 * (∫ t, Frr t)) := by
    intro r
    have hsup := sup_bound_of_l1 hw_cd hR hw_supp r
    have h1 : 2 * Real.pi * |w r| ≤ 16 * (∫ t, Fang t) + 2 * (∫ t, Frr t) := by
      have h2 := le_trans hsup hsob
      nlinarith
    rw [inv_mul_eq_div, le_div_iff₀' h2pi_pos]
    exact h1
  have hL1_lb : c1 ≤ (∫ r, F0 r) + (∫ r, Frr r) + (∫ r, Fang r) := by
    have h1w : ∀ r, 2 * Real.pi * a r ≤
        2 * Real.pi * a r * |1 - w r| + a r * (16 * (∫ t, Fang t) + 2 * (∫ t, Frr t)) := by
      intro r
      have htri : (1 : ℝ) ≤ |1 - w r| + |w r| := by
        have := abs_add_le (1 - w r) (w r)
        simpa using this
      have hwu := hw_unif r
      have har := ha_pos r
      have h2p : 2 * Real.pi * a r * |w r| ≤ a r * (16 * (∫ t, Fang t) + 2 * (∫ t, Frr t)) := by
        have hmul := mul_le_mul_of_nonneg_left hwu (mul_nonneg (le_of_lt h2pi_pos) (le_of_lt har))
        have heq : 2 * Real.pi * a r * ((2 * Real.pi)⁻¹ * (16 * (∫ t, Fang t) + 2 * (∫ t, Frr t))) =
            a r * (16 * (∫ t, Fang t) + 2 * (∫ t, Frr t)) := by
          have hne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt h2pi_pos
          field_simp [hne]
        linarith
      have hmul1 : 2 * Real.pi * a r * 1 ≤ 2 * Real.pi * a r * (|1 - w r| + |w r|) :=
        mul_le_mul_of_nonneg_left htri (mul_nonneg (le_of_lt h2pi_pos) (le_of_lt har))
      linarith
    have hint_1w : Integrable (fun r => 2 * Real.pi * a r * |1 - w r|) :=
      hF0_int.mono' (((continuous_const.mul ha_cd.continuous).mul (continuous_const.sub hw_cd.continuous).abs).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun r => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (le_of_lt h2pi_pos) (le_of_lt (ha_pos r))) (abs_nonneg _))]
          exact hw_F0 r)
    have hint_sum := integral_mono (ha_int.const_mul (2 * Real.pi))
      (hint_1w.add (ha_int.mul_const (16 * (∫ t, Fang t) + 2 * (∫ t, Frr t)))) h1w
    have hrhs_s : ∫ r, (2 * Real.pi * a r * |1 - w r| + a r * (16 * (∫ t, Fang t) + 2 * (∫ t, Frr t))) =
        (∫ r, 2 * Real.pi * a r * |1 - w r|) + A * (16 * (∫ t, Fang t) + 2 * (∫ t, Frr t)) := by
      rw [integral_add (f := fun r => 2 * Real.pi * a r * |1 - w r|)
        (g := fun r => a r * (16 * (∫ t, Fang t) + 2 * (∫ t, Frr t)))
        hint_1w (ha_int.mul_const _), integral_mul_const]
    rw [integral_const_mul] at hint_sum
    change 2 * Real.pi * A ≤ ∫ r, (2 * Real.pi * a r * |1 - w r| + a r * (16 * (∫ t, Fang t) + 2 * (∫ t, Frr t))) at hint_sum
    rw [hrhs_s] at hint_sum
    have hE0_nn : 0 ≤ ∫ r, F0 r := integral_nonneg fun r =>
      intervalIntegral.integral_nonneg (le_of_lt h2pi_pos) fun θ _ => mul_nonneg (le_of_lt (ha_pos r)) (abs_nonneg _)
    have hErr_nn : 0 ≤ ∫ r, Frr r := integral_nonneg fun r =>
      intervalIntegral.integral_nonneg (le_of_lt h2pi_pos) fun θ _ => mul_nonneg (le_of_lt (ha_pos r)) (abs_nonneg _)
    have hEang_nn : 0 ≤ ∫ r, Fang r := integral_nonneg fun r =>
      intervalIntegral.integral_nonneg (le_of_lt h2pi_pos) fun θ _ => mul_nonneg (le_of_lt (ha_pos r)) (abs_nonneg _)
    have hmain_ineq : 2 * Real.pi * A ≤
        max 1 (16 * A) * ((∫ r, F0 r) + (∫ r, Frr r) + (∫ r, Fang r)) := by
      have hm1 : (1 : ℝ) ≤ max 1 (16 * A) := le_max_left _ _
      have hm2 : 16 * A ≤ max 1 (16 * A) := le_max_right _ _
      have hm3 : 2 * A ≤ max 1 (16 * A) := le_trans (by linarith) hm2
      have hcomb : (∫ r, F0 r) + A * (16 * (∫ t, Fang t) + 2 * (∫ t, Frr t)) ≤
          max 1 (16 * A) * ((∫ r, F0 r) + (∫ r, Frr r) + (∫ r, Fang r)) := by
        nlinarith
      linarith
    dsimp only [c1]
    rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
    linarith
  -- Lift from L^1 to L^p using rpow_young_trick!
  have hpt_p : ∀ r, F0 r + Frr r + Fang r ≤ 3 * (2 * Real.pi * a r) * δ + δ ^ (1 - p) * Gtot r := by
    intro r
    dsimp only [F0, Frr, Fang, Gtot]
    have hc0 : Continuous (fun θ => a r * |v (r, θ)|) :=
      continuous_const.mul (hv_cd.continuous.comp (continuous_const.prodMk continuous_id)).abs
    have hcrr : Continuous (fun θ => a r * |dr (dr v) (r, θ)|) :=
      continuous_const.mul (hdr2v_cd.continuous.comp (continuous_const.prodMk continuous_id)).abs
    have hcang : Continuous (fun θ => a r * |angularHessian a v (r, θ)|) :=
      continuous_const.mul (hangv_cont.comp (continuous_const.prodMk continuous_id)).abs
    have hp0 : 0 ≤ p := by linarith
    have hcG : Continuous (fun θ => a r *
        (|v (r, θ)| ^ p + |dr v (r, θ)| ^ p + |dtheta v (r, θ) / a r| ^ p +
          |dr (dr v) (r, θ)| ^ p + 2 * |mixedHessian a v (r, θ)| ^ p +
          |angularHessian a v (r, θ)| ^ p)) := by
      refine continuous_const.mul ?_
      have h1 : Continuous (fun θ => |v (r, θ)| ^ p) :=
        (hv_cd.continuous.comp (continuous_const.prodMk continuous_id)).abs.rpow_const fun _ => Or.inr hp0
      have h2 : Continuous (fun θ => |dr v (r, θ)| ^ p) :=
        (hdrv_cd.continuous.comp (continuous_const.prodMk continuous_id)).abs.rpow_const fun _ => Or.inr hp0
      have h3 : Continuous (fun θ => |dtheta v (r, θ) / a r| ^ p) :=
        ((hdthv_cd.continuous.comp (continuous_const.prodMk continuous_id)).div_const (a r)).abs.rpow_const fun _ => Or.inr hp0
      have h4 : Continuous (fun θ => |dr (dr v) (r, θ)| ^ p) :=
        (hdr2v_cd.continuous.comp (continuous_const.prodMk continuous_id)).abs.rpow_const fun _ => Or.inr hp0
      have h5 : Continuous (fun θ => 2 * |mixedHessian a v (r, θ)| ^ p) :=
        continuous_const.mul ((hmixv_cont.comp (continuous_const.prodMk continuous_id)).abs.rpow_const fun _ => Or.inr hp0)
      have h6 : Continuous (fun θ => |angularHessian a v (r, θ)| ^ p) :=
        (hangv_cont.comp (continuous_const.prodMk continuous_id)).abs.rpow_const fun _ => Or.inr hp0
      exact ((((h1.add h2).add h3).add h4).add h5).add h6
    rw [← intervalIntegral.integral_add (f := fun θ => a r * |v (r, θ)|)
        (g := fun θ => a r * |dr (dr v) (r, θ)|) (hc0.intervalIntegrable _ _) (hcrr.intervalIntegrable _ _),
      ← intervalIntegral.integral_add (f := fun θ => a r * |v (r, θ)| + a r * |dr (dr v) (r, θ)|)
        (g := fun θ => a r * |angularHessian a v (r, θ)|) ((hc0.add hcrr).intervalIntegrable _ _) (hcang.intervalIntegrable _ _)]
    have hrhs : 3 * (2 * Real.pi * a r) * δ + δ ^ (1 - p) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), a r *
          (|v (r, θ)| ^ p + |dr v (r, θ)| ^ p + |dtheta v (r, θ) / a r| ^ p +
            |dr (dr v) (r, θ)| ^ p + 2 * |mixedHessian a v (r, θ)| ^ p +
            |angularHessian a v (r, θ)| ^ p) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (3 * a r * δ + δ ^ (1 - p) * (a r *
            (|v (r, θ)| ^ p + |dr v (r, θ)| ^ p + |dtheta v (r, θ) / a r| ^ p +
              |dr (dr v) (r, θ)| ^ p + 2 * |mixedHessian a v (r, θ)| ^ p +
              |angularHessian a v (r, θ)| ^ p))) := by
      rw [intervalIntegral.integral_add (f := fun _ => 3 * a r * δ)
        (g := fun θ => δ ^ (1 - p) * (a r *
          (|v (r, θ)| ^ p + |dr v (r, θ)| ^ p + |dtheta v (r, θ) / a r| ^ p +
            |dr (dr v) (r, θ)| ^ p + 2 * |mixedHessian a v (r, θ)| ^ p +
            |angularHessian a v (r, θ)| ^ p)))
        intervalIntegrable_const ((continuous_const.mul hcG).intervalIntegrable _ _),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        intervalIntegral.integral_const_mul (r := δ ^ (1 - p))]
      ring
    rw [hrhs]
    refine intervalIntegral.integral_mono_on (le_of_lt h2pi_pos)
      (((hc0.add hcrr).add hcang).intervalIntegrable _ _)
      ((continuous_const.add (continuous_const.mul hcG)).intervalIntegrable _ _)
      fun θ _ => ?_
    have hy1 := rpow_young_trick (abs_nonneg (v (r, θ))) hδ_pos hp
    have hy2 := rpow_young_trick (abs_nonneg (dr (dr v) (r, θ))) hδ_pos hp
    have hy3 := rpow_young_trick (abs_nonneg (angularHessian a v (r, θ))) hδ_pos hp
    have hn1 : 0 ≤ |dr v (r, θ)| ^ p := Real.rpow_nonneg (abs_nonneg _) _
    have hn2 : 0 ≤ |dtheta v (r, θ) / a r| ^ p := Real.rpow_nonneg (abs_nonneg _) _
    have hn3 : 0 ≤ 2 * |mixedHessian a v (r, θ)| ^ p := mul_nonneg (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _)
    have har := ha_pos r
    have hdp : 0 ≤ δ ^ (1 - p) := Real.rpow_nonneg (le_of_lt hδ_pos) _
    have hsum3 : |v (r, θ)| + |dr (dr v) (r, θ)| + |angularHessian a v (r, θ)| ≤
        3 * δ + δ ^ (1 - p) * (|v (r, θ)| ^ p + |dr v (r, θ)| ^ p + |dtheta v (r, θ) / a r| ^ p +
          |dr (dr v) (r, θ)| ^ p + 2 * |mixedHessian a v (r, θ)| ^ p +
          |angularHessian a v (r, θ)| ^ p) := by
      have hge : |v (r, θ)| ^ p + |dr (dr v) (r, θ)| ^ p + |angularHessian a v (r, θ)| ^ p ≤
          |v (r, θ)| ^ p + |dr v (r, θ)| ^ p + |dtheta v (r, θ) / a r| ^ p +
            |dr (dr v) (r, θ)| ^ p + 2 * |mixedHessian a v (r, θ)| ^ p +
            |angularHessian a v (r, θ)| ^ p := by linarith
      have hmul_dp := mul_le_mul_of_nonneg_left hge hdp
      linarith
    have hmul_a := mul_le_mul_of_nonneg_left hsum3 (le_of_lt har)
    linarith
  have h1_int : Integrable (fun r => F0 r + Frr r + Fang r) := (hF0_int.add hFrr_int).add hFang_int
  have h2_int : Integrable (fun r => 3 * (2 * Real.pi * a r) * δ + δ ^ (1 - p) * Gtot r) :=
    (((ha_int.const_mul (2 * Real.pi)).const_mul 3).mul_const δ).add (hGtot_int.const_mul (δ ^ (1 - p)))
  have hint_p := integral_mono h1_int h2_int hpt_p
  have hlhs_eq : ∫ r, (F0 r + Frr r + Fang r) = (∫ r, F0 r) + (∫ r, Frr r) + (∫ r, Fang r) := by
    rw [integral_add (f := fun r => F0 r + Frr r) (g := Fang) (hF0_int.add hFrr_int) hFang_int,
      integral_add (f := F0) (g := Frr) hF0_int hFrr_int]
  have hrhs_eq : ∫ r, (3 * (2 * Real.pi * a r) * δ + δ ^ (1 - p) * Gtot r) =
      3 * (2 * Real.pi * A) * δ + δ ^ (1 - p) * ∫ r, Gtot r := by
    rw [integral_add (f := fun r => 3 * (2 * Real.pi * a r) * δ) (g := fun r => δ ^ (1 - p) * Gtot r)
      (((ha_int.const_mul (2 * Real.pi)).const_mul 3).mul_const δ)
      (hGtot_int.const_mul (δ ^ (1 - p))), integral_mul_const, integral_const_mul,
      integral_const_mul, integral_const_mul]
  rw [hlhs_eq, hrhs_eq] at hint_p
  have h3δ : 3 * (2 * Real.pi * A) * δ = c1 / 2 := by
    dsimp only [δ]
    have hne : (12 * Real.pi * A : ℝ) ≠ 0 := by positivity
    field_simp [hne]
    ring
  have hG_ge : c1 / 2 ≤ δ ^ (1 - p) * ∫ r, Gtot r := by linarith
  have hfinal : c1 / 2 * δ ^ (p - 1) ≤ ∫ r, Gtot r := by
    have hmul := mul_le_mul_of_nonneg_right hG_ge (Real.rpow_nonneg (le_of_lt hδ_pos) (p - 1))
    have hprod : δ ^ (1 - p) * (∫ r, Gtot r) * δ ^ (p - 1) = ∫ r, Gtot r := by
      calc δ ^ (1 - p) * (∫ r, Gtot r) * δ ^ (p - 1)
          = (δ ^ (1 - p) * δ ^ (p - 1)) * (∫ r, Gtot r) := by ring
        _ = δ ^ ((1 - p) + (p - 1)) * (∫ r, Gtot r) := by rw [← Real.rpow_add hδ_pos]
        _ = ∫ r, Gtot r := by simp
    linarith
  exact hfinal

-- ============================================================
-- Part 5: 1D du Bois-Reymond lemmas & Conjunct #10 (radial witness f)
-- ============================================================

-- Clean version with strict margin: support ⊆ [-M, M] implies ∫ f = ∫_{-(M+1)}^{M+1} f
lemma integral_eq_interval_of_support_subset {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hsupp : ∀ r, M < |r| → f r = 0) :
    (∫ r, f r) = ∫ r in (-(M + 1))..(M + 1), f r := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro r hr
  have hgt : M < |r| := by
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hr
    rcases hr with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact hsupp r hgt

lemma exists_radius_of_hasCompactSupport {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r, M < |r| → f r = 0 := by
  obtain ⟨R, hR⟩ := hf.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max R 0, le_max_right _ _, fun r hr => ?_⟩
  by_contra hne
  have hmem : r ∈ tsupport f := subset_tsupport f hne
  have hball := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hball
  linarith [le_max_left R 0]

lemma integral_mul_deriv_compact {f g : ℝ → ℝ}
    (hf : ContDiff ℝ smooth f) (hg : ContDiff ℝ smooth g)
    (hsupp : HasCompactSupport g) :
    ∫ r, f r * deriv g r = - ∫ r, deriv f r * g r := by
  obtain ⟨M, hM, hg_supp⟩ := exists_radius_of_hasCompactSupport hsupp
  have hg'_supp : ∀ r, M < |r| → deriv g r = 0 := fun r hr => by
    have hev : g =ᶠ[𝓝 r] (fun _ => (0 : ℝ)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hr] with s hs
      exact hg_supp s hs
    rw [hev.deriv_eq, deriv_const]
  rw [integral_eq_interval_of_support_subset hM (fun r hr => by simp [hg'_supp r hr]),
    integral_eq_interval_of_support_subset hM (fun r hr => by simp [hg_supp r hr])]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := f) (u' := deriv f) (v := g) (v' := deriv g) (a := -(M + 1)) (b := M + 1)
    (fun r _ => (hf.differentiable (by simp)).differentiableAt.hasDerivAt)
    (fun r _ => (hg.differentiable (by simp)).differentiableAt.hasDerivAt)
    ((contDiff_deriv_smooth hf).continuous.intervalIntegrable _ _)
    ((contDiff_deriv_smooth hg).continuous.intervalIntegrable _ _)
  have hg1 : g (M + 1) = 0 := hg_supp (M + 1) (by rw [abs_of_pos (by linarith)]; linarith)
  have hg2 : g (-(M + 1)) = 0 := hg_supp (-(M + 1)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
  simp only [hg1, hg2, mul_zero, sub_self, zero_sub] at hibp
  exact hibp

lemma integral_mul_deriv_c1_compact {f g : ℝ → ℝ}
    (hf_d : ∀ r, HasDerivAt f (deriv f r) r) (hf'_cont : Continuous (deriv f))
    (hg : ContDiff ℝ smooth g) (hsupp : HasCompactSupport g) :
    ∫ r, f r * deriv g r = - ∫ r, deriv f r * g r := by
  obtain ⟨M, hM, hg_supp⟩ := exists_radius_of_hasCompactSupport hsupp
  have hg'_supp : ∀ r, M < |r| → deriv g r = 0 := fun r hr => by
    have hev : g =ᶠ[𝓝 r] (fun _ => (0 : ℝ)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hr] with s hs
      exact hg_supp s hs
    rw [hev.deriv_eq, deriv_const]
  rw [integral_eq_interval_of_support_subset hM (fun r hr => by simp [hg'_supp r hr]),
    integral_eq_interval_of_support_subset hM (fun r hr => by simp [hg_supp r hr])]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := f) (u' := deriv f) (v := g) (v' := deriv g) (a := -(M + 1)) (b := M + 1)
    (fun r _ => hf_d r)
    (fun r _ => (hg.differentiable (by simp)).differentiableAt.hasDerivAt)
    (hf'_cont.intervalIntegrable _ _)
    ((contDiff_deriv_smooth hg).continuous.intervalIntegrable _ _)
  have hg1 : g (M + 1) = 0 := hg_supp (M + 1) (by rw [abs_of_pos (by linarith)]; linarith)
  have hg2 : g (-(M + 1)) = 0 := hg_supp (-(M + 1)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
  simp only [hg1, hg2, mul_zero, sub_self, zero_sub] at hibp
  exact hibp

lemma antideriv_compact_of_integral_zero {ψ : ℝ → ℝ}
    (hψ_cd : ContDiff ℝ smooth ψ) (hψ_supp : HasCompactSupport ψ)
    (hψ_int : ∫ r, ψ r = 0) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ smooth φ ∧ HasCompactSupport φ ∧ deriv φ = ψ := by
  obtain ⟨M, hM, hM_supp⟩ := exists_radius_of_hasCompactSupport hψ_supp
  let N : ℝ := M + 1
  let φ : ℝ → ℝ := fun r => ∫ t in (-N)..r, ψ t
  have hφ_d : ∀ r, HasDerivAt φ (ψ r) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right (hψ_cd.continuous.intervalIntegrable _ _)
      (hψ_cd.continuous.stronglyMeasurableAtFilter _ _) hψ_cd.continuous.continuousAt
  have hφ_cd : ContDiff ℝ smooth φ := contDiff_smooth_of_hasDerivAt hφ_d hψ_cd
  have hφ_supp : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -N) (b := N)) fun r hr => ?_
    by_contra hnot
    apply hr
    simp only [mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with h | h
    · dsimp only [φ]
      refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_ge (le_of_lt h)] at ht
      exact hM_supp t (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2])
    · dsimp only [φ]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hψ_cd.continuous.intervalIntegrable (μ := volume) (-N) N)
        (hψ_cd.continuous.intervalIntegrable (μ := volume) N r)
      have hpart1 : ∫ t in (-N)..N, ψ t = 0 := by
        rw [← integral_eq_interval_of_support_subset hM hM_supp, hψ_int]
      have hpart2 : ∫ t in N..r, ψ t = 0 := by
        refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
        rw [uIcc_of_le (le_of_lt h)] at ht
        exact hM_supp t (by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1])
      linarith
  exact ⟨φ, hφ_cd, hφ_supp, funext fun r => (hφ_d r).deriv⟩

lemma duBoisReymond1 {h : ℝ → ℝ} (hh : LocallyIntegrable h volume)
    (horth : ∀ φ : ℝ → ℝ, ContDiff ℝ smooth φ → HasCompactSupport φ → ∫ r, deriv φ r * h r = 0) :
    ∃ c : ℝ, h =ᵐ[volume] fun _ => c := by
  let c : ℝ := ∫ r, kernel r * h r
  refine ⟨c, ?_⟩
  have hsub_loc : LocallyIntegrable (fun r => h r - c) volume :=
    hh.sub (continuous_const.locallyIntegrable)
  have hzero : ∀ (ψ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ r, ψ r • (h r - c) = 0 := by
    intro ψ hψ_cd hψ_supp
    have hψ_sm : ContDiff ℝ smooth ψ := hψ_cd
    let Iψ : ℝ := ∫ t, ψ t
    let ψt : ℝ → ℝ := fun r => ψ r - Iψ * kernel r
    have hψt_cd : ContDiff ℝ smooth ψt := hψ_sm.sub (contDiff_const.mul contDiff_kernel)
    have hψt_supp : HasCompactSupport ψt :=
      hψ_supp.sub (hasCompactSupport_kernel.mul_left)
    have hψt_int : ∫ r, ψt r = 0 := by
      dsimp only [ψt]
      rw [integral_sub (hψ_sm.continuous.integrable_of_hasCompactSupport hψ_supp)
        (integrable_kernel.const_mul Iψ), integral_const_mul, integral_kernel, mul_one, sub_self]
    obtain ⟨φ, hφ_cd, hφ_supp, hφ_d⟩ := antideriv_compact_of_integral_zero hψt_cd hψt_supp hψt_int
    have h0 := horth φ hφ_cd hφ_supp
    rw [hφ_d] at h0
    have hint1 : Integrable (fun r => ψ r * h r) := by
      have := hh.integrable_smul_left_of_hasCompactSupport hψ_sm.continuous hψ_supp
      simpa [smul_eq_mul] using this
    have hint2 : Integrable (fun r => (Iψ * kernel r) * h r) := by
      have := hh.integrable_smul_left_of_hasCompactSupport (g := fun r => Iψ * kernel r)
        (continuous_const.mul contDiff_kernel.continuous) hasCompactSupport_kernel.mul_left
      simpa [smul_eq_mul] using this
    have hint3 : Integrable (fun r => ψ r * c) :=
      (hψ_sm.continuous.integrable_of_hasCompactSupport hψ_supp).mul_const c
    have heq1 : ∫ r, ψt r * h r = (∫ r, ψ r * h r) - Iψ * c := by
      have hfun : (fun r => ψt r * h r) = fun r => ψ r * h r - (Iψ * kernel r) * h r := by
        funext r; dsimp only [ψt]; ring
      rw [hfun, integral_sub hint1 hint2]
      have hfun2 : (fun r => (Iψ * kernel r) * h r) = fun r => Iψ * (kernel r * h r) := by
        funext r; ring
      rw [hfun2, integral_const_mul]
    have heq2 : ∫ r, ψ r • (h r - c) = (∫ r, ψ r * h r) - Iψ * c := by
      have hfun : (fun r => ψ r • (h r - c)) = fun r => ψ r * h r - ψ r * c := by
        funext r; simp [smul_eq_mul, mul_sub]
      rw [hfun, integral_sub hint1 hint3, integral_mul_const]
    linarith
  have hae := ae_eq_zero_of_integral_contDiff_smul_eq_zero hsub_loc hzero
  filter_upwards [hae] with r hr
  linarith

lemma duBoisReymond2 {h : ℝ → ℝ} (hh : LocallyIntegrable h volume)
    (horth : ∀ φ : ℝ → ℝ, ContDiff ℝ smooth φ → HasCompactSupport φ →
      ∫ r, deriv (deriv φ) r * h r = 0) :
    ∃ c₀ c₁ : ℝ, h =ᵐ[volume] fun r => c₀ + c₁ * r := by
  let mA : ℝ := ∫ r, r * kernel r
  let ηB : ℝ → ℝ := fun r => kernel (r - 1)
  have hηB_cd : ContDiff ℝ smooth ηB := contDiff_kernel.comp (contDiff_id.sub contDiff_const)
  have hηB_supp : HasCompactSupport ηB :=
    hasCompactSupport_kernel.comp_homeomorph (Homeomorph.subRight (1 : ℝ))
  have hηB_int : ∫ r, ηB r = 1 := by
    dsimp only [ηB]
    rw [MeasureTheory.integral_sub_right_eq_self (μ := volume) kernel (1 : ℝ), integral_kernel]
  have hηB_mom : ∫ r, r * ηB r = mA + 1 := by
    dsimp only [ηB, mA]
    have hsub := MeasureTheory.integral_sub_right_eq_self (μ := volume) (fun t => (t + 1) * kernel t) (1 : ℝ)
    have hfun : (fun r => (r - 1 + 1) * kernel (r - 1)) = fun r => r * kernel (r - 1) := by
      funext r; ring
    rw [hfun] at hsub
    rw [hsub]
    have hadd : (fun t => (t + 1) * kernel t) = fun t => t * kernel t + kernel t := by
      funext t; ring
    rw [hadd, integral_add (f := fun t => t * kernel t) (g := kernel)
      ((continuous_id.mul contDiff_kernel.continuous).integrable_of_hasCompactSupport hasCompactSupport_kernel.mul_left)
      integrable_kernel, integral_kernel]
  let η₁ : ℝ → ℝ := fun r => ηB r - kernel r
  let η₀ : ℝ → ℝ := fun r => kernel r - mA * η₁ r
  have hη₁_cd : ContDiff ℝ smooth η₁ := hηB_cd.sub contDiff_kernel
  have hη₁_supp : HasCompactSupport η₁ := hηB_supp.sub hasCompactSupport_kernel
  have hη₀_cd : ContDiff ℝ smooth η₀ := contDiff_kernel.sub (contDiff_const.mul hη₁_cd)
  have hη₀_supp : HasCompactSupport η₀ := hasCompactSupport_kernel.sub hη₁_supp.mul_left
  have hη₁_int : ∫ r, η₁ r = 0 := by
    dsimp only [η₁]
    rw [integral_sub (hηB_cd.continuous.integrable_of_hasCompactSupport hηB_supp) integrable_kernel,
      hηB_int, integral_kernel, sub_self]
  have hη₁_mom : ∫ r, r * η₁ r = 1 := by
    dsimp only [η₁]
    have hfun : (fun r => r * (ηB r - kernel r)) = fun r => r * ηB r - r * kernel r := by
      funext r; ring
    rw [hfun, integral_sub (f := fun r => r * ηB r) (g := fun r => r * kernel r)
      ((continuous_id.mul hηB_cd.continuous).integrable_of_hasCompactSupport hηB_supp.mul_left)
      ((continuous_id.mul contDiff_kernel.continuous).integrable_of_hasCompactSupport hasCompactSupport_kernel.mul_left),
      hηB_mom]
    dsimp only [mA]; ring
  have hη₀_int : ∫ r, η₀ r = 1 := by
    dsimp only [η₀]
    rw [integral_sub integrable_kernel ((hη₁_cd.continuous.integrable_of_hasCompactSupport hη₁_supp).const_mul mA),
      integral_const_mul, integral_kernel, hη₁_int, mul_zero, sub_zero]
  have hη₀_mom : ∫ r, r * η₀ r = 0 := by
    dsimp only [η₀]
    have hfun : (fun r => r * (kernel r - mA * η₁ r)) = fun r => r * kernel r - mA * (r * η₁ r) := by
      funext r; ring
    rw [hfun, integral_sub (f := fun r => r * kernel r) (g := fun r => mA * (r * η₁ r))
      ((continuous_id.mul contDiff_kernel.continuous).integrable_of_hasCompactSupport hasCompactSupport_kernel.mul_left)
      (((continuous_id.mul hη₁_cd.continuous).integrable_of_hasCompactSupport hη₁_supp.mul_left).const_mul mA),
      integral_const_mul, hη₁_mom, mul_one]
    dsimp only [mA]; ring
  let c₀ : ℝ := ∫ r, η₀ r * h r
  let c₁ : ℝ := ∫ r, η₁ r * h r
  refine ⟨c₀, c₁, ?_⟩
  have hsub_loc : LocallyIntegrable (fun r => h r - (c₀ + c₁ * r)) volume :=
    hh.sub ((continuous_const.add (continuous_const.mul continuous_id)).locallyIntegrable)
  have hzero : ∀ (ψ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ r, ψ r • (h r - (c₀ + c₁ * r)) = 0 := by
    intro ψ hψ_cd hψ_supp
    have hψ_sm : ContDiff ℝ smooth ψ := hψ_cd
    let I₀ : ℝ := ∫ t, ψ t
    let I₁ : ℝ := ∫ t, t * ψ t
    let ψt : ℝ → ℝ := fun r => ψ r - I₀ * η₀ r - I₁ * η₁ r
    have hψt_cd : ContDiff ℝ smooth ψt :=
      (hψ_sm.sub (contDiff_const.mul hη₀_cd)).sub (contDiff_const.mul hη₁_cd)
    have hψt_supp : HasCompactSupport ψt :=
      (hψ_supp.sub hη₀_supp.mul_left).sub hη₁_supp.mul_left
    have hψ_int_f : Integrable ψ := hψ_sm.continuous.integrable_of_hasCompactSupport hψ_supp
    have hη₀_int_f : Integrable η₀ := hη₀_cd.continuous.integrable_of_hasCompactSupport hη₀_supp
    have hη₁_int_f : Integrable η₁ := hη₁_cd.continuous.integrable_of_hasCompactSupport hη₁_supp
    have hψt_int : ∫ r, ψt r = 0 := by
      dsimp only [ψt]
      rw [integral_sub (f := fun r => ψ r - I₀ * η₀ r) (g := fun r => I₁ * η₁ r)
        (hψ_int_f.sub (hη₀_int_f.const_mul I₀)) (hη₁_int_f.const_mul I₁),
        integral_sub (f := ψ) (g := fun r => I₀ * η₀ r) hψ_int_f (hη₀_int_f.const_mul I₀),
        integral_const_mul, integral_const_mul, hη₀_int, hη₁_int]
      dsimp only [I₀]; ring
    have hψt_mom : ∫ r, r * ψt r = 0 := by
      have hfun : (fun r => r * ψt r) = fun r => (r * ψ r - I₀ * (r * η₀ r)) - I₁ * (r * η₁ r) := by
        funext r; dsimp only [ψt]; ring
      rw [hfun]
      have hi1 : Integrable (fun r => r * ψ r) :=
        (continuous_id.mul hψ_sm.continuous).integrable_of_hasCompactSupport hψ_supp.mul_left
      have hi2 : Integrable (fun r => r * η₀ r) :=
        (continuous_id.mul hη₀_cd.continuous).integrable_of_hasCompactSupport hη₀_supp.mul_left
      have hi3 : Integrable (fun r => r * η₁ r) :=
        (continuous_id.mul hη₁_cd.continuous).integrable_of_hasCompactSupport hη₁_supp.mul_left
      rw [integral_sub (f := fun r => r * ψ r - I₀ * (r * η₀ r)) (g := fun r => I₁ * (r * η₁ r))
        (hi1.sub (hi2.const_mul I₀)) (hi3.const_mul I₁),
        integral_sub (f := fun r => r * ψ r) (g := fun r => I₀ * (r * η₀ r)) hi1 (hi2.const_mul I₀),
        integral_const_mul, integral_const_mul, hη₀_mom, hη₁_mom]
      dsimp only [I₁]; ring
    obtain ⟨φ₁, hφ₁_cd, hφ₁_supp, hφ₁_d⟩ := antideriv_compact_of_integral_zero hψt_cd hψt_supp hψt_int
    have hφ₁_int : ∫ r, φ₁ r = 0 := by
      have hibp := integral_mul_deriv_compact (f := fun r => r) (g := φ₁) contDiff_id hφ₁_cd hφ₁_supp
      have hid : deriv (fun r : ℝ => r) = fun _ => 1 := funext fun r => deriv_id r
      rw [hφ₁_d, hid] at hibp
      have h1 : ∫ r, (1 : ℝ) * φ₁ r = ∫ r, φ₁ r := by simp
      linarith
    obtain ⟨φ, hφ_cd, hφ_supp, hφ_d⟩ := antideriv_compact_of_integral_zero hφ₁_cd hφ₁_supp hφ₁_int
    have h0 := horth φ hφ_cd hφ_supp
    rw [hφ_d, hφ₁_d] at h0
    have hint1 : Integrable (fun r => ψ r * h r) := by
      simpa [smul_eq_mul] using hh.integrable_smul_left_of_hasCompactSupport (g := ψ) hψ_sm.continuous hψ_supp
    have hint2 : Integrable (fun r => (I₀ * η₀ r) * h r) := by
      simpa [smul_eq_mul] using hh.integrable_smul_left_of_hasCompactSupport (g := fun r => I₀ * η₀ r)
        (continuous_const.mul hη₀_cd.continuous) hη₀_supp.mul_left
    have hint3 : Integrable (fun r => (I₁ * η₁ r) * h r) := by
      simpa [smul_eq_mul] using hh.integrable_smul_left_of_hasCompactSupport (g := fun r => I₁ * η₁ r)
        (continuous_const.mul hη₁_cd.continuous) hη₁_supp.mul_left
    have heq1 : ∫ r, ψt r * h r = (∫ r, ψ r * h r) - I₀ * c₀ - I₁ * c₁ := by
      have hfun : (fun r => ψt r * h r) = fun r => (ψ r * h r - (I₀ * η₀ r) * h r) - (I₁ * η₁ r) * h r := by
        funext r; dsimp only [ψt]; ring
      rw [hfun, integral_sub (f := fun r => ψ r * h r - (I₀ * η₀ r) * h r) (g := fun r => (I₁ * η₁ r) * h r)
        (hint1.sub hint2) hint3,
        integral_sub (f := fun r => ψ r * h r) (g := fun r => (I₀ * η₀ r) * h r) hint1 hint2]
      have hf2 : (fun r => (I₀ * η₀ r) * h r) = fun r => I₀ * (η₀ r * h r) := by funext r; ring
      have hf3 : (fun r => (I₁ * η₁ r) * h r) = fun r => I₁ * (η₁ r * h r) := by funext r; ring
      rw [hf2, hf3, integral_const_mul, integral_const_mul]
    have heq2 : ∫ r, ψ r • (h r - (c₀ + c₁ * r)) = (∫ r, ψ r * h r) - I₀ * c₀ - I₁ * c₁ := by
      have hfun : (fun r => ψ r • (h r - (c₀ + c₁ * r))) =
          fun r => (ψ r * h r - ψ r * c₀) - c₁ * (r * ψ r) := by
        funext r; simp only [smul_eq_mul]; ring
      have hi_m : Integrable (fun r => r * ψ r) :=
        (continuous_id.mul hψ_sm.continuous).integrable_of_hasCompactSupport hψ_supp.mul_left
      rw [hfun, integral_sub (f := fun r => ψ r * h r - ψ r * c₀) (g := fun r => c₁ * (r * ψ r))
        (hint1.sub (hψ_int_f.mul_const c₀)) (hi_m.const_mul c₁),
        integral_sub (f := fun r => ψ r * h r) (g := fun r => ψ r * c₀) hint1 (hψ_int_f.mul_const c₀),
        integral_mul_const, integral_const_mul]
      dsimp only [I₀, I₁]; ring
    linarith
  have hae := ae_eq_zero_of_integral_contDiff_smul_eq_zero hsub_loc hzero
  filter_upwards [hae] with r hr
  linarith

-- Helper: locally integrable from Lp ℝ 2
lemma locallyIntegrable_of_memLp_two {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    LocallyIntegrable f volume :=
  hf.locallyIntegrable (by norm_num)

-- Helper: C^n of antiderivative ∫_0^r q
lemma contDiff_intervalIntegral_zero {q : ℝ → ℝ} {n : ℕ} (hq : ContDiff ℝ (n : WithTop ℕ∞) q) :
    ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (fun r => ∫ t in (0 : ℝ)..r, q t) := by
  have hd : ∀ r, HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, q t) (q r) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right (hq.continuous.intervalIntegrable 0 r)
      (hq.continuous.stronglyMeasurableAtFilter _ _) hq.continuous.continuousAt
  have hcast : (((n + 1 : ℕ) : WithTop ℕ∞)) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
  rw [hcast, contDiff_succ_iff_deriv]
  refine ⟨fun r => (hd r).differentiableAt, by simp, ?_⟩
  have heq : deriv (fun r => ∫ t in (0 : ℝ)..r, q t) = q := funext fun r => (hd r).deriv
  rwa [heq]

-- Main Lemma for Conjunct #10: existence of radial orthogonal witness f
set_option maxHeartbeats 800000 in
lemma exists_radial_witness {b : ℝ → ℝ} (hb_cd : ContDiff ℝ smooth b)
    (hb_pos : ∀ r, 0 < b r) (hb_d1 : ∀ r, |deriv b r| ≤ 1 / 100)
    (hb_int : Integrable b) :
    let a := radius b
    ∃ f : ℝ → ℝ, ContDiff ℝ smooth f ∧ FiniteRadialEnergy a f ∧
      Tendsto f atTop (𝓝 1) ∧ Tendsto f atBot (𝓝 1) ∧
      ∀ u : CylinderCoordinates → ℝ, CompactCylinderTest u → testPairing a f u = 0 := by
  set a := radius b
  have ha_cd : ContDiff ℝ smooth a := contDiff_radius hb_cd hb_pos
  have ha_pos : ∀ r, 0 < a r := fun r => lt_of_lt_of_le (by linarith [hb_pos r]) (radius_bounds hb_pos r).1
  have ha_int : Integrable a := integrable_radius hb_cd hb_pos hb_int
  have hA_pos : 0 < ∫ r, a r :=
    integral_pos_of_integrable_nonneg_nonzero (x := (0 : ℝ)) ha_cd.continuous ha_int
      (fun r => le_of_lt (ha_pos r)) (ne_of_gt (ha_pos 0))
  set A : ℝ := ∫ r, a r
  -- Hilbert space E = PiLp 2 (Fin 4 → Lp ℝ 2 volume)
  let E := PiLp 2 (fun _ : Fin 4 => Lp ℝ 2 (volume : Measure ℝ))
  have hsq_mem : MemLp (fun r => Real.sqrt (a r)) 2 volume := by
    have hmeas : AEStronglyMeasurable (fun r => Real.sqrt (a r)) volume :=
      (Real.continuous_sqrt.comp ha_cd.continuous).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hmeas]
    exact ha_int.congr (Filter.Eventually.of_forall fun r => (Real.sq_sqrt (le_of_lt (ha_pos r))).symm)
  let sqA : Lp ℝ 2 (volume : Measure ℝ) := hsq_mem.toLp (fun r => Real.sqrt (a r))
  have hsqA_norm : ‖sqA‖ = Real.sqrt A := by
    have hinner : inner ℝ sqA sqA = A := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hsq_mem.coeFn_toLp] with r hr
      rw [hr, RCLike.inner_apply, conj_trivial, Real.mul_self_sqrt (le_of_lt (ha_pos r))]
    rw [← Real.sqrt_sq (norm_nonneg sqA), ← real_inner_self_eq_norm_sq, hinner]
  -- Embedding Φ of smooth compactly supported φ into E
  have hΦ_mem : ∀ (φ : ℝ → ℝ), ContDiff ℝ smooth φ → HasCompactSupport φ →
      MemLp (fun r => Real.sqrt (a r) * φ r) 2 volume ∧
      MemLp (fun r => Real.sqrt (a r) * deriv φ r) 2 volume ∧
      MemLp (fun r => Real.sqrt (a r) * deriv (deriv φ) r) 2 volume ∧
      MemLp (fun r => (deriv a r / Real.sqrt (a r)) * deriv φ r) 2 volume := by
    intro φ hcd hsupp
    have hsupp1 : HasCompactSupport (deriv φ) := by
      obtain ⟨M, _, hM⟩ := exists_radius_of_hasCompactSupport hsupp
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M)) fun r hr => ?_
      by_contra hnot
      have hgt : M < |r| := by
        simp only [mem_Icc, not_and_or, not_le] at hnot
        rcases hnot with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hev : φ =ᶠ[𝓝 r] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
        exact hM s hs
      exact hr (by rw [hev.deriv_eq, deriv_const])
    have hsupp2 : HasCompactSupport (deriv (deriv φ)) := by
      obtain ⟨M, _, hM⟩ := exists_radius_of_hasCompactSupport hsupp1
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M)) fun r hr => ?_
      by_contra hnot
      have hgt : M < |r| := by
        simp only [mem_Icc, not_and_or, not_le] at hnot
        rcases hnot with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hev : deriv φ =ᶠ[𝓝 r] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
        exact hM s hs
      exact hr (by rw [hev.deriv_eq, deriv_const])
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ((Real.continuous_sqrt.comp ha_cd.continuous).mul hcd.continuous).memLp_of_hasCompactSupport
        hsupp.mul_left
    · exact ((Real.continuous_sqrt.comp ha_cd.continuous).mul (contDiff_deriv_smooth hcd).continuous).memLp_of_hasCompactSupport
        hsupp1.mul_left
    · exact ((Real.continuous_sqrt.comp ha_cd.continuous).mul
        (contDiff_deriv_smooth (contDiff_deriv_smooth hcd)).continuous).memLp_of_hasCompactSupport
        hsupp2.mul_left
    · exact (((contDiff_deriv_smooth ha_cd).continuous.div (Real.continuous_sqrt.comp ha_cd.continuous)
        (fun r => ne_of_gt (Real.sqrt_pos.mpr (ha_pos r)))).mul
        (contDiff_deriv_smooth hcd).continuous).memLp_of_hasCompactSupport hsupp1.mul_left
  let Φ : ∀ (φ : ℝ → ℝ), ContDiff ℝ smooth φ → HasCompactSupport φ → E := fun φ hcd hsupp =>
    WithLp.toLp 2 fun i : Fin 4 =>
      match i with
      | 0 => (hΦ_mem φ hcd hsupp).1.toLp _
      | 1 => (hΦ_mem φ hcd hsupp).2.1.toLp _
      | 2 => (hΦ_mem φ hcd hsupp).2.2.1.toLp _
      | 3 => (hΦ_mem φ hcd hsupp).2.2.2.toLp _
  -- Linearity of Φ
  have hΦ_add : ∀ (φ₁ φ₂ : ℝ → ℝ) (h1 : ContDiff ℝ smooth φ₁) (s1 : HasCompactSupport φ₁)
      (h2 : ContDiff ℝ smooth φ₂) (s2 : HasCompactSupport φ₂),
      Φ (fun r => φ₁ r + φ₂ r) (h1.add h2) (s1.add s2) = Φ φ₁ h1 s1 + Φ φ₂ h2 s2 := by
    intro φ₁ φ₂ h1 s1 h2 s2
    refine PiLp.ext fun i => ?_
    fin_cases i
    · refine Lp.ext_iff.mpr ?_
      filter_upwards [(hΦ_mem _ (h1.add h2) (s1.add s2)).1.coeFn_toLp,
        (hΦ_mem _ h1 s1).1.coeFn_toLp, (hΦ_mem _ h2 s2).1.coeFn_toLp,
        Lp.coeFn_add ((hΦ_mem _ h1 s1).1.toLp _) ((hΦ_mem _ h2 s2).1.toLp _)] with r hr0 hr1 hr2 hr3
      change ((hΦ_mem _ (h1.add h2) (s1.add s2)).1.toLp _) r =
        (((hΦ_mem _ h1 s1).1.toLp _) + ((hΦ_mem _ h2 s2).1.toLp _)) r
      rw [hr0, hr3, Pi.add_apply, hr1, hr2]; ring
    · refine Lp.ext_iff.mpr ?_
      filter_upwards [(hΦ_mem _ (h1.add h2) (s1.add s2)).2.1.coeFn_toLp,
        (hΦ_mem _ h1 s1).2.1.coeFn_toLp, (hΦ_mem _ h2 s2).2.1.coeFn_toLp,
        Lp.coeFn_add ((hΦ_mem _ h1 s1).2.1.toLp _) ((hΦ_mem _ h2 s2).2.1.toLp _)] with r hr0 hr1 hr2 hr3
      change ((hΦ_mem _ (h1.add h2) (s1.add s2)).2.1.toLp _) r =
        (((hΦ_mem _ h1 s1).2.1.toLp _) + ((hΦ_mem _ h2 s2).2.1.toLp _)) r
      have hd : deriv (fun x => φ₁ x + φ₂ x) r = deriv φ₁ r + deriv φ₂ r :=
        (((h1.differentiable (by simp)).differentiableAt.hasDerivAt).add
          ((h2.differentiable (by simp)).differentiableAt.hasDerivAt)).deriv
      rw [hr0, hr3, Pi.add_apply, hr1, hr2, hd]; ring
    · refine Lp.ext_iff.mpr ?_
      filter_upwards [(hΦ_mem _ (h1.add h2) (s1.add s2)).2.2.1.coeFn_toLp,
        (hΦ_mem _ h1 s1).2.2.1.coeFn_toLp, (hΦ_mem _ h2 s2).2.2.1.coeFn_toLp,
        Lp.coeFn_add ((hΦ_mem _ h1 s1).2.2.1.toLp _) ((hΦ_mem _ h2 s2).2.2.1.toLp _)] with r hr0 hr1 hr2 hr3
      change ((hΦ_mem _ (h1.add h2) (s1.add s2)).2.2.1.toLp _) r =
        (((hΦ_mem _ h1 s1).2.2.1.toLp _) + ((hΦ_mem _ h2 s2).2.2.1.toLp _)) r
      have hd1 : deriv (fun x => φ₁ x + φ₂ x) = fun x => deriv φ₁ x + deriv φ₂ x :=
        funext fun x => (((h1.differentiable (by simp)).differentiableAt.hasDerivAt).add
          ((h2.differentiable (by simp)).differentiableAt.hasDerivAt)).deriv
      have hd2 : deriv (fun x => deriv φ₁ x + deriv φ₂ x) r = deriv (deriv φ₁) r + deriv (deriv φ₂) r :=
        ((((contDiff_deriv_smooth h1).differentiable (by simp)).differentiableAt.hasDerivAt).add
          (((contDiff_deriv_smooth h2).differentiable (by simp)).differentiableAt.hasDerivAt)).deriv
      rw [hr0, hr3, Pi.add_apply, hr1, hr2, hd1, hd2]; ring
    · refine Lp.ext_iff.mpr ?_
      filter_upwards [(hΦ_mem _ (h1.add h2) (s1.add s2)).2.2.2.coeFn_toLp,
        (hΦ_mem _ h1 s1).2.2.2.coeFn_toLp, (hΦ_mem _ h2 s2).2.2.2.coeFn_toLp,
        Lp.coeFn_add ((hΦ_mem _ h1 s1).2.2.2.toLp _) ((hΦ_mem _ h2 s2).2.2.2.toLp _)] with r hr0 hr1 hr2 hr3
      change ((hΦ_mem _ (h1.add h2) (s1.add s2)).2.2.2.toLp _) r =
        (((hΦ_mem _ h1 s1).2.2.2.toLp _) + ((hΦ_mem _ h2 s2).2.2.2.toLp _)) r
      have hd : deriv (fun x => φ₁ x + φ₂ x) r = deriv φ₁ r + deriv φ₂ r :=
        (((h1.differentiable (by simp)).differentiableAt.hasDerivAt).add
          ((h2.differentiable (by simp)).differentiableAt.hasDerivAt)).deriv
      rw [hr0, hr3, Pi.add_apply, hr1, hr2, hd]; ring
  have hΦ_smul : ∀ (c : ℝ) (φ : ℝ → ℝ) (h1 : ContDiff ℝ smooth φ) (s1 : HasCompactSupport φ),
      Φ (fun r => c * φ r) (contDiff_const.mul h1) (s1.mul_left) = c • Φ φ h1 s1 := by
    intro c φ h1 s1
    refine PiLp.ext fun i => ?_
    fin_cases i
    · refine Lp.ext_iff.mpr ?_
      filter_upwards [(hΦ_mem _ (contDiff_const.mul h1) s1.mul_left).1.coeFn_toLp,
        (hΦ_mem _ h1 s1).1.coeFn_toLp, Lp.coeFn_smul c ((hΦ_mem _ h1 s1).1.toLp _)] with r hr0 hr1 hr2
      change ((hΦ_mem _ (contDiff_const.mul h1) s1.mul_left).1.toLp _) r = (c • ((hΦ_mem _ h1 s1).1.toLp _)) r
      rw [hr0, hr2, Pi.smul_apply, smul_eq_mul, hr1]; ring
    · refine Lp.ext_iff.mpr ?_
      filter_upwards [(hΦ_mem _ (contDiff_const.mul h1) s1.mul_left).2.1.coeFn_toLp,
        (hΦ_mem _ h1 s1).2.1.coeFn_toLp, Lp.coeFn_smul c ((hΦ_mem _ h1 s1).2.1.toLp _)] with r hr0 hr1 hr2
      change ((hΦ_mem _ (contDiff_const.mul h1) s1.mul_left).2.1.toLp _) r = (c • ((hΦ_mem _ h1 s1).2.1.toLp _)) r
      rw [hr0, hr2, Pi.smul_apply, smul_eq_mul, hr1, deriv_const_mul c ((h1.differentiable (by simp)).differentiableAt)]; ring
    · refine Lp.ext_iff.mpr ?_
      filter_upwards [(hΦ_mem _ (contDiff_const.mul h1) s1.mul_left).2.2.1.coeFn_toLp,
        (hΦ_mem _ h1 s1).2.2.1.coeFn_toLp, Lp.coeFn_smul c ((hΦ_mem _ h1 s1).2.2.1.toLp _)] with r hr0 hr1 hr2
      change ((hΦ_mem _ (contDiff_const.mul h1) s1.mul_left).2.2.1.toLp _) r = (c • ((hΦ_mem _ h1 s1).2.2.1.toLp _)) r
      have hd1 : deriv (fun x => c * φ x) = fun x => c * deriv φ x :=
        funext fun x => deriv_const_mul c ((h1.differentiable (by simp)).differentiableAt)
      rw [hr0, hr2, Pi.smul_apply, smul_eq_mul, hr1, hd1,
        deriv_const_mul c (((contDiff_deriv_smooth h1).differentiable (by simp)).differentiableAt)]; ring
    · refine Lp.ext_iff.mpr ?_
      filter_upwards [(hΦ_mem _ (contDiff_const.mul h1) s1.mul_left).2.2.2.coeFn_toLp,
        (hΦ_mem _ h1 s1).2.2.2.coeFn_toLp, Lp.coeFn_smul c ((hΦ_mem _ h1 s1).2.2.2.toLp _)] with r hr0 hr1 hr2
      change ((hΦ_mem _ (contDiff_const.mul h1) s1.mul_left).2.2.2.toLp _) r = (c • ((hΦ_mem _ h1 s1).2.2.2.toLp _)) r
      rw [hr0, hr2, Pi.smul_apply, smul_eq_mul, hr1, deriv_const_mul c ((h1.differentiable (by simp)).differentiableAt)]; ring
  -- Submodule V0 of images Φ(φ) and its closure V
  let V₀ : Submodule ℝ E := {
    carrier := {x : E | ∃ (φ : ℝ → ℝ) (hcd : ContDiff ℝ smooth φ) (hsupp : HasCompactSupport φ), x = Φ φ hcd hsupp}
    zero_mem' := by
      refine ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero, ?_⟩
      refine PiLp.ext fun i => ?_
      fin_cases i
      · refine Lp.ext_iff.mpr ?_
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ),
          (hΦ_mem (fun _ => 0) contDiff_const HasCompactSupport.zero).1.coeFn_toLp] with r hz h0
        change (0 : Lp ℝ 2 (volume : Measure ℝ)) r = ((hΦ_mem (fun _ => 0) contDiff_const HasCompactSupport.zero).1.toLp _) r
        rw [hz, h0]; simp
      · refine Lp.ext_iff.mpr ?_
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ),
          (hΦ_mem (fun _ => 0) contDiff_const HasCompactSupport.zero).2.1.coeFn_toLp] with r hz h1
        change (0 : Lp ℝ 2 (volume : Measure ℝ)) r = ((hΦ_mem (fun _ => 0) contDiff_const HasCompactSupport.zero).2.1.toLp _) r
        rw [hz, h1]; simp
      · refine Lp.ext_iff.mpr ?_
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ),
          (hΦ_mem (fun _ => 0) contDiff_const HasCompactSupport.zero).2.2.1.coeFn_toLp] with r hz h2
        change (0 : Lp ℝ 2 (volume : Measure ℝ)) r = ((hΦ_mem (fun _ => 0) contDiff_const HasCompactSupport.zero).2.2.1.toLp _) r
        rw [hz, h2]; simp
      · refine Lp.ext_iff.mpr ?_
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ),
          (hΦ_mem (fun _ => 0) contDiff_const HasCompactSupport.zero).2.2.2.coeFn_toLp] with r hz h3
        change (0 : Lp ℝ 2 (volume : Measure ℝ)) r = ((hΦ_mem (fun _ => 0) contDiff_const HasCompactSupport.zero).2.2.2.toLp _) r
        rw [hz, h3]; simp
    add_mem' := by
      rintro _ _ ⟨φ₁, h1, s1, rfl⟩ ⟨φ₂, h2, s2, rfl⟩
      exact ⟨fun r => φ₁ r + φ₂ r, h1.add h2, s1.add s2, (hΦ_add φ₁ φ₂ h1 s1 h2 s2).symm⟩
    smul_mem' := by
      rintro c _ ⟨φ, h1, s1, rfl⟩
      exact ⟨fun r => c * φ r, contDiff_const.mul h1, s1.mul_left, (hΦ_smul c φ h1 s1).symm⟩
  }
  let V : Submodule ℝ E := V₀.topologicalClosure
  haveI : CompleteSpace V := (Submodule.isClosed_topologicalClosure V₀).completeSpace_coe
  let e₁ : E := WithLp.toLp 2 fun i : Fin 4 =>
    match i with
    | 0 => sqA
    | 1 => 0
    | 2 => 0
    | 3 => 0
  let w_vec : E := V.starProjection e₁
  let v : E := e₁ - w_vec
  have hw_mem : w_vec ∈ V := Submodule.starProjection_apply_mem V e₁
  have hv_orth : v ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal e₁
  -- Uniform bound on φ from ‖Φ φ‖
  have hsup_E : ∀ (φ : ℝ → ℝ) (hcd : ContDiff ℝ smooth φ) (hsupp : HasCompactSupport φ) (r : ℝ),
      |φ r| ≤ 18 * Real.sqrt A * ‖Φ φ hcd hsupp‖ := by
    intro φ hcd hsupp r
    obtain ⟨R, hR, hR_supp⟩ := exists_radius_of_hasCompactSupport hsupp
    have hsob := l1_sobolev_bound hb_cd hb_pos hb_d1 hcd hR hR_supp
    have hsup := sup_bound_of_l1 hcd hR hR_supp r
    have hcomp_norm : ∀ i : Fin 4, ‖(Φ φ hcd hsupp) i‖ ≤ ‖Φ φ hcd hsupp‖ := fun i =>
      PiLp.norm_apply_le (Φ φ hcd hsupp) i
    -- Cauchy-Schwarz for ∫ |a'| * |φ'| ≤ √A * ‖(Φ φ) 3‖
    have hcs3 : ∫ t, |deriv a t| * |deriv φ t| ≤ Real.sqrt A * ‖(Φ φ hcd hsupp) 3‖ := by
      have habs_mem : MemLp (fun t => |(deriv a t / Real.sqrt (a t)) * deriv φ t|) 2 volume :=
        (hΦ_mem φ hcd hsupp).2.2.2.abs
      let g3 : Lp ℝ 2 (volume : Measure ℝ) := habs_mem.toLp _
      have hg3_norm : ‖g3‖ = ‖(Φ φ hcd hsupp) 3‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        congr 1
        refine eLpNorm_congr_norm_ae ?_
        filter_upwards [habs_mem.coeFn_toLp, (hΦ_mem φ hcd hsupp).2.2.2.coeFn_toLp] with t ht1 ht2
        change ‖g3 t‖ = ‖((hΦ_mem φ hcd hsupp).2.2.2.toLp _) t‖
        rw [ht1, ht2, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
      have hinner : inner ℝ sqA g3 = ∫ t, |deriv a t| * |deriv φ t| := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hsq_mem.coeFn_toLp, habs_mem.coeFn_toLp] with t ht1 ht2
        rw [ht1, ht2, RCLike.inner_apply, conj_trivial, abs_mul, abs_div,
          abs_of_pos (Real.sqrt_pos.mpr (ha_pos t))]
        have hsne : Real.sqrt (a t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (ha_pos t))
        field_simp [hsne]
      calc ∫ t, |deriv a t| * |deriv φ t| = inner ℝ sqA g3 := hinner.symm
        _ ≤ |inner ℝ sqA g3| := le_abs_self _
        _ ≤ ‖sqA‖ * ‖g3‖ := abs_real_inner_le_norm sqA g3
        _ = Real.sqrt A * ‖(Φ φ hcd hsupp) 3‖ := by rw [hsqA_norm, hg3_norm]
    have hcs2 : ∫ t, a t * |deriv (deriv φ) t| ≤ Real.sqrt A * ‖(Φ φ hcd hsupp) 2‖ := by
      have habs_mem : MemLp (fun t => |Real.sqrt (a t) * deriv (deriv φ) t|) 2 volume :=
        (hΦ_mem φ hcd hsupp).2.2.1.abs
      let g2 : Lp ℝ 2 (volume : Measure ℝ) := habs_mem.toLp _
      have hg2_norm : ‖g2‖ = ‖(Φ φ hcd hsupp) 2‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        congr 1
        refine eLpNorm_congr_norm_ae ?_
        filter_upwards [habs_mem.coeFn_toLp, (hΦ_mem φ hcd hsupp).2.2.1.coeFn_toLp] with t ht1 ht2
        change ‖g2 t‖ = ‖((hΦ_mem φ hcd hsupp).2.2.1.toLp _) t‖
        rw [ht1, ht2, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
      have hinner : inner ℝ sqA g2 = ∫ t, a t * |deriv (deriv φ) t| := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hsq_mem.coeFn_toLp, habs_mem.coeFn_toLp] with t ht1 ht2
        rw [ht1, ht2, RCLike.inner_apply, conj_trivial, abs_mul,
          abs_of_pos (Real.sqrt_pos.mpr (ha_pos t))]
        calc Real.sqrt (a t) * |deriv (deriv φ) t| * Real.sqrt (a t)
            = (Real.sqrt (a t) * Real.sqrt (a t)) * |deriv (deriv φ) t| := by ring
          _ = a t * |deriv (deriv φ) t| := by rw [Real.mul_self_sqrt (le_of_lt (ha_pos t))]
      calc ∫ t, a t * |deriv (deriv φ) t| = inner ℝ sqA g2 := hinner.symm
        _ ≤ |inner ℝ sqA g2| := le_abs_self _
        _ ≤ ‖sqA‖ * ‖g2‖ := abs_real_inner_le_norm sqA g2
        _ = Real.sqrt A * ‖(Φ φ hcd hsupp) 2‖ := by rw [hsqA_norm, hg2_norm]
    have h2n := hcomp_norm 2
    have h3n := hcomp_norm 3
    have hsqA_nn : 0 ≤ Real.sqrt A := Real.sqrt_nonneg A
    nlinarith
  -- Extract sequence φ_n with Φ(φ_n) → w_vec
  have hseq : ∃ (φ : ℕ → ℝ → ℝ) (hcd : ∀ n, ContDiff ℝ smooth (φ n))
      (hsupp : ∀ n, HasCompactSupport (φ n)),
      Tendsto (fun n => Φ (φ n) (hcd n) (hsupp n)) atTop (𝓝 w_vec) := by
    have hmem_cl : w_vec ∈ closure (V₀ : Set E) := hw_mem
    rw [mem_closure_iff_seq_limit] at hmem_cl
    obtain ⟨x, hxV, hx_lim⟩ := hmem_cl
    have hx_ex : ∀ n, ∃ (φ : ℝ → ℝ), ∃ (hcd : ContDiff ℝ smooth φ) (hsupp : HasCompactSupport φ),
        x n = Φ φ hcd hsupp := fun n => hxV n
    choose φ hcd hsupp hxeq using hx_ex
    exact ⟨φ, hcd, hsupp, hx_lim.congr fun n => hxeq n⟩
  obtain ⟨φ, hφ_cd, hφ_supp, hΦ_lim⟩ := hseq
  -- Uniform Cauchyness and uniform limit g of φ_n
  have hφ_uc : UniformCauchySeqOn φ atTop univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have hC_pos : 0 < 18 * Real.sqrt A := mul_pos (by norm_num) (Real.sqrt_pos.mpr hA_pos)
    have hcauchy := Metric.cauchySeq_iff.mp hΦ_lim.cauchySeq (ε / (18 * Real.sqrt A)) (div_pos hε hC_pos)
    obtain ⟨N, hN⟩ := hcauchy
    refine ⟨N, fun n hn m hm r _ => ?_⟩
    rw [Real.dist_eq]
    have hsub_Φ : Φ (fun t => φ n t - φ m t) ((hφ_cd n).sub (hφ_cd m)) ((hφ_supp n).sub (hφ_supp m)) =
        Φ (φ n) (hφ_cd n) (hφ_supp n) - Φ (φ m) (hφ_cd m) (hφ_supp m) := by
      have hneg : (fun t => φ n t - φ m t) = fun t => φ n t + (-1 : ℝ) * φ m t := by funext t; ring
      have h1 := hΦ_add (φ n) (fun t => (-1 : ℝ) * φ m t) (hφ_cd n) (hφ_supp n)
        (contDiff_const.mul (hφ_cd m)) (hφ_supp m).mul_left
      have h2 := hΦ_smul (-1 : ℝ) (φ m) (hφ_cd m) (hφ_supp m)
      have heq_sub : Φ (fun t => φ n t - φ m t) ((hφ_cd n).sub (hφ_cd m)) ((hφ_supp n).sub (hφ_supp m)) =
          Φ (fun t => φ n t + (-1 : ℝ) * φ m t) ((hφ_cd n).add (contDiff_const.mul (hφ_cd m)))
            ((hφ_supp n).add (hφ_supp m).mul_left) := by
        refine PiLp.ext fun i => ?_
        fin_cases i
        · refine Lp.ext_iff.mpr ?_
          filter_upwards [(hΦ_mem _ ((hφ_cd n).sub (hφ_cd m)) ((hφ_supp n).sub (hφ_supp m))).1.coeFn_toLp,
            (hΦ_mem _ ((hφ_cd n).add (contDiff_const.mul (hφ_cd m))) ((hφ_supp n).add (hφ_supp m).mul_left)).1.coeFn_toLp] with t h1 h2
          change ((hΦ_mem _ ((hφ_cd n).sub (hφ_cd m)) ((hφ_supp n).sub (hφ_supp m))).1.toLp _) t =
            ((hΦ_mem _ ((hφ_cd n).add (contDiff_const.mul (hφ_cd m))) ((hφ_supp n).add (hφ_supp m).mul_left)).1.toLp _) t
          rw [h1, h2]; ring
        · refine Lp.ext_iff.mpr ?_
          filter_upwards [(hΦ_mem _ ((hφ_cd n).sub (hφ_cd m)) ((hφ_supp n).sub (hφ_supp m))).2.1.coeFn_toLp,
            (hΦ_mem _ ((hφ_cd n).add (contDiff_const.mul (hφ_cd m))) ((hφ_supp n).add (hφ_supp m).mul_left)).2.1.coeFn_toLp] with t h1 h2
          change ((hΦ_mem _ ((hφ_cd n).sub (hφ_cd m)) ((hφ_supp n).sub (hφ_supp m))).2.1.toLp _) t =
            ((hΦ_mem _ ((hφ_cd n).add (contDiff_const.mul (hφ_cd m))) ((hφ_supp n).add (hφ_supp m).mul_left)).2.1.toLp _) t
          rw [h1, h2, hneg]
        · refine Lp.ext_iff.mpr ?_
          filter_upwards [(hΦ_mem _ ((hφ_cd n).sub (hφ_cd m)) ((hφ_supp n).sub (hφ_supp m))).2.2.1.coeFn_toLp,
            (hΦ_mem _ ((hφ_cd n).add (contDiff_const.mul (hφ_cd m))) ((hφ_supp n).add (hφ_supp m).mul_left)).2.2.1.coeFn_toLp] with t h1 h2
          change ((hΦ_mem _ ((hφ_cd n).sub (hφ_cd m)) ((hφ_supp n).sub (hφ_supp m))).2.2.1.toLp _) t =
            ((hΦ_mem _ ((hφ_cd n).add (contDiff_const.mul (hφ_cd m))) ((hφ_supp n).add (hφ_supp m).mul_left)).2.2.1.toLp _) t
          rw [h1, h2, hneg]
        · refine Lp.ext_iff.mpr ?_
          filter_upwards [(hΦ_mem _ ((hφ_cd n).sub (hφ_cd m)) ((hφ_supp n).sub (hφ_supp m))).2.2.2.coeFn_toLp,
            (hΦ_mem _ ((hφ_cd n).add (contDiff_const.mul (hφ_cd m))) ((hφ_supp n).add (hφ_supp m).mul_left)).2.2.2.coeFn_toLp] with t h1 h2
          change ((hΦ_mem _ ((hφ_cd n).sub (hφ_cd m)) ((hφ_supp n).sub (hφ_supp m))).2.2.2.toLp _) t =
            ((hΦ_mem _ ((hφ_cd n).add (contDiff_const.mul (hφ_cd m))) ((hφ_supp n).add (hφ_supp m).mul_left)).2.2.2.toLp _) t
          rw [h1, h2, hneg]
      rw [heq_sub, h1, h2, neg_one_smul, sub_eq_add_neg]
    have hbd := hsup_E (fun t => φ n t - φ m t) ((hφ_cd n).sub (hφ_cd m)) ((hφ_supp n).sub (hφ_supp m)) r
    rw [hsub_Φ, ← dist_eq_norm] at hbd
    have hlt := hN n hn m hm
    calc |φ n r - φ m r| ≤ 18 * Real.sqrt A * dist (Φ (φ n) (hφ_cd n) (hφ_supp n)) (Φ (φ m) (hφ_cd m) (hφ_supp m)) := hbd
      _ < 18 * Real.sqrt A * (ε / (18 * Real.sqrt A)) := mul_lt_mul_of_pos_left hlt hC_pos
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hC_pos)
  have hg_ex : ∃ g : ℝ → ℝ, TendstoUniformly φ g atTop := by
    have hpt : ∀ r, ∃ y, Tendsto (fun n => φ n r) atTop (𝓝 y) := fun r =>
      cauchySeq_tendsto_of_complete (hφ_uc.cauchySeq (mem_univ r))
    choose g hg using hpt
    refine ⟨g, ?_⟩
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hφ_uc (ε / 2) (half_pos hε)
    refine eventually_atTop.mpr ⟨N, fun n hn r => ?_⟩
    have hle : dist (g r) (φ n r) ≤ ε / 2 := by
      refine le_of_tendsto ((hg r).dist (tendsto_const_nhds (x := φ n r))) ?_
      refine eventually_atTop.mpr ⟨N, fun m hm => le_of_lt (hN m hm n hn r (mem_univ r))⟩
    linarith
  obtain ⟨g, hg_unif⟩ := hg_ex
  have hg_cont : Continuous g := hg_unif.continuous (Filter.Frequently.of_forall fun n => (hφ_cd n).continuous)
  have hg_top : Tendsto g atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.mp hg_unif (ε / 2) (half_pos hε)).exists
    obtain ⟨M, _, hM⟩ := exists_radius_of_hasCompactSupport (hφ_supp n)
    refine ⟨M + 1, fun r hr => ?_⟩
    have h0 : φ n r = 0 := hM r (by rw [abs_of_pos (by linarith [abs_nonneg M])]; linarith [le_abs_self M])
    have h1 := hn r
    rw [Real.dist_eq, h0, sub_zero] at h1
    rw [Real.dist_eq, sub_zero]
    linarith
  have hg_bot : Tendsto g atBot (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.mp hg_unif (ε / 2) (half_pos hε)).exists
    obtain ⟨M, hM0, hM⟩ := exists_radius_of_hasCompactSupport (hφ_supp n)
    rw [Filter.eventually_atBot]
    refine ⟨-(M + 1), fun r hr => ?_⟩
    have h0 : φ n r = 0 := hM r (by rw [abs_of_neg (by linarith)]; linarith)
    have h1 := hn r
    rw [Real.dist_eq, h0, sub_zero] at h1
    rw [Real.dist_eq, sub_zero]
    linarith
  -- Component limits in Lp ℝ 2
  have hcomp_lim : ∀ i : Fin 4, Tendsto (fun n => (Φ (φ n) (hφ_cd n) (hφ_supp n)) i) atTop (𝓝 (w_vec i)) :=
    fun i => ((PiLp.continuous_apply 2 _ i).continuousAt.tendsto).comp hΦ_lim
  -- Helper: testing L2 convergence against any smooth compactly supported ψ
  have hL2_test : ∀ (i : Fin 4) (ψ : ℝ → ℝ) (hψ_cd : ContDiff ℝ smooth ψ) (hψ_supp : HasCompactSupport ψ),
      Tendsto (fun n => ∫ r, ψ r * ((Φ (φ n) (hφ_cd n) (hφ_supp n)) i) r) atTop
        (𝓝 (∫ r, ψ r * (w_vec i) r)) := by
    intro i ψ hψ_cd hψ_supp
    let ψL2 : Lp ℝ 2 (volume : Measure ℝ) := (hψ_cd.continuous.memLp_of_hasCompactSupport hψ_supp).toLp ψ
    have hlim : Tendsto (fun n => inner ℝ ψL2 ((Φ (φ n) (hφ_cd n) (hφ_supp n)) i)) atTop
        (𝓝 (inner ℝ ψL2 (w_vec i))) :=
      ((continuous_inner.comp (continuous_const.prodMk continuous_id) :
        Continuous fun x : Lp ℝ 2 (volume : Measure ℝ) => inner ℝ ψL2 x).continuousAt.tendsto).comp (hcomp_lim i)
    have heq_rhs : inner ℝ ψL2 (w_vec i) = ∫ r, ψ r * (w_vec i) r := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hψ_cd.continuous.memLp_of_hasCompactSupport hψ_supp).coeFn_toLp] with r hr
      rw [hr, RCLike.inner_apply, conj_trivial]; ring
    rw [heq_rhs] at hlim
    refine hlim.congr fun n => ?_
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hψ_cd.continuous.memLp_of_hasCompactSupport hψ_supp).coeFn_toLp] with r hr
    rw [hr, RCLike.inner_apply, conj_trivial]; ring
  -- Helper: dividing by √a preserves smooth + compact support
  have hdiv_sq : ∀ (ψ : ℝ → ℝ), ContDiff ℝ smooth ψ → HasCompactSupport ψ →
      ContDiff ℝ smooth (fun r => ψ r / Real.sqrt (a r)) ∧ HasCompactSupport (fun r => ψ r / Real.sqrt (a r)) := by
    intro ψ hψ_cd hψ_supp
    refine ⟨hψ_cd.div (ha_cd.sqrt fun r => ne_of_gt (ha_pos r))
      (fun r => ne_of_gt (Real.sqrt_pos.mpr (ha_pos r))), ?_⟩
    obtain ⟨M, _, hM⟩ := exists_radius_of_hasCompactSupport hψ_supp
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M)) fun r hr => ?_
    by_contra hnot
    have hgt : M < |r| := by
      simp only [mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact hr (by simp [hM r hgt])
  -- Helper: uniform convergence implies ∫ ψ * φ_n → ∫ ψ * g
  have htest_unif : ∀ (ψ : ℝ → ℝ), ContDiff ℝ smooth ψ → HasCompactSupport ψ →
      Tendsto (fun n => ∫ r, ψ r * φ n r) atTop (𝓝 (∫ r, ψ r * g r)) := by
    intro ψ hψ_cd hψ_supp
    obtain ⟨M, hM, hM_supp⟩ := exists_radius_of_hasCompactSupport hψ_supp
    have hψ_int : Integrable (fun r => |ψ r|) := hψ_cd.continuous.abs.integrable_of_hasCompactSupport
      (hψ_supp.comp_left abs_zero)
    rw [Metric.tendsto_atTop]
    intro ε hε
    let Iψ : ℝ := ∫ r, |ψ r|
    have hIψ_nn : 0 ≤ Iψ := integral_nonneg fun _ => abs_nonneg _
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hg_unif
      (ε / (Iψ + 1)) (div_pos hε (by linarith)))
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, ← integral_sub (f := fun r => ψ r * φ n r) (g := fun r => ψ r * g r)
      ((hψ_cd.continuous.mul (hφ_cd n).continuous).integrable_of_hasCompactSupport hψ_supp.mul_right)
      ((hψ_cd.continuous.mul hg_cont).integrable_of_hasCompactSupport hψ_supp.mul_right)]
    have h1 : |∫ r, (ψ r * φ n r - ψ r * g r)| ≤ ∫ r, |ψ r| * (ε / (Iψ + 1)) := by
      calc |∫ r, (ψ r * φ n r - ψ r * g r)|
          ≤ ∫ r, |ψ r * φ n r - ψ r * g r| := abs_integral_le_integral_abs
        _ ≤ ∫ r, |ψ r| * (ε / (Iψ + 1)) := by
            have hdiff_c : Continuous (fun r => |ψ r * φ n r - ψ r * g r|) :=
              ((hψ_cd.continuous.mul (hφ_cd n).continuous).sub (hψ_cd.continuous.mul hg_cont)).abs
            have hdiff_s : HasCompactSupport (fun r => |ψ r * φ n r - ψ r * g r|) := by
              have h1 : HasCompactSupport (fun r => ψ r * φ n r) := hψ_supp.mul_right
              have h2 : HasCompactSupport (fun r => ψ r * g r) := hψ_supp.mul_right
              exact (h1.sub h2).comp_left abs_zero
            refine integral_mono (hdiff_c.integrable_of_hasCompactSupport hdiff_s)
              (hψ_int.mul_const _) fun r => ?_
            have heq : ψ r * φ n r - ψ r * g r = ψ r * (φ n r - g r) := by ring
            rw [heq, abs_mul]
            have hdist := hN n hn r
            rw [Real.dist_eq, abs_sub_comm] at hdist
            exact mul_le_mul_of_nonneg_left (le_of_lt hdist) (abs_nonneg _)
    rw [integral_mul_const] at h1
    have hlt : Iψ * (ε / (Iψ + 1)) < ε := by
      have hpos : 0 < Iψ + 1 := by linarith
      rw [mul_div_assoc', div_lt_iff₀ hpos]
      nlinarith
    exact lt_of_le_of_lt h1 hlt
  -- Identify w_vec 0 =ᵐ √a * g
  have hw0_ae : (w_vec 0 : ℝ → ℝ) =ᵐ[volume] fun r => Real.sqrt (a r) * g r := by
    refine ae_eq_of_integral_contDiff_smul_eq (locallyIntegrable_of_memLp_two (Lp.memLp (w_vec 0)))
      ((Real.continuous_sqrt.comp ha_cd.continuous).mul hg_cont).locallyIntegrable fun ψ hψ_cd hψ_supp => ?_
    have hψ_sm : ContDiff ℝ smooth ψ := hψ_cd
    have h1 := hL2_test 0 ψ hψ_sm hψ_supp
    have h2 := htest_unif (fun r => ψ r * Real.sqrt (a r))
      (hψ_sm.mul (ha_cd.sqrt fun r => ne_of_gt (ha_pos r))) hψ_supp.mul_right
    have h1' : Tendsto (fun n => ∫ r, ψ r * Real.sqrt (a r) * φ n r) atTop (𝓝 (∫ r, ψ r * (w_vec 0) r)) := by
      refine h1.congr fun n => ?_
      refine integral_congr_ae ?_
      filter_upwards [(hΦ_mem (φ n) (hφ_cd n) (hφ_supp n)).1.coeFn_toLp] with r hr
      change ψ r * ((hΦ_mem (φ n) (hφ_cd n) (hφ_supp n)).1.toLp _) r = ψ r * Real.sqrt (a r) * φ n r
      rw [hr]; ring
    have heq := tendsto_nhds_unique h1' h2
    simpa [smul_eq_mul, mul_assoc] using heq
  -- Define u1 = w_vec 1 / √a and u2 = w_vec 2 / √a (both locally integrable)
  let u1 : ℝ → ℝ := fun r => (w_vec 1) r / Real.sqrt (a r)
  let u2 : ℝ → ℝ := fun r => (w_vec 2) r / Real.sqrt (a r)
  have hu1_loc : LocallyIntegrable u1 volume := by
    have hc : Continuous (fun r => (Real.sqrt (a r))⁻¹) :=
      (Real.continuous_sqrt.comp ha_cd.continuous).inv₀ (fun r => ne_of_gt (Real.sqrt_pos.mpr (ha_pos r)))
    have h := (locallyIntegrable_of_memLp_two (Lp.memLp (w_vec 1))).continuous_smul hc
    exact h.congr (Filter.Eventually.of_forall fun r => by simp [u1, div_eq_mul_inv, smul_eq_mul, mul_comm])
  have hu2_loc : LocallyIntegrable u2 volume := by
    have hc : Continuous (fun r => (Real.sqrt (a r))⁻¹) :=
      (Real.continuous_sqrt.comp ha_cd.continuous).inv₀ (fun r => ne_of_gt (Real.sqrt_pos.mpr (ha_pos r)))
    have h := (locallyIntegrable_of_memLp_two (Lp.memLp (w_vec 2))).continuous_smul hc
    exact h.congr (Filter.Eventually.of_forall fun r => by simp [u2, div_eq_mul_inv, smul_eq_mul, mul_comm])
  -- Weak derivative relations: ∫ ψ * u1 = - ∫ ψ' * g and ∫ ψ * u2 = - ∫ ψ' * u1
  have hu1_weak : ∀ (ψ : ℝ → ℝ), ContDiff ℝ smooth ψ → HasCompactSupport ψ →
      ∫ r, ψ r * u1 r = - ∫ r, deriv ψ r * g r := by
    intro ψ hψ_cd hψ_supp
    obtain ⟨hcd', hsupp'⟩ := hdiv_sq ψ hψ_cd hψ_supp
    have hlim1 := hL2_test 1 (fun r => ψ r / Real.sqrt (a r)) hcd' hsupp'
    have hlim1' : Tendsto (fun n => ∫ r, ψ r * deriv (φ n) r) atTop (𝓝 (∫ r, ψ r * u1 r)) := by
      have heq_r : ∫ r, (ψ r / Real.sqrt (a r)) * (w_vec 1) r = ∫ r, ψ r * u1 r := by
        congr 1; funext r; dsimp only [u1]; ring
      rw [heq_r] at hlim1
      refine hlim1.congr fun n => ?_
      refine integral_congr_ae ?_
      filter_upwards [(hΦ_mem (φ n) (hφ_cd n) (hφ_supp n)).2.1.coeFn_toLp] with r hr
      change (ψ r / Real.sqrt (a r)) * ((hΦ_mem (φ n) (hφ_cd n) (hφ_supp n)).2.1.toLp _) r = ψ r * deriv (φ n) r
      rw [hr]
      have hsne : Real.sqrt (a r) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (ha_pos r))
      field_simp [hsne]
    have hlim2 : Tendsto (fun n => - ∫ r, deriv ψ r * φ n r) atTop (𝓝 (- ∫ r, deriv ψ r * g r)) := by
      have hsupp_d : HasCompactSupport (deriv ψ) := by
        obtain ⟨M, _, hM⟩ := exists_radius_of_hasCompactSupport hψ_supp
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M)) fun r hr => ?_
        by_contra hnot
        have hgt : M < |r| := by
          simp only [mem_Icc, not_and_or, not_le] at hnot
          rcases hnot with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hev : ψ =ᶠ[𝓝 r] (fun _ => (0 : ℝ)) := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
          exact hM s hs
        exact hr (by rw [hev.deriv_eq, deriv_const])
      exact (htest_unif (deriv ψ) (contDiff_deriv_smooth hψ_cd) hsupp_d).neg
    have hlim1'' : Tendsto (fun n => - ∫ r, deriv ψ r * φ n r) atTop (𝓝 (∫ r, ψ r * u1 r)) := by
      refine hlim1'.congr fun n => ?_
      exact integral_mul_deriv_compact hψ_cd (hφ_cd n) (hφ_supp n)
    exact tendsto_nhds_unique hlim1'' hlim2
  have hu2_weak : ∀ (ψ : ℝ → ℝ), ContDiff ℝ smooth ψ → HasCompactSupport ψ →
      ∫ r, ψ r * u2 r = - ∫ r, deriv ψ r * u1 r := by
    intro ψ hψ_cd hψ_supp
    obtain ⟨hcd', hsupp'⟩ := hdiv_sq ψ hψ_cd hψ_supp
    have hlim1 := hL2_test 2 (fun r => ψ r / Real.sqrt (a r)) hcd' hsupp'
    have hlim1' : Tendsto (fun n => ∫ r, ψ r * deriv (deriv (φ n)) r) atTop (𝓝 (∫ r, ψ r * u2 r)) := by
      have heq_r : ∫ r, (ψ r / Real.sqrt (a r)) * (w_vec 2) r = ∫ r, ψ r * u2 r := by
        congr 1; funext r; dsimp only [u2]; ring
      rw [heq_r] at hlim1
      refine hlim1.congr fun n => ?_
      refine integral_congr_ae ?_
      filter_upwards [(hΦ_mem (φ n) (hφ_cd n) (hφ_supp n)).2.2.1.coeFn_toLp] with r hr
      change (ψ r / Real.sqrt (a r)) * ((hΦ_mem (φ n) (hφ_cd n) (hφ_supp n)).2.2.1.toLp _) r = ψ r * deriv (deriv (φ n)) r
      rw [hr]
      have hsne : Real.sqrt (a r) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (ha_pos r))
      field_simp [hsne]
    have hsupp_d : HasCompactSupport (deriv ψ) := by
      obtain ⟨M, _, hM⟩ := exists_radius_of_hasCompactSupport hψ_supp
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M)) fun r hr => ?_
      by_contra hnot
      have hgt : M < |r| := by
        simp only [mem_Icc, not_and_or, not_le] at hnot
        rcases hnot with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hev : ψ =ᶠ[𝓝 r] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
        exact hM s hs
      exact hr (by rw [hev.deriv_eq, deriv_const])
    obtain ⟨hcd_d', hsupp_d'⟩ := hdiv_sq (deriv ψ) (contDiff_deriv_smooth hψ_cd) hsupp_d
    have hlim2 := (hL2_test 1 (fun r => deriv ψ r / Real.sqrt (a r)) hcd_d' hsupp_d').neg
    have hlim2' : Tendsto (fun n => - ∫ r, deriv ψ r * deriv (φ n) r) atTop (𝓝 (- ∫ r, deriv ψ r * u1 r)) := by
      have heq_r : ∫ r, (deriv ψ r / Real.sqrt (a r)) * (w_vec 1) r = ∫ r, deriv ψ r * u1 r := by
        congr 1; funext r; dsimp only [u1]; ring
      rw [heq_r] at hlim2
      refine hlim2.congr fun n => ?_
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [(hΦ_mem (φ n) (hφ_cd n) (hφ_supp n)).2.1.coeFn_toLp] with r hr
      change (deriv ψ r / Real.sqrt (a r)) * ((hΦ_mem (φ n) (hφ_cd n) (hφ_supp n)).2.1.toLp _) r =
        deriv ψ r * deriv (φ n) r
      rw [hr]
      have hsne : Real.sqrt (a r) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (ha_pos r))
      field_simp [hsne]
    have hlim1'' : Tendsto (fun n => - ∫ r, deriv ψ r * deriv (φ n) r) atTop (𝓝 (∫ r, ψ r * u2 r)) := by
      refine hlim1'.congr fun n => ?_
      have hsupp_φ' : HasCompactSupport (deriv (φ n)) := by
        obtain ⟨M, _, hM⟩ := exists_radius_of_hasCompactSupport (hφ_supp n)
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M)) fun r hr => ?_
        by_contra hnot
        have hgt : M < |r| := by
          simp only [mem_Icc, not_and_or, not_le] at hnot
          rcases hnot with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hev : φ n =ᶠ[𝓝 r] (fun _ => (0 : ℝ)) := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
          exact hM s hs
        exact hr (by rw [hev.deriv_eq, deriv_const])
      exact integral_mul_deriv_compact hψ_cd (contDiff_deriv_smooth (hφ_cd n)) hsupp_φ'
    exact tendsto_nhds_unique hlim1'' hlim2'
  -- Step 1: U2(r) = ∫_0^r u2 is continuous, and u1 =ᵐ U2 + c1 by duBoisReymond1!
  have hu2_ii : ∀ x y : ℝ, IntervalIntegrable u2 volume x y := fun x y =>
    ⟨(hu2_loc.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self,
     (hu2_loc.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self⟩
  let U2 : ℝ → ℝ := fun r => ∫ t in (0 : ℝ)..r, u2 t
  have hU2_cont : Continuous U2 :=
    intervalIntegral.continuous_primitive (fun x y => hu2_ii x y) 0
  have hU2_ibp : ∀ (ψ : ℝ → ℝ), ContDiff ℝ smooth ψ → HasCompactSupport ψ →
      ∫ r, deriv ψ r * U2 r = - ∫ r, ψ r * u2 r := by
    intro ψ hψ_cd hψ_supp
    obtain ⟨M, hM, hM_supp⟩ := exists_radius_of_hasCompactSupport hψ_supp
    let N : ℝ := M + 1
    have hψ'_supp : ∀ r, M < |r| → deriv ψ r = 0 := fun r hr => by
      have hev : ψ =ᶠ[𝓝 r] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hr] with s hs
        exact hM_supp s hs
      rw [hev.deriv_eq, deriv_const]
    rw [integral_eq_interval_of_support_subset hM (fun r hr => by simp [hψ'_supp r hr]),
      integral_eq_interval_of_support_subset hM (fun r hr => by simp [hM_supp r hr])]
    have hU2_shift : ∀ r, U2 r = (∫ t in (-N)..r, u2 t) - (∫ t in (-N)..0, u2 t) := fun r => by
      dsimp only [U2]
      have h := intervalIntegral.integral_add_adjacent_intervals (hu2_ii (-N) 0) (hu2_ii 0 r)
      linarith
    have hψ_bdy1 : ψ N = 0 := hM_supp N (by rw [abs_of_pos (by linarith)]; linarith)
    have hψ_bdy2 : ψ (-N) = 0 := hM_supp (-N) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
    have hN_le : -N ≤ N := by linarith
    have hconst_zero : ∫ r in (-N)..N, deriv ψ r * (∫ t in (-N)..0, u2 t) = 0 := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => (hψ_cd.differentiable (by simp)).differentiableAt.hasDerivAt)
          ((contDiff_deriv_smooth hψ_cd).continuous.intervalIntegrable _ _),
        hψ_bdy1, hψ_bdy2, sub_self, zero_mul]
    have hstep1 : ∫ r in (-N)..N, deriv ψ r * U2 r =
        ∫ r in (-N)..N, deriv ψ r * (∫ t in (-N)..r, u2 t) := by
      have hfun : (fun r => deriv ψ r * U2 r) =
          fun r => deriv ψ r * (∫ t in (-N)..r, u2 t) - deriv ψ r * (∫ t in (-N)..0, u2 t) := by
        funext r; rw [hU2_shift r]; ring
      rw [hfun, intervalIntegral.integral_sub (f := fun r => deriv ψ r * (∫ t in (-N)..r, u2 t))
        (g := fun r => deriv ψ r * (∫ t in (-N)..0, u2 t))
        (((contDiff_deriv_smooth hψ_cd).continuous.mul (intervalIntegral.continuous_primitive (fun x y => hu2_ii x y) (-N))).intervalIntegrable _ _)
        (((contDiff_deriv_smooth hψ_cd).continuous.mul continuous_const).intervalIntegrable _ _),
        hconst_zero, sub_zero]
    rw [hstep1, intervalIntegral.integral_of_le hN_le, intervalIntegral.integral_of_le hN_le]
    let μN : Measure ℝ := volume.restrict (Ioc (-N) N)
    have hprod_int : Integrable (Function.uncurry fun r t : ℝ => Set.indicator {q : ℝ × ℝ | q.2 ≤ q.1}
        (fun q => deriv ψ q.1 * u2 q.2) (r, t)) (μN.prod μN) := by
      have hmeas_set : MeasurableSet {q : ℝ × ℝ | q.2 ≤ q.1} :=
        measurableSet_le measurable_snd measurable_fst
      have hu2_ioc : IntegrableOn u2 (Ioc (-N) N) volume :=
        (hu2_loc.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hprod_base : Integrable (fun p : ℝ × ℝ => deriv ψ p.1 * u2 p.2) (μN.prod μN) :=
        ((contDiff_deriv_smooth hψ_cd).continuous.integrableOn_Ioc).mul_prod hu2_ioc
      exact hprod_base.indicator hmeas_set
    have hfub := MeasureTheory.integral_integral_swap hprod_int
    have hlhs_fub : ∫ r, (∫ t, Set.indicator {q : ℝ × ℝ | q.2 ≤ q.1}
        (fun q => deriv ψ q.1 * u2 q.2) (r, t) ∂μN) ∂μN =
        ∫ r in Ioc (-N) N, deriv ψ r * (∫ t in (-N)..r, u2 t) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      rw [intervalIntegral.integral_of_le (le_of_lt hr.1)]
      have hfun : (fun t => Set.indicator {q : ℝ × ℝ | q.2 ≤ q.1} (fun q => deriv ψ q.1 * u2 q.2) (r, t)) =
          Set.indicator (Iic r) (fun t => deriv ψ r * u2 t) := by
        funext t
        by_cases htr : t ≤ r <;> simp [htr]
      rw [hfun, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        Iic_inter_Ioc_of_le hr.2, integral_const_mul]
    have hrhs_fub : ∫ t, (∫ r, Set.indicator {q : ℝ × ℝ | q.2 ≤ q.1}
        (fun q => deriv ψ q.1 * u2 q.2) (r, t) ∂μN) ∂μN =
        - ∫ t in Ioc (-N) N, ψ t * u2 t := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have hfun : (fun r => Set.indicator {q : ℝ × ℝ | q.2 ≤ q.1} (fun q => deriv ψ q.1 * u2 q.2) (r, t)) =
          Set.indicator (Ici t) (fun r => deriv ψ r * u2 t) := by
        funext r
        by_cases htr : t ≤ r <;> simp [htr]
      rw [hfun, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
      have hinter : Ici t ∩ Ioc (-N) N = Icc t N := by
        ext r; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
        constructor
        · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, lt_of_lt_of_le ht.1 h1, h2⟩
      rw [hinter, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.2,
        intervalIntegral.integral_mul_const,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => (hψ_cd.differentiable (by simp)).differentiableAt.hasDerivAt)
          ((contDiff_deriv_smooth hψ_cd).continuous.intervalIntegrable _ _),
        hψ_bdy1, zero_sub]
      ring
    rw [← hlhs_fub, hfub, hrhs_fub]
  have hu1_eq_U2 : ∃ cU : ℝ, u1 =ᵐ[volume] fun r => U2 r + cU := by
    obtain ⟨cU, hcU⟩ := duBoisReymond1 (hu1_loc.sub hU2_cont.locallyIntegrable) fun φ hφ_cd hφ_supp => by
      have hfun : (fun r => deriv φ r * (u1 - U2) r) = fun r => deriv φ r * u1 r - deriv φ r * U2 r := by
        funext r; simp only [Pi.sub_apply]; ring
      have hsupp_d : HasCompactSupport (deriv φ) := by
        obtain ⟨M, _, hM⟩ := exists_radius_of_hasCompactSupport hφ_supp
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M)) fun r hr => ?_
        by_contra hnot
        have hgt : M < |r| := by
          simp only [mem_Icc, not_and_or, not_le] at hnot
          rcases hnot with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hev : φ =ᶠ[𝓝 r] (fun _ => (0 : ℝ)) := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
          exact hM s hs
        exact hr (by rw [hev.deriv_eq, deriv_const])
      have hi1 : Integrable (fun r => deriv φ r * u1 r) := by
        simpa [smul_eq_mul] using hu1_loc.integrable_smul_left_of_hasCompactSupport (g := deriv φ)
          (contDiff_deriv_smooth hφ_cd).continuous hsupp_d
      have hi2 : Integrable (fun r => deriv φ r * U2 r) :=
        ((contDiff_deriv_smooth hφ_cd).continuous.mul hU2_cont).integrable_of_hasCompactSupport hsupp_d.mul_right
      rw [hfun, integral_sub hi1 hi2, hU2_ibp φ hφ_cd hφ_supp, hu2_weak φ hφ_cd hφ_supp]
      ring
    refine ⟨cU, ?_⟩
    filter_upwards [hcU] with r hr
    simp only [Pi.sub_apply] at hr
    linarith
  obtain ⟨cU, hu1_ae⟩ := hu1_eq_U2
  let g1 : ℝ → ℝ := fun r => U2 r + cU
  have hg1_cont : Continuous g1 := hU2_cont.add continuous_const
  -- Step 2: g is C^1 with deriv g = g1 everywhere!
  let G1 : ℝ → ℝ := fun r => ∫ t in (0 : ℝ)..r, g1 t
  have hG1_d : ∀ r, HasDerivAt G1 (g1 r) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right (hg1_cont.intervalIntegrable 0 r)
      (hg1_cont.stronglyMeasurableAtFilter _ _) hg1_cont.continuousAt
  have hg_eq_G1 : ∃ cG : ℝ, ∀ r, g r = G1 r + cG := by
    obtain ⟨cG, hcG⟩ := duBoisReymond1 (hg_cont.locallyIntegrable.sub
      (continuous_iff_continuousAt.mpr fun r => (hG1_d r).continuousAt).locallyIntegrable)
      fun φ hφ_cd hφ_supp => by
        have hsupp_d : HasCompactSupport (deriv φ) := by
          obtain ⟨M, _, hM⟩ := exists_radius_of_hasCompactSupport hφ_supp
          refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M)) fun r hr => ?_
          by_contra hnot
          have hgt : M < |r| := by
            simp only [mem_Icc, not_and_or, not_le] at hnot
            rcases hnot with h | h
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          have hev : φ =ᶠ[𝓝 r] (fun _ => (0 : ℝ)) := by
            filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
            exact hM s hs
          exact hr (by rw [hev.deriv_eq, deriv_const])
        have hfun : (fun r => deriv φ r * (g - G1) r) = fun r => deriv φ r * g r - G1 r * deriv φ r := by
          funext r; simp only [Pi.sub_apply]; ring
        have hG1_cont : Continuous G1 := continuous_iff_continuousAt.mpr fun r => (hG1_d r).continuousAt
        rw [hfun, integral_sub (f := fun r => deriv φ r * g r) (g := fun r => G1 r * deriv φ r)
          (((contDiff_deriv_smooth hφ_cd).continuous.mul hg_cont).integrable_of_hasCompactSupport hsupp_d.mul_right)
          ((hG1_cont.mul (contDiff_deriv_smooth hφ_cd).continuous).integrable_of_hasCompactSupport hsupp_d.mul_left),
          integral_mul_deriv_c1_compact (fun r => by rw [(hG1_d r).deriv]; exact hG1_d r)
            (by rw [show deriv G1 = g1 from funext fun r => (hG1_d r).deriv]; exact hg1_cont) hφ_cd hφ_supp]
        have heq_d : deriv G1 = g1 := funext fun r => (hG1_d r).deriv
        rw [heq_d]
        have heq_u1 : ∫ r, g1 r * φ r = ∫ r, φ r * u1 r := by
          refine integral_congr_ae ?_
          filter_upwards [hu1_ae] with r hr
          rw [hr]; dsimp only [g1]; ring
        rw [heq_u1, hu1_weak φ hφ_cd hφ_supp]
        ring
    refine ⟨cG, fun r => ?_⟩
    have hcont_eq : (g - G1) = fun _ => cG :=
      (Continuous.ae_eq_iff_eq volume
        (hg_cont.sub (continuous_iff_continuousAt.mpr fun x => (hG1_d x).continuousAt))
        continuous_const).mp hcG
    have := congrFun hcont_eq r
    simp only [Pi.sub_apply] at this
    linarith
  obtain ⟨cG, hg_eq⟩ := hg_eq_G1
  have hg_d : ∀ r, HasDerivAt g (g1 r) r := fun r => by
    have heq : g = fun x => G1 x + cG := funext hg_eq
    rw [heq]
    exact (hG1_d r).add_const cG
  -- Identify w_vec 1 =ᵐ √a * deriv g and w_vec 3 =ᵐ (a' / √a) * deriv g
  have hw1_ae : (w_vec 1 : ℝ → ℝ) =ᵐ[volume] fun r => Real.sqrt (a r) * deriv g r := by
    filter_upwards [hu1_ae] with r hr
    rw [(hg_d r).deriv]
    have hne : Real.sqrt (a r) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (ha_pos r))
    dsimp only [u1] at hr
    have := (div_eq_iff hne).mp hr
    linarith
  have hw3_ae : (w_vec 3 : ℝ → ℝ) =ᵐ[volume] fun r => (deriv a r / Real.sqrt (a r)) * deriv g r := by
    have hmul_cont : Continuous (fun r => deriv a r / a r) :=
      (contDiff_deriv_smooth ha_cd).continuous.div ha_cd.continuous (fun r => ne_of_gt (ha_pos r))
    have hw3_loc : LocallyIntegrable (fun r => (w_vec 3) r) volume :=
      locallyIntegrable_of_memLp_two (Lp.memLp (w_vec 3))
    have hrhs_loc : LocallyIntegrable (fun r => (deriv a r / Real.sqrt (a r)) * deriv g r) volume := by
      have heq : deriv g = g1 := funext fun r => (hg_d r).deriv
      rw [heq]
      exact (((contDiff_deriv_smooth ha_cd).continuous.div (Real.continuous_sqrt.comp ha_cd.continuous)
        (fun r => ne_of_gt (Real.sqrt_pos.mpr (ha_pos r)))).mul hg1_cont).locallyIntegrable
    refine ae_eq_of_integral_contDiff_smul_eq hw3_loc hrhs_loc fun ψ hψ_cd hψ_supp => ?_
    have hψ_sm : ContDiff ℝ smooth ψ := hψ_cd
    have h1 := hL2_test 3 ψ hψ_sm hψ_supp
    have hψa_cd : ContDiff ℝ smooth (fun r => ψ r * (deriv a r / a r)) :=
      hψ_sm.mul ((contDiff_deriv_smooth ha_cd).div ha_cd (fun r => ne_of_gt (ha_pos r)))
    have h2 := hL2_test 1 (fun r => ψ r * (deriv a r / a r)) hψa_cd hψ_supp.mul_right
    have h1' : Tendsto (fun n => ∫ r, ψ r * (deriv a r / a r) * ((Φ (φ n) (hφ_cd n) (hφ_supp n)) 1) r)
        atTop (𝓝 (∫ r, ψ r * (w_vec 3) r)) := by
      refine h1.congr fun n => ?_
      refine integral_congr_ae ?_
      filter_upwards [(hΦ_mem (φ n) (hφ_cd n) (hφ_supp n)).2.1.coeFn_toLp,
        (hΦ_mem (φ n) (hφ_cd n) (hφ_supp n)).2.2.2.coeFn_toLp] with r hr1 hr3
      change ψ r * ((hΦ_mem (φ n) (hφ_cd n) (hφ_supp n)).2.2.2.toLp _) r =
        ψ r * (deriv a r / a r) * ((hΦ_mem (φ n) (hφ_cd n) (hφ_supp n)).2.1.toLp _) r
      rw [hr1, hr3]
      have hsne : Real.sqrt (a r) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (ha_pos r))
      field_simp [hsne, ne_of_gt (ha_pos r)]
      rw [Real.sq_sqrt (le_of_lt (ha_pos r))]
      try ring
    have heq := tendsto_nhds_unique h1' h2
    have hrhs_eq : ∫ r, ψ r * (deriv a r / a r) * (w_vec 1) r =
        ∫ r, ψ r • ((deriv a r / Real.sqrt (a r)) * deriv g r) := by
      refine integral_congr_ae ?_
      filter_upwards [hw1_ae] with r hr
      rw [hr, smul_eq_mul]
      have hsne : Real.sqrt (a r) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (ha_pos r))
      field_simp [hsne, ne_of_gt (ha_pos r)]
      rw [Real.sq_sqrt (le_of_lt (ha_pos r))]
      try ring
    simpa [smul_eq_mul] using heq.trans hrhs_eq
  -- Step 3: Set f = 1 - g!
  let f : ℝ → ℝ := fun r => 1 - g r
  have hf_d : ∀ r, HasDerivAt f (-g1 r) r := fun r => by
    have h := (hasDerivAt_const r (1 : ℝ)).sub (hg_d r)
    rwa [zero_sub] at h
  have hf_cont : Continuous f := continuous_const.sub hg_cont
  have hf'_cont : Continuous (deriv f) := by
    have heq : deriv f = fun r => -g1 r := funext fun r => (hf_d r).deriv
    rw [heq]; exact hg1_cont.neg
  have hf_top : Tendsto f atTop (𝓝 1) := by
    simpa [f] using tendsto_const_nhds.sub hg_top
  have hf_bot : Tendsto f atBot (𝓝 1) := by
    simpa [f] using tendsto_const_nhds.sub hg_bot
  -- Identify v = e1 - w_vec components a.e.
  have hv0_ae : (v 0 : ℝ → ℝ) =ᵐ[volume] fun r => Real.sqrt (a r) * f r := by
    filter_upwards [Lp.coeFn_sub sqA (w_vec 0), hsq_mem.coeFn_toLp, hw0_ae] with r hsub hsq hw0
    change (sqA - w_vec 0) r = Real.sqrt (a r) * f r
    rw [hsub, Pi.sub_apply, hsq, hw0]; dsimp only [f]; ring
  have hv1_ae : (v 1 : ℝ → ℝ) =ᵐ[volume] fun r => Real.sqrt (a r) * deriv f r := by
    filter_upwards [Lp.coeFn_sub (0 : Lp ℝ 2 (volume : Measure ℝ)) (w_vec 1),
      Lp.coeFn_zero ℝ 2 (volume : Measure ℝ), hw1_ae] with r hsub hz hw1
    change ((0 : Lp ℝ 2 (volume : Measure ℝ)) - w_vec 1) r = Real.sqrt (a r) * deriv f r
    rw [hsub, Pi.sub_apply, hz, hw1, (hf_d r).deriv, (hg_d r).deriv]; simp
  have hv2_ae : (v 2 : ℝ → ℝ) =ᵐ[volume] fun r => -(w_vec 2) r := by
    filter_upwards [Lp.coeFn_sub (0 : Lp ℝ 2 (volume : Measure ℝ)) (w_vec 2),
      Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with r hsub hz
    change ((0 : Lp ℝ 2 (volume : Measure ℝ)) - w_vec 2) r = -(w_vec 2) r
    rw [hsub, Pi.sub_apply, hz]; simp
  have hv3_ae : (v 3 : ℝ → ℝ) =ᵐ[volume] fun r => (deriv a r / Real.sqrt (a r)) * deriv f r := by
    filter_upwards [Lp.coeFn_sub (0 : Lp ℝ 2 (volume : Measure ℝ)) (w_vec 3),
      Lp.coeFn_zero ℝ 2 (volume : Measure ℝ), hw3_ae] with r hsub hz hw3
    change ((0 : Lp ℝ 2 (volume : Measure ℝ)) - w_vec 3) r = (deriv a r / Real.sqrt (a r)) * deriv f r
    rw [hsub, Pi.sub_apply, hz, hw3, (hf_d r).deriv, (hg_d r).deriv]; simp
  -- Orthogonality ⟪v, Φ(φ)⟫ = 0 expanded explicitly
  have hv_inner_zero : ∀ (ψ : ℝ → ℝ) (hcd : ContDiff ℝ smooth ψ) (hsupp : HasCompactSupport ψ),
      (∫ r, a r * f r * ψ r) +
      (∫ r, (a r + (deriv a r) ^ 2 / a r) * deriv f r * deriv ψ r) +
      (∫ r, Real.sqrt (a r) * (v 2) r * deriv (deriv ψ) r) = 0 := by
    intro ψ hcd hsupp
    have hmemV : Φ ψ hcd hsupp ∈ V :=
      Submodule.le_topologicalClosure V₀ ⟨ψ, hcd, hsupp, rfl⟩
    have h0 : inner ℝ (Φ ψ hcd hsupp) v = 0 := hv_orth (Φ ψ hcd hsupp) hmemV
    rw [PiLp.inner_apply, Fin.sum_univ_four] at h0
    have ht0 : inner ℝ ((Φ ψ hcd hsupp) 0) (v 0) = ∫ r, a r * f r * ψ r := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hΦ_mem ψ hcd hsupp).1.coeFn_toLp, hv0_ae] with r h1 h2
      change inner ℝ (((hΦ_mem ψ hcd hsupp).1.toLp _) r) ((v 0) r) = a r * f r * ψ r
      rw [h1, h2, RCLike.inner_apply, conj_trivial]
      calc Real.sqrt (a r) * f r * (Real.sqrt (a r) * ψ r)
          = (Real.sqrt (a r) * Real.sqrt (a r)) * f r * ψ r := by ring
        _ = a r * f r * ψ r := by rw [Real.mul_self_sqrt (le_of_lt (ha_pos r))]
    have ht1 : inner ℝ ((Φ ψ hcd hsupp) 1) (v 1) = ∫ r, a r * deriv f r * deriv ψ r := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hΦ_mem ψ hcd hsupp).2.1.coeFn_toLp, hv1_ae] with r h1 h2
      change inner ℝ (((hΦ_mem ψ hcd hsupp).2.1.toLp _) r) ((v 1) r) = a r * deriv f r * deriv ψ r
      rw [h1, h2, RCLike.inner_apply, conj_trivial]
      calc Real.sqrt (a r) * deriv f r * (Real.sqrt (a r) * deriv ψ r)
          = (Real.sqrt (a r) * Real.sqrt (a r)) * deriv f r * deriv ψ r := by ring
        _ = a r * deriv f r * deriv ψ r := by rw [Real.mul_self_sqrt (le_of_lt (ha_pos r))]
    have ht2 : inner ℝ ((Φ ψ hcd hsupp) 2) (v 2) = ∫ r, Real.sqrt (a r) * (v 2) r * deriv (deriv ψ) r := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hΦ_mem ψ hcd hsupp).2.2.1.coeFn_toLp] with r h1
      change inner ℝ (((hΦ_mem ψ hcd hsupp).2.2.1.toLp _) r) ((v 2) r) = Real.sqrt (a r) * (v 2) r * deriv (deriv ψ) r
      rw [h1, RCLike.inner_apply, conj_trivial]; ring
    have ht3 : inner ℝ ((Φ ψ hcd hsupp) 3) (v 3) = ∫ r, ((deriv a r) ^ 2 / a r) * deriv f r * deriv ψ r := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hΦ_mem ψ hcd hsupp).2.2.2.coeFn_toLp, hv3_ae] with r h1 h2
      change inner ℝ (((hΦ_mem ψ hcd hsupp).2.2.2.toLp _) r) ((v 3) r) = ((deriv a r) ^ 2 / a r) * deriv f r * deriv ψ r
      rw [h1, h2, RCLike.inner_apply, conj_trivial]
      have hsne : Real.sqrt (a r) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (ha_pos r))
      field_simp [hsne, ne_of_gt (ha_pos r)]
      rw [Real.sq_sqrt (le_of_lt (ha_pos r))]
      try ring
    rw [ht0, ht1, ht2, ht3] at h0
    have hsupp_d : HasCompactSupport (deriv ψ) := by
      obtain ⟨M, _, hM⟩ := exists_radius_of_hasCompactSupport hsupp
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M)) fun r hr => ?_
      by_contra hnot
      have hgt : M < |r| := by
        simp only [mem_Icc, not_and_or, not_le] at hnot
        rcases hnot with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hev : ψ =ᶠ[𝓝 r] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
        exact hM s hs
      exact hr (by rw [hev.deriv_eq, deriv_const])
    have hi1 : Integrable (fun r => a r * deriv f r * deriv ψ r) :=
      ((ha_cd.continuous.mul hf'_cont).mul (contDiff_deriv_smooth hcd).continuous).integrable_of_hasCompactSupport hsupp_d.mul_left
    have hi3 : Integrable (fun r => ((deriv a r) ^ 2 / a r) * deriv f r * deriv ψ r) :=
      (((((contDiff_deriv_smooth ha_cd).continuous.pow 2).div ha_cd.continuous (fun r => ne_of_gt (ha_pos r))).mul
        hf'_cont).mul (contDiff_deriv_smooth hcd).continuous).integrable_of_hasCompactSupport hsupp_d.mul_left
    have hcomb : (∫ r, a r * deriv f r * deriv ψ r) + (∫ r, ((deriv a r) ^ 2 / a r) * deriv f r * deriv ψ r) =
        ∫ r, (a r + (deriv a r) ^ 2 / a r) * deriv f r * deriv ψ r := by
      rw [← integral_add hi1 hi3]
      congr 1; funext r; ring
    linarith
  -- Step 4: Elliptic bootstrap via duBoisReymond2!
  let p0 : ℝ → ℝ := fun r => a r * f r
  let p1 : ℝ → ℝ := fun r => (a r + (deriv a r) ^ 2 / a r) * deriv f r
  let P0 : ℝ → ℝ := fun r => ∫ t in (0 : ℝ)..r, p0 t
  let PP0 : ℝ → ℝ := fun r => ∫ t in (0 : ℝ)..r, P0 t
  let P1 : ℝ → ℝ := fun r => ∫ t in (0 : ℝ)..r, p1 t
  have hp0_cont : Continuous p0 := ha_cd.continuous.mul hf_cont
  have hp1_cont : Continuous p1 :=
    (ha_cd.continuous.add (((contDiff_deriv_smooth ha_cd).continuous.pow 2).div ha_cd.continuous
      (fun r => ne_of_gt (ha_pos r)))).mul hf'_cont
  have hP0_d : ∀ r, HasDerivAt P0 (p0 r) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right (hp0_cont.intervalIntegrable 0 r)
      (hp0_cont.stronglyMeasurableAtFilter _ _) hp0_cont.continuousAt
  have hP0_cont : Continuous P0 := continuous_iff_continuousAt.mpr fun r => (hP0_d r).continuousAt
  have hPP0_d : ∀ r, HasDerivAt PP0 (P0 r) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right (hP0_cont.intervalIntegrable 0 r)
      (hP0_cont.stronglyMeasurableAtFilter _ _) hP0_cont.continuousAt
  have hPP0_cont : Continuous PP0 := continuous_iff_continuousAt.mpr fun r => (hPP0_d r).continuousAt
  have hP1_d : ∀ r, HasDerivAt P1 (p1 r) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right (hp1_cont.intervalIntegrable 0 r)
      (hp1_cont.stronglyMeasurableAtFilter _ _) hp1_cont.continuousAt
  have hP1_cont : Continuous P1 := continuous_iff_continuousAt.mpr fun r => (hP1_d r).continuousAt
  have hp2_loc : LocallyIntegrable (fun r => Real.sqrt (a r) * (v 2) r) volume := by
    have h := (locallyIntegrable_of_memLp_two (Lp.memLp (v 2))).continuous_smul
      (Real.continuous_sqrt.comp ha_cd.continuous)
    exact h.congr (Filter.Eventually.of_forall fun r => by simp [smul_eq_mul])
  have hdbr2 : ∃ c0 c1 : ℝ, (fun r => Real.sqrt (a r) * (v 2) r + PP0 r - P1 r) =ᵐ[volume]
      fun r => c0 + c1 * r := by
    refine duBoisReymond2 ((hp2_loc.add hPP0_cont.locallyIntegrable).sub hP1_cont.locallyIntegrable) ?_
    intro ψ hψ_cd hψ_supp
    have hsupp_d : HasCompactSupport (deriv ψ) := by
      obtain ⟨M, _, hM⟩ := exists_radius_of_hasCompactSupport hψ_supp
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M)) fun r hr => ?_
      by_contra hnot
      have hgt : M < |r| := by
        simp only [mem_Icc, not_and_or, not_le] at hnot
        rcases hnot with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hev : ψ =ᶠ[𝓝 r] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
        exact hM s hs
      exact hr (by rw [hev.deriv_eq, deriv_const])
    have hsupp_d2 : HasCompactSupport (deriv (deriv ψ)) := by
      obtain ⟨M, _, hM⟩ := exists_radius_of_hasCompactSupport hsupp_d
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M)) fun r hr => ?_
      by_contra hnot
      have hgt : M < |r| := by
        simp only [mem_Icc, not_and_or, not_le] at hnot
        rcases hnot with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hev : deriv ψ =ᶠ[𝓝 r] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
        exact hM s hs
      exact hr (by rw [hev.deriv_eq, deriv_const])
    -- IBP: ∫ PP0 * ψ'' = - ∫ P0 * ψ' = ∫ p0 * ψ
    have hibp_p0 : ∫ r, deriv (deriv ψ) r * PP0 r = ∫ r, a r * f r * ψ r := by
      have h1 := integral_mul_deriv_c1_compact (f := PP0) (g := deriv ψ)
        (fun r => by rw [(hPP0_d r).deriv]; exact hPP0_d r)
        (by rw [show deriv PP0 = P0 from funext fun r => (hPP0_d r).deriv]; exact hP0_cont)
        (contDiff_deriv_smooth hψ_cd) hsupp_d
      have h2 := integral_mul_deriv_c1_compact (f := P0) (g := ψ)
        (fun r => by rw [(hP0_d r).deriv]; exact hP0_d r)
        (by rw [show deriv P0 = p0 from funext fun r => (hP0_d r).deriv]; exact hp0_cont)
        hψ_cd hψ_supp
      have hPP0_eq : deriv PP0 = P0 := funext fun r => (hPP0_d r).deriv
      have hP0_eq : deriv P0 = p0 := funext fun r => (hP0_d r).deriv
      rw [hPP0_eq] at h1
      rw [hP0_eq] at h2
      have hcomm : ∫ r, deriv (deriv ψ) r * PP0 r = ∫ r, PP0 r * deriv (deriv ψ) r := by
        congr 1; funext r; ring
      have hcomm2 : ∫ r, p0 r * ψ r = ∫ r, a r * f r * ψ r := rfl
      linarith
    -- IBP: - ∫ P1 * ψ'' = ∫ p1 * ψ'
    have hibp_p1 : - ∫ r, deriv (deriv ψ) r * P1 r =
        ∫ r, (a r + (deriv a r) ^ 2 / a r) * deriv f r * deriv ψ r := by
      have h1 := integral_mul_deriv_c1_compact (f := P1) (g := deriv ψ)
        (fun r => by rw [(hP1_d r).deriv]; exact hP1_d r)
        (by rw [show deriv P1 = p1 from funext fun r => (hP1_d r).deriv]; exact hp1_cont)
        (contDiff_deriv_smooth hψ_cd) hsupp_d
      have hP1_eq : deriv P1 = p1 := funext fun r => (hP1_d r).deriv
      rw [hP1_eq] at h1
      have hcomm : ∫ r, deriv (deriv ψ) r * P1 r = ∫ r, P1 r * deriv (deriv ψ) r := by
        congr 1; funext r; ring
      have hcomm2 : ∫ r, p1 r * deriv ψ r = ∫ r, (a r + (deriv a r) ^ 2 / a r) * deriv f r * deriv ψ r := rfl
      linarith
    have hiA : Integrable (fun r => deriv (deriv ψ) r * (Real.sqrt (a r) * (v 2) r)) := by
      simpa [smul_eq_mul] using hp2_loc.integrable_smul_left_of_hasCompactSupport (g := deriv (deriv ψ))
        (contDiff_deriv_smooth (contDiff_deriv_smooth hψ_cd)).continuous hsupp_d2
    have hiB : Integrable (fun r => deriv (deriv ψ) r * PP0 r) :=
      ((contDiff_deriv_smooth (contDiff_deriv_smooth hψ_cd)).continuous.mul hPP0_cont).integrable_of_hasCompactSupport
        hsupp_d2.mul_right
    have hiC : Integrable (fun r => deriv (deriv ψ) r * P1 r) :=
      ((contDiff_deriv_smooth (contDiff_deriv_smooth hψ_cd)).continuous.mul hP1_cont).integrable_of_hasCompactSupport
        hsupp_d2.mul_right
    have hsplit : (fun r => deriv (deriv ψ) r * (Real.sqrt (a r) * (v 2) r + PP0 r - P1 r)) =
        fun r => (deriv (deriv ψ) r * (Real.sqrt (a r) * (v 2) r) + deriv (deriv ψ) r * PP0 r) -
          deriv (deriv ψ) r * P1 r := by
      funext r; ring
    rw [hsplit, integral_sub (f := fun r => deriv (deriv ψ) r * (Real.sqrt (a r) * (v 2) r) + deriv (deriv ψ) r * PP0 r)
      (g := fun r => deriv (deriv ψ) r * P1 r) (hiA.add hiB) hiC,
      integral_add (f := fun r => deriv (deriv ψ) r * (Real.sqrt (a r) * (v 2) r))
        (g := fun r => deriv (deriv ψ) r * PP0 r) hiA hiB]
    have hcommA : ∫ r, deriv (deriv ψ) r * (Real.sqrt (a r) * (v 2) r) =
        ∫ r, Real.sqrt (a r) * (v 2) r * deriv (deriv ψ) r := by
      congr 1; funext r; ring
    have h0 := hv_inner_zero ψ hψ_cd hψ_supp
    linarith
  obtain ⟨c0, c1, hv2_eq_ae⟩ := hdbr2
  let q : ℝ → ℝ := fun r => (c0 + c1 * r + P1 r - PP0 r) / a r
  have hq_ae : (fun r => -u2 r) =ᵐ[volume] q := by
    filter_upwards [hv2_eq_ae, hv2_ae] with r hr1 hr2
    dsimp only [u2, q]
    have hane : a r ≠ 0 := ne_of_gt (ha_pos r)
    have hsne : Real.sqrt (a r) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (ha_pos r))
    have hsq : Real.sqrt (a r) * Real.sqrt (a r) = a r := Real.mul_self_sqrt (le_of_lt (ha_pos r))
    have h1 : Real.sqrt (a r) * (v 2) r = c0 + c1 * r + P1 r - PP0 r := by linarith
    rw [hr2] at h1
    field_simp [hsne, hane]
    rw [← h1]
    calc -((w_vec 2) r * a r)
        = -((w_vec 2) r * (Real.sqrt (a r) * Real.sqrt (a r))) := by rw [hsq]
      _ = Real.sqrt (a r) * (Real.sqrt (a r) * -(w_vec 2) r) := by ring
  have hf'_eq_int : ∀ r, deriv f r = deriv f 0 + ∫ t in (0 : ℝ)..r, q t := by
    intro r
    have h1 : deriv f r = -g1 r := (hf_d r).deriv
    have h0 : deriv f 0 = -cU := by
      rw [(hf_d 0).deriv]; dsimp only [g1, U2]; simp
    have hint_ae : ∫ t in (0 : ℝ)..r, (-u2 t) = ∫ t in (0 : ℝ)..r, q t :=
      intervalIntegral.integral_congr_ae (hq_ae.mono fun t ht _ => ht)
    rw [intervalIntegral.integral_neg] at hint_ae
    dsimp only [g1, U2] at h1
    linarith
  -- Bootstrap ContDiff ℝ (n : WithTop ℕ∞) f for all n : ℕ!
  have hf_cd_n : ∀ n : ℕ, ContDiff ℝ (n : WithTop ℕ∞) f := by
    intro n
    induction n with
    | zero =>
      rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiff_zero]
      exact hf_cont
    | succ k ih =>
      cases k with
      | zero =>
        rw [show ((1 : ℕ) : WithTop ℕ∞) = 0 + 1 from rfl, contDiff_succ_iff_deriv]
        refine ⟨fun r => (hf_d r).differentiableAt, by simp, ?_⟩
        rw [contDiff_zero]; exact hf'_cont
      | succ m =>
        -- f is C^(m+1) ⇒ p0 is C^(m+1) ⇒ P0 is C^(m+2) ⇒ PP0 is C^(m+3) ≥ C^(m+1)
        -- deriv f is C^m ⇒ p1 is C^m ⇒ P1 is C^(m+1) ⇒ q is C^(m+1) ⇒ deriv f is C^(m+2) ⇒ f is C^(m+3) ≥ C^(m+2)
        have hcast_m1 : (((m + 1 : ℕ) : WithTop ℕ∞)) = (m : WithTop ℕ∞) + 1 := by push_cast; rfl
        have hdf_m : ContDiff ℝ (m : WithTop ℕ∞) (deriv f) := by
          have ih' : ContDiff ℝ ((m : WithTop ℕ∞) + 1) f := by rwa [← hcast_m1]
          exact ih'.deriv'
        have ha_m1 : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) a := ha_cd.of_le (WithTop.coe_le_coe.mpr le_top)
        have ha'_m : ContDiff ℝ (m : WithTop ℕ∞) (deriv a) :=
          (contDiff_deriv_smooth ha_cd).of_le (WithTop.coe_le_coe.mpr le_top)
        have hp0_m1 : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) p0 := ha_m1.mul ih
        have hP0_m2 : ContDiff ℝ ((m + 2 : ℕ) : WithTop ℕ∞) P0 := contDiff_intervalIntegral_zero hp0_m1
        have hPP0_m1 : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) PP0 :=
          (contDiff_intervalIntegral_zero hP0_m2).of_le (by exact_mod_cast (by omega : m + 1 ≤ m + 3))
        have hp1_m : ContDiff ℝ (m : WithTop ℕ∞) p1 :=
          ((ha_cd.of_le (WithTop.coe_le_coe.mpr le_top)).add
            ((ha'_m.pow 2).div (ha_cd.of_le (WithTop.coe_le_coe.mpr le_top)) (fun r => ne_of_gt (ha_pos r)))).mul hdf_m
        have hP1_m1 : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) P1 := contDiff_intervalIntegral_zero hp1_m
        have hq_m1 : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) q :=
          (((contDiff_const.add (contDiff_const.mul contDiff_id)).add hP1_m1).sub hPP0_m1).div
            ha_m1 (fun r => ne_of_gt (ha_pos r))
        have hdf_m1 : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (deriv f) := by
          have heq : deriv f = fun r => deriv f 0 + ∫ t in (0 : ℝ)..r, q t := funext hf'_eq_int
          rw [heq]
          exact contDiff_const.add ((contDiff_intervalIntegral_zero hq_m1).of_le
            (by exact_mod_cast (by omega : m + 1 ≤ m + 2)))
        have hcast_m2 : (((m + 2 : ℕ) : WithTop ℕ∞)) = ((m + 1 : ℕ) : WithTop ℕ∞) + 1 := by push_cast; rfl
        rw [hcast_m2, contDiff_succ_iff_deriv]
        exact ⟨fun r => (hf_d r).differentiableAt, by simp, hdf_m1⟩
  have hf_cd : ContDiff ℝ smooth f := by
    rw [show smooth = ((⊤ : ℕ∞) : WithTop ℕ∞) from rfl, contDiff_infty]
    exact hf_cd_n
  -- Identify v 2 =ᵐ √a * deriv (deriv f)
  have hf''_eq_q : ∀ r, deriv (deriv f) r = q r := by
    intro r
    have heq : deriv f = fun x => deriv f 0 + ∫ t in (0 : ℝ)..x, q t := funext hf'_eq_int
    rw [heq]
    have hq_cont : Continuous q :=
      (((continuous_const.add (continuous_const.mul continuous_id)).add hP1_cont).sub hPP0_cont).div
        ha_cd.continuous (fun x => ne_of_gt (ha_pos x))
    have hd := (intervalIntegral.integral_hasDerivAt_right (hq_cont.intervalIntegrable 0 r)
      (hq_cont.stronglyMeasurableAtFilter _ _) hq_cont.continuousAt).const_add (deriv f 0)
    exact hd.deriv
  have hv2_f''_ae : (v 2 : ℝ → ℝ) =ᵐ[volume] fun r => Real.sqrt (a r) * deriv (deriv f) r := by
    filter_upwards [hv2_ae, hq_ae] with r h1 h2
    rw [hf''_eq_q r, ← h2, h1]
    dsimp only [u2]
    have hsne : Real.sqrt (a r) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (ha_pos r))
    field_simp [hsne]
  -- FiniteRadialEnergy a f
  have hfin : FiniteRadialEnergy a f := by
    unfold FiniteRadialEnergy
    have hv_sq : ∀ i : Fin 4, Integrable (fun r => ((v i) r) ^ 2) := fun i =>
      (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable (v i))).mp (Lp.memLp (v i))
    have hsum_int : Integrable (fun r => ((v 0) r) ^ 2 + ((v 1) r) ^ 2 + ((v 2) r) ^ 2 + ((v 3) r) ^ 2) :=
      (((hv_sq 0).add (hv_sq 1)).add (hv_sq 2)).add (hv_sq 3)
    refine hsum_int.congr ?_
    filter_upwards [hv0_ae, hv1_ae, hv2_f''_ae, hv3_ae] with r h0 h1 h2 h3
    rw [h0, h1, h2, h3]
    have hsq : Real.sqrt (a r) ^ 2 = a r := Real.sq_sqrt (le_of_lt (ha_pos r))
    have hane : a r ≠ 0 := ne_of_gt (ha_pos r)
    rw [mul_pow, mul_pow, mul_pow, mul_pow, div_pow, hsq]
    field_simp [hane]
  -- testPairing a f u = 0 for every CompactCylinderTest u
  have hpair : ∀ u : CylinderCoordinates → ℝ, CompactCylinderTest u → testPairing a f u = 0 := by
    intro u hu
    obtain ⟨hcd_u, hper_u, R, hR, hsupp_u⟩ := hu
    let ψ : ℝ → ℝ := fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), u (r, θ)
    have hψ_cd : ContDiff ℝ smooth ψ := contDiff_radialAvg ⟨hcd_u, hper_u, R, hR, hsupp_u⟩
    have hψ_supp : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun r hr => by
        by_contra hnot
        have hgt : R < |r| := by
          simp only [mem_Icc, not_and_or, not_le] at hnot
          rcases hnot with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        apply hr
        dsimp only [ψ]
        have heq : (fun θ => u (r, θ)) = fun _ => 0 := funext fun θ => hsupp_u r θ hgt
        rw [heq, intervalIntegral.integral_zero]
    have hψ_d1 : ∀ r, deriv ψ r = ∫ θ in (0 : ℝ)..(2 * Real.pi), dr u (r, θ) := fun r =>
      (hasDerivAt_radialAvg ⟨hcd_u, hper_u, R, hR, hsupp_u⟩ r).deriv
    have hψ_d2 : ∀ r, deriv (deriv ψ) r = ∫ θ in (0 : ℝ)..(2 * Real.pi), dr (dr u) (r, θ) := by
      intro r
      have heq : deriv ψ = fun x => ∫ θ in (0 : ℝ)..(2 * Real.pi), dr u (x, θ) := funext hψ_d1
      rw [heq]
      exact (hasDerivAt_radialAvg (compactCylinderTest_dr ⟨hcd_u, hper_u, R, hR, hsupp_u⟩) r).deriv
    -- Simplify inner θ-integral for each r!
    have hinner_r : ∀ r, ∫ θ in (0 : ℝ)..(2 * Real.pi), a r *
        (f r * u (r, θ) + deriv f r * dr u (r, θ) +
          deriv (deriv f) r * dr (dr u) (r, θ) +
          (deriv a r / a r * deriv f r) * angularHessian a u (r, θ)) =
        a r * f r * ψ r + (a r + (deriv a r) ^ 2 / a r) * deriv f r * deriv ψ r +
          a r * deriv (deriv f) r * deriv (deriv ψ) r := by
      intro r
      have hdt2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), dtheta (dtheta u) (r, θ) = 0 :=
        integral_dtheta_eq_zero (compactCylinderTest_dtheta ⟨hcd_u, hper_u, R, hR, hsupp_u⟩) r
      have hu_c : Continuous (fun θ => u (r, θ)) :=
        hcd_u.continuous.comp (continuous_const.prodMk continuous_id)
      have hdru_c : Continuous (fun θ => dr u (r, θ)) :=
        (compactCylinderTest_dr ⟨hcd_u, hper_u, R, hR, hsupp_u⟩).1.continuous.comp
          (continuous_const.prodMk continuous_id)
      have hdr2u_c : Continuous (fun θ => dr (dr u) (r, θ)) :=
        (compactCylinderTest_dr (compactCylinderTest_dr ⟨hcd_u, hper_u, R, hR, hsupp_u⟩)).1.continuous.comp
          (continuous_const.prodMk continuous_id)
      have hdt2u_c : Continuous (fun θ => dtheta (dtheta u) (r, θ)) :=
        (compactCylinderTest_dtheta (compactCylinderTest_dtheta ⟨hcd_u, hper_u, R, hR, hsupp_u⟩)).1.continuous.comp
          (continuous_const.prodMk continuous_id)
      have hfun : (fun θ => a r * (f r * u (r, θ) + deriv f r * dr u (r, θ) +
          deriv (deriv f) r * dr (dr u) (r, θ) +
          (deriv a r / a r * deriv f r) * angularHessian a u (r, θ))) =
          fun θ => ((a r * f r) * u (r, θ) + ((a r + (deriv a r) ^ 2 / a r) * deriv f r) * dr u (r, θ)) +
            ((a r * deriv (deriv f) r) * dr (dr u) (r, θ) +
              (deriv a r / (a r) ^ 2 * deriv f r) * dtheta (dtheta u) (r, θ)) := by
        funext θ
        unfold angularHessian
        have hane : a r ≠ 0 := ne_of_gt (ha_pos r)
        field_simp [hane]
        ring
      have h1 : IntervalIntegrable (fun θ => (a r * f r) * u (r, θ)) volume 0 (2 * Real.pi) :=
        (continuous_const.mul hu_c).intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun θ => ((a r + (deriv a r) ^ 2 / a r) * deriv f r) * dr u (r, θ)) volume 0 (2 * Real.pi) :=
        (continuous_const.mul hdru_c).intervalIntegrable _ _
      have h3 : IntervalIntegrable (fun θ => (a r * deriv (deriv f) r) * dr (dr u) (r, θ)) volume 0 (2 * Real.pi) :=
        (continuous_const.mul hdr2u_c).intervalIntegrable _ _
      have h4 : IntervalIntegrable (fun θ => (deriv a r / (a r) ^ 2 * deriv f r) * dtheta (dtheta u) (r, θ)) volume 0 (2 * Real.pi) :=
        (continuous_const.mul hdt2u_c).intervalIntegrable _ _
      rw [hfun,
        intervalIntegral.integral_add
          (f := fun θ => (a r * f r) * u (r, θ) + ((a r + (deriv a r) ^ 2 / a r) * deriv f r) * dr u (r, θ))
          (g := fun θ => (a r * deriv (deriv f) r) * dr (dr u) (r, θ) +
            (deriv a r / (a r) ^ 2 * deriv f r) * dtheta (dtheta u) (r, θ))
          (h1.add h2) (h3.add h4),
        intervalIntegral.integral_add (f := fun θ => (a r * f r) * u (r, θ))
          (g := fun θ => ((a r + (deriv a r) ^ 2 / a r) * deriv f r) * dr u (r, θ)) h1 h2,
        intervalIntegral.integral_add (f := fun θ => (a r * deriv (deriv f) r) * dr (dr u) (r, θ))
          (g := fun θ => (deriv a r / (a r) ^ 2 * deriv f r) * dtheta (dtheta u) (r, θ)) h3 h4,
        intervalIntegral.integral_const_mul (r := a r * f r),
        intervalIntegral.integral_const_mul (r := (a r + (deriv a r) ^ 2 / a r) * deriv f r),
        intervalIntegral.integral_const_mul (r := a r * deriv (deriv f) r),
        intervalIntegral.integral_const_mul (r := deriv a r / (a r) ^ 2 * deriv f r),
        hdt2, mul_zero, add_zero, ← hψ_d1 r, ← hψ_d2 r]
    unfold testPairing
    have hfun_r : (fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), a r *
        (f r * u (r, θ) + deriv f r * dr u (r, θ) +
          deriv (deriv f) r * dr (dr u) (r, θ) +
          (deriv a r / a r * deriv f r) * angularHessian a u (r, θ))) =
        fun r => a r * f r * ψ r + (a r + (deriv a r) ^ 2 / a r) * deriv f r * deriv ψ r +
          a r * deriv (deriv f) r * deriv (deriv ψ) r := funext hinner_r
    rw [hfun_r]
    have hsupp_d : HasCompactSupport (deriv ψ) := by
      obtain ⟨M, _, hM⟩ := exists_radius_of_hasCompactSupport hψ_supp
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M)) fun r hr => ?_
      by_contra hnot
      have hgt : M < |r| := by
        simp only [mem_Icc, not_and_or, not_le] at hnot
        rcases hnot with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hev : ψ =ᶠ[𝓝 r] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
        exact hM s hs
      exact hr (by rw [hev.deriv_eq, deriv_const])
    have hsupp_d2 : HasCompactSupport (deriv (deriv ψ)) := by
      obtain ⟨M, _, hM⟩ := exists_radius_of_hasCompactSupport hsupp_d
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M)) fun r hr => ?_
      by_contra hnot
      have hgt : M < |r| := by
        simp only [mem_Icc, not_and_or, not_le] at hnot
        rcases hnot with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hev : deriv ψ =ᶠ[𝓝 r] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
        exact hM s hs
      exact hr (by rw [hev.deriv_eq, deriv_const])
    have hi0 : Integrable (fun r => a r * f r * ψ r) :=
      ((ha_cd.continuous.mul hf_cont).mul hψ_cd.continuous).integrable_of_hasCompactSupport hψ_supp.mul_left
    have hi1 : Integrable (fun r => (a r + (deriv a r) ^ 2 / a r) * deriv f r * deriv ψ r) :=
      (hp1_cont.mul (contDiff_deriv_smooth hψ_cd).continuous).integrable_of_hasCompactSupport hsupp_d.mul_left
    have hi2 : Integrable (fun r => a r * deriv (deriv f) r * deriv (deriv ψ) r) :=
      ((ha_cd.continuous.mul (contDiff_deriv_smooth (contDiff_deriv_smooth hf_cd)).continuous).mul
        (contDiff_deriv_smooth (contDiff_deriv_smooth hψ_cd)).continuous).integrable_of_hasCompactSupport hsupp_d2.mul_left
    rw [integral_add (f := fun r => a r * f r * ψ r + (a r + (deriv a r) ^ 2 / a r) * deriv f r * deriv ψ r)
      (g := fun r => a r * deriv (deriv f) r * deriv (deriv ψ) r) (hi0.add hi1) hi2,
      integral_add (f := fun r => a r * f r * ψ r)
      (g := fun r => (a r + (deriv a r) ^ 2 / a r) * deriv f r * deriv ψ r) hi0 hi1]
    have hlast : ∫ r, a r * deriv (deriv f) r * deriv (deriv ψ) r =
        ∫ r, Real.sqrt (a r) * (v 2) r * deriv (deriv ψ) r := by
      refine integral_congr_ae ?_
      filter_upwards [hv2_f''_ae] with r hr
      rw [hr]
      have hsq : Real.sqrt (a r) * Real.sqrt (a r) = a r := Real.mul_self_sqrt (le_of_lt (ha_pos r))
      rw [← mul_assoc (Real.sqrt (a r)), hsq]
    rw [hlast]
    exact hv_inner_zero ψ hψ_cd hψ_supp
  exact ⟨f, hf_cd, hfin, hf_top, hf_bot, hpair⟩

end MO191706Proof

theorem OMA.solution : type_of% @OMA.S_mo_191706.main := by
  intro H hH hH1 hHint
  dsimp only
  set b := OMA.S_mo_191706.scale H
  set a := OMA.S_mo_191706.radius b
  have hb_cd : ContDiff ℝ OMA.S_mo_191706.smooth b := MO191706Proof.contDiff_scale hH hH1
  have hb_bds : ∀ r : ℝ, 0 < b r ∧ (H |r|)⁻¹ ≤ b r ∧ b r ≤ 1 := MO191706Proof.scale_bounds hH hH1
  have hb_pos : ∀ r : ℝ, 0 < b r := fun r => (hb_bds r).1
  have hb_der : ∀ r : ℝ, |deriv b r| ≤ 1 / 100 ∧ |deriv (deriv b) r| ≤ 1 / 100 :=
    MO191706Proof.scale_deriv_bounds hH hH1
  have hb_int : MeasureTheory.Integrable b := MO191706Proof.integrable_scale hH hH1 hHint
  have ha_cd : ContDiff ℝ OMA.S_mo_191706.smooth a := MO191706Proof.contDiff_radius hb_cd hb_pos
  have ha_pos : ∀ r : ℝ, 0 < a r := fun r =>
    lt_of_lt_of_le (by linarith [hb_pos r]) (MO191706Proof.radius_bounds hb_pos r).1
  have ha_d1 : ∀ r : ℝ, |deriv a r| < 1 / 2 :=
    MO191706Proof.radius_deriv_abs_lt_half hb_cd hb_pos (fun r => (hb_der r).1)
  refine ⟨hb_cd, ha_cd, MO191706Proof.contDiff_height ha_cd ha_d1,
    fun r => ⟨(hb_bds r).1, (hb_bds r).2.1, (hb_bds r).2.2, (hb_der r).1, (hb_der r).2⟩,
    hb_int,
    fun r => ⟨ha_pos r, ha_d1 r, MO191706Proof.height_pythagoras ha_cd ha_d1 r,
      MO191706Proof.gaussianCurvature_bound hH hH1 r⟩,
    MO191706Proof.integrable_radius hb_cd hb_pos hb_int,
    MO191706Proof.isClosedEmbedding_surface ha_cd ha_pos ha_d1,
    fun p hp => MO191706Proof.smoothEnergy_lower_bound hb_cd hb_pos (fun r => (hb_der r).1) hb_int p hp,
    MO191706Proof.exists_radial_witness hb_cd hb_pos (fun r => (hb_der r).1) hb_int⟩


