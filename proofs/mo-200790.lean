import OMAStatements.S_mo_200790
import Mathlib
-- Credit: @pankajarm

open Set MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace

namespace OMA.S_mo_200790

noncomputable def Tf (s : ℝ) : ℝ := (1 - s)⁻¹
noncomputable def Gf (s : ℝ) : ℝ := Tf s - Real.sin (Tf s)
noncomputable def Gd (s : ℝ) : ℝ := Tf s ^ 2 * (1 - Real.cos (Tf s))
noncomputable def Wf (s : ℝ) : ℝ := Real.exp (-Tf s) + 2 * Gd s
noncomputable def wfun (z : ℂ) : ℝ := Wf (‖z‖ ^ 2)

theorem Gd_nonneg' (s : ℝ) : 0 ≤ Gd s :=
  mul_nonneg (sq_nonneg _) (by linarith [Real.cos_le_one (Tf s)])

theorem Wf_pos' (s : ℝ) : 0 < Wf s := by
  unfold Wf; have := Gd_nonneg' s; positivity

theorem Tf_hasDeriv' {s : ℝ} (h : s ≠ 1) : HasDerivAt Tf (Tf s ^ 2) s := by
  have h1 : (1 : ℝ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have := ((hasDerivAt_id s).const_sub 1).inv h1
  refine this.congr_deriv ?_
  unfold Tf; simp only [id]; field_simp

theorem Gf_hasDeriv' {s : ℝ} (h : s ≠ 1) : HasDerivAt Gf (Gd s) s := by
  have hT := Tf_hasDeriv' h
  have := hT.sub hT.sin
  refine this.congr_deriv ?_
  unfold Gd; ring

theorem Gd_cont' {s : ℝ} (h : s ≠ 1) : ContinuousAt Gd s := by
  have hT := (Tf_hasDeriv' h).continuousAt
  exact (hT.pow 2).mul (continuousAt_const.sub (Real.continuous_cos.continuousAt.comp hT))

theorem Wf_cont' {s : ℝ} (h : s ≠ 1) : ContinuousAt Wf s := by
  have hT := (Tf_hasDeriv' h).continuousAt
  exact (Real.continuous_exp.continuousAt.comp hT.neg).add (continuousAt_const.mul (Gd_cont' h))

theorem wfun_pos' (z : ℂ) : 0 < wfun z := Wf_pos' _

theorem disk_sq' {z : ℂ} (hz : z ∈ disk) : ‖z‖ ^ 2 < 1 := by
  have : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  nlinarith [norm_nonneg z]

theorem wfun_smooth' : ContDiffOn ℝ ∞ wfun disk := by
  have hs : ContDiffOn ℝ ∞ (fun z : ℂ => (1 - ‖z‖ ^ 2)⁻¹) disk := by
    apply ContDiffOn.inv (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn
    intro z hz
    have := disk_sq' hz
    linarith
  have h1 := Real.contDiff_exp.comp_contDiffOn hs.neg
  have h2 := Real.contDiff_cos.comp_contDiffOn hs
  have h3 : ContDiffOn ℝ ∞ (fun z : ℂ => Real.exp (-(1 - ‖z‖ ^ 2)⁻¹) +
      2 * ((1 - ‖z‖ ^ 2)⁻¹ ^ 2 * (1 - Real.cos ((1 - ‖z‖ ^ 2)⁻¹)))) disk :=
    h1.add (contDiffOn_const.mul ((hs.pow 2).mul (contDiffOn_const.sub h2)))
  exact h3

theorem pathLength_eq' {x y : Disk} (c : SmoothPath x y) :
    pathLength wfun c = ∫ t in (0 : ℝ)..1, wfun (c.curve t) *
          ‖derivWithin c.curve (Icc 0 1) t‖ := by
  unfold pathLength tensor
  congr 1
  funext t
  rw [real_inner_self_eq_norm_sq, ← mul_pow,
    Real.sqrt_sq (mul_nonneg (wfun_pos' _).le (norm_nonneg _))]

def segPath' (x y : Disk) : SmoothPath x y where
  curve := fun t => (x : ℂ) + (t : ℂ) * ((y : ℂ) - x)
  smooth := by
    apply ContDiff.contDiffOn
    exact contDiff_const.add ((Complex.ofRealCLM.contDiff).mul contDiff_const)
  inside := by
    intro t ht
    have hc : Convex ℝ disk := convex_ball 0 1
    have := hc.add_smul_sub_mem x.2 y.2 ht
    simpa [Complex.real_smul] using this
  start := by simp
  finish := by simp

theorem gdist_lt_top' (x y : Disk) : gdist wfun x y < ⊤ :=
  lt_of_le_of_lt (iInf_le _ (segPath' x y)) ENNReal.ofReal_lt_top

theorem lower' {x y : Disk} (c : SmoothPath x y) :
    Gf (‖(y : ℂ)‖ ^ 2) - Gf (‖(x : ℂ)‖ ^ 2) ≤ pathLength wfun c := by
  rw [pathLength_eq']
  set c' := derivWithin c.curve (Icc 0 1) with hc'
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, ‖c.curve t‖ < 1 := fun t ht =>
    mem_ball_zero_iff.mp (c.inside ht)
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, ‖c.curve t‖ ^ 2 ≠ 1 := fun t ht =>
    (disk_sq' (c.inside ht)).ne
  have hcc : ContinuousOn c.curve (Icc 0 1) := c.smooth.continuousOn
  have hcc' : ContinuousOn c' (Icc 0 1) :=
    c.smooth.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hdc : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt c.curve (c' t) t := by
    intro t ht
    have hmem : Icc (0 : ℝ) 1 ∈ nhds t := Icc_mem_nhds ht.1 ht.2
    have hd : DifferentiableWithinAt ℝ c.curve (Icc 0 1) t :=
      (c.smooth.differentiableOn one_ne_zero) t (Ioo_subset_Icc_self ht)
    have := (hd.differentiableAt hmem).hasDerivAt
    rw [hc', derivWithin_of_mem_nhds hmem]
    exact this
  have hsq : ContinuousOn (fun t => ‖c.curve t‖ ^ 2) (Icc 0 1) := hcc.norm.pow 2
  have hfcont : ContinuousOn (fun t => Gf (‖c.curve t‖ ^ 2)) (Icc 0 1) := by
    intro t ht
    exact ContinuousAt.comp_continuousWithinAt (g := Gf) (f := fun t => ‖c.curve t‖ ^ 2)
      ((Gf_hasDeriv' (hne t ht)).continuousAt) (hsq t ht)
  have hf'cont : ContinuousOn
      (fun t => Gd (‖c.curve t‖ ^ 2) * (2 * ⟪c.curve t, c' t⟫_ℝ)) (Icc 0 1) := by
    intro t ht
    have e1 := ContinuousAt.comp_continuousWithinAt (g := Gd) (f := fun t => ‖c.curve t‖ ^ 2)
      (Gd_cont' (hne t ht)) (hsq t ht)
    have e2 : ContinuousWithinAt (fun t => ⟪c.curve t, c' t⟫_ℝ) (Icc 0 1) t :=
      (hcc t ht).inner (hcc' t ht)
    exact e1.mul (continuousWithinAt_const.mul e2)
  have hgcont : ContinuousOn (fun t => wfun (c.curve t) * ‖c' t‖) (Icc 0 1) := by
    intro t ht
    have e1 := ContinuousAt.comp_continuousWithinAt (g := Wf) (f := fun t => ‖c.curve t‖ ^ 2)
      (Wf_cont' (hne t ht)) (hsq t ht)
    exact e1.mul (hcc' t ht).norm
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun t => Gd (‖c.curve t‖ ^ 2) * (2 * ⟪c.curve t, c' t⟫_ℝ)) zero_le_one hfcont
    (fun t ht => HasDerivAt.comp (h₂ := Gf) (h := fun t => ‖c.curve t‖ ^ 2) t
      (Gf_hasDeriv' (hne t (Ioo_subset_Icc_self ht))) ((hdc t ht).norm_sq)) (hf'cont.intervalIntegrable_of_Icc zero_le_one)
  simp only [c.start, c.finish] at hftc
  rw [← hftc]
  apply intervalIntegral.integral_mono_on zero_le_one
    (hf'cont.intervalIntegrable_of_Icc zero_le_one) (hgcont.intervalIntegrable_of_Icc zero_le_one)
  intro t ht
  have h1 : ⟪c.curve t, c' t⟫_ℝ ≤ ‖c' t‖ := by
    have := real_inner_le_norm (c.curve t) (c' t)
    have h2 := hin t ht
    nlinarith [norm_nonneg (c' t)]
  have hG := Gd_nonneg' (‖c.curve t‖ ^ 2)
  have hE := Real.exp_pos (-Tf (‖c.curve t‖ ^ 2))
  show Gd (‖c.curve t‖ ^ 2) * (2 * ⟪c.curve t, c' t⟫_ℝ) ≤
    (Real.exp (-Tf (‖c.curve t‖ ^ 2)) + 2 * Gd (‖c.curve t‖ ^ 2)) * ‖c' t‖
  nlinarith [norm_nonneg (c' t), mul_le_mul_of_nonneg_left h1 hG,
    mul_nonneg hE.le (norm_nonneg (c' t))]

theorem arc_curve_deriv' (x : ℂ) (θ t : ℝ) :
    HasDerivAt (fun t : ℝ => x * Complex.exp (((t * θ : ℝ) : ℂ) * Complex.I))
      (x * (Complex.exp (((t * θ : ℝ) : ℂ) * Complex.I) * (((1 * θ : ℝ) : ℂ) * Complex.I))) t := by
  have h1 : HasDerivAt (fun t : ℝ => ((t * θ : ℝ) : ℂ)) (((1 * θ : ℝ) : ℂ)) t :=
    ((hasDerivAt_id t).mul_const θ).ofReal_comp
  exact ((h1.mul_const Complex.I).cexp).const_mul x

noncomputable def arcPath' (x y : Disk) (hx0 : (x : ℂ) ≠ 0) (hxy : ‖(x : ℂ)‖ = ‖(y : ℂ)‖) : SmoothPath x y where
  curve := fun t => (x : ℂ) * Complex.exp (((t * Complex.arg ((y : ℂ) / x) : ℝ) : ℂ) * Complex.I)
  smooth := by
    apply ContDiff.contDiffOn
    have h1 : ContDiff ℝ 1 (fun t : ℝ => ((t * Complex.arg ((y : ℂ) / x) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_id.mul contDiff_const)
    exact contDiff_const.mul ((h1.mul contDiff_const).cexp)
  inside := by
    intro t _
    show _ ∈ Metric.ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mem_ball_zero_iff.mp x.2
  start := by simp
  finish := by
    have hn : ‖(y : ℂ) / x‖ = 1 := by
      rw [norm_div, hxy, div_self]
      rw [← hxy]; exact norm_ne_zero_iff.mpr hx0
    have := Complex.norm_mul_exp_arg_mul_I ((y : ℂ) / x)
    rw [hn, Complex.ofReal_one, one_mul] at this
    simp only [one_mul]
    rw [this]
    field_simp

theorem arc' (x y : Disk) (hx0 : (x : ℂ) ≠ 0) (hxy : ‖(x : ℂ)‖ = ‖(y : ℂ)‖) :
    gdist wfun x y ≤ ENNReal.ofReal (Wf (‖(x : ℂ)‖ ^ 2) * Real.pi) := by
  refine le_trans (iInf_le _ (arcPath' x y hx0 hxy)) (ENNReal.ofReal_le_ofReal ?_)
  rw [pathLength_eq']
  set θ := Complex.arg ((y : ℂ) / x)
  have hcongr : ∀ t ∈ uIcc (0 : ℝ) 1,
      wfun ((arcPath' x y hx0 hxy).curve t) *
        ‖derivWithin (arcPath' x y hx0 hxy).curve (Icc 0 1) t‖ =
      Wf (‖(x : ℂ)‖ ^ 2) * (‖(x : ℂ)‖ * |θ|) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hd := (arc_curve_deriv' (x : ℂ) θ t).hasDerivWithinAt (s := Icc 0 1)
    have hdw : derivWithin (arcPath' x y hx0 hxy).curve (Icc 0 1) t =
        (x : ℂ) * (Complex.exp (((t * θ : ℝ) : ℂ) * Complex.I) *
          (((1 * θ : ℝ) : ℂ) * Complex.I)) :=
      hd.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    rw [hdw]
    unfold wfun
    simp only [arcPath']
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, mul_one, one_mul]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
  simp only [sub_zero, one_smul]
  have hW := Wf_pos' (‖(x : ℂ)‖ ^ 2)
  have hx1 : ‖(x : ℂ)‖ ≤ 1 := (mem_ball_zero_iff.mp x.2).le
  have hθ : |θ| ≤ Real.pi := Complex.abs_arg_le_pi _
  apply mul_le_mul_of_nonneg_left _ hW.le
  calc ‖(x : ℂ)‖ * |θ| ≤ 1 * |θ| := mul_le_mul_of_nonneg_right hx1 (abs_nonneg _)
    _ ≤ Real.pi := by linarith

theorem cpt_bound' (f : Disk → Disk) (hf : Continuous f) (r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1) :
    ∃ σ < 1, ∀ z : Disk, ‖(z : ℂ)‖ ≤ r → ‖(f z : ℂ)‖ ≤ σ := by
  have hmem : ∀ z : Metric.closedBall (0 : ℂ) r, (z : ℂ) ∈ disk := fun z =>
    mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp z.2) hr)
  let g : Metric.closedBall (0 : ℂ) r → Disk := fun z => f ⟨z.1, hmem z⟩
  have hg : Continuous g := hf.comp (Continuous.subtype_mk continuous_subtype_val _)
  have : CompactSpace (Metric.closedBall (0 : ℂ) r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hK := isCompact_range hg
  obtain ⟨m, _, hmax⟩ := hK.exists_isMaxOn
    (range_nonempty_iff_nonempty.mpr ⟨⟨0, by simp [hr0]⟩⟩)
    (continuous_norm.comp continuous_subtype_val).continuousOn
  refine ⟨‖(m : ℂ)‖, mem_ball_zero_iff.mp m.2, ?_⟩
  intro z hz
  exact hmax ⟨⟨z.1, mem_closedBall_zero_iff.mpr hz⟩, rfl⟩

theorem ray' (e : Disk ≃ₜ Disk) (ρ r : ℝ)
    (hρ : ∀ z : Disk, ‖(e z : ℂ)‖ ≤ 1 / 2 → ‖(z : ℂ)‖ ≤ ρ) (hρ0 : 0 ≤ ρ) (hρr : ρ < r)
    (hr : r < 1) (d : ℂ) (hd : ‖d‖ = 1) :
    ∃ x : Disk, ‖(x : ℂ)‖ = r ∧ ∃ t : ℝ, 1 / 2 < t ∧ (e x : ℂ) = t * d := by
  obtain ⟨σ, hσ1, hσ⟩ := cpt_bound' e e.continuous r (by linarith) hr
  set th := (1 + max σ 0) / 2 with hth
  have hth0 : 0 ≤ th := by rw [hth]; have := le_max_right σ 0; linarith
  have hth1 : th < 1 := by
    rw [hth]; have := max_lt hσ1 one_pos; linarith
  have hσth : σ < th := by rw [hth]; have := le_max_left σ 0; linarith
  have hmk : ∀ t : ℝ, ((projIcc 0 th hth0 t : ℝ) : ℂ) * d ∈ disk := by
    intro t
    show _ ∈ Metric.ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, norm_mul, hd, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (projIcc 0 th hth0 t).2.1]
    exact lt_of_le_of_lt (projIcc 0 th hth0 t).2.2 hth1
  let mk : ℝ → Disk := fun t => ⟨((projIcc 0 th hth0 t : ℝ) : ℂ) * d, hmk t⟩
  have hmkc : Continuous mk := by
    apply Continuous.subtype_mk
    exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_projIcc)).mul
      continuous_const
  let h : ℝ → ℝ := fun t => ‖((e.symm (mk t) : Disk) : ℂ)‖
  have hc : Continuous h := continuous_norm.comp (continuous_subtype_val.comp
    (e.symm.continuous.comp hmkc))
  have hmkv : ∀ t ∈ Icc 0 th, ((mk t : Disk) : ℂ) = (t : ℂ) * d := by
    intro t ht
    show ((projIcc 0 th hth0 t : ℝ) : ℂ) * d = _
    rw [projIcc_of_mem hth0 ht]
  have h0 : h 0 ≤ ρ := by
    apply hρ
    rw [e.apply_symm_apply, hmkv 0 ⟨le_rfl, hth0⟩]
    simp
  have h1 : r < h th := by
    by_contra hcon
    push Not at hcon
    have := hσ _ hcon
    rw [e.apply_symm_apply, hmkv th ⟨hth0, le_rfl⟩, norm_mul, hd, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hth0] at this
    linarith
  obtain ⟨t, ht, hrt⟩ := intermediate_value_Icc hth0 hc.continuousOn
    ⟨by linarith, h1.le⟩
  refine ⟨e.symm (mk t), hrt, t, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    have := hρ (e.symm (mk t))
    rw [e.apply_symm_apply, hmkv t ht, norm_mul, hd, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ht.1] at this
    have := this hcon
    have : h t ≤ ρ := this
    linarith
  · rw [e.apply_symm_apply, hmkv t ht]

theorem part_small' (e : Disk ≃ₜ Disk) (C p : ℝ) (hC : 0 < C) (hp : 0 < p) :
    ∃ x y : Disk, (gdist wfun x y).toReal < C * (dist (e x) (e y)) ^ p := by
  obtain ⟨ρ0, hρ01, hρ0⟩ := cpt_bound' e.symm e.symm.continuous (1 / 2) (by norm_num)
    (by norm_num)
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = max ρ0 0 := ⟨_, rfl⟩
  have hρnn : 0 ≤ ρ := by rw [hρdef]; exact le_max_right _ _
  have hρ : ∀ z : Disk, ‖(e z : ℂ)‖ ≤ 1 / 2 → ‖(z : ℂ)‖ ≤ ρ := by
    intro z hz
    have := hρ0 (e z) hz
    rw [e.symm_apply_apply] at this
    rw [hρdef]
    exact le_trans this (le_max_left _ _)
  have hρ1 : ρ < 1 := by rw [hρdef]; exact max_lt hρ01 one_pos
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  have hpos : 0 < 1 - ρ ^ 2 := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (max (1 / (1 - ρ ^ 2)) (Real.pi / C) + 1)
  have hm1 := le_max_left (1 / (1 - ρ ^ 2)) (Real.pi / C)
  have hm2 := le_max_right (1 / (1 - ρ ^ 2)) (Real.pi / C)
  have hq : 0 < 1 / (1 - ρ ^ 2) := by positivity
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = (k : ℝ) * (2 * Real.pi) := ⟨_, rfl⟩
  have hτk : (k : ℝ) ≤ τ := by rw [hτ]; nlinarith [Real.pi_gt_three]
  have hτ1 : 1 < τ := by linarith
  have hτ0 : 0 < τ := by linarith
  have hτρ : 1 / τ < 1 - ρ ^ 2 := by
    rw [div_lt_iff₀ hτ0]
    have : 1 / (1 - ρ ^ 2) < τ := by linarith
    rw [div_lt_iff₀ hpos] at this
    linarith
  have hτC : Real.pi < C * τ := by
    have : Real.pi / C < τ := by linarith
    rw [div_lt_iff₀ hC] at this
    linarith
  have hiτ : 0 < 1 / τ := by positivity
  have hiτ1 : 1 / τ < 1 := by rw [div_lt_one hτ0]; exact hτ1
  obtain ⟨r, hrdef⟩ : ∃ r, r = Real.sqrt (1 - 1 / τ) := ⟨_, rfl⟩
  have hr2 : r ^ 2 = 1 - 1 / τ := by rw [hrdef]; exact Real.sq_sqrt (by linarith)
  have hr0 : 0 ≤ r := by rw [hrdef]; exact Real.sqrt_nonneg _
  have hr1 : r < 1 := by nlinarith
  have hρr : ρ < r := by
    by_contra hcon
    push Not at hcon
    nlinarith
  obtain ⟨x, hx, t1, ht1, hex⟩ := ray' e ρ r hρ hρnn hρr hr1 1 (by simp)
  obtain ⟨y, hy, t2, ht2, hey⟩ := ray' e ρ r hρ hρnn hρr hr1 (-1) (by simp)
  refine ⟨x, y, ?_⟩
  have hdist : 1 ≤ dist (e x) (e y) := by
    rw [Subtype.dist_eq, hex, hey, dist_eq_norm]
    have : (t1 : ℂ) * 1 - t2 * (-1) = ((t1 + t2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hx0 : (x : ℂ) ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [hx]; linarith
  have harc := arc' x y hx0 (by rw [hx, hy])
  have hW : Wf (‖(x : ℂ)‖ ^ 2) = Real.exp (-τ) := by
    rw [hx, hr2]
    have hT : Tf (1 - 1 / τ) = τ := by
      unfold Tf
      rw [sub_sub_cancel, one_div, inv_inv]
    unfold Wf Gd
    rw [hT, hτ, Real.cos_nat_mul_two_pi]
    ring
  rw [hW] at harc
  have hle := ENNReal.toReal_le_of_le_ofReal (by positivity) harc
  have hexp : Real.exp (-τ) * τ < 1 := by
    rw [Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos τ)]
    linarith [Real.add_one_lt_exp hτ0.ne']
  have hlt : Real.exp (-τ) * Real.pi < C := by
    have h1 : Real.exp (-τ) * Real.pi * τ < C * τ := by
      have := mul_lt_mul_of_pos_right hexp Real.pi_pos
      nlinarith
    exact lt_of_mul_lt_mul_right h1 hτ0.le
  have hCd : C ≤ C * (dist (e x) (e y)) ^ p :=
    le_mul_of_one_le_right hC.le (Real.one_le_rpow hdist hp.le)
  linarith

theorem part_large' (e : Disk ≃ₜ Disk) (C p : ℝ) (hC : 0 < C) (hp : 0 < p) :
    ∃ x y : Disk, C * (dist (e x) (e y)) ^ p < (gdist wfun x y).toReal := by
  have h2p : 0 < C * (2 : ℝ) ^ p := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (C * (2 : ℝ) ^ p + 4)
  have hN2 : (2 : ℝ) ≤ N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hiN : 1 / (N : ℝ) < 1 := by rw [div_lt_one hN0]; linarith
  have hiN0 : 0 < 1 / (N : ℝ) := by positivity
  obtain ⟨a, hadef⟩ : ∃ a, a = Real.sqrt (1 - 1 / (N : ℝ)) := ⟨_, rfl⟩
  have ha2 : a ^ 2 = 1 - 1 / (N : ℝ) := by rw [hadef]; exact Real.sq_sqrt (by linarith)
  have ha0 : 0 ≤ a := by rw [hadef]; exact Real.sqrt_nonneg _
  have ha1 : a < 1 := by nlinarith
  have hya : ‖((a : ℝ) : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0]
  let y : Disk := ⟨(a : ℂ), mem_ball_zero_iff.mpr (by rw [hya]; exact ha1)⟩
  let x : Disk := ⟨0, mem_ball_zero_iff.mpr (by simp)⟩
  refine ⟨x, y, ?_⟩
  have hGy : Gf (‖(y : ℂ)‖ ^ 2) = N - Real.sin N := by
    show Gf (‖((a : ℝ) : ℂ)‖ ^ 2) = _
    rw [hya, ha2]
    unfold Gf Tf
    rw [sub_sub_cancel, one_div, inv_inv]
  have hGx : Gf (‖(x : ℂ)‖ ^ 2) = 1 - Real.sin 1 := by
    show Gf (‖(0 : ℂ)‖ ^ 2) = _
    unfold Gf Tf
    simp
  have hlow : ∀ c : SmoothPath x y, (N : ℝ) - Real.sin N - (1 - Real.sin 1) ≤ pathLength wfun c := by
    intro c
    have := lower' c
    rw [hGy, hGx] at this
    exact this
  have hD : (N : ℝ) - 3 ≤ (N : ℝ) - Real.sin N - (1 - Real.sin 1) := by
    linarith [Real.sin_le_one (N : ℝ), Real.neg_one_le_sin 1]
  have hge : ENNReal.ofReal ((N : ℝ) - Real.sin N - (1 - Real.sin 1)) ≤ gdist wfun x y :=
    le_iInf fun c => ENNReal.ofReal_le_ofReal (hlow c)
  have hge' := ENNReal.toReal_mono (gdist_lt_top' x y).ne hge
  rw [ENNReal.toReal_ofReal (by linarith)] at hge'
  have hd2 : dist (e x) (e y) ≤ 2 := by
    rw [Subtype.dist_eq]
    have h1 := dist_le_norm_add_norm ((e x : Disk) : ℂ) ((e y : Disk) : ℂ)
    have h2 := (mem_ball_zero_iff.mp (e x).2).le
    have h3 := (mem_ball_zero_iff.mp (e y).2).le
    linarith
  have hCd : C * (dist (e x) (e y)) ^ p ≤ C * (2 : ℝ) ^ p :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd2 hp.le) hC.le
  linarith

theorem solution' : type_of% @OMA.S_mo_200790.main := by
  refine ⟨?_, wfun, wfun_smooth', fun z _ => wfun_pos' z,
    ⟨fun z => Real.log (wfun z), wfun_smooth'.log (fun z _ => (wfun_pos' z).ne'), ?_⟩,
    fun x y c => pathLength_eq' c, gdist_lt_top',
    fun e C p hC hp => ⟨part_small' e C p hC hp, part_large' e C p hC hp⟩⟩
  · show SimplyConnectedSpace ↥(Metric.ball (0 : ℂ) 1)
    have := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    infer_instance
  · intro z _ v₁ v₂
    unfold tensor
    rw [two_mul, Real.exp_add, Real.exp_log (wfun_pos' z)]
    ring

end OMA.S_mo_200790

theorem OMA.solution : type_of% @OMA.S_mo_200790.main := OMA.S_mo_200790.solution'
