import OMAStatements.S_mo_478233

noncomputable section

open Complex Filter MeasureTheory OMA.S_mo_478233

namespace OMA_mo_478233_Aux

/-! ### Complex exponential and cross-product helpers -/

private lemma exp_neg_mul_I_eq (α : ℝ) :
    Complex.exp (-((α : ℂ) * I)) = (Real.cos α : ℂ) - (Real.sin α : ℂ) * I := by
  have h : -((α : ℂ) * I) = (((-α : ℝ) : ℂ) * I) := by push_cast; ring
  rw [h, Complex.exp_mul_I]
  have hc : Complex.cos ((-α : ℝ) : ℂ) = (Real.cos α : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_neg]
  have hs : Complex.sin ((-α : ℝ) : ℂ) = -(Real.sin α : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_neg, Complex.ofReal_neg]
  rw [hc, hs]
  ring

private lemma exp_neg_mul_I_re (α : ℝ) : (Complex.exp (-((α : ℂ) * I))).re = Real.cos α := by
  rw [exp_neg_mul_I_eq]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero]

private lemma exp_neg_mul_I_im (α : ℝ) : (Complex.exp (-((α : ℂ) * I))).im = -Real.sin α := by
  rw [exp_neg_mul_I_eq]
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_sub]

private lemma norm_exp_neg_mul_I (α : ℝ) : ‖Complex.exp (-((α : ℂ) * I))‖ = 1 := by
  have h : -((α : ℂ) * I) = (((-α : ℝ) : ℂ) * I) := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma exp_neg_pi_div_two_mul_I :
    Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * I) = -I := by
  have h : -((Real.pi / 2 : ℝ) : ℂ) * I = -(((Real.pi / 2 : ℝ) : ℂ) * I) := by ring
  rw [h, exp_neg_mul_I_eq, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma cross_mul_exp_neg (α : ℝ) (u v : ℂ) :
    cross (Complex.exp (-((α : ℂ) * I)) * u) (Complex.exp (-((α : ℂ) * I)) * v) = cross u v := by
  simp only [cross, Complex.mul_re, Complex.mul_im, exp_neg_mul_I_re, exp_neg_mul_I_im]
  have hcs := Real.cos_sq_add_sin_sq α
  linear_combination (u.re * v.im - u.im * v.re) * hcs

private lemma trig_alpha_bounds {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ Real.pi / 4) :
    0 < Real.sin α ∧ 0 < Real.cos α ∧ Real.sin α ≤ Real.cos α := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hle : Real.sin α ≤ Real.cos α := by
    have h1 : Real.sin α ≤ Real.sin (Real.pi / 4) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hα1
    have h2 : Real.cos (Real.pi / 4) ≤ Real.cos α :=
      Real.cos_le_cos_of_nonneg_of_le_pi hα0.le (by linarith) hα1
    rw [Real.sin_pi_div_four] at h1
    rw [Real.cos_pi_div_four] at h2
    linarith
  exact ⟨hsin, hcos, hle⟩

/-! ### Periodicity, bounds, and positive gyration radius for Admissible ρ -/

private lemma periodic_add_int_mul {ρ : ℝ → ℝ} (hper : Function.Periodic ρ (2 * Real.pi))
    (k : ℤ) (x : ℝ) : ρ (x + (k : ℝ) * (2 * Real.pi)) = ρ x := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih =>
    have h1 : x + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
        (x + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
    rw [h1, hper]
    simpa using ih x
  | pred n ih =>
    have h1 : (x + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
        x + (-(n : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [← hper (x + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)), h1]
    simpa using ih x

private lemma admissible_bounds {ρ : ℝ → ℝ} (hρ : Admissible ρ) :
    ∃ rmin rmax : ℝ, 0 < rmin ∧ rmin ≤ rmax ∧ ∀ χ, rmin ≤ ρ χ ∧ ρ χ ≤ rmax := by
  have hcont : Continuous ρ := hρ.smooth.continuous
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_refl 0, by linarith [Real.pi_pos]⟩
  obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont.continuousOn
  obtain ⟨x1, hx1, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont.continuousOn
  refine ⟨ρ x0, ρ x1, hρ.pos x0, hmin hx1, fun χ => ?_⟩
  set k : ℤ := ⌊χ / (2 * Real.pi)⌋
  set χ' : ℝ := χ - (k : ℝ) * (2 * Real.pi)
  have h2pi : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  have hle : (k : ℝ) ≤ χ / (2 * Real.pi) := Int.floor_le _
  have hlt : χ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hχ' : χ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    constructor
    · have := (le_div_iff₀ h2pi).mp hle
      linarith
    · have := (div_lt_iff₀ h2pi).mp hlt
      linarith
  have heq : ρ χ = ρ χ' := by
    have hdecomp : χ = χ' + (k : ℝ) * (2 * Real.pi) := by ring
    rw [hdecomp, periodic_add_int_mul hρ.periodic k χ']
  rw [heq]
  exact ⟨hmin hχ', hmax hχ'⟩

private lemma admissible_lipschitz {ρ : ℝ → ℝ} (hρ : Admissible ρ) {rmax : ℝ}
    (hmax : ∀ χ, ρ χ ≤ rmax) (x y : ℝ) :
    |ρ x - ρ y| ≤ (rmax / 4) * |x - y| := by
  have hdiff : Differentiable ℝ ρ := hρ.smooth.differentiable (by norm_num)
  have hdcont : Continuous (deriv ρ) := hρ.smooth.continuous_deriv (by norm_num)
  have hsub : ρ x - ρ y = ∫ t in y..x, deriv ρ t := by
    exact (intervalIntegral.integral_deriv_eq_sub (fun t _ => hdiff t)
      (hdcont.intervalIntegrable y x)).symm
  rw [hsub]
  have hbound : ∀ t ∈ Set.uIoc y x, ‖deriv ρ t‖ ≤ rmax / 4 := fun t _ => by
    rw [Real.norm_eq_abs]
    exact (hρ.slope t).trans (by linarith [hmax t])
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs] at h1
  exact h1

private lemma gyrationSq_pos {ρ : ℝ → ℝ} (hρ : Admissible ρ) :
    0 < gyrationSq (polarShape ρ) := by
  obtain ⟨rmin, rmax, hrmin, hle, hbd⟩ := admissible_bounds hρ
  have hsub1 : Metric.closedBall (0 : ℂ) rmin ⊆ polarShape ρ := fun z hz => by
    simp only [Metric.mem_closedBall, dist_zero_right] at hz
    exact hz.trans (hbd (arg z)).1
  have hsub2 : polarShape ρ ⊆ Metric.closedBall (0 : ℂ) rmax := fun z hz => by
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact hz.trans (hbd (arg z)).2
  set c0 : ℂ := ((3 / 4 * rmin : ℝ) : ℂ)
  set b0 : Set ℂ := Metric.ball c0 (rmin / 8)
  have hb0_sub : b0 ⊆ polarShape ρ := fun z hz => by
    apply hsub1
    simp only [Metric.mem_closedBall, dist_zero_right]
    simp only [b0, Metric.mem_ball, dist_eq_norm] at hz
    have hc0 : ‖c0‖ = 3 / 4 * rmin := by
      simp [c0, Complex.norm_real, abs_of_pos hrmin]
    have htri : ‖z‖ ≤ ‖z - c0‖ + ‖c0‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - c0) c0
    linarith
  have hb0_norm : ∀ z ∈ b0, (rmin / 2) ^ 2 ≤ ‖z‖ ^ 2 := fun z hz => by
    simp only [b0, Metric.mem_ball, dist_eq_norm] at hz
    have hc0 : ‖c0‖ = 3 / 4 * rmin := by
      simp [c0, Complex.norm_real, abs_of_pos hrmin]
    have htri : ‖c0‖ ≤ ‖c0 - z‖ + ‖z‖ := by
      simpa [sub_add_cancel] using norm_add_le (c0 - z) z
    rw [norm_sub_rev] at htri
    have hz_ge : rmin / 2 ≤ ‖z‖ := by linarith
    nlinarith
  have hvol_b0_pos : 0 < volume b0 :=
    Metric.measure_ball_pos volume c0 (by linarith)
  have hvol_b0_lt_top : volume b0 < ⊤ :=
    (measure_mono (hb0_sub.trans hsub2)).trans_lt measure_closedBall_lt_top
  have hvol_B_pos : 0 < volume (polarShape ρ) :=
    hvol_b0_pos.trans_le (measure_mono hb0_sub)
  have hvol_B_lt_top : volume (polarShape ρ) < ⊤ :=
    (measure_mono hsub2).trans_lt measure_closedBall_lt_top
  have hvol_B_real_pos : 0 < volume.real (polarShape ρ) :=
    ENNReal.toReal_pos hvol_B_pos.ne' hvol_B_lt_top.ne
  have hvol_b0_real_pos : 0 < volume.real b0 :=
    ENNReal.toReal_pos hvol_b0_pos.ne' hvol_b0_lt_top.ne
  have hint_max : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) (Metric.closedBall (0 : ℂ) rmax) volume :=
    (continuous_norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 rmax)
  have hint_B : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) (polarShape ρ) volume :=
    hint_max.mono_set hsub2
  have hint_b0 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) b0 volume :=
    hint_B.mono_set hb0_sub
  have hint_const : IntegrableOn (fun _ : ℂ => (rmin / 2) ^ 2) b0 volume :=
    integrableOn_const hvol_b0_lt_top.ne
  have h1 : (rmin / 2) ^ 2 * volume.real b0 ≤ ∫ z in b0, ‖z‖ ^ 2 := by
    have hconst : ∫ _ in b0, (rmin / 2) ^ 2 = volume.real b0 * (rmin / 2) ^ 2 := by
      rw [setIntegral_const, smul_eq_mul]
    rw [mul_comm, ← hconst]
    exact setIntegral_mono_on hint_const hint_b0 Metric.isOpen_ball.measurableSet hb0_norm
  have h2 : ∫ z in b0, ‖z‖ ^ 2 ≤ ∫ z in polarShape ρ, ‖z‖ ^ 2 :=
    setIntegral_mono_set hint_B (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall hb0_sub)
  have hint_pos : 0 < ∫ z in polarShape ρ, ‖z‖ ^ 2 :=
    lt_of_lt_of_le (mul_pos (sq_pos_of_pos (by linarith)) hvol_b0_real_pos) (h1.trans h2)
  rw [gyrationSq, hρ.centred]
  simp only [sub_zero, setAverage_eq, smul_eq_mul]
  exact mul_pos (inv_pos.mpr hvol_B_real_pos) hint_pos

/-! ### Reusable C² global inverse lemma -/

private lemma inv_of_contDiff2_deriv_pos {f : ℝ → ℝ} (hf2 : ContDiff ℝ 2 f)
    {c : ℝ} (hc : 0 < c) (hf' : ∀ x, c ≤ deriv f x) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ (∀ y, f (g y) = y) ∧ (∀ x, g (f x) = x) ∧
      (∀ y, HasDerivAt g (deriv f (g y))⁻¹ y) ∧ StrictMono g := by
  have hf_diff : Differentiable ℝ f := hf2.differentiable (by norm_num)
  have hf_cont : Continuous f := hf_diff.continuous
  have hf'_cont : Continuous (deriv f) := hf2.continuous_deriv (by norm_num)
  have hf'_c1 : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).mp hf2).2.2
  have hf_mono : StrictMono f := strictMono_of_deriv_pos (fun x => lt_of_lt_of_le hc (hf' x))
  have hf_top : Tendsto f atTop atTop := by
    have hge : ∀ x : ℝ, 0 ≤ x → f 0 + c * x ≤ f x := fun x hx => by
      have hsub : f x - f 0 = ∫ t in (0 : ℝ)..x, deriv f t :=
        (intervalIntegral.integral_deriv_eq_sub (fun t _ => hf_diff t)
          (hf'_cont.intervalIntegrable 0 x)).symm
      have hint : c * x ≤ ∫ t in (0 : ℝ)..x, deriv f t := by
        have hconst : ∫ _ in (0 : ℝ)..x, c = c * x := by simp [mul_comm]
        rw [← hconst]
        exact intervalIntegral.integral_mono_on hx intervalIntegrable_const
          (hf'_cont.intervalIntegrable 0 x) (fun t _ => hf' t)
      linarith
    have hlin : Tendsto (fun x : ℝ => f 0 + c * x) atTop atTop :=
      tendsto_atTop_add_const_left atTop (f 0) (Tendsto.const_mul_atTop hc tendsto_id)
    exact tendsto_atTop_mono' atTop (Filter.eventually_ge_atTop 0 |>.mono hge) hlin
  have hf_bot : Tendsto f atBot atBot := by
    have hle : ∀ x : ℝ, x ≤ 0 → f x ≤ f 0 + c * x := fun x hx => by
      have hsub : f 0 - f x = ∫ t in x..(0 : ℝ), deriv f t :=
        (intervalIntegral.integral_deriv_eq_sub (fun t _ => hf_diff t)
          (hf'_cont.intervalIntegrable x 0)).symm
      have hint : c * (-x) ≤ ∫ t in x..(0 : ℝ), deriv f t := by
        have hconst : ∫ _ in x..(0 : ℝ), c = c * (-x) := by simp [mul_comm]
        rw [← hconst]
        exact intervalIntegral.integral_mono_on hx intervalIntegrable_const
          (hf'_cont.intervalIntegrable x 0) (fun t _ => hf' t)
      linarith
    have hlin : Tendsto (fun x : ℝ => f 0 + c * x) atBot atBot :=
      tendsto_atBot_add_const_left atBot (f 0) ((tendsto_const_mul_atBot_of_pos hc).mpr tendsto_id)
    exact tendsto_atBot_mono' atBot (Filter.eventually_le_atBot 0 |>.mono hle) hlin
  have hf_surj : Function.Surjective f := hf_cont.surjective hf_top hf_bot
  let e : ℝ ≃o ℝ := hf_mono.orderIsoOfSurjective f hf_surj
  let g : ℝ → ℝ := e.symm
  have hg_cont : Continuous g := e.toHomeomorph.continuous_symm
  have hfg : ∀ y, f (g y) = y := e.apply_symm_apply
  have hgf : ∀ x, g (f x) = x := e.symm_apply_apply
  have hg_deriv : ∀ y, HasDerivAt g (deriv f (g y))⁻¹ y := fun y =>
    (hf_diff (g y)).hasDerivAt.of_local_left_inverse hg_cont.continuousAt
      (ne_of_gt (lt_of_lt_of_le hc (hf' (g y)))) (Filter.Eventually.of_forall hfg)
  have hg_diff : Differentiable ℝ g := fun y => (hg_deriv y).differentiableAt
  have hderiv_g : deriv g = fun y => (deriv f (g y))⁻¹ := by
    ext y; exact (hg_deriv y).deriv
  have hg_c1 : ContDiff ℝ 1 g := by
    rw [contDiff_one_iff_deriv]
    refine ⟨hg_diff, ?_⟩
    rw [hderiv_g]
    exact (hf'_cont.comp hg_cont).inv₀ (fun y => ne_of_gt (lt_of_lt_of_le hc (hf' (g y))))
  have hg_c2 : ContDiff ℝ 2 g := by
    refine (contDiff_succ_iff_deriv (n := 1)).mpr ⟨hg_diff, by simp, ?_⟩
    rw [hderiv_g]
    exact (hf'_c1.comp hg_c1).inv (fun y => ne_of_gt (lt_of_lt_of_le hc (hf' (g y))))
  exact ⟨g, hg_c2, hfg, hgf, hg_deriv, e.symm.strictMono⟩

/-! ### Arc-length function S and curve geometry of road ρ α -/

private def Sfun (ρ : ℝ → ℝ) (φ : ℝ) : ℝ := ∫ u in (0 : ℝ)..φ, ρ u

private lemma hasDerivAt_Sfun {ρ : ℝ → ℝ} (hρ : Admissible ρ) (φ : ℝ) :
    HasDerivAt (Sfun ρ) (ρ φ) φ :=
  (hρ.smooth.continuous.integral_hasStrictDerivAt 0 φ).hasDerivAt

private lemma contDiff2_Sfun {ρ : ℝ → ℝ} (hρ : Admissible ρ) : ContDiff ℝ 2 (Sfun ρ) := by
  have hdiff : Differentiable ℝ (Sfun ρ) := fun φ => (hasDerivAt_Sfun hρ φ).differentiableAt
  have hd : deriv (Sfun ρ) = ρ := by ext φ; exact (hasDerivAt_Sfun hρ φ).deriv
  have h2 : (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 := by norm_num
  rw [h2, contDiff_succ_iff_deriv]
  exact ⟨hdiff, by simp, by simpa [hd] using hρ.smooth⟩

private lemma Sfun_sub_eq {ρ : ℝ → ℝ} (hρ : Admissible ρ) (a b : ℝ) :
    Sfun ρ b - Sfun ρ a = ∫ u in a..b, ρ u := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hρ.smooth.continuous.intervalIntegrable (μ := volume) 0 a)
    (hρ.smooth.continuous.intervalIntegrable (μ := volume) a b)
  unfold Sfun
  linarith

private lemma Sfun_lipschitz {ρ : ℝ → ℝ} (hρ : Admissible ρ) {rmax : ℝ}
    (hmax : ∀ χ, ρ χ ≤ rmax) (x y : ℝ) :
    |Sfun ρ x - Sfun ρ y| ≤ rmax * |x - y| := by
  rw [Sfun_sub_eq hρ y x]
  have hbound : ∀ t ∈ Set.uIoc y x, ‖ρ t‖ ≤ rmax := fun t _ => by
    rw [Real.norm_eq_abs, abs_of_pos (hρ.pos t)]
    exact hmax t
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs] at h1
  exact h1

private lemma hasDerivAt_road {ρ : ℝ → ℝ} (hρ : Admissible ρ) (α φ : ℝ) :
    HasDerivAt (road ρ α)
      (Complex.exp (-((α : ℂ) * I)) * ((ρ φ : ℂ) - I * Complex.ofReal (deriv ρ φ))) φ := by
  have hS : HasDerivAt (fun t => (Sfun ρ t : ℂ)) (ρ φ : ℂ) φ :=
    (hasDerivAt_Sfun hρ φ).ofReal_comp
  have hρ' : HasDerivAt (fun t => (ρ t : ℂ)) (Complex.ofReal (deriv ρ φ)) φ :=
    (hρ.smooth.differentiable (by norm_num) φ).hasDerivAt.ofReal_comp
  have h1 : HasDerivAt (fun t => (Sfun ρ t : ℂ) - I * (ρ t : ℂ))
      ((ρ φ : ℂ) - I * Complex.ofReal (deriv ρ φ)) φ :=
    hS.sub (hρ'.const_mul I)
  exact h1.const_mul (Complex.exp (-((α : ℂ) * I)))

private lemma road_isCurve_and_tendsto {ρ : ℝ → ℝ} (hρ : Admissible ρ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ Real.pi / 4) :
    IsCurve (road ρ α) ∧ Tendsto (fun s => (road ρ α s).im) atTop atBot := by
  obtain ⟨rmin, rmax, hrmin, _, hbd⟩ := admissible_bounds hρ
  obtain ⟨hsin, hcos, hsc⟩ := trig_alpha_bounds hα0 hα1
  have hd_eq : deriv (road ρ α) = fun φ =>
      Complex.exp (-((α : ℂ) * I)) * ((ρ φ : ℂ) - I * Complex.ofReal (deriv ρ φ)) := by
    ext φ; exact (hasDerivAt_road hρ α φ).deriv
  have hsmooth : ContDiff ℝ 1 (road ρ α) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun φ => (hasDerivAt_road hρ α φ).differentiableAt, ?_⟩
    rw [hd_eq]
    have h1 : Continuous (fun φ => (ρ φ : ℂ)) :=
      Complex.continuous_ofReal.comp hρ.smooth.continuous
    have h2 : Continuous (fun φ => Complex.ofReal (deriv ρ φ)) :=
      Complex.continuous_ofReal.comp (hρ.smooth.continuous_deriv (by norm_num))
    exact continuous_const.mul (h1.sub (continuous_const.mul h2))
  have hfwd : ∀ s, 0 < (deriv (road ρ α) s).re := fun s => by
    rw [hd_eq]
    have hre : (Complex.exp (-((α : ℂ) * I)) * ((ρ s : ℂ) - I * Complex.ofReal (deriv ρ s))).re =
        Real.cos α * ρ s - Real.sin α * deriv ρ s := by
      simp [Complex.mul_re, exp_neg_mul_I_re, exp_neg_mul_I_im]
    rw [hre]
    have hsl : deriv ρ s ≤ ρ s / 4 := (abs_le.mp (hρ.slope s)).2
    have hpos : 0 < ρ s := hρ.pos s
    nlinarith
  have hS_ge : ∀ s : ℝ, 0 ≤ s → rmin * s ≤ Sfun ρ s := fun s hs => by
    have hconst : ∫ _ in (0 : ℝ)..s, rmin = rmin * s := by simp [mul_comm]
    rw [Sfun, ← hconst]
    exact intervalIntegral.integral_mono_on hs intervalIntegrable_const
      (hρ.smooth.continuous.intervalIntegrable 0 s) (fun t _ => (hbd t).1)
  have hS_le : ∀ s : ℝ, s ≤ 0 → Sfun ρ s ≤ rmin * s := fun s hs => by
    have hsub : -Sfun ρ s = ∫ u in s..(0 : ℝ), ρ u := by
      simpa [Sfun] using (Sfun_sub_eq hρ s 0)
    have hconst : ∫ _ in s..(0 : ℝ), rmin = rmin * (-s) := by simp [mul_comm]
    have hint : rmin * (-s) ≤ ∫ u in s..(0 : ℝ), ρ u := by
      rw [← hconst]
      exact intervalIntegral.integral_mono_on hs intervalIntegrable_const
        (hρ.smooth.continuous.intervalIntegrable s 0) (fun t _ => (hbd t).1)
    linarith
  have hroad_re : ∀ s, (road ρ α s).re = Real.cos α * Sfun ρ s - Real.sin α * ρ s := fun s => by
    simp [road, Sfun, Complex.mul_re, exp_neg_mul_I_re, exp_neg_mul_I_im]
  have hroad_im : ∀ s, (road ρ α s).im = -Real.sin α * Sfun ρ s - Real.cos α * ρ s := fun s => by
    simp [road, Sfun, Complex.mul_im, exp_neg_mul_I_re, exp_neg_mul_I_im]
    ring
  have hright : Tendsto (fun s => (road ρ α s).re) atTop atTop := by
    have hlin : Tendsto (fun s : ℝ => Real.cos α * (rmin * s) - Real.sin α * rmax) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-(Real.sin α * rmax))
        (Tendsto.const_mul_atTop (mul_pos hcos hrmin) tendsto_id)).congr (fun s => by dsimp only [id]; ring)
    refine tendsto_atTop_mono' atTop (Filter.eventually_ge_atTop 0 |>.mono fun s hs => ?_) hlin
    dsimp only
    rw [hroad_re]
    nlinarith [hS_ge s hs, (hbd s).2]
  have hleft : Tendsto (fun s => (road ρ α s).re) atBot atBot := by
    have hlin : Tendsto (fun s : ℝ => Real.cos α * (rmin * s)) atBot atBot :=
      ((tendsto_const_mul_atBot_of_pos (mul_pos hcos hrmin)).mpr tendsto_id).congr (fun s => by dsimp only [id]; ring)
    refine tendsto_atBot_mono' atBot (Filter.eventually_le_atBot 0 |>.mono fun s hs => ?_) hlin
    dsimp only
    rw [hroad_re]
    nlinarith [hS_le s hs, hρ.pos s]
  have him : Tendsto (fun s => (road ρ α s).im) atTop atBot := by
    have hlin : Tendsto (fun s : ℝ => -(Real.sin α * rmin) * s) atTop atBot := by
      have h1 : Tendsto (fun s : ℝ => (Real.sin α * rmin) * s) atTop atTop :=
        Tendsto.const_mul_atTop (mul_pos hsin hrmin) tendsto_id
      exact (tendsto_neg_atTop_atBot.comp h1).congr (fun s => by simp only [Function.comp_apply, id]; ring)
    refine tendsto_atBot_mono' atTop (Filter.eventually_ge_atTop 0 |>.mono fun s hs => ?_) hlin
    dsimp only
    rw [hroad_im]
    nlinarith [hS_ge s hs, hρ.pos s]
  exact ⟨⟨hsmooth, hfwd, hleft, hright⟩, him⟩

/-! ### Trigonometric and Grönwall inequalities for the contact theorem -/

private lemma cos_add_sin_ge_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    1 ≤ Real.cos x + Real.sin x := by
  have hc : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hx1⟩
  have hs : 0 ≤ Real.sin x := Real.sin_nonneg_of_mem_Icc ⟨hx0, by linarith [Real.pi_pos]⟩
  have hsq : (1 : ℝ) ^ 2 ≤ (Real.cos x + Real.sin x) ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq x
    nlinarith
  nlinarith

private lemma trig_ineq_case1 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < Real.pi / 2) :
    Real.sin δ < 4 * (2 - Real.exp (-δ / 4) - Real.cos δ) := by
  let h1 : ℝ → ℝ := fun x => 4 * (2 - Real.exp (-x / 4) - Real.cos x) - Real.sin x
  let h1' : ℝ → ℝ := fun x => Real.exp (-x / 4) + 4 * Real.sin x - Real.cos x
  let h1'' : ℝ → ℝ := fun x => -(1 / 4) * Real.exp (-x / 4) + 4 * Real.cos x + Real.sin x
  have hd_exp : ∀ x, HasDerivAt (fun t => Real.exp (-t / 4)) (-(1 / 4) * Real.exp (-x / 4)) x := fun x =>
    (((hasDerivAt_id x).neg.div_const 4).exp).congr_deriv (by simp only [Pi.neg_apply, id_eq]; ring)
  have hd1 : ∀ x, HasDerivAt h1 (h1' x) x := fun x => by
    have h := (((hasDerivAt_const x (2 : ℝ)).sub (hd_exp x)).sub (Real.hasDerivAt_cos x)).const_mul 4
      |>.sub (Real.hasDerivAt_sin x)
    exact h.congr_deriv (by simp only [h1']; ring)
  have hd2 : ∀ x, HasDerivAt h1' (h1'' x) x := fun x => by
    have h := ((hd_exp x).add ((Real.hasDerivAt_sin x).const_mul 4)).sub (Real.hasDerivAt_cos x)
    exact h.congr_deriv (by simp only [h1'']; ring)
  have h2_pos : ∀ x ∈ interior (Set.Icc (0 : ℝ) (Real.pi / 2)), 0 < deriv h1' x := by
    intro x hx
    rw [interior_Icc] at hx
    rw [(hd2 x).deriv]
    simp only [h1'']
    have hexp : Real.exp (-x / 4) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith [hx.1])
    have hc : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hx.1], hx.2.le⟩
    have hcs := cos_add_sin_ge_one hx.1.le hx.2.le
    linarith
  have hm1' : StrictMonoOn h1' (Set.Icc (0 : ℝ) (Real.pi / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
      (fun x _ => (hd2 x).continuousAt.continuousWithinAt) h2_pos
  have h1'_pos : ∀ x ∈ interior (Set.Icc (0 : ℝ) (Real.pi / 2)), 0 < deriv h1 x := by
    intro x hx
    rw [interior_Icc] at hx
    rw [(hd1 x).deriv]
    have h0 : h1' 0 = 0 := by simp [h1']
    rw [← h0]
    exact hm1' ⟨le_refl 0, by linarith [Real.pi_pos]⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
  have hm1 : StrictMonoOn h1 (Set.Icc (0 : ℝ) (Real.pi / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
      (fun x _ => (hd1 x).continuousAt.continuousWithinAt) h1'_pos
  have h0 : h1 0 = 0 := by simp [h1]; norm_num
  have hpos : 0 < h1 δ := by
    rw [← h0]
    exact hm1 ⟨le_refl 0, by linarith [Real.pi_pos]⟩ ⟨hδ0.le, hδ1.le⟩ hδ0
  simp only [h1] at hpos
  linarith

private lemma trig_ineq_case2 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < Real.pi / 2) :
    4 * Real.cos δ * (Real.exp (δ / 4) * Real.cos δ - 1) < Real.sin δ := by
  let p : ℝ → ℝ := fun x => Real.exp (x / 4) * (Real.cos x - 4 * Real.sin x)
  have hd_exp : ∀ x, HasDerivAt (fun t => Real.exp (t / 4)) ((1 / 4) * Real.exp (x / 4)) x := fun x =>
    (((hasDerivAt_id x).div_const 4).exp).congr_deriv (by simp only [id_eq]; ring)
  have hdp : ∀ x, HasDerivAt p (Real.exp (x / 4) * (-(15 / 4) * Real.cos x - 2 * Real.sin x)) x := fun x => by
    have h1 : HasDerivAt (fun t => Real.cos t - 4 * Real.sin t) (-Real.sin x - 4 * Real.cos x) x :=
      (Real.hasDerivAt_cos x).sub ((Real.hasDerivAt_sin x).const_mul 4)
    exact ((hd_exp x).mul h1).congr_deriv (by ring)
  have hp_anti : StrictAntiOn p (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.pi / 2))
      (fun x _ => (hdp x).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hdp x).deriv]
    have hc : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hx.1], hx.2.le⟩
    have hs : 0 ≤ Real.sin x := Real.sin_nonneg_of_mem_Icc ⟨hx.1.le, by linarith [Real.pi_pos, hx.2]⟩
    have hcs := cos_add_sin_ge_one hx.1.le hx.2.le
    have hneg : -(15 / 4) * Real.cos x - 2 * Real.sin x < 0 := by linarith
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) hneg
  let k : ℝ → ℝ := fun x => Real.sin x / Real.cos x - 4 * Real.exp (x / 4) * Real.cos x + 4
  have hcos_pos : ∀ x ∈ Set.Ico (0 : ℝ) (Real.pi / 2), 0 < Real.cos x := fun x hx =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩
  have hdk : ∀ x ∈ Set.Ico (0 : ℝ) (Real.pi / 2),
      HasDerivAt k (1 / Real.cos x ^ 2 - p x) x := fun x hx => by
    have hcne : Real.cos x ≠ 0 := (hcos_pos x hx).ne'
    have hdiv : HasDerivAt (fun t => Real.sin t / Real.cos t) (1 / Real.cos x ^ 2) x := by
      refine ((Real.hasDerivAt_sin x).div (Real.hasDerivAt_cos x) hcne).congr_deriv ?_
      have hcs := Real.cos_sq_add_sin_sq x
      field_simp [hcne]
      linarith
    have hprod : HasDerivAt (fun t => 4 * Real.exp (t / 4) * Real.cos t) (p x) x :=
      (((hd_exp x).const_mul 4).mul (Real.hasDerivAt_cos x)).congr_deriv (by simp only [p]; ring)
    exact (hdiv.sub hprod).add_const 4
  have hk_cont : ContinuousOn k (Set.Ico (0 : ℝ) (Real.pi / 2)) :=
    fun x hx => (hdk x hx).continuousAt.continuousWithinAt
  have hk_mono : StrictMonoOn k (Set.Ico (0 : ℝ) (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 (Real.pi / 2)) hk_cont fun x hx => ?_
    rw [interior_Ico] at hx
    rw [(hdk x ⟨hx.1.le, hx.2⟩).deriv]
    have hp_lt : p x < 1 := by
      have h0 : p 0 = 1 := by simp [p]
      rw [← h0]
      exact hp_anti ⟨le_refl 0, by linarith [Real.pi_pos]⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
    have hcsq_le : Real.cos x ^ 2 ≤ 1 := by
      have := Real.cos_sq_add_sin_sq x
      nlinarith [sq_nonneg (Real.sin x)]
    have hcsq_pos : 0 < Real.cos x ^ 2 := sq_pos_of_pos (hcos_pos x ⟨hx.1.le, hx.2⟩)
    have hge1 : 1 ≤ 1 / Real.cos x ^ 2 := (one_le_div hcsq_pos).mpr hcsq_le
    linarith
  have hk0 : k 0 = 0 := by simp [k]
  have hk_pos : 0 < k δ := by
    rw [← hk0]
    exact hk_mono ⟨le_refl 0, by linarith [Real.pi_pos]⟩ ⟨hδ0.le, hδ1⟩ hδ0
  have hcδ : 0 < Real.cos δ := hcos_pos δ ⟨hδ0.le, hδ1⟩
  have hmul : 0 < k δ * Real.cos δ := mul_pos hk_pos hcδ
  have hrew : k δ * Real.cos δ =
      Real.sin δ - 4 * Real.cos δ * (Real.exp (δ / 4) * Real.cos δ - 1) := by
    simp only [k]
    field_simp [hcδ.ne']
    ring
  linarith

private lemma gronwall_bounds {q : ℝ → ℝ} (hq_diff : Differentiable ℝ q)
    (hq_pos : ∀ v, 0 < q v) (hq_slope : ∀ v, |deriv q v| ≤ q v / 4) {a b : ℝ} (hab : a ≤ b) :
    q a * Real.exp (-(b - a) / 4) ≤ q b ∧ q b ≤ q a * Real.exp ((b - a) / 4) := by
  have h1 : Monotone (fun t => q t * Real.exp (t / 4)) := by
    refine monotone_of_deriv_nonneg ?_ fun t => ?_
    · exact hq_diff.mul (Real.differentiable_exp.comp (differentiable_id.div_const 4))
    · have hd : HasDerivAt (fun t => q t * Real.exp (t / 4))
          ((deriv q t + q t / 4) * Real.exp (t / 4)) t := by
        have hexp : HasDerivAt (fun s => Real.exp (s / 4)) ((1 / 4) * Real.exp (t / 4)) t :=
          (((hasDerivAt_id t).div_const 4).exp).congr_deriv (by simp only [id_eq]; ring)
        exact ((hq_diff t).hasDerivAt.mul hexp).congr_deriv (by ring)
      rw [hd.deriv]
      have hge : -(q t / 4) ≤ deriv q t := (abs_le.mp (hq_slope t)).1
      exact mul_nonneg (by linarith) (Real.exp_pos _).le
  have h2 : Antitone (fun t => q t * Real.exp (-t / 4)) := by
    refine antitone_of_deriv_nonpos ?_ fun t => ?_
    · exact hq_diff.mul (Real.differentiable_exp.comp (differentiable_id.neg.div_const 4))
    · have hd : HasDerivAt (fun t => q t * Real.exp (-t / 4))
          ((deriv q t - q t / 4) * Real.exp (-t / 4)) t := by
        have hexp : HasDerivAt (fun s => Real.exp (-s / 4)) (-(1 / 4) * Real.exp (-t / 4)) t :=
          (((hasDerivAt_id t).neg.div_const 4).exp).congr_deriv (by simp only [Pi.neg_apply, id_eq]; ring)
        exact ((hq_diff t).hasDerivAt.mul hexp).congr_deriv (by ring)
      rw [hd.deriv]
      have hle : deriv q t ≤ q t / 4 := (abs_le.mp (hq_slope t)).2
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  constructor
  · have hm := h1 hab
    have hexp : q a * Real.exp (-(b - a) / 4) =
        (q a * Real.exp (a / 4)) * Real.exp (-b / 4) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hexp]
    have hmul := mul_le_mul_of_nonneg_right hm (Real.exp_pos (-b / 4)).le
    have hcancel : q b * Real.exp (b / 4) * Real.exp (-b / 4) = q b := by
      rw [mul_assoc, ← Real.exp_add]
      have : b / 4 + -b / 4 = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    linarith
  · have ha := h2 hab
    have hexp : q a * Real.exp ((b - a) / 4) =
        (q a * Real.exp (-a / 4)) * Real.exp (b / 4) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hexp]
    have hmul := mul_le_mul_of_nonneg_right ha (Real.exp_pos (b / 4)).le
    have hcancel : q b * Real.exp (-b / 4) * Real.exp (b / 4) = q b := by
      rw [mul_assoc, ← Real.exp_add]
      have : -b / 4 + b / 4 = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    linarith

/-! ### Contact theorem: placed (polarShape ρ) G θ ∩ below (road ρ α) = {road ρ α φ} -/

private lemma contact_core_nonneg {q : ℝ → ℝ} (hq_c1 : ContDiff ℝ 1 q)
    (hq_pos : ∀ v, 0 < q v) (hq_slope : ∀ v, |deriv q v| ≤ q v / 4)
    {δ r u0 : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < Real.pi / 2)
    (hr0 : 0 < r) (hr : r ≤ q δ)
    (hQ : (∫ t in (0 : ℝ)..u0, q t) = r * Real.sin δ)
    (hq : q u0 ≤ r * Real.cos δ) :
    u0 = 0 ∧ δ = 0 ∧ r = q 0 := by
  have hq_cont : Continuous q := hq_c1.continuous
  have hq_diff : Differentiable ℝ q := hq_c1.differentiable (by norm_num)
  have hQ_mono : StrictMono (fun v => ∫ t in (0 : ℝ)..v, q t) :=
    strictMono_of_hasDerivAt_pos (fun v => (hq_cont.integral_hasStrictDerivAt 0 v).hasDerivAt) hq_pos
  have hu0_nonneg : 0 ≤ u0 := by
    have hsin0 : 0 ≤ Real.sin δ := Real.sin_nonneg_of_mem_Icc ⟨hδ0, by linarith [Real.pi_pos]⟩
    have h0 : (∫ t in (0 : ℝ)..(0 : ℝ), q t) ≤ ∫ t in (0 : ℝ)..u0, q t := by
      rw [intervalIntegral.integral_same, hQ]
      exact mul_nonneg hr0.le hsin0
    by_contra hlt
    push_neg at hlt
    exact (not_le_of_gt (hQ_mono hlt)) h0
  by_cases hδ_eq : δ = 0
  · subst hδ_eq
    simp only [Real.sin_zero, mul_zero, Real.cos_zero, mul_one] at hQ hq
    have hu0 : u0 = 0 := by
      have h0 : (∫ t in (0 : ℝ)..u0, q t) = ∫ t in (0 : ℝ)..(0 : ℝ), q t := by
        rw [hQ, intervalIntegral.integral_same]
      exact hQ_mono.injective h0
    subst hu0
    exact ⟨rfl, rfl, le_antisymm hr hq⟩
  · exfalso
    have hδ_pos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδ_eq)
    have hcos_pos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδ1⟩
    have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_pos])
    have hq_le_cos : q u0 ≤ q δ * Real.cos δ := hq.trans (mul_le_mul_of_nonneg_right hr hcos_pos.le)
    rcases le_or_gt δ u0 with hle | hlt
    · -- Case 1: δ ≤ u0
      have hgr := (gronwall_bounds hq_diff hq_pos hq_slope hle).1
      have hexp_le_cos : Real.exp (-(u0 - δ) / 4) ≤ Real.cos δ := by
        have : q δ * Real.exp (-(u0 - δ) / 4) ≤ q δ * Real.cos δ := hgr.trans hq_le_cos
        exact le_of_mul_le_mul_left this (hq_pos δ)
      have hsplit : (∫ t in (0 : ℝ)..u0, q t) =
          (∫ t in (0 : ℝ)..δ, q t) + ∫ t in δ..u0, q t :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hq_cont.intervalIntegrable 0 δ) (hq_cont.intervalIntegrable δ u0)).symm
      have hint1 : 4 * q δ * (1 - Real.exp (-δ / 4)) ≤ ∫ t in (0 : ℝ)..δ, q t := by
        have hprim : ∀ t ∈ Set.uIcc (0 : ℝ) δ,
            HasDerivAt (fun s => 4 * q δ * Real.exp ((s - δ) / 4))
              (q δ * Real.exp ((t - δ) / 4)) t := fun t _ =>
          (((((hasDerivAt_id t).sub_const δ).div_const 4).exp).const_mul (4 * q δ)).congr_deriv
            (by simp only [id_eq]; ring)
        have hval : ∫ t in (0 : ℝ)..δ, q δ * Real.exp ((t - δ) / 4) =
            4 * q δ * (1 - Real.exp (-δ / 4)) := by
          have hc : Continuous (fun t => q δ * Real.exp ((t - δ) / 4)) :=
            continuous_const.mul (Real.continuous_exp.comp ((continuous_id.sub continuous_const).div_const 4))
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hc.intervalIntegrable 0 δ)]
          have h0 : (δ - δ) / 4 = 0 := by ring
          have h1 : (0 - δ) / 4 = -δ / 4 := by ring
          rw [h0, h1, Real.exp_zero]; ring
        rw [← hval]
        have hc : Continuous (fun t => q δ * Real.exp ((t - δ) / 4)) :=
          continuous_const.mul (Real.continuous_exp.comp ((continuous_id.sub continuous_const).div_const 4))
        refine intervalIntegral.integral_mono_on hδ0 (hc.intervalIntegrable 0 δ)
          (hq_cont.intervalIntegrable 0 δ) fun t ht => ?_
        have hup := (gronwall_bounds hq_diff hq_pos hq_slope ht.2).2
        have hmul := mul_le_mul_of_nonneg_right hup (Real.exp_pos ((t - δ) / 4)).le
        have hcancel : q t * Real.exp ((δ - t) / 4) * Real.exp ((t - δ) / 4) = q t := by
          rw [mul_assoc, ← Real.exp_add]
          have : (δ - t) / 4 + (t - δ) / 4 = 0 := by ring
          rw [this, Real.exp_zero, mul_one]
        linarith
      have hint2 : 4 * q δ * (1 - Real.exp (-(u0 - δ) / 4)) ≤ ∫ t in δ..u0, q t := by
        have hprim : ∀ t ∈ Set.uIcc δ u0,
            HasDerivAt (fun s => -4 * q δ * Real.exp ((δ - s) / 4))
              (q δ * Real.exp ((δ - t) / 4)) t := fun t _ =>
          (((((hasDerivAt_const t δ).sub (hasDerivAt_id t)).div_const 4).exp).const_mul
            (-4 * q δ)).congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)
        have hc : Continuous (fun t => q δ * Real.exp ((δ - t) / 4)) :=
          continuous_const.mul (Real.continuous_exp.comp ((continuous_const.sub continuous_id).div_const 4))
        have hval : ∫ t in δ..u0, q δ * Real.exp ((δ - t) / 4) =
            4 * q δ * (1 - Real.exp (-(u0 - δ) / 4)) := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hc.intervalIntegrable δ u0)]
          have h0 : (δ - δ) / 4 = 0 := by ring
          have h1 : (δ - u0) / 4 = -(u0 - δ) / 4 := by ring
          rw [h0, h1, Real.exp_zero]; ring
        rw [← hval]
        refine intervalIntegral.integral_mono_on hle (hc.intervalIntegrable δ u0)
          (hq_cont.intervalIntegrable δ u0) fun t ht => ?_
        have hlo := (gronwall_bounds hq_diff hq_pos hq_slope ht.1).1
        have heq : -(t - δ) / 4 = (δ - t) / 4 := by ring
        rwa [heq] at hlo
      have hsum : 4 * q δ * (2 - Real.exp (-δ / 4) - Real.cos δ) ≤ q δ * Real.sin δ := by
        have h1 : r * Real.sin δ ≤ q δ * Real.sin δ :=
          mul_le_mul_of_nonneg_right hr hsin_pos.le
        have h2 : 4 * q δ * (1 - Real.cos δ) ≤ 4 * q δ * (1 - Real.exp (-(u0 - δ) / 4)) := by
          nlinarith [hq_pos δ]
        linarith
      have hsin_ge : 4 * (2 - Real.exp (-δ / 4) - Real.cos δ) ≤ Real.sin δ := by
        have : q δ * (4 * (2 - Real.exp (-δ / 4) - Real.cos δ)) ≤ q δ * Real.sin δ := by linarith
        exact le_of_mul_le_mul_left this (hq_pos δ)
      linarith [trig_ineq_case1 hδ_pos hδ1]
    · -- Case 2: 0 ≤ u0 < δ
      have hgr := (gronwall_bounds hq_diff hq_pos hq_slope hlt.le).2
      have hexp_le_cos : Real.exp (-(δ - u0) / 4) ≤ Real.cos δ := by
        have hmul := mul_le_mul_of_nonneg_right hgr (Real.exp_pos (-(δ - u0) / 4)).le
        have hcancel : q u0 * Real.exp ((δ - u0) / 4) * Real.exp (-(δ - u0) / 4) = q u0 := by
          rw [mul_assoc, ← Real.exp_add]
          have : (δ - u0) / 4 + -(δ - u0) / 4 = 0 := by ring
          rw [this, Real.exp_zero, mul_one]
        have : q δ * Real.exp (-(δ - u0) / 4) ≤ q δ * Real.cos δ := by linarith
        exact le_of_mul_le_mul_left this (hq_pos δ)
      have hexp_u0 : Real.exp (u0 / 4) ≤ Real.exp (δ / 4) * Real.cos δ := by
        have hmul := mul_le_mul_of_nonneg_left hexp_le_cos (Real.exp_pos (δ / 4)).le
        have hadd : Real.exp (δ / 4) * Real.exp (-(δ - u0) / 4) = Real.exp (u0 / 4) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith
      have hint : ∫ t in (0 : ℝ)..u0, q t ≤ 4 * q u0 * (Real.exp (u0 / 4) - 1) := by
        have hprim : ∀ t ∈ Set.uIcc (0 : ℝ) u0,
            HasDerivAt (fun s => -4 * q u0 * Real.exp ((u0 - s) / 4))
              (q u0 * Real.exp ((u0 - t) / 4)) t := fun t _ =>
          (((((hasDerivAt_const t u0).sub (hasDerivAt_id t)).div_const 4).exp).const_mul
            (-4 * q u0)).congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)
        have hc : Continuous (fun t => q u0 * Real.exp ((u0 - t) / 4)) :=
          continuous_const.mul (Real.continuous_exp.comp ((continuous_const.sub continuous_id).div_const 4))
        have hval : ∫ t in (0 : ℝ)..u0, q u0 * Real.exp ((u0 - t) / 4) =
            4 * q u0 * (Real.exp (u0 / 4) - 1) := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hc.intervalIntegrable 0 u0)]
          have h0 : (u0 - u0) / 4 = 0 := by ring
          have h1 : (u0 - 0) / 4 = u0 / 4 := by ring
          rw [h0, h1, Real.exp_zero]; ring
        rw [← hval]
        refine intervalIntegral.integral_mono_on hu0_nonneg (hq_cont.intervalIntegrable 0 u0)
          (hc.intervalIntegrable 0 u0) fun t ht => ?_
        have hlo := (gronwall_bounds hq_diff hq_pos hq_slope ht.2).1
        have hmul := mul_le_mul_of_nonneg_right hlo (Real.exp_pos ((u0 - t) / 4)).le
        have hcancel : q t * Real.exp (-(u0 - t) / 4) * Real.exp ((u0 - t) / 4) = q t := by
          rw [mul_assoc, ← Real.exp_add]
          have : -(u0 - t) / 4 + (u0 - t) / 4 = 0 := by ring
          rw [this, Real.exp_zero, mul_one]
        linarith
      have hge0 : 0 ≤ Real.exp (u0 / 4) - 1 := by
        have : 1 ≤ Real.exp (u0 / 4) := by
          rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
        linarith
      have hsin_le : r * Real.sin δ ≤ 4 * r * Real.cos δ * (Real.exp (δ / 4) * Real.cos δ - 1) := by
        have h1 : 4 * q u0 * (Real.exp (u0 / 4) - 1) ≤
            4 * (r * Real.cos δ) * (Real.exp (u0 / 4) - 1) := by
          nlinarith
        have h2 : 4 * (r * Real.cos δ) * (Real.exp (u0 / 4) - 1) ≤
            4 * (r * Real.cos δ) * (Real.exp (δ / 4) * Real.cos δ - 1) := by
          nlinarith [mul_pos hr0 hcos_pos]
        linarith
      have hsin_le' : Real.sin δ ≤ 4 * Real.cos δ * (Real.exp (δ / 4) * Real.cos δ - 1) := by
        have : r * Real.sin δ ≤ r * (4 * Real.cos δ * (Real.exp (δ / 4) * Real.cos δ - 1)) := by
          linarith
        exact le_of_mul_le_mul_left this hr0
      linarith [trig_ineq_case2 hδ_pos hδ1]

private lemma contact_core {q : ℝ → ℝ} (hq_c1 : ContDiff ℝ 1 q)
    (hq_pos : ∀ v, 0 < q v) (hq_slope : ∀ v, |deriv q v| ≤ q v / 4)
    {δ r u0 : ℝ} (hδ_lo : -Real.pi < δ) (hδ_hi : δ ≤ Real.pi)
    (hr0 : 0 ≤ r) (hr : r ≤ q δ)
    (hQ : (∫ t in (0 : ℝ)..u0, q t) = r * Real.sin δ)
    (hq : q u0 ≤ r * Real.cos δ) :
    u0 = 0 ∧ δ = 0 ∧ r = q 0 := by
  have hrcos : 0 < r * Real.cos δ := lt_of_lt_of_le (hq_pos u0) hq
  have hr_pos : 0 < r := by
    rcases eq_or_lt_of_le hr0 with rfl | h
    · simp at hrcos
    · exact h
  have hcos_pos : 0 < Real.cos δ := pos_of_mul_pos_right hrcos hr_pos.le
  have hδ_lt_half : δ < Real.pi / 2 := by
    by_contra hge
    push_neg at hge
    have hneg : Real.cos δ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Real.pi_pos])
    linarith
  have hδ_gt_neg_half : -(Real.pi / 2) < δ := by
    by_contra hle
    push_neg at hle
    have hneg : Real.cos (-δ) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
    rw [Real.cos_neg] at hneg
    linarith
  rcases le_or_gt 0 δ with hδ_nn | hδ_neg
  · exact contact_core_nonneg hq_c1 hq_pos hq_slope hδ_nn hδ_lt_half hr_pos hr hQ hq
  · let q' : ℝ → ℝ := fun v => q (-v)
    have hq'_c1 : ContDiff ℝ 1 q' := hq_c1.comp contDiff_neg
    have hq'_pos : ∀ v, 0 < q' v := fun v => hq_pos (-v)
    have hq'_slope : ∀ v, |deriv q' v| ≤ q' v / 4 := fun v => by
      have hd : HasDerivAt q' (-deriv q (-v)) v :=
        ((hq_c1.differentiable (by norm_num) (-v)).hasDerivAt.comp v (hasDerivAt_neg v)).congr_deriv (by ring)
      rw [hd.deriv, abs_neg]
      exact hq_slope (-v)
    have hQ' : (∫ t in (0 : ℝ)..(-u0), q' t) = r * Real.sin (-δ) := by
      have hcomp := intervalIntegral.integral_comp_neg (f := q) (a := 0) (b := -u0)
      simp only [neg_neg, neg_zero] at hcomp
      change (∫ t in (0 : ℝ)..(-u0), q (-t)) = r * Real.sin (-δ)
      rw [hcomp, intervalIntegral.integral_symm, hQ, Real.sin_neg]
      ring
    have hq' : q' (-u0) ≤ r * Real.cos (-δ) := by
      simpa [q', Real.cos_neg] using hq
    have hr' : r ≤ q' (-δ) := by simpa [q'] using hr
    obtain ⟨hu, hδ, hrr⟩ := contact_core_nonneg hq'_c1 hq'_pos hq'_slope (by linarith)
      (by linarith) hr_pos hr' hQ' hq'
    have hu0 : u0 = 0 := by linarith
    have hδ0 : δ = 0 := by linarith
    have hr0' : r = q 0 := by simpa [q'] using hrr
    exact ⟨hu0, hδ0, hr0'⟩

private lemma contact_road {ρ : ℝ → ℝ} (hρ : Admissible ρ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ Real.pi / 4) (φ : ℝ) :
    placed (polarShape ρ) (Complex.exp (-((α : ℂ) * I)) * (Sfun ρ φ : ℂ))
      (-φ - α - Real.pi / 2) ∩ below (road ρ α) = {road ρ α φ} := by
  obtain ⟨rmin, _, hrmin, _, hbd⟩ := admissible_bounds hρ
  obtain ⟨hsin, hcos, hsc⟩ := trig_alpha_bounds hα0 hα1
  ext w
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, ⟨s, hs_re, hs_im⟩⟩
    dsimp only at hs_re hs_im ⊢
    rw [hρ.centred, sub_zero] at hs_re hs_im ⊢
    set G : ℂ := Complex.exp (-((α : ℂ) * I)) * (Sfun ρ φ : ℂ)
    set θ : ℝ := -φ - α - Real.pi / 2
    set w0 : ℂ := G + Complex.exp ((θ : ℂ) * I) * z
    set r : ℝ := ‖z‖
    set χ : ℝ := arg z
    set δ : ℝ := arg (Complex.exp (((χ - φ : ℝ) : ℂ) * I))
    have hδ_lo : -Real.pi < δ := Complex.neg_pi_lt_arg _
    have hδ_hi : δ ≤ Real.pi := Complex.arg_le_pi _
    have hexp_δ : Complex.exp ((δ : ℂ) * I) = Complex.exp (((χ - φ : ℝ) : ℂ) * I) := by
      have h1 := Complex.norm_mul_exp_arg_mul_I (Complex.exp (((χ - φ : ℝ) : ℂ) * I))
      rw [Complex.norm_exp_ofReal_mul_I] at h1
      simpa [δ] using h1
    have hρ_eq : ρ (φ + δ) = ρ χ := by
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_δ
      have hre : δ = (χ - φ) + (k : ℝ) * (2 * Real.pi) := by
        have hI := congr_arg (fun c : ℂ => c.im) hk
        simp at hI
        linarith
      have hsum : φ + δ = χ + (k : ℝ) * (2 * Real.pi) := by linarith
      rw [hsum, periodic_add_int_mul hρ.periodic k χ]
    have hr_le : r ≤ ρ (φ + δ) := by
      rw [hρ_eq]
      exact hz
    have hrot_w : Complex.exp ((α : ℂ) * I) * (w0 - G) =
        ((r * Real.sin δ : ℝ) : ℂ) - I * ((r * Real.cos δ : ℝ) : ℂ) := by
      have hz_eq : z = (r : ℂ) * Complex.exp ((χ : ℂ) * I) :=
        (Complex.norm_mul_exp_arg_mul_I z).symm
      have h1 : Complex.exp ((α : ℂ) * I) * (w0 - G) =
          (r : ℂ) * (Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * I) *
            Complex.exp (((χ - φ : ℝ) : ℂ) * I)) := by
        simp only [w0, add_sub_cancel_left]
        rw [hz_eq]
        have he : Complex.exp ((α : ℂ) * I) * Complex.exp ((θ : ℂ) * I) *
            Complex.exp ((χ : ℂ) * I) =
            Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * I) *
              Complex.exp (((χ - φ : ℝ) : ℂ) * I) := by
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 1; simp only [θ]; push_cast; ring
        calc Complex.exp ((α : ℂ) * I) *
              (Complex.exp ((θ : ℂ) * I) * ((r : ℂ) * Complex.exp ((χ : ℂ) * I)))
            = (r : ℂ) * (Complex.exp ((α : ℂ) * I) * Complex.exp ((θ : ℂ) * I) *
                Complex.exp ((χ : ℂ) * I)) := by ring
          _ = _ := by rw [he]
      rw [h1, ← hexp_δ, exp_neg_pi_div_two_mul_I, Complex.exp_mul_I]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_mul, Complex.ofReal_mul]
      have hI2 : I * I = -1 := Complex.I_mul_I
      linear_combination -(r : ℂ) * (Real.sin δ : ℂ) * hI2
    have hrot_c : Complex.exp ((α : ℂ) * I) * (road ρ α s - G) =
        ((Sfun ρ s - Sfun ρ φ : ℝ) : ℂ) - I * (ρ s : ℂ) := by
      simp only [road, Sfun, G]
      have hcancel : Complex.exp ((α : ℂ) * I) * Complex.exp (-((α : ℂ) * I)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      calc Complex.exp ((α : ℂ) * I) *
            (Complex.exp (-((α : ℂ) * I)) * (((∫ u in (0 : ℝ)..s, ρ u : ℝ) : ℂ) - I * (ρ s : ℂ)) -
             Complex.exp (-((α : ℂ) * I)) * ((∫ u in (0 : ℝ)..φ, ρ u : ℝ) : ℂ))
          = (Complex.exp ((α : ℂ) * I) * Complex.exp (-((α : ℂ) * I))) *
              ((((∫ u in (0 : ℝ)..s, ρ u : ℝ) : ℂ) - I * (ρ s : ℂ)) -
                ((∫ u in (0 : ℝ)..φ, ρ u : ℝ) : ℂ)) := by ring
        _ = _ := by rw [hcancel, one_mul]; push_cast; ring
    set Δ : ℝ := (road ρ α s).im - w0.im
    have hΔ_nn : 0 ≤ Δ := sub_nonneg.mpr hs_im
    have hdiff_eq : w0 - road ρ α s = -(Δ : ℂ) * I := by
      apply Complex.ext
      · simp [hs_re]
      · simp [Δ]
    have hrot_diff : Complex.exp ((α : ℂ) * I) * (w0 - road ρ α s) =
        ((Δ * Real.sin α : ℝ) : ℂ) - I * ((Δ * Real.cos α : ℝ) : ℂ) := by
      rw [hdiff_eq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.ofReal_mul, Complex.ofReal_mul]
      have hI2 : I * I = -1 := Complex.I_mul_I
      linear_combination -(Δ : ℂ) * (Real.sin α : ℂ) * hI2
    have hcomb : Complex.exp ((α : ℂ) * I) * (w0 - G) =
        Complex.exp ((α : ℂ) * I) * (road ρ α s - G) +
        Complex.exp ((α : ℂ) * I) * (w0 - road ρ α s) := by ring
    rw [hrot_w, hrot_c, hrot_diff] at hcomb
    have hre_eq : r * Real.sin δ = (Sfun ρ s - Sfun ρ φ) + Δ * Real.sin α := by
      have h := congr_arg Complex.re hcomb
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero] at h
      exact h
    have him_eq : r * Real.cos δ = ρ s + Δ * Real.cos α := by
      have h := congr_arg Complex.im hcomb
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_sub] at h
      linarith
    let q : ℝ → ℝ := fun v => ρ (φ + v)
    have hq_c1 : ContDiff ℝ 1 q := hρ.smooth.comp (contDiff_const.add contDiff_id)
    have hq_pos : ∀ v, 0 < q v := fun v => hρ.pos (φ + v)
    have hq_slope : ∀ v, |deriv q v| ≤ q v / 4 := fun v => by
      have hd : HasDerivAt q (deriv ρ (φ + v)) v :=
        (hρ.smooth.differentiable (by norm_num) (φ + v)).hasDerivAt.comp_const_add φ
      rw [hd.deriv]
      exact hρ.slope (φ + v)
    have hQ_eq : ∀ v, (∫ t in (0 : ℝ)..v, q t) = Sfun ρ (φ + v) - Sfun ρ φ := fun v => by
      rw [Sfun_sub_eq hρ φ (φ + v)]
      have h := intervalIntegral.integral_comp_add_left (f := ρ) (a := 0) (b := v) φ
      simpa [q] using h
    have hS_inv := inv_of_contDiff2_deriv_pos (contDiff2_Sfun hρ) hrmin (fun x => by
      rw [(hasDerivAt_Sfun hρ x).deriv]; exact (hbd x).1)
    obtain ⟨Sinv, _, hSSinv, _, _, _⟩ := hS_inv
    set u0 : ℝ := Sinv (Sfun ρ φ + r * Real.sin δ) - φ
    have hQu0 : (∫ t in (0 : ℝ)..u0, q t) = r * Real.sin δ := by
      rw [hQ_eq u0]
      have hadd : φ + u0 = Sinv (Sfun ρ φ + r * Real.sin δ) := by ring
      rw [hadd, hSSinv]
      ring
    set u : ℝ := s - φ
    have hQu : (∫ t in (0 : ℝ)..u, q t) = Sfun ρ s - Sfun ρ φ := by
      rw [hQ_eq u]; congr 2; ring
    have hQ_mono : StrictMono (fun v => ∫ t in (0 : ℝ)..v, q t) :=
      strictMono_of_hasDerivAt_pos
        (fun v => (hq_c1.continuous.integral_hasStrictDerivAt 0 v).hasDerivAt) hq_pos
    have hu_le : u ≤ u0 := by
      by_contra hlt
      push_neg at hlt
      have := hQ_mono hlt
      dsimp only at this
      rw [hQu, hQu0] at this
      nlinarith
    have hq_diff_le : q u0 - q u ≤ (Δ * Real.sin α) / 4 := by
      have hsub : q u0 - q u = ∫ t in u..u0, deriv q t :=
        (intervalIntegral.integral_deriv_eq_sub
          (fun t _ => hq_c1.differentiable (by norm_num) t)
          ((hq_c1.continuous_deriv (by norm_num)).intervalIntegrable u u0)).symm
      have hint : ∫ t in u..u0, deriv q t ≤ ∫ t in u..u0, q t / 4 :=
        intervalIntegral.integral_mono_on hu_le
          ((hq_c1.continuous_deriv (by norm_num)).intervalIntegrable u u0)
          ((hq_c1.continuous.div_const 4).intervalIntegrable u u0)
          (fun t _ => (abs_le.mp (hq_slope t)).2)
      have hq4 : ∫ t in u..u0, q t / 4 = ((∫ t in (0 : ℝ)..u0, q t) - ∫ t in (0 : ℝ)..u, q t) / 4 := by
        rw [intervalIntegral.integral_div]
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hq_c1.continuous.intervalIntegrable (μ := volume) 0 u)
          (hq_c1.continuous.intervalIntegrable (μ := volume) u u0)
        linarith
      rw [hsub]
      linarith [hint, hq4, hQu0, hQu, hre_eq]
    have hqu_eq : q u = ρ s := by simp [q, u]
    have hqu0_le : q u0 ≤ r * Real.cos δ - Δ * (Real.cos α - Real.sin α / 4) := by
      linarith
    have hcoeff_pos : 0 < Real.cos α - Real.sin α / 4 := by linarith
    have hqu0_le' : q u0 ≤ r * Real.cos δ := by nlinarith
    obtain ⟨hu0_zero, hδ_zero, hr_eq⟩ := contact_core hq_c1 hq_pos hq_slope hδ_lo hδ_hi
      (norm_nonneg z) hr_le hQu0 hqu0_le'
    change r = q 0 at hr_eq
    have hΔ_zero : Δ = 0 := by
      rw [hu0_zero, hδ_zero, Real.cos_zero, mul_one, hr_eq] at hqu0_le
      nlinarith
    have hw_eq : Complex.exp ((α : ℂ) * I) * (w0 - G) =
        Complex.exp ((α : ℂ) * I) * (road ρ α φ - G) := by
      rw [hrot_w, hδ_zero, Real.sin_zero, Real.cos_zero, mul_zero, mul_one, hr_eq]
      have hrot_cφ : Complex.exp ((α : ℂ) * I) * (road ρ α φ - G) = -I * (ρ φ : ℂ) := by
        simp only [road, Sfun, G]
        have hcancel : Complex.exp ((α : ℂ) * I) * Complex.exp (-((α : ℂ) * I)) = 1 := by
          rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        calc Complex.exp ((α : ℂ) * I) *
              (Complex.exp (-((α : ℂ) * I)) * (((∫ u in (0 : ℝ)..φ, ρ u : ℝ) : ℂ) - I * (ρ φ : ℂ)) -
               Complex.exp (-((α : ℂ) * I)) * ((∫ u in (0 : ℝ)..φ, ρ u : ℝ) : ℂ))
            = (Complex.exp ((α : ℂ) * I) * Complex.exp (-((α : ℂ) * I))) * (-I * (ρ φ : ℂ)) := by ring
          _ = -I * (ρ φ : ℂ) := by rw [hcancel, one_mul]
      rw [hrot_cφ]
      simp [q]
    have hexp_ne : Complex.exp ((α : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
    have hsub_eq : w0 - G = road ρ α φ - G := mul_left_cancel₀ hexp_ne hw_eq
    exact sub_left_inj.mp hsub_eq
  · rintro rfl
    refine ⟨?_, ⟨φ, rfl, le_refl _⟩⟩
    refine ⟨(ρ φ : ℂ) * Complex.exp ((φ : ℂ) * I), ?_, ?_⟩
    · change ‖(ρ φ : ℂ) * Complex.exp ((φ : ℂ) * I)‖ ≤
        ρ (arg ((ρ φ : ℂ) * Complex.exp ((φ : ℂ) * I)))
      have hnorm : ‖(ρ φ : ℂ) * Complex.exp ((φ : ℂ) * I)‖ = ρ φ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hρ.pos φ),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hexp_arg : Complex.exp ((arg ((ρ φ : ℂ) * Complex.exp ((φ : ℂ) * I)) : ℂ) * I) =
          Complex.exp ((φ : ℂ) * I) := by
        have h1 := Complex.norm_mul_exp_arg_mul_I ((ρ φ : ℂ) * Complex.exp ((φ : ℂ) * I))
        rw [hnorm] at h1
        exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hρ.pos φ).ne') h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_arg
      have harg_eq : arg ((ρ φ : ℂ) * Complex.exp ((φ : ℂ) * I)) =
          φ + (k : ℝ) * (2 * Real.pi) := by
        have hI := congr_arg Complex.im hk
        simp at hI
        linarith
      rw [hnorm, harg_eq, periodic_add_int_mul hρ.periodic k φ]
    · dsimp only
      rw [hρ.centred, sub_zero, road, Sfun]
      have h1 : Complex.exp (((-φ - α - Real.pi / 2 : ℝ) : ℂ) * I) *
          ((ρ φ : ℂ) * Complex.exp ((φ : ℂ) * I)) =
          Complex.exp (-((α : ℂ) * I)) * (-I * (ρ φ : ℂ)) := by
        have he : Complex.exp (((-φ - α - Real.pi / 2 : ℝ) : ℂ) * I) *
            Complex.exp ((φ : ℂ) * I) =
            Complex.exp (-((α : ℂ) * I)) * Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * I) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast; ring
        calc Complex.exp (((-φ - α - Real.pi / 2 : ℝ) : ℂ) * I) *
              ((ρ φ : ℂ) * Complex.exp ((φ : ℂ) * I))
            = (ρ φ : ℂ) * (Complex.exp (((-φ - α - Real.pi / 2 : ℝ) : ℂ) * I) *
                Complex.exp ((φ : ℂ) * I)) := by ring
          _ = (ρ φ : ℂ) * (Complex.exp (-((α : ℂ) * I)) * (-I)) := by
                rw [he, exp_neg_pi_div_two_mul_I]
          _ = Complex.exp (-((α : ℂ) * I)) * (-I * (ρ φ : ℂ)) := by ring
      rw [h1]
      ring

/-! ### Part 1: Quadrature dynamics and RollsDown for any Admissible ρ -/

set_option maxHeartbeats 1600000 in
private lemma rollsDown_polarShape {ρ : ℝ → ℝ} (hρ : Admissible ρ) {g α : ℝ}
    (hg : 0 < g) (hα0 : 0 < α) (hα1 : α ≤ Real.pi / 4) :
    RollsDown (polarShape ρ) g (road ρ α) := by
  obtain ⟨hcurve, hroad_im⟩ := road_isCurve_and_tendsto hρ hα0 hα1
  refine ⟨hcurve, hroad_im, ?_⟩
  obtain ⟨rmin, rmax, hrmin, hrle, hbd⟩ := admissible_bounds hρ
  obtain ⟨hsin, hcos, hsc⟩ := trig_alpha_bounds hα0 hα1
  set I0 : ℝ := gyrationSq (polarShape ρ)
  have hI0 : 0 < I0 := gyrationSq_pos hρ
  set a : ℝ := g * Real.sin α
  have ha : 0 < a := mul_pos hg hsin
  obtain ⟨Sinv, hSinv_c2, hSSinv, hSinvS, hSinv_deriv, hSinv_mono⟩ :=
    inv_of_contDiff2_deriv_pos (contDiff2_Sfun hρ) hrmin (fun x => by
      rw [(hasDerivAt_Sfun hρ x).deriv]; exact (hbd x).1)
  have hSinv_deriv_eq : ∀ y, HasDerivAt Sinv (ρ (Sinv y))⁻¹ y := fun y => by
    have h := hSinv_deriv y
    rwa [(hasDerivAt_Sfun hρ (Sinv y)).deriv] at h
  have hSinv_lip : ∀ y1 y2, |Sinv y1 - Sinv y2| ≤ rmin⁻¹ * |y1 - y2| := fun y1 y2 => by
    have hsub : Sinv y1 - Sinv y2 = ∫ t in y2..y1, deriv Sinv t :=
      (intervalIntegral.integral_deriv_eq_sub
        (fun t _ => (hSinv_deriv_eq t).differentiableAt)
        ((hSinv_c2.continuous_deriv (by norm_num)).intervalIntegrable y2 y1)).symm
    rw [hsub]
    have hb : ∀ t ∈ Set.uIoc y2 y1, ‖deriv Sinv t‖ ≤ rmin⁻¹ := fun t _ => by
      rw [(hSinv_deriv_eq t).deriv, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hρ.pos _))]
      exact inv_anti₀ hrmin (hbd _).1
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs] at h1
    exact h1
  -- Speed function H(φ) = a * ρ(φ) / √(2 * (I0 + ρ(φ)^2))
  let H : ℝ → ℝ := fun φ => a * ρ φ / Real.sqrt (2 * (I0 + ρ φ ^ 2))
  have hdenom_pos : ∀ φ, 0 < 2 * (I0 + ρ φ ^ 2) := fun φ => by nlinarith [sq_nonneg (ρ φ)]
  have hH_c1 : ContDiff ℝ 1 H :=
    (contDiff_const.mul hρ.smooth).div
      ((contDiff_const.mul (contDiff_const.add (hρ.smooth.pow 2))).sqrt
        (fun φ => (hdenom_pos φ).ne'))
      (fun φ => (Real.sqrt_pos.mpr (hdenom_pos φ)).ne')
  set Hmin : ℝ := a * rmin / Real.sqrt (2 * (I0 + rmax ^ 2))
  set Hmax : ℝ := a * rmax / Real.sqrt (2 * I0)
  have hHmin_pos : 0 < Hmin := div_pos (mul_pos ha hrmin) (Real.sqrt_pos.mpr (by nlinarith))
  have hHmax_pos : 0 < Hmax := div_pos (mul_pos ha (by linarith)) (Real.sqrt_pos.mpr (by linarith))
  have hH_bounds : ∀ φ, Hmin ≤ H φ ∧ H φ ≤ Hmax := fun φ => by
    have h1 := hbd φ
    have hsq1 : ρ φ ^ 2 ≤ rmax ^ 2 := by nlinarith
    constructor
    · exact div_le_div₀ (mul_pos ha (by linarith)).le (mul_le_mul_of_nonneg_left h1.1 ha.le)
        (Real.sqrt_pos.mpr (hdenom_pos φ)) (Real.sqrt_le_sqrt (by linarith))
    · exact div_le_div₀ (mul_pos ha (by linarith)).le (mul_le_mul_of_nonneg_left h1.2 ha.le)
        (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (ρ φ)]))
  -- Energy E(p), initial w0(p), and map ψ(p, w)
  let E : ℝ × ℝ → ℝ := fun p => (I0 + ρ p.1 ^ 2) * p.2 ^ 2 / 2 - a * Sfun ρ p.1
  let w0 : ℝ × ℝ → ℝ := fun p => Real.sqrt ((I0 + ρ p.1 ^ 2) / 2) * p.2
  let ψ : ℝ × ℝ → ℝ → ℝ := fun p w => Sinv ((w ^ 2 - E p) / a)
  have hw0_sq : ∀ p, w0 p ^ 2 = E p + a * Sfun ρ p.1 := fun p => by
    simp only [w0, E, mul_pow]
    rw [Real.sq_sqrt (by nlinarith [sq_nonneg (ρ p.1)])]
    ring
  have hψ_w0 : ∀ p, ψ p (w0 p) = p.1 := fun p => by
    simp only [ψ]
    rw [hw0_sq p]
    have hcancel : (E p + a * Sfun ρ p.1 - E p) / a = Sfun ρ p.1 := by
      field_simp [ha.ne']; ring
    rw [hcancel, hSinvS]
  have hS_ψ : ∀ p w, Sfun ρ (ψ p w) = (w ^ 2 - E p) / a := fun p w => hSSinv _
  have hψ_c2 : ∀ p, ContDiff ℝ 2 (ψ p) := fun p =>
    hSinv_c2.comp (((contDiff_id.pow 2).sub contDiff_const).div_const a)
  -- Time integral τ(p, w) = ∫_{w0 p}^w (H (ψ p u))⁻¹ du
  let τ : ℝ × ℝ → ℝ → ℝ := fun p w => ∫ u in w0 p..w, (H (ψ p u))⁻¹
  have hτ_inv_c1 : ∀ p, ContDiff ℝ 1 (fun u => (H (ψ p u))⁻¹) := fun p =>
    (hH_c1.comp ((hψ_c2 p).of_le (by norm_num))).inv (fun u => (lt_of_lt_of_le hHmin_pos (hH_bounds _).1).ne')
  have hτ_deriv : ∀ p w, HasDerivAt (τ p) (H (ψ p w))⁻¹ w := fun p w =>
    ((hτ_inv_c1 p).continuous.integral_hasStrictDerivAt (w0 p) w).hasDerivAt
  have hτ_c2 : ∀ p, ContDiff ℝ 2 (τ p) := fun p => by
    have hd : deriv (τ p) = fun w => (H (ψ p w))⁻¹ := by ext w; exact (hτ_deriv p w).deriv
    exact (contDiff_succ_iff_deriv (n := 1)).mpr
      ⟨fun w => (hτ_deriv p w).differentiableAt, by simp, hd ▸ hτ_inv_c1 p⟩
  -- Global C² inverse w_sol(p, t) for each p
  have hw_ex : ∀ p, ∃ w : ℝ → ℝ, ContDiff ℝ 2 w ∧ (∀ t, τ p (w t) = t) ∧
      (∀ u, w (τ p u) = u) ∧ (∀ t, HasDerivAt w (H (ψ p (w t))) t) ∧ StrictMono w := fun p => by
    obtain ⟨w, hw_c2, hτw, hwτ, hw_d, hw_mono⟩ :=
      inv_of_contDiff2_deriv_pos (hτ_c2 p) (inv_pos.mpr hHmax_pos) (fun u => by
        rw [(hτ_deriv p u).deriv]
        exact inv_anti₀ (lt_of_lt_of_le hHmin_pos (hH_bounds _).1) (hH_bounds _).2)
    refine ⟨w, hw_c2, hτw, hwτ, fun t => ?_, hw_mono⟩
    have h := hw_d t
    rw [(hτ_deriv p (w t)).deriv, inv_inv] at h
    exact h
  choose w_sol hw_c2 hτw hwτ hw_deriv hw_mono using hw_ex
  have hw_zero : ∀ p, w_sol p 0 = w0 p := fun p => by
    have h0 : τ p (w0 p) = 0 := intervalIntegral.integral_same
    rw [← h0, hwτ p (w0 p)]
  -- Define σ, G, θ
  let σ : ℝ × ℝ → ℝ → ℝ := fun p t => ψ p (w_sol p t)
  let G : ℝ × ℝ → ℝ → ℂ := fun p t =>
    Complex.exp (-((α : ℂ) * I)) * (Sfun ρ (σ p t) : ℂ)
  let θ : ℝ × ℝ → ℝ → ℝ := fun p t => -σ p t - α - Real.pi / 2
  have hσ_c2 : ∀ p, ContDiff ℝ 2 (σ p) := fun p => (hψ_c2 p).comp (hw_c2 p)
  have hσ_zero : ∀ p, σ p 0 = p.1 := fun p => by simp only [σ, hw_zero p, hψ_w0 p]
  have hσ_deriv : ∀ p t, HasDerivAt (σ p)
      (Real.sqrt 2 * w_sol p t / Real.sqrt (I0 + ρ (σ p t) ^ 2)) t := fun p t => by
    have hinner : HasDerivAt (fun s => (w_sol p s ^ 2 - E p) / a)
        (2 * w_sol p t * H (σ p t) / a) t := by
      have h1 : HasDerivAt (fun s => w_sol p s ^ 2) (2 * w_sol p t * H (σ p t)) t :=
        ((hw_deriv p t).pow 2).congr_deriv (by simp [σ])
      exact ((h1.sub_const (E p)).div_const a).congr_deriv (by ring)
    have hcomp := (hSinv_deriv_eq ((w_sol p t ^ 2 - E p) / a)).comp t hinner
    refine hcomp.congr_deriv ?_
    have hρpos : 0 < ρ (σ p t) := hρ.pos _
    have hMpos : 0 < I0 + ρ (σ p t) ^ 2 := by nlinarith [sq_nonneg (ρ (σ p t))]
    have hsq2 : Real.sqrt (2 * (I0 + ρ (σ p t) ^ 2)) =
        Real.sqrt 2 * Real.sqrt (I0 + ρ (σ p t) ^ 2) :=
      Real.sqrt_mul (by norm_num) _
    have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    change (ρ (σ p t))⁻¹ * (2 * w_sol p t * (a * ρ (σ p t) / Real.sqrt (2 * (I0 + ρ (σ p t) ^ 2))) / a) =
      Real.sqrt 2 * w_sol p t / Real.sqrt (I0 + ρ (σ p t) ^ 2)
    rw [hsq2]
    have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hMne : Real.sqrt (I0 + ρ (σ p t) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
    field_simp [ha.ne', hρpos.ne', h2ne, hMne]
    rw [hsq2_sq]
    ring
  have hσ_deriv_zero : ∀ p, deriv (σ p) 0 = p.2 := fun p => by
    rw [(hσ_deriv p 0).deriv, hw_zero p, hσ_zero p]
    simp only [w0]
    have hMpos : 0 < I0 + ρ p.1 ^ 2 := by nlinarith [sq_nonneg (ρ p.1)]
    rw [Real.sqrt_div hMpos.le]
    have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hMne : Real.sqrt (I0 + ρ p.1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
    field_simp [h2ne, hMne]
  -- Second-order ODE for σ
  have hσ_ode : ∀ p t,
      (I0 + ρ (σ p t) ^ 2) * deriv (deriv (σ p)) t +
      ρ (σ p t) * deriv ρ (σ p t) * deriv (σ p) t ^ 2 = a * ρ (σ p t) := fun p t => by
    let R : ℝ → ℝ := fun s => Real.sqrt (I0 + ρ (σ p s) ^ 2)
    have hMpos : ∀ s, 0 < I0 + ρ (σ p s) ^ 2 := fun s => by nlinarith [sq_nonneg (ρ (σ p s))]
    have hRpos : ∀ s, 0 < R s := fun s => Real.sqrt_pos.mpr (hMpos s)
    have hprod_eq : (fun s => R s * deriv (σ p) s) = fun s => Real.sqrt 2 * w_sol p s := by
      ext s
      rw [(hσ_deriv p s).deriv]
      simp only [R]
      field_simp [(hRpos s).ne']
    have hd_rhs : HasDerivAt (fun s => Real.sqrt 2 * w_sol p s)
        (Real.sqrt 2 * H (σ p t)) t := (hw_deriv p t).const_mul (Real.sqrt 2)
    have hd_R : HasDerivAt R (ρ (σ p t) * deriv ρ (σ p t) * deriv (σ p) t / R t) t := by
      have hρσ : HasDerivAt (fun s => ρ (σ p s)) (deriv ρ (σ p t) * deriv (σ p) t) t :=
        (hρ.smooth.differentiable (by norm_num) (σ p t)).hasDerivAt.comp t
          ((hσ_c2 p).differentiable (by norm_num) t).hasDerivAt
      have hM : HasDerivAt (fun s => I0 + ρ (σ p s) ^ 2)
          (2 * ρ (σ p t) * (deriv ρ (σ p t) * deriv (σ p) t)) t :=
        ((hρσ.pow 2).const_add I0).congr_deriv (by ring)
      refine (hM.sqrt (hMpos t).ne').congr_deriv ?_
      simp only [R]
      field_simp [(hRpos t).ne']
    have hd_σ' : HasDerivAt (deriv (σ p)) (deriv (deriv (σ p)) t) t :=
      (((contDiff_succ_iff_deriv (n := 1)).mp (hσ_c2 p)).2.2.differentiable (by norm_num) t).hasDerivAt
    have hd_lhs : HasDerivAt (fun s => R s * deriv (σ p) s)
        ((ρ (σ p t) * deriv ρ (σ p t) * deriv (σ p) t / R t) * deriv (σ p) t +
          R t * deriv (deriv (σ p)) t) t := hd_R.mul hd_σ'
    rw [hprod_eq] at hd_lhs
    have heq := hd_lhs.unique hd_rhs
    have hRsq : R t * R t = I0 + ρ (σ p t) ^ 2 := Real.mul_self_sqrt (hMpos t).le
    have hHmul : R t * (Real.sqrt 2 * H (σ p t)) = a * ρ (σ p t) := by
      simp only [H, R]
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [h2ne, (hRpos t).ne']
    have hmulR := congr_arg (fun x => R t * x) heq
    rw [hHmul] at hmulR
    have hlhs_simp : R t * ((ρ (σ p t) * deriv ρ (σ p t) * deriv (σ p) t / R t) * deriv (σ p) t +
        R t * deriv (deriv (σ p)) t) =
        (I0 + ρ (σ p t) ^ 2) * deriv (deriv (σ p)) t +
        ρ (σ p t) * deriv ρ (σ p t) * deriv (σ p) t ^ 2 := by
      have hne := (hRpos t).ne'
      calc R t * ((ρ (σ p t) * deriv ρ (σ p t) * deriv (σ p) t / R t) * deriv (σ p) t +
            R t * deriv (deriv (σ p)) t)
          = (R t * R t) * deriv (deriv (σ p)) t +
            (R t / R t) * (ρ (σ p t) * deriv ρ (σ p t) * deriv (σ p) t ^ 2) := by ring
        _ = (I0 + ρ (σ p t) ^ 2) * deriv (deriv (σ p)) t +
            ρ (σ p t) * deriv ρ (σ p t) * deriv (σ p) t ^ 2 := by
              rw [hRsq, div_self hne, one_mul]
    linarith
  -- Bounds on w_sol p t for t ≥ 0
  have hw_lin : ∀ p t, 0 ≤ t → w0 p + Hmin * t ≤ w_sol p t ∧ w_sol p t ≤ w0 p + Hmax * t := by
    intro p t ht
    have hsub : w_sol p t - w0 p = ∫ s in (0 : ℝ)..t, H (σ p s) := by
      rw [← hw_zero p]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hw_deriv p s)
        ((hH_c1.continuous.comp (hσ_c2 p).continuous).intervalIntegrable 0 t)).symm
    have hlo : Hmin * t ≤ ∫ s in (0 : ℝ)..t, H (σ p s) := by
      have hc : ∫ _ in (0 : ℝ)..t, Hmin = Hmin * t := by simp [mul_comm]
      rw [← hc]
      exact intervalIntegral.integral_mono_on ht intervalIntegrable_const
        ((hH_c1.continuous.comp (hσ_c2 p).continuous).intervalIntegrable 0 t)
        (fun s _ => (hH_bounds (σ p s)).1)
    have hhi : ∫ s in (0 : ℝ)..t, H (σ p s) ≤ Hmax * t := by
      have hc : ∫ _ in (0 : ℝ)..t, Hmax = Hmax * t := by simp [mul_comm]
      rw [← hc]
      exact intervalIntegral.integral_mono_on ht
        ((hH_c1.continuous.comp (hσ_c2 p).continuous).intervalIntegrable 0 t)
        intervalIntegrable_const (fun s _ => (hH_bounds (σ p s)).2)
    constructor <;> linarith
  refine ⟨G, θ, σ, ?_, ?_⟩
  · -- First half: RollsOn, initial data, Tendsto, StrictAntiOn
    intro p
    have hG_c2 : ContDiff ℝ 2 (G p) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ((contDiff2_Sfun hρ).comp (hσ_c2 p)))
    have hθ_c2 : ContDiff ℝ 2 (θ p) :=
      ((hσ_c2 p).neg.sub contDiff_const).sub contDiff_const
    have hσ_c1 : ContDiff ℝ 1 (σ p) := (hσ_c2 p).of_le (by norm_num)
    have hG_deriv : ∀ t, HasDerivAt (G p)
        (Complex.exp (-((α : ℂ) * I)) * ((ρ (σ p t) * deriv (σ p) t : ℝ) : ℂ)) t := fun t => by
      have hSσ : HasDerivAt (fun s => Sfun ρ (σ p s)) (ρ (σ p t) * deriv (σ p) t) t :=
        (hasDerivAt_Sfun hρ (σ p t)).comp t ((hσ_c2 p).differentiable (by norm_num) t).hasDerivAt
      simpa [G] using hSσ.ofReal_comp.const_mul (Complex.exp (-((α : ℂ) * I)))
    have hθ_deriv : ∀ t, HasDerivAt (θ p) (-deriv (σ p) t) t := fun t => by
      have h := (((hσ_c2 p).differentiable (by norm_num) t).hasDerivAt.neg.sub_const α).sub_const
        (Real.pi / 2)
      simpa [θ] using h
    have hG_deriv2 : ∀ t, HasDerivAt (deriv (G p))
        (Complex.exp (-((α : ℂ) * I)) *
          ((deriv ρ (σ p t) * deriv (σ p) t ^ 2 + ρ (σ p t) * deriv (deriv (σ p)) t : ℝ) : ℂ)) t := by
      intro t
      have hG'_eq : deriv (G p) = fun s =>
          Complex.exp (-((α : ℂ) * I)) * ((ρ (σ p s) * deriv (σ p) s : ℝ) : ℂ) := by
        ext s; exact (hG_deriv s).deriv
      rw [hG'_eq]
      have hρσ : HasDerivAt (fun s => ρ (σ p s)) (deriv ρ (σ p t) * deriv (σ p) t) t :=
        (hρ.smooth.differentiable (by norm_num) (σ p t)).hasDerivAt.comp t
          ((hσ_c2 p).differentiable (by norm_num) t).hasDerivAt
      have hσ'' : HasDerivAt (deriv (σ p)) (deriv (deriv (σ p)) t) t :=
        (((contDiff_succ_iff_deriv (n := 1)).mp (hσ_c2 p)).2.2.differentiable (by norm_num) t).hasDerivAt
      have hprod : HasDerivAt (fun s => ρ (σ p s) * deriv (σ p) s)
          (deriv ρ (σ p t) * deriv (σ p) t ^ 2 + ρ (σ p t) * deriv (deriv (σ p)) t) t :=
        (hρσ.mul hσ'').congr_deriv (by ring)
      exact hprod.ofReal_comp.const_mul (Complex.exp (-((α : ℂ) * I)))
    have hθ_deriv2 : ∀ t, HasDerivAt (deriv (θ p)) (-deriv (deriv (σ p)) t) t := fun t => by
      have hθ'_eq : deriv (θ p) = fun s => -deriv (σ p) s := by
        ext s; exact (hθ_deriv s).deriv
      rw [hθ'_eq]
      exact ((((contDiff_succ_iff_deriv (n := 1)).mp (hσ_c2 p)).2.2.differentiable
        (by norm_num) t).hasDerivAt).neg
    have hrolls : RollsOn (polarShape ρ) g (road ρ α) (G p) (θ p) (σ p) := by
      refine ⟨hG_c2, hθ_c2, hσ_c1, ?_, ?_, ?_⟩
      · -- contact
        intro t
        exact contact_road hρ hα0 hα1 (σ p t)
      · -- noSlip
        intro t
        rw [(hG_deriv t).deriv, (hθ_deriv t).deriv]
        have hdiff : road ρ α (σ p t) - G p t =
            Complex.exp (-((α : ℂ) * I)) * (-I * (ρ (σ p t) : ℂ)) := by
          simp only [road, Sfun, G]; ring
        rw [hdiff]
        push_cast
        have hI2 : I * I = -1 := Complex.I_mul_I
        linear_combination
          Complex.exp (-((α : ℂ) * I)) * Complex.ofReal (deriv (σ p) t) * (ρ (σ p t) : ℂ) * hI2
      · -- newton
        intro t
        set φ := σ p t
        set r := ρ φ
        set r' := deriv ρ φ
        set v := deriv (σ p) t
        set acc := deriv (deriv (σ p)) t
        set e : ℂ := Complex.exp (-((α : ℂ) * I))
        set D : ℝ := ‖deriv (road ρ α) φ‖
        have hd_road : deriv (road ρ α) φ = e * ((r : ℂ) - I * (r' : ℂ)) :=
          (hasDerivAt_road hρ α φ).deriv
        have hD_sq : D ^ 2 = r ^ 2 + r' ^ 2 := by
          simp only [D, hd_road, e, norm_mul, norm_exp_neg_mul_I, one_mul]
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp
          ring
        have hD_pos : 0 < D := by
          have hrpos : 0 < r := hρ.pos φ
          have hsq : 0 < D ^ 2 := by rw [hD_sq]; nlinarith [sq_nonneg r']
          exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at hsq; norm_num at hsq)
        set Fx : ℝ := r' * v ^ 2 + r * acc - a
        set Fy : ℝ := g * Real.cos α
        set N : ℝ := (Fx * r' + Fy * r) / D
        set f : ℝ := (Fx * r - Fy * r') / D
        have hode : (I0 + r ^ 2) * acc + r * r' * v ^ 2 = a * r := hσ_ode p t
        have hFx_id : Fx * (I0 + r ^ 2) = I0 * (r' * v ^ 2 - a) := by
          simp only [Fx]; linear_combination r * hode
        have hN_pos : 0 < N := by
          refine div_pos ?_ hD_pos
          have hmul : (I0 + r ^ 2) * (Fx * r' + Fy * r) =
              I0 * (r' ^ 2 * v ^ 2) + g * ((I0 + r ^ 2) * Real.cos α * r - I0 * Real.sin α * r') := by
            have : (I0 + r ^ 2) * (Fx * r' + Fy * r) =
                (Fx * (I0 + r ^ 2)) * r' + (I0 + r ^ 2) * Fy * r := by ring
            rw [this, hFx_id]
            simp only [Fy, a]
            ring
          have hMpos : 0 < I0 + r ^ 2 := by nlinarith [sq_nonneg r]
          have hrpos : 0 < r := hρ.pos φ
          have hr'le : r' ≤ r / 4 := (abs_le.mp (hρ.slope φ)).2
          have hterm1 : 0 ≤ I0 * (r' ^ 2 * v ^ 2) := by positivity
          have hterm2 : 0 < g * ((I0 + r ^ 2) * Real.cos α * r - I0 * Real.sin α * r') := by
            refine mul_pos hg ?_
            have h1 : I0 * Real.sin α * r' ≤ I0 * Real.cos α * (r / 4) := by
              have ha1 : I0 * Real.sin α * r' ≤ I0 * Real.sin α * (r / 4) := by
                nlinarith [mul_pos hI0 hsin]
              have ha2 : I0 * Real.sin α * (r / 4) ≤ I0 * Real.cos α * (r / 4) := by
                nlinarith [mul_pos hI0 hrpos]
              linarith
            nlinarith [mul_pos hI0 (mul_pos hcos hrpos), mul_pos (sq_pos_of_pos hrpos) (mul_pos hcos hrpos)]
          have hpos_prod : 0 < (I0 + r ^ 2) * (Fx * r' + Fy * r) := by linarith
          exact pos_of_mul_pos_right hpos_prod hMpos.le
        have hFc : (N : ℂ) * (I * tangent (road ρ α) φ) + (f : ℂ) * tangent (road ρ α) φ =
            e * ((Fx : ℂ) + I * (Fy : ℂ)) := by
          have htan : tangent (road ρ α) φ = e * ((r : ℂ) - I * (r' : ℂ)) / (D : ℂ) := by
            change deriv (road ρ α) φ / (D : ℂ) = _
            rw [hd_road]
          rw [htan]
          have hDne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
          have hD2c : (D : ℂ) ^ 2 = (r : ℂ) ^ 2 + (r' : ℂ) ^ 2 := by
            exact_mod_cast hD_sq
          have hI2 : I * I = -1 := Complex.I_mul_I
          simp only [N, f]
          push_cast
          field_simp [hDne]
          linear_combination
            -(e * ((Fx : ℂ) + I * (Fy : ℂ)) * hD2c) -
            e * ((Fx : ℂ) * (r' : ℂ) + (Fy : ℂ) * (r : ℂ)) * (r' : ℂ) * hI2
        refine ⟨N, f, hN_pos, ?_, ?_⟩
        · -- Newton linear equation
          rw [(hG_deriv2 t).deriv, hFc]
          have hI_rot : (g : ℂ) * I = e * (-((a : ℂ)) + I * (Fy : ℂ)) := by
            simp only [e, a, Fy, exp_neg_mul_I_eq, Complex.ofReal_mul]
            have hI2 : I * I = -1 := Complex.I_mul_I
            have hcs : ((Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2) = 1 := by
              exact_mod_cast Real.cos_sq_add_sin_sq α
            linear_combination
              -((g : ℂ) * I * hcs) + (g : ℂ) * (Real.cos α : ℂ) * (Real.sin α : ℂ) * hI2
          rw [hI_rot]
          simp only [Fx]
          push_cast
          ring
        · -- Newton torque equation
          rw [(hθ_deriv2 t).deriv, hFc]
          have hdiff : road ρ α φ - G p t = e * (-I * (r : ℂ)) := by
            simp only [road, Sfun, G, e, φ, r]; ring
          rw [hdiff, cross_mul_exp_neg]
          have hcr : cross (-I * (r : ℂ)) ((Fx : ℂ) + I * (Fy : ℂ)) = r * Fx := by
            simp [cross]
          rw [hcr]
          simp only [Fx, I0] at hode ⊢
          linarith
    -- Tendsto (G p t).im atTop atBot
    have hG_im_eq : ∀ t, (G p t).im = -Real.sin α * Sfun ρ (σ p t) := fun t => by
      simp [G, Complex.mul_im, exp_neg_mul_I_im]
    have hG_tendsto : Tendsto (fun t => (G p t).im) atTop atBot := by
      have hw_top : Tendsto (w_sol p) atTop atTop := by
        have hlin : Tendsto (fun t : ℝ => w0 p + Hmin * t) atTop atTop :=
          tendsto_atTop_add_const_left atTop (w0 p) (Tendsto.const_mul_atTop hHmin_pos tendsto_id)
        exact tendsto_atTop_mono' atTop
          (Filter.eventually_ge_atTop 0 |>.mono fun t ht => (hw_lin p t ht).1) hlin
      have hS_top : Tendsto (fun t => Sfun ρ (σ p t)) atTop atTop := by
        have hrew : (fun t => Sfun ρ (σ p t)) = fun t => (w_sol p t ^ 2 - E p) / a := by
          ext t; exact hS_ψ p (w_sol p t)
        rw [hrew]
        have hsq : Tendsto (fun x : ℝ => (x ^ 2 - E p) / a) atTop atTop := by
          have h1 : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := by
            simpa [sq] using Filter.Tendsto.atTop_mul_atTop₀ tendsto_id tendsto_id
          have h2 : Tendsto (fun x : ℝ => x ^ 2 - E p) atTop atTop :=
            (tendsto_atTop_add_const_right atTop (-E p) h1).congr (fun x => by ring)
          exact (Tendsto.const_mul_atTop (inv_pos.mpr ha) h2).congr (fun x => by rw [div_eq_inv_mul])
        exact hsq.comp hw_top
      have h1 : Tendsto (fun t => -(Real.sin α * Sfun ρ (σ p t))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hsin hS_top)
      exact h1.congr (fun t => by rw [hG_im_eq t]; ring)
    -- StrictAntiOn for 0 ≤ p.2
    have hanti : 0 ≤ p.2 → StrictAntiOn (fun t => (G p t).im) (Set.Ici 0) := by
      intro hp2 t1 ht1 t2 ht2 hlt
      dsimp only
      rw [hG_im_eq t1, hG_im_eq t2, hS_ψ p (w_sol p t1), hS_ψ p (w_sol p t2)]
      have hw0_nn : 0 ≤ w0 p := mul_nonneg (Real.sqrt_nonneg _) hp2
      have hw1_nn : 0 ≤ w_sol p t1 := hw0_nn.trans (by rw [← hw_zero p]; exact (hw_mono p).monotone ht1)
      have hw_lt : w_sol p t1 < w_sol p t2 := hw_mono p hlt
      have hsq_lt : w_sol p t1 ^ 2 < w_sol p t2 ^ 2 := by nlinarith
      have hdiv_lt : (w_sol p t1 ^ 2 - E p) / a < (w_sol p t2 ^ 2 - E p) / a :=
        div_lt_div_of_pos_right (by linarith) ha
      nlinarith
    exact ⟨hrolls, hσ_zero p, hσ_deriv_zero p, hG_tendsto, hanti⟩
  · -- Second half: linear separation for 0 < p.2
    clear hcurve hroad_im hSinvS hSinv_deriv hSinv_mono hSinv_deriv_eq hψ_c2 hτ_inv_c1
      hτ_deriv hτ_c2 hw_c2 hwτ hw_deriv hσ_c2 hσ_zero hσ_deriv hσ_deriv_zero hσ_ode
    intro p hp2
    have hw0p_pos : 0 < w0 p := mul_pos (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (ρ p.1)])) hp2
    let c0 : ℝ := w0 p ^ 2 / 2
    have hc0_pos : 0 < c0 := by positivity
    let Ly : ℝ := a * rmax
    have hLy_pos : 0 < Ly := mul_pos ha (by linarith)
    let LE : ℝ := (rmax ^ 2 / 4) * (|p.2| + 1) ^ 2 + (I0 + rmax ^ 2) * (|p.2| + 1) + a * rmax
    have hLE_pos : 0 < LE := by positivity
    let δ : ℝ := min 1 (min (p.2 / 2) (min (w0 p ^ 2 / (4 * Ly)) (w0 p ^ 2 / (4 * LE))))
    have hδ_pos : 0 < δ := by
      refine lt_min zero_lt_one (lt_min (by linarith) (lt_min ?_ ?_))
      · exact div_pos (sq_pos_of_pos hw0p_pos) (by positivity)
      · exact div_pos (sq_pos_of_pos hw0p_pos) (by positivity)
    let Wb : ℝ := Real.sqrt ((I0 + rmax ^ 2) / 2) * (|p.2| + 1)
    have hWb_nn : 0 ≤ Wb := by positivity
    let C3 : ℝ := Wb + Real.sqrt c0 + Hmax
    have hC3_pos : 0 < C3 := by linarith [Real.sqrt_nonneg c0]
    let Cy : ℝ := 2 * Hmax * C3 * (Ly / (2 * Hmin * Real.sqrt c0) + LE / (2 * Hmin * Real.sqrt c0))
    let K : ℝ := (1 / a + 1 / (a * rmin)) * Cy
    refine ⟨K, δ, hδ_pos, fun q hq t ht => ?_⟩
    have hdist1 : |q.1 - p.1| ≤ dist q p := by
      rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
    have hdist2 : |q.2 - p.2| ≤ dist q p := by
      rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
    have hq_lt1 : dist q p < 1 := lt_of_lt_of_le hq (min_le_left _ _)
    have hq_lt_p2 : dist q p < p.2 / 2 :=
      lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_left _ _))
    have hq_lt_y : dist q p < w0 p ^ 2 / (4 * Ly) :=
      lt_of_lt_of_le hq ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hq_lt_E : dist q p < w0 p ^ 2 / (4 * LE) :=
      lt_of_lt_of_le hq ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hq2_pos : 0 < q.2 := by
      have := (abs_le.mp (hdist2.trans hq_lt_p2.le)).1
      linarith
    have hq2_abs : |q.2| ≤ |p.2| + 1 := by
      have h1 : |q.2| - |p.2| ≤ |q.2 - p.2| := abs_sub_abs_le_abs_sub q.2 p.2
      linarith
    have hw0q_pos : 0 < w0 q :=
      mul_pos (Real.sqrt_pos.mpr (div_pos (add_pos_of_pos_of_nonneg hI0 (sq_nonneg _)) two_pos)) hq2_pos
    have hw0q_le : w0 q ≤ Wb := by
      simp only [w0, Wb]
      have h1 : Real.sqrt ((I0 + ρ q.1 ^ 2) / 2) ≤ Real.sqrt ((I0 + rmax ^ 2) / 2) :=
        Real.sqrt_le_sqrt (by nlinarith [(hbd q.1).2, hρ.pos q.1])
      have h2 : q.2 ≤ |p.2| + 1 := (le_abs_self q.2).trans hq2_abs
      exact mul_le_mul h1 h2 hq2_pos.le (Real.sqrt_nonneg _)
    have hw0p_le : w0 p ≤ Wb := by
      simp only [w0, Wb]
      have h1 : Real.sqrt ((I0 + ρ p.1 ^ 2) / 2) ≤ Real.sqrt ((I0 + rmax ^ 2) / 2) :=
        Real.sqrt_le_sqrt (by nlinarith [(hbd p.1).2, hρ.pos p.1])
      have h2 : p.2 ≤ |p.2| + 1 := by linarith [le_abs_self p.2]
      exact mul_le_mul h1 h2 hp2.le (Real.sqrt_nonneg _)
    -- Lipschitz bounds on y0 = a * Sfun ρ p.1 and E
    let y0 : ℝ × ℝ → ℝ := fun r => a * Sfun ρ r.1
    let yt : ℝ × ℝ → ℝ := fun r => a * Sfun ρ (σ r t)
    have hy0_eq : ∀ r, y0 r = w0 r ^ 2 - E r := fun r => by
      simp only [y0]; linarith [hw0_sq r]
    have hyt_eq : ∀ r, yt r = w_sol r t ^ 2 - E r := fun r => by
      simp only [yt, σ, hS_ψ r (w_sol r t)]
      field_simp [ha.ne']
    have hy0_lip : |y0 q - y0 p| ≤ Ly * dist q p := by
      have : y0 q - y0 p = a * (Sfun ρ q.1 - Sfun ρ p.1) := by simp only [y0]; ring
      rw [this, abs_mul, abs_of_pos ha]
      calc a * |Sfun ρ q.1 - Sfun ρ p.1| ≤ a * (rmax * |q.1 - p.1|) :=
            mul_le_mul_of_nonneg_left (Sfun_lipschitz hρ (fun x => (hbd x).2) q.1 p.1) ha.le
        _ ≤ Ly * dist q p := by simp only [Ly]; nlinarith
    have hE_lip : |E q - E p| ≤ LE * dist q p := by
      have hdecomp : E q - E p =
          (ρ q.1 ^ 2 - ρ p.1 ^ 2) * (q.2 ^ 2 / 2) +
          ((I0 + ρ p.1 ^ 2) / 2) * (q.2 ^ 2 - p.2 ^ 2) -
          a * (Sfun ρ q.1 - Sfun ρ p.1) := by simp only [E]; ring
      have hρ_lip := admissible_lipschitz hρ (fun x => (hbd x).2) q.1 p.1
      have hρsq : |ρ q.1 ^ 2 - ρ p.1 ^ 2| ≤ (rmax ^ 2 / 2) * dist q p := by
        have hfac : ρ q.1 ^ 2 - ρ p.1 ^ 2 = (ρ q.1 + ρ p.1) * (ρ q.1 - ρ p.1) := by ring
        rw [hfac, abs_mul, abs_of_pos (by linarith [hρ.pos q.1, hρ.pos p.1])]
        have hsum : ρ q.1 + ρ p.1 ≤ 2 * rmax := by linarith [(hbd q.1).2, (hbd p.1).2]
        calc (ρ q.1 + ρ p.1) * |ρ q.1 - ρ p.1|
            ≤ (2 * rmax) * ((rmax / 4) * |q.1 - p.1|) :=
              mul_le_mul hsum hρ_lip (abs_nonneg _) (by linarith)
          _ ≤ (rmax ^ 2 / 2) * dist q p := by nlinarith
      have hq2sq : q.2 ^ 2 ≤ (|p.2| + 1) ^ 2 := by
        rw [← sq_abs q.2]; nlinarith [abs_nonneg q.2]
      have hvsq : |q.2 ^ 2 - p.2 ^ 2| ≤ 2 * (|p.2| + 1) * dist q p := by
        have hfac : q.2 ^ 2 - p.2 ^ 2 = (q.2 + p.2) * (q.2 - p.2) := by ring
        rw [hfac, abs_mul]
        have hsum : |q.2 + p.2| ≤ 2 * (|p.2| + 1) := by
          calc |q.2 + p.2| ≤ |q.2| + |p.2| := abs_add_le _ _
            _ ≤ (|p.2| + 1) + |p.2| := by linarith
            _ ≤ 2 * (|p.2| + 1) := by linarith
        exact (mul_le_mul hsum hdist2 (abs_nonneg _) (by positivity))
      have hS_l := Sfun_lipschitz hρ (fun x => (hbd x).2) q.1 p.1
      have hIp : (I0 + ρ p.1 ^ 2) / 2 ≤ (I0 + rmax ^ 2) / 2 := by
        nlinarith [(hbd p.1).2, hρ.pos p.1]
      have ht1 : |(ρ q.1 ^ 2 - ρ p.1 ^ 2) * (q.2 ^ 2 / 2)| ≤
          (rmax ^ 2 / 4) * (|p.2| + 1) ^ 2 * dist q p := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ q.2 ^ 2 / 2)]
        calc |ρ q.1 ^ 2 - ρ p.1 ^ 2| * (q.2 ^ 2 / 2)
            ≤ ((rmax ^ 2 / 2) * dist q p) * ((|p.2| + 1) ^ 2 / 2) :=
              mul_le_mul hρsq (by linarith) (by positivity) (by positivity)
          _ = _ := by ring
      have ht2 : |((I0 + ρ p.1 ^ 2) / 2) * (q.2 ^ 2 - p.2 ^ 2)| ≤
          (I0 + rmax ^ 2) * (|p.2| + 1) * dist q p := by
        rw [abs_mul, abs_of_pos (div_pos (add_pos_of_pos_of_nonneg hI0 (sq_nonneg _)) two_pos)]
        calc (I0 + ρ p.1 ^ 2) / 2 * |q.2 ^ 2 - p.2 ^ 2|
            ≤ ((I0 + rmax ^ 2) / 2) * (2 * (|p.2| + 1) * dist q p) :=
              mul_le_mul hIp hvsq (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have ht3 : |a * (Sfun ρ q.1 - Sfun ρ p.1)| ≤ a * rmax * dist q p := by
        rw [abs_mul, abs_of_pos ha]
        calc a * |Sfun ρ q.1 - Sfun ρ p.1| ≤ a * (rmax * |q.1 - p.1|) :=
              mul_le_mul_of_nonneg_left hS_l ha.le
          _ = (a * rmax) * |q.1 - p.1| := by ring
          _ ≤ a * rmax * dist q p :=
              mul_le_mul_of_nonneg_left hdist1 (mul_nonneg ha.le (hrmin.le.trans hrle))
      rw [hdecomp]
      have htri1 := abs_sub ((ρ q.1 ^ 2 - ρ p.1 ^ 2) * (q.2 ^ 2 / 2) +
        ((I0 + ρ p.1 ^ 2) / 2) * (q.2 ^ 2 - p.2 ^ 2)) (a * (Sfun ρ q.1 - Sfun ρ p.1))
      have htri2 := abs_add_le ((ρ q.1 ^ 2 - ρ p.1 ^ 2) * (q.2 ^ 2 / 2))
        (((I0 + ρ p.1 ^ 2) / 2) * (q.2 ^ 2 - p.2 ^ 2))
      have hle_eq : LE * dist q p =
          (rmax ^ 2 / 4) * (|p.2| + 1) ^ 2 * dist q p +
          (I0 + rmax ^ 2) * (|p.2| + 1) * dist q p + a * rmax * dist q p := by
        simp only [LE]; ring
      linarith only [htri1, htri2, ht1, ht2, ht3, hle_eq]
    have hy0_small : |y0 q - y0 p| ≤ w0 p ^ 2 / 4 := by
      have h1 : Ly * dist q p ≤ Ly * (w0 p ^ 2 / (4 * Ly)) :=
        mul_le_mul_of_nonneg_left hq_lt_y.le hLy_pos.le
      have h2 : Ly * (w0 p ^ 2 / (4 * Ly)) = w0 p ^ 2 / 4 := by field_simp [hLy_pos.ne']
      linarith only [hy0_lip, h1, h2]
    have hE_small : |E q - E p| ≤ w0 p ^ 2 / 4 := by
      have h1 : LE * dist q p ≤ LE * (w0 p ^ 2 / (4 * LE)) :=
        mul_le_mul_of_nonneg_left hq_lt_E.le hLE_pos.le
      have h2 : LE * (w0 p ^ 2 / (4 * LE)) = w0 p ^ 2 / 4 := by field_simp [hLE_pos.ne']
      linarith only [hE_lip, h1, h2]
    -- Positivity of s + E p and s + E q for all s ≥ min (y0 p) (y0 q)
    let y_base : ℝ := min (y0 p) (y0 q)
    have hpos_E : ∀ s, y_base ≤ s → c0 ≤ s + E p ∧ c0 ≤ s + E q := fun s hs => by
      have hsq_nn : 0 ≤ w0 p ^ 2 := sq_nonneg (w0 p)
      have hy0p_le : y0 p - w0 p ^ 2 / 4 ≤ y_base := by
        refine le_min (by linarith only [hsq_nn]) ?_
        have h1 := (abs_le.mp hy0_small).1
        linarith only [h1]
      have hp_ge : (3 / 4) * w0 p ^ 2 ≤ s + E p := by
        have h1 := hy0_eq p
        linarith only [hs, hy0p_le, h1]
      have hq_ge : c0 ≤ s + E q := by
        have h1 := (abs_le.mp hE_small).1
        simp only [c0]
        linarith only [hp_ge, h1]
      exact ⟨by simp only [c0]; linarith only [hp_ge, hsq_nn], hq_ge⟩
    -- Change of variables: t = ∫_{y0 r}^{yt r} invH(Sinv(s/a)) / (2 * √(s + E r)) ds
    let invH : ℝ → ℝ := fun s => (H (Sinv (s / a)))⁻¹
    have hinvH_cont : Continuous invH :=
      (hH_c1.continuous.comp (hSinv_c2.continuous.comp (continuous_id.div_const a))).inv₀
        (fun s => (lt_of_lt_of_le hHmin_pos (hH_bounds _).1).ne')
    have hinvH_bd : ∀ s, Hmax⁻¹ ≤ invH s ∧ invH s ≤ Hmin⁻¹ := fun s =>
      ⟨inv_anti₀ (lt_of_lt_of_le hHmin_pos (hH_bounds _).1) (hH_bounds _).2,
       inv_anti₀ hHmin_pos (hH_bounds _).1⟩
    let φ_int : ℝ → ℝ → ℝ := fun Er s => invH s / (2 * Real.sqrt (s + Er))
    have hcov : ∀ r : ℝ × ℝ, 0 < w0 r →
        t = ∫ s in y0 r..yt r, φ_int (E r) s := fun r hwr => by
      have hwt : w0 r ≤ w_sol r t := by
        rw [← hw_zero r]; exact (hw_mono r).monotone ht
      have hτ_eq : t = ∫ u in w0 r..w_sol r t, invH (u ^ 2 - E r) := (hτw r t).symm
      rw [hτ_eq, hy0_eq r, hyt_eq r]
      let g_sub : ℝ → ℝ := fun u => u ^ 2 - E r
      let g'_sub : ℝ → ℝ := fun u => 2 * u
      have hgd : ∀ u ∈ Set.uIcc (w0 r) (w_sol r t), HasDerivAt g_sub (g'_sub u) u := fun u _ => by
        simpa [g_sub, g'_sub] using ((hasDerivAt_id u).pow 2).sub_const (E r)
      have hgd_cont : ContinuousOn g'_sub (Set.uIcc (w0 r) (w_sol r t)) :=
        (continuous_const.mul continuous_id).continuousOn
      have hφ_cont : ContinuousOn (φ_int (E r)) (g_sub '' Set.uIcc (w0 r) (w_sol r t)) := by
        rintro s ⟨u, hu, rfl⟩
        rw [Set.uIcc_of_le hwt] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le hwr hu.1
        have hpos : 0 < g_sub u + E r := by
          simp only [g_sub, sub_add_cancel]
          exact sq_pos_of_pos hu_pos
        refine (hinvH_cont.continuousAt.div ?_ ?_).continuousWithinAt
        · exact continuous_const.mul
            (Real.continuous_sqrt.comp (continuous_id.add continuous_const)) |>.continuousAt
        · exact (mul_pos (by norm_num) (Real.sqrt_pos.mpr hpos)).ne'
      have hsub := intervalIntegral.integral_comp_mul_deriv' hgd hgd_cont hφ_cont
      rw [← hsub]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hwt] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le hwr hu.1
      simp only [Function.comp_apply, φ_int, g_sub, g'_sub]
      have hadd : u ^ 2 - E r + E r = u ^ 2 := by ring
      rw [hadd, Real.sqrt_sq hu_pos.le]
      field_simp [hu_pos.ne']
    have ht_p : t = ∫ s in y0 p..yt p, φ_int (E p) s := hcov p hw0p_pos
    have ht_q : t = ∫ s in y0 q..yt q, φ_int (E q) s := hcov q hw0q_pos
    -- Ordering of endpoints ≥ y_base
    have hyp_ge : y0 p ≤ yt p := by
      rw [hy0_eq p, hyt_eq p]
      have h1 : w0 p ≤ w_sol p t := by rw [← hw_zero p]; exact (hw_mono p).monotone ht
      nlinarith only [h1, hw0p_pos]
    have hyq_ge : y0 q ≤ yt q := by
      rw [hy0_eq q, hyt_eq q]
      have h1 : w0 q ≤ w_sol q t := by rw [← hw_zero q]; exact (hw_mono q).monotone ht
      nlinarith only [h1, hw0q_pos]
    have hint_φq : ∀ a1 b1, y_base ≤ a1 → y_base ≤ b1 →
        IntervalIntegrable (φ_int (E q)) volume a1 b1 := fun a1 b1 ha1 hb1 => by
      refine ContinuousOn.intervalIntegrable fun s hs => ?_
      have hs_ge : y_base ≤ s := (le_min ha1 hb1).trans hs.1
      have hpos : 0 < s + E q := lt_of_lt_of_le hc0_pos (hpos_E s hs_ge).2
      refine (hinvH_cont.continuousAt.div ?_ ?_).continuousWithinAt
      · exact (continuous_const.mul
          (Real.continuous_sqrt.comp (continuous_id.add continuous_const))).continuousAt
      · exact (mul_pos (by norm_num) (Real.sqrt_pos.mpr hpos)).ne'
    have hint_φp : ∀ a1 b1, y_base ≤ a1 → y_base ≤ b1 →
        IntervalIntegrable (φ_int (E p)) volume a1 b1 := fun a1 b1 ha1 hb1 => by
      refine ContinuousOn.intervalIntegrable fun s hs => ?_
      have hs_ge : y_base ≤ s := (le_min ha1 hb1).trans hs.1
      have hpos : 0 < s + E p := lt_of_lt_of_le hc0_pos (hpos_E s hs_ge).1
      refine (hinvH_cont.continuousAt.div ?_ ?_).continuousWithinAt
      · exact (continuous_const.mul
          (Real.continuous_sqrt.comp (continuous_id.add continuous_const))).continuousAt
      · exact (mul_pos (by norm_num) (Real.sqrt_pos.mpr hpos)).ne'
    -- 3-piece splitting identity
    have hsplit : (∫ s in yt p..yt q, φ_int (E q) s) =
        (∫ s in y0 p..y0 q, φ_int (E q) s) +
        (∫ s in y0 p..yt p, (φ_int (E p) s - φ_int (E q) s)) := by
      have ha1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_φq (y0 p) (y0 q) (min_le_left _ _) (min_le_right _ _))
        (hint_φq (y0 q) (yt q) (min_le_right _ _) ((min_le_right _ _).trans hyq_ge))
      have ha2 := intervalIntegral.integral_add_adjacent_intervals
        (hint_φq (y0 p) (yt p) (min_le_left _ _) ((min_le_left _ _).trans hyp_ge))
        (hint_φq (yt p) (yt q) ((min_le_left _ _).trans hyp_ge) ((min_le_right _ _).trans hyq_ge))
      have hsub := intervalIntegral.integral_sub
        (hint_φp (y0 p) (yt p) (min_le_left _ _) ((min_le_left _ _).trans hyp_ge))
        (hint_φq (y0 p) (yt p) (min_le_left _ _) ((min_le_left _ _).trans hyp_ge))
      linarith only [ha1, ha2, hsub, ht_p, ht_q]
    -- Piece 1 bound
    have hp1 : |∫ s in y0 p..y0 q, φ_int (E q) s| ≤
        (Ly / (2 * Hmin * Real.sqrt c0)) * dist q p := by
      have hbd1 : ∀ s ∈ Set.uIoc (y0 p) (y0 q), ‖φ_int (E q) s‖ ≤ (2 * Hmin * Real.sqrt c0)⁻¹ := by
        intro s hs
        have hs_ge : y_base ≤ s := hs.1.le
        have hsq : Real.sqrt c0 ≤ Real.sqrt (s + E q) := Real.sqrt_le_sqrt (hpos_E s hs_ge).2
        have hφ_nn : 0 ≤ φ_int (E q) s :=
          div_nonneg (inv_pos.mpr (lt_of_lt_of_le hHmin_pos (hH_bounds _).1)).le
            (by positivity)
        rw [Real.norm_eq_abs, abs_of_nonneg hφ_nn]
        simp only [φ_int]
        have h1 : invH s / (2 * Real.sqrt (s + E q)) ≤ Hmin⁻¹ / (2 * Real.sqrt c0) :=
          div_le_div₀ (inv_pos.mpr hHmin_pos).le (hinvH_bd s).2
            (mul_pos (by norm_num) (Real.sqrt_pos.mpr hc0_pos)) (by linarith only [hsq])
        have h2 : Hmin⁻¹ / (2 * Real.sqrt c0) = (2 * Hmin * Real.sqrt c0)⁻¹ := by
          field_simp [hHmin_pos.ne', (Real.sqrt_pos.mpr hc0_pos).ne']
        linarith only [h1, h2]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd1
      rw [Real.norm_eq_abs] at h1
      calc |∫ s in y0 p..y0 q, φ_int (E q) s|
          ≤ (2 * Hmin * Real.sqrt c0)⁻¹ * |y0 q - y0 p| := h1
        _ ≤ (2 * Hmin * Real.sqrt c0)⁻¹ * (Ly * dist q p) :=
            mul_le_mul_of_nonneg_left hy0_lip (by positivity)
        _ = (Ly / (2 * Hmin * Real.sqrt c0)) * dist q p := by ring
    -- Piece 2 bound
    have hp2_bd : |∫ s in y0 p..yt p, (φ_int (E p) s - φ_int (E q) s)| ≤
        (LE / (2 * Hmin * Real.sqrt c0)) * dist q p := by
      let Emin : ℝ := min (E p) (E q)
      have hEmin_pos : ∀ s, y_base ≤ s → c0 ≤ s + Emin := fun s hs => by
        rcases le_total (E p) (E q) with h | h
        · simp only [Emin, min_eq_left h]; exact (hpos_E s hs).1
        · simp only [Emin, min_eq_right h]; exact (hpos_E s hs).2
      have hpt : ∀ s ∈ Set.Icc (y0 p) (yt p),
          |φ_int (E p) s - φ_int (E q) s| ≤
            (|E q - E p| / (4 * Hmin)) * (1 / ((s + Emin) * Real.sqrt (s + Emin))) := by
        intro s hs
        have hs_ge : y_base ≤ s := (min_le_left _ _).trans hs.1
        have hA : 0 < s + E p := lt_of_lt_of_le hc0_pos (hpos_E s hs_ge).1
        have hB : 0 < s + E q := lt_of_lt_of_le hc0_pos (hpos_E s hs_ge).2
        have hM : 0 < s + Emin := lt_of_lt_of_le hc0_pos (hEmin_pos s hs_ge)
        have hsA : Real.sqrt (s + Emin) ≤ Real.sqrt (s + E p) :=
          Real.sqrt_le_sqrt (by simp only [Emin]; linarith only [min_le_left (E p) (E q)])
        have hsB : Real.sqrt (s + Emin) ≤ Real.sqrt (s + E q) :=
          Real.sqrt_le_sqrt (by simp only [Emin]; linarith only [min_le_right (E p) (E q)])
        have hsM_pos : 0 < Real.sqrt (s + Emin) := Real.sqrt_pos.mpr hM
        have hsA_pos : 0 < Real.sqrt (s + E p) := Real.sqrt_pos.mpr hA
        have hsB_pos : 0 < Real.sqrt (s + E q) := Real.sqrt_pos.mpr hB
        have hdiff_sqrt : 1 / Real.sqrt (s + E p) - 1 / Real.sqrt (s + E q) =
            (E q - E p) / (Real.sqrt (s + E p) * Real.sqrt (s + E q) *
              (Real.sqrt (s + E p) + Real.sqrt (s + E q))) := by
          have hsqA : Real.sqrt (s + E p) ^ 2 = s + E p := Real.sq_sqrt hA.le
          have hsqB : Real.sqrt (s + E q) ^ 2 = s + E q := Real.sq_sqrt hB.le
          have hsum_pos : 0 < Real.sqrt (s + E p) + Real.sqrt (s + E q) := add_pos hsA_pos hsB_pos
          field_simp [hsA_pos.ne', hsB_pos.ne', hsum_pos.ne']
          linear_combination hsqB - hsqA
        have hdenom_ge : 2 * (s + Emin) * Real.sqrt (s + Emin) ≤
            Real.sqrt (s + E p) * Real.sqrt (s + E q) *
              (Real.sqrt (s + E p) + Real.sqrt (s + E q)) := by
          have hsqM : Real.sqrt (s + Emin) * Real.sqrt (s + Emin) = s + Emin :=
            Real.mul_self_sqrt hM.le
          have h1 : (s + Emin) ≤ Real.sqrt (s + E p) * Real.sqrt (s + E q) := by
            rw [← hsqM]; exact mul_le_mul hsA hsB hsM_pos.le hsA_pos.le
          have h2 : 2 * Real.sqrt (s + Emin) ≤ Real.sqrt (s + E p) + Real.sqrt (s + E q) := by
            linarith only [hsA, hsB]
          have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
          linarith only [h3]
        have hinv_diff : |1 / Real.sqrt (s + E p) - 1 / Real.sqrt (s + E q)| ≤
            |E q - E p| / (2 * (s + Emin) * Real.sqrt (s + Emin)) := by
          rw [hdiff_sqrt, abs_div,
            abs_of_pos (mul_pos (mul_pos hsA_pos hsB_pos) (add_pos hsA_pos hsB_pos))]
          exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos (mul_pos two_pos hM) hsM_pos) hdenom_ge
        have hrew : φ_int (E p) s - φ_int (E q) s =
            (invH s / 2) * (1 / Real.sqrt (s + E p) - 1 / Real.sqrt (s + E q)) := by
          simp only [φ_int]; ring
        rw [hrew, abs_mul, abs_of_pos (div_pos (lt_of_lt_of_le (inv_pos.mpr hHmax_pos) (hinvH_bd s).1) (by norm_num))]
        calc (invH s / 2) * |1 / Real.sqrt (s + E p) - 1 / Real.sqrt (s + E q)|
            ≤ (Hmin⁻¹ / 2) * (|E q - E p| / (2 * (s + Emin) * Real.sqrt (s + Emin))) :=
              mul_le_mul (div_le_div_of_nonneg_right (hinvH_bd s).2 (by norm_num))
                hinv_diff (abs_nonneg _) (by positivity)
          _ = (|E q - E p| / (4 * Hmin)) * (1 / ((s + Emin) * Real.sqrt (s + Emin))) := by
              field_simp [hHmin_pos.ne', hM.ne', hsM_pos.ne']; ring
      have hprim : ∀ s ∈ Set.uIcc (y0 p) (yt p),
          HasDerivAt (fun x => -2 / Real.sqrt (x + Emin))
            (1 / ((s + Emin) * Real.sqrt (s + Emin))) s := fun s hs => by
        rw [Set.uIcc_of_le hyp_ge] at hs
        have hM : 0 < s + Emin := lt_of_lt_of_le hc0_pos (hEmin_pos s ((min_le_left _ _).trans hs.1))
        have hsM : Real.sqrt (s + Emin) ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
        have hsq : HasDerivAt (fun x => Real.sqrt (x + Emin))
            (1 / (2 * Real.sqrt (s + Emin))) s :=
          (((hasDerivAt_id s).add_const Emin).sqrt hM.ne').congr_deriv (by simp)
        refine ((hasDerivAt_const s (-2 : ℝ)).div hsq hsM).congr_deriv ?_
        rw [Real.sq_sqrt hM.le]
        field_simp [hM.ne', hsM]
        ring
      have hcont_rhs : ContinuousOn (fun s => 1 / ((s + Emin) * Real.sqrt (s + Emin)))
          (Set.uIcc (y0 p) (yt p)) := fun s hs => by
        rw [Set.uIcc_of_le hyp_ge] at hs
        have hM : 0 < s + Emin := lt_of_lt_of_le hc0_pos (hEmin_pos s ((min_le_left _ _).trans hs.1))
        refine (continuousAt_const.div ?_ ?_).continuousWithinAt
        · exact ((continuous_id.add continuous_const).mul
            (Real.continuous_sqrt.comp (continuous_id.add continuous_const))).continuousAt
        · exact (mul_pos hM (Real.sqrt_pos.mpr hM)).ne'
      have hint_val : ∫ s in y0 p..yt p, 1 / ((s + Emin) * Real.sqrt (s + Emin)) ≤
          2 / Real.sqrt c0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hcont_rhs.intervalIntegrable]
        have hM1 : c0 ≤ y0 p + Emin := hEmin_pos (y0 p) (min_le_left _ _)
        have hM2 : c0 ≤ yt p + Emin := hEmin_pos (yt p) ((min_le_left _ _).trans hyp_ge)
        have h1 : 2 / Real.sqrt (y0 p + Emin) ≤ 2 / Real.sqrt c0 :=
          div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hc0_pos) (Real.sqrt_le_sqrt hM1)
        have h2 : 0 ≤ 2 / Real.sqrt (yt p + Emin) := by positivity
        simp only [neg_div, sub_neg_eq_add]
        linarith only [h1, h2]
      have habs_le : |∫ s in y0 p..yt p, (φ_int (E p) s - φ_int (E q) s)| ≤
          ∫ s in y0 p..yt p, |φ_int (E p) s - φ_int (E q) s| := by
        simpa [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm
            (f := fun s => φ_int (E p) s - φ_int (E q) s) (μ := volume) hyp_ge
      have hmono : ∫ s in y0 p..yt p, |φ_int (E p) s - φ_int (E q) s| ≤
          (|E q - E p| / (4 * Hmin)) * ∫ s in y0 p..yt p, 1 / ((s + Emin) * Real.sqrt (s + Emin)) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on hyp_ge
          ((hint_φp (y0 p) (yt p) (min_le_left _ _) ((min_le_left _ _).trans hyp_ge)).sub
            (hint_φq (y0 p) (yt p) (min_le_left _ _) ((min_le_left _ _).trans hyp_ge))).abs
          (hcont_rhs.intervalIntegrable.const_mul _) hpt
      calc |∫ s in y0 p..yt p, (φ_int (E p) s - φ_int (E q) s)|
          ≤ (|E q - E p| / (4 * Hmin)) * (2 / Real.sqrt c0) :=
            habs_le.trans (hmono.trans (mul_le_mul_of_nonneg_left hint_val (by positivity)))
        _ ≤ ((LE * dist q p) / (4 * Hmin)) * (2 / Real.sqrt c0) := by
            have h1 : |E q - E p| / (4 * Hmin) ≤ (LE * dist q p) / (4 * Hmin) :=
              div_le_div_of_nonneg_right hE_lip (by positivity)
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (LE / (2 * Hmin * Real.sqrt c0)) * dist q p := by
            field_simp [hHmin_pos.ne', (Real.sqrt_pos.mpr hc0_pos).ne']; ring
    -- Lower bound on LHS |∫_{yt p}^{yt q} φ_int (E q) s ds|
    let Mt : ℝ := max (yt p) (yt q)
    have hMt_bound : Real.sqrt (Mt + E q) ≤ C3 * (1 + t) := by
      have hsq_le : Mt + E q ≤ (C3 * (1 + t)) ^ 2 := by
        have hq_le : yt q + E q ≤ (C3 * (1 + t)) ^ 2 := by
          rw [hyt_eq q]
          have h1 : w_sol q t ≤ Wb + Hmax * t := by linarith only [(hw_lin q t ht).2, hw0q_le]
          have h2 : 0 ≤ w_sol q t := le_trans hw0q_pos.le (by rw [← hw_zero q]; exact (hw_mono q).monotone ht)
          have h3 : Wb + Hmax * t ≤ C3 * (1 + t) := by
            simp only [C3]; nlinarith only [Real.sqrt_nonneg c0, hWb_nn, hHmax_pos, ht]
          have h4 : w_sol q t ^ 2 ≤ (C3 * (1 + t)) ^ 2 := by nlinarith only [h1, h2, h3]
          linarith only [h4]
        have hp_le : yt p + E q ≤ (C3 * (1 + t)) ^ 2 := by
          rw [hyt_eq p]
          have h1 : w_sol p t ≤ Wb + Hmax * t := by linarith only [(hw_lin p t ht).2, hw0p_le]
          have h2 : 0 ≤ w_sol p t := le_trans hw0p_pos.le (by rw [← hw_zero p]; exact (hw_mono p).monotone ht)
          have hEd : E q - E p ≤ c0 := by
            have h1 := (abs_le.mp hE_small).2
            have hsq_nn : 0 ≤ w0 p ^ 2 := sq_nonneg (w0 p)
            simp only [c0]; linarith only [h1, hsq_nn]
          have h3 : w_sol p t ^ 2 + c0 ≤ (Wb + Hmax * t + Real.sqrt c0) ^ 2 := by
            have hsqc : Real.sqrt c0 ^ 2 = c0 := Real.sq_sqrt hc0_pos.le
            nlinarith only [h1, h2, hsqc, Real.sqrt_nonneg c0, hWb_nn, hHmax_pos, ht]
          have h4 : Wb + Hmax * t + Real.sqrt c0 ≤ C3 * (1 + t) := by
            simp only [C3]; nlinarith only [Real.sqrt_nonneg c0, hWb_nn, hHmax_pos, ht]
          have h5 : (Wb + Hmax * t + Real.sqrt c0) ^ 2 ≤ (C3 * (1 + t)) ^ 2 :=
            pow_le_pow_left₀ (add_nonneg (add_nonneg hWb_nn (mul_nonneg hHmax_pos.le ht)) (Real.sqrt_nonneg c0)) h4 2
          linarith only [hEd, h3, h5]
        rcases le_total (yt p) (yt q) with h | h
        · simp only [Mt, max_eq_right h]; exact hq_le
        · simp only [Mt, max_eq_left h]; exact hp_le
      exact (Real.sqrt_le_sqrt hsq_le).trans (by rw [Real.sqrt_sq (mul_nonneg hC3_pos.le (by linarith only [ht]))])
    have hlhs_ge : |yt q - yt p| / (2 * Hmax * C3 * (1 + t)) ≤
        |∫ s in yt p..yt q, φ_int (E q) s| := by
      let L : ℝ := (2 * Hmax * C3 * (1 + t))⁻¹
      have hL_pos : 0 < L :=
        inv_pos.mpr (mul_pos (mul_pos (mul_pos two_pos hHmax_pos) hC3_pos) (by linarith only [ht]))
      have hge_L : ∀ s ∈ Set.uIcc (yt p) (yt q), L ≤ φ_int (E q) s := fun s hs => by
        have hs_ge : y_base ≤ s :=
          (le_min ((min_le_left _ _).trans hyp_ge) ((min_le_right _ _).trans hyq_ge)).trans hs.1
        have hs_le : s ≤ Mt := hs.2
        have hpos : 0 < s + E q := lt_of_lt_of_le hc0_pos (hpos_E s hs_ge).2
        have hsq : Real.sqrt (s + E q) ≤ C3 * (1 + t) :=
          (Real.sqrt_le_sqrt (by linarith only [hs_le])).trans hMt_bound
        simp only [φ_int, L]
        have h1 : Hmax⁻¹ / (2 * (C3 * (1 + t))) ≤ invH s / (2 * Real.sqrt (s + E q)) :=
          div_le_div₀ ((inv_pos.mpr hHmax_pos).le.trans (hinvH_bd s).1) (hinvH_bd s).1
            (mul_pos (by norm_num) (Real.sqrt_pos.mpr hpos)) (by linarith only [hsq])
        have h2 : Hmax⁻¹ / (2 * (C3 * (1 + t))) = (2 * Hmax * C3 * (1 + t))⁻¹ := by
          field_simp [hHmax_pos.ne', hC3_pos.ne', (by linarith only [ht] : (0 : ℝ) < 1 + t).ne']
        linarith only [h1, h2]
      rcases le_total (yt p) (yt q) with hle | hle
      · have hconst : ∫ _ in yt p..yt q, L = L * (yt q - yt p) := by simp [mul_comm]
        have hint : L * (yt q - yt p) ≤ ∫ s in yt p..yt q, φ_int (E q) s := by
          rw [← hconst]
          exact intervalIntegral.integral_mono_on hle intervalIntegrable_const
            (hint_φq (yt p) (yt q) ((min_le_left _ _).trans hyp_ge) ((min_le_right _ _).trans hyq_ge))
            (fun s hs => hge_L s (by rwa [Set.uIcc_of_le hle]))
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        have : (yt q - yt p) / (2 * Hmax * C3 * (1 + t)) = L * (yt q - yt p) := by
          simp only [L]; ring
        rw [this]
        exact hint.trans (le_abs_self _)
      · have hconst : ∫ _ in yt q..yt p, L = L * (yt p - yt q) := by simp [mul_comm]
        have hint : L * (yt p - yt q) ≤ ∫ s in yt q..yt p, φ_int (E q) s := by
          rw [← hconst]
          exact intervalIntegral.integral_mono_on hle intervalIntegrable_const
            (hint_φq (yt q) (yt p) ((min_le_right _ _).trans hyq_ge) ((min_le_left _ _).trans hyp_ge))
            (fun s hs => hge_L s (by rw [Set.uIcc_of_ge hle]; exact hs))
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        have : (yt p - yt q) / (2 * Hmax * C3 * (1 + t)) = L * (yt p - yt q) := by
          simp only [L]; ring
        rw [this, intervalIntegral.integral_symm (yt q) (yt p), abs_neg]
        exact hint.trans (le_abs_self _)
    -- Combine to bound |yt q - yt p|
    have hyt_bd : |yt q - yt p| ≤ Cy * (1 + t) * dist q p := by
      have hrhs : |∫ s in yt p..yt q, φ_int (E q) s| ≤
          (Ly / (2 * Hmin * Real.sqrt c0) + LE / (2 * Hmin * Real.sqrt c0)) * dist q p := by
        rw [hsplit]
        have htri := abs_add_le (∫ s in y0 p..y0 q, φ_int (E q) s)
          (∫ s in y0 p..yt p, (φ_int (E p) s - φ_int (E q) s))
        have hadd_eq : (Ly / (2 * Hmin * Real.sqrt c0) + LE / (2 * Hmin * Real.sqrt c0)) * dist q p =
            (Ly / (2 * Hmin * Real.sqrt c0)) * dist q p +
            (LE / (2 * Hmin * Real.sqrt c0)) * dist q p := by ring
        linarith only [htri, hp1, hp2_bd, hadd_eq]
      have hcomb := hlhs_ge.trans hrhs
      have hden_pos : 0 < 2 * Hmax * C3 * (1 + t) :=
        mul_pos (mul_pos (mul_pos two_pos hHmax_pos) hC3_pos) (by linarith only [ht])
      have hmul := (div_le_iff₀ hden_pos).mp hcomb
      calc |yt q - yt p|
          ≤ (Ly / (2 * Hmin * Real.sqrt c0) + LE / (2 * Hmin * Real.sqrt c0)) * dist q p *
              (2 * Hmax * C3 * (1 + t)) := hmul
        _ = Cy * (1 + t) * dist q p := by simp only [Cy]; ring
    -- Conclude ‖G q t - G p t‖ + |θ q t - θ p t| ≤ K * (1 + t) * dist q p
    have hG_bd : ‖G q t - G p t‖ ≤ (1 / a) * |yt q - yt p| := by
      have h1 : G q t - G p t =
          Complex.exp (-((α : ℂ) * I)) * ((Sfun ρ (σ q t) - Sfun ρ (σ p t) : ℝ) : ℂ) := by
        simp only [G]; push_cast; ring
      rw [h1, norm_mul, norm_exp_neg_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have h2 : Sfun ρ (σ q t) - Sfun ρ (σ p t) = (1 / a) * (yt q - yt p) := by
        simp only [yt]; field_simp [ha.ne']
      rw [h2, abs_mul, abs_of_pos (one_div_pos.mpr ha)]
    have hθ_bd : |θ q t - θ p t| ≤ (1 / (a * rmin)) * |yt q - yt p| := by
      have h1 : θ q t - θ p t = -(σ q t - σ p t) := by simp only [θ]; ring
      rw [h1, abs_neg]
      have h2 : σ q t = Sinv (yt q / a) := by
        simp only [yt, hS_ψ q (w_sol q t), σ, ψ]
        congr 1; field_simp [ha.ne']
      have h3 : σ p t = Sinv (yt p / a) := by
        simp only [yt, hS_ψ p (w_sol p t), σ, ψ]
        congr 1; field_simp [ha.ne']
      rw [h2, h3]
      calc |Sinv (yt q / a) - Sinv (yt p / a)|
          ≤ rmin⁻¹ * |yt q / a - yt p / a| := hSinv_lip _ _
        _ = (1 / (a * rmin)) * |yt q - yt p| := by
            have : yt q / a - yt p / a = (yt q - yt p) / a := by ring
            rw [this, abs_div, abs_of_pos ha]
            field_simp [ha.ne', hrmin.ne']
    calc ‖G q t - G p t‖ + |θ q t - θ p t|
        ≤ (1 / a + 1 / (a * rmin)) * |yt q - yt p| := by
          have : (1 / a + 1 / (a * rmin)) * |yt q - yt p| =
              (1 / a) * |yt q - yt p| + (1 / (a * rmin)) * |yt q - yt p| := by ring
          linarith only [hG_bd, hθ_bd, this]
      _ ≤ (1 / a + 1 / (a * rmin)) * (Cy * (1 + t) * dist q p) :=
          mul_le_mul_of_nonneg_left hyt_bd
            (add_nonneg (one_div_nonneg.mpr ha.le) (one_div_nonneg.mpr (mul_nonneg ha.le hrmin.le)))
      _ = K * (1 + t) * dist q p := by simp only [K]; ring

/-! ### Part 2: Ellipse properties -/

private lemma ellipse_ne_closedBall {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (z : ℂ) (r : ℝ) : ellipse a b ≠ Metric.closedBall z r := by
  intro heq
  have ha : 0 < a := hb.trans hba
  have hp1 : (a : ℂ) ∈ Metric.closedBall z r := by
    rw [← heq]
    simp [ellipse, div_self ha.ne']
  have hp2 : (-(a : ℂ)) ∈ Metric.closedBall z r := by
    rw [← heq]
    simp [ellipse, neg_div, div_self ha.ne']
  simp only [Metric.mem_closedBall, dist_eq_norm] at hp1 hp2
  have ha_le_r : a ≤ r := by
    have htri : ‖(a : ℂ) - (-(a : ℂ))‖ ≤ ‖(a : ℂ) - z‖ + ‖z - (-(a : ℂ))‖ := by
      have h1 : (a : ℂ) - (-(a : ℂ)) = ((a : ℂ) - z) + (z - (-(a : ℂ))) := by ring
      rw [h1]
      exact norm_add_le _ _
    rw [norm_sub_rev z (-(a : ℂ))] at htri
    have h2a : ‖(a : ℂ) - (-(a : ℂ))‖ = 2 * a := by
      have : (a : ℂ) - (-(a : ℂ)) = ((2 * a : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hr_pos : 0 < r := ha.trans_le ha_le_r
  have hq1 : z + (r : ℂ) * I ∈ ellipse a b := by
    rw [heq]
    simp [Metric.mem_closedBall, dist_eq_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
  have hq2 : z - (r : ℂ) * I ∈ ellipse a b := by
    rw [heq]
    simp [Metric.mem_closedBall, dist_eq_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
  simp only [ellipse, Set.mem_setOf_eq, Complex.add_im, Complex.sub_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
    add_zero] at hq1 hq2
  have h1 : ((z.im + r) / b) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (((z + (r : ℂ) * I).re) / a)]
  have h2 : ((z.im - r) / b) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (((z - (r : ℂ) * I).re) / a)]
  have hb1 : z.im + r ≤ b := by
    have : (z.im + r) ^ 2 ≤ b ^ 2 := by
      rw [div_pow, div_le_one (sq_pos_of_pos hb)] at h1; exact h1
    nlinarith
  have hb2 : -(z.im - r) ≤ b := by
    have : (z.im - r) ^ 2 ≤ b ^ 2 := by
      rw [div_pow, div_le_one (sq_pos_of_pos hb)] at h2; exact h2
    nlinarith
  linarith

private lemma ellipse_denom_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (χ : ℝ) :
    0 < (Real.cos χ / a) ^ 2 + (Real.sin χ / b) ^ 2 := by
  have hcs := Real.cos_sq_add_sin_sq χ
  have h1 : (Real.cos χ / a) ^ 2 = Real.cos χ ^ 2 / a ^ 2 := div_pow _ _ 2
  have h2 : (Real.sin χ / b) ^ 2 = Real.sin χ ^ 2 / b ^ 2 := div_pow _ _ 2
  rw [h1, h2]
  have hmax : 0 < max (a ^ 2) (b ^ 2) := lt_max_of_lt_left (sq_pos_of_pos ha)
  have h3 : Real.cos χ ^ 2 / max (a ^ 2) (b ^ 2) ≤ Real.cos χ ^ 2 / a ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos ha) (le_max_left _ _)
  have h4 : Real.sin χ ^ 2 / max (a ^ 2) (b ^ 2) ≤ Real.sin χ ^ 2 / b ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hb) (le_max_right _ _)
  have h5 : 1 / max (a ^ 2) (b ^ 2) =
      Real.cos χ ^ 2 / max (a ^ 2) (b ^ 2) + Real.sin χ ^ 2 / max (a ^ 2) (b ^ 2) := by
    rw [← add_div, hcs]
  have h6 : 0 < 1 / max (a ^ 2) (b ^ 2) := div_pos one_pos hmax
  linarith

private lemma ellipse_eq_polarShape {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    ellipse a b = polarShape (ellipseRadius a b) := by
  have ha : 0 < a := hb.trans hba
  ext z
  simp only [ellipse, polarShape, ellipseRadius, Set.mem_setOf_eq]
  set D : ℝ := (Real.cos (arg z) / a) ^ 2 + (Real.sin (arg z) / b) ^ 2
  have hD : 0 < D := ellipse_denom_pos ha hb (arg z)
  have hsqD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  by_cases hz : z = 0
  · subst hz
    simp only [Complex.zero_re, Complex.zero_im, zero_div, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, zero_le_one, norm_zero, true_iff]
    exact (div_pos one_pos hsqD).le
  · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hre : z.re = ‖z‖ * Real.cos (arg z) := by
      rw [Complex.cos_arg hz]; field_simp [hnorm_pos.ne']
    have him : z.im = ‖z‖ * Real.sin (arg z) := by
      rw [Complex.sin_arg]; field_simp [hnorm_pos.ne']
    have hquad : (z.re / a) ^ 2 + (z.im / b) ^ 2 = ‖z‖ ^ 2 * D := by
      rw [hre, him]; simp only [D]; ring
    rw [hquad]
    constructor
    · intro h
      have h1 : ‖z‖ ^ 2 ≤ (1 / Real.sqrt D) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt hD.le, le_div_iff₀ hD]
        exact h
      nlinarith [norm_nonneg z, div_pos one_pos hsqD]
    · intro h
      have h1 : ‖z‖ ^ 2 ≤ (1 / Real.sqrt D) ^ 2 := by
        nlinarith [norm_nonneg z, div_pos one_pos hsqD]
      rw [div_pow, one_pow, Real.sq_sqrt hD.le, le_div_iff₀ hD] at h1
      exact h1

private lemma admissible_ellipseRadius {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (hflat : a ^ 2 - b ^ 2 ≤ a * b / 2) :
    Admissible (ellipseRadius a b) := by
  have ha : 0 < a := hb.trans hba
  let D : ℝ → ℝ := fun χ => (Real.cos χ / a) ^ 2 + (Real.sin χ / b) ^ 2
  have hD_pos : ∀ χ, 0 < D χ := fun χ => ellipse_denom_pos ha hb χ
  have hD_c1 : ContDiff ℝ 1 D :=
    (((Real.contDiff_cos (n := 1)).div_const a).pow 2).add
      (((Real.contDiff_sin (n := 1)).div_const b).pow 2)
  have hsmooth : ContDiff ℝ 1 (ellipseRadius a b) :=
    contDiff_const.div (hD_c1.sqrt (fun χ => (hD_pos χ).ne'))
      (fun χ => (Real.sqrt_pos.mpr (hD_pos χ)).ne')
  have hperiodic : Function.Periodic (ellipseRadius a b) (2 * Real.pi) := fun χ => by
    simp only [ellipseRadius, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hpos : ∀ χ, 0 < ellipseRadius a b χ := fun χ =>
    div_pos one_pos (Real.sqrt_pos.mpr (hD_pos χ))
  have hcentred : centroid (polarShape (ellipseRadius a b)) = 0 := by
    rw [← ellipse_eq_polarShape hb hba, centroid, setAverage_eq]
    have hpre : (Neg.neg : ℂ → ℂ) ⁻¹' ellipse a b = ellipse a b := by
      ext z
      simp only [Set.mem_preimage, ellipse, Set.mem_setOf_eq, Complex.neg_re, Complex.neg_im,
        neg_div, neg_sq]
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℂ)).setIntegral_preimage_emb
      (Homeomorph.neg ℂ).measurableEmbedding (fun z : ℂ => z) (ellipse a b)
    rw [hpre, integral_neg] at hmp
    have hint0 : ∫ z in ellipse a b, z = 0 := by
      have : (∫ z in ellipse a b, z) + (∫ z in ellipse a b, z) = 0 := by
        calc (∫ z in ellipse a b, z) + (∫ z in ellipse a b, z)
            = -(∫ z in ellipse a b, z) + (∫ z in ellipse a b, z) := by rw [hmp]
          _ = 0 := neg_add_cancel _
      have h2 : (2 : ℂ) * (∫ z in ellipse a b, z) = 0 := by linear_combination this
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [hint0, smul_zero]
  have hslope : ∀ χ, |deriv (ellipseRadius a b) χ| ≤ ellipseRadius a b χ / 4 := fun χ => by
    have hdD : HasDerivAt D (2 * Real.sin χ * Real.cos χ * (1 / b ^ 2 - 1 / a ^ 2)) χ := by
      have h1 : HasDerivAt (fun t => (Real.cos t / a) ^ 2)
          (2 * (Real.cos χ / a) ^ 1 * (-Real.sin χ / a)) χ :=
        ((Real.hasDerivAt_cos χ).div_const a).pow 2
      have h2 : HasDerivAt (fun t => (Real.sin t / b) ^ 2)
          (2 * (Real.sin χ / b) ^ 1 * (Real.cos χ / b)) χ :=
        ((Real.hasDerivAt_sin χ).div_const b).pow 2
      exact (h1.add h2).congr_deriv (by ring)
    have hsqD_pos : 0 < Real.sqrt (D χ) := Real.sqrt_pos.mpr (hD_pos χ)
    have hdsq : HasDerivAt (fun t => Real.sqrt (D t))
        ((2 * Real.sin χ * Real.cos χ * (1 / b ^ 2 - 1 / a ^ 2)) / (2 * Real.sqrt (D χ))) χ :=
      hdD.sqrt (hD_pos χ).ne'
    have hdρ : HasDerivAt (ellipseRadius a b)
        (-((2 * Real.sin χ * Real.cos χ * (1 / b ^ 2 - 1 / a ^ 2)) / (2 * D χ)) *
          ellipseRadius a b χ) χ := by
      refine ((hasDerivAt_const χ (1 : ℝ)).div hdsq hsqD_pos.ne').congr_deriv ?_
      change (0 * Real.sqrt (D χ) -
          1 * (2 * Real.sin χ * Real.cos χ * (1 / b ^ 2 - 1 / a ^ 2) / (2 * Real.sqrt (D χ)))) /
          Real.sqrt (D χ) ^ 2 =
        -(2 * Real.sin χ * Real.cos χ * (1 / b ^ 2 - 1 / a ^ 2) / (2 * D χ)) * (1 / Real.sqrt (D χ))
      rw [Real.sq_sqrt (hD_pos χ).le]
      field_simp [(hD_pos χ).ne', hsqD_pos.ne']
      ring
    rw [hdρ.deriv, abs_mul, abs_neg, abs_of_pos (hpos χ)]
    have hcoeff : |2 * Real.sin χ * Real.cos χ * (1 / b ^ 2 - 1 / a ^ 2) / (2 * D χ)| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos (mul_pos (by norm_num) (hD_pos χ)),
        div_le_iff₀ (mul_pos (by norm_num) (hD_pos χ))]
      have hdiff_pos : 0 ≤ 1 / b ^ 2 - 1 / a ^ 2 := by
        have : 1 / a ^ 2 ≤ 1 / b ^ 2 :=
          div_le_div_of_nonneg_left one_pos.le (sq_pos_of_pos hb) (by nlinarith)
        linarith
      have habs : |2 * Real.sin χ * Real.cos χ * (1 / b ^ 2 - 1 / a ^ 2)| =
          2 * |Real.sin χ| * |Real.cos χ| * ((a ^ 2 - b ^ 2) / (a ^ 2 * b ^ 2)) := by
        have h1 : 1 / b ^ 2 - 1 / a ^ 2 = (a ^ 2 - b ^ 2) / (a ^ 2 * b ^ 2) := by
          field_simp [ha.ne', hb.ne']
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg hdiff_pos, h1]
      rw [habs]
      have hstep1 : 2 * |Real.sin χ| * |Real.cos χ| * ((a ^ 2 - b ^ 2) / (a ^ 2 * b ^ 2)) ≤
          |Real.sin χ| * |Real.cos χ| / (a * b) := by
        have h1 : (a ^ 2 - b ^ 2) / (a ^ 2 * b ^ 2) ≤ (a * b / 2) / (a ^ 2 * b ^ 2) :=
          div_le_div_of_nonneg_right hflat (by positivity)
        have h2 : 2 * |Real.sin χ| * |Real.cos χ| * ((a * b / 2) / (a ^ 2 * b ^ 2)) =
            |Real.sin χ| * |Real.cos χ| / (a * b) := by
          field_simp [ha.ne', hb.ne']
        calc 2 * |Real.sin χ| * |Real.cos χ| * ((a ^ 2 - b ^ 2) / (a ^ 2 * b ^ 2))
            ≤ 2 * |Real.sin χ| * |Real.cos χ| * ((a * b / 2) / (a ^ 2 * b ^ 2)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = _ := h2
      have hamgm : 2 * (|Real.cos χ| / a) * (|Real.sin χ| / b) ≤ D χ := by
        have hsq : 0 ≤ (|Real.cos χ| / a - |Real.sin χ| / b) ^ 2 := sq_nonneg _
        have hc2 : (|Real.cos χ| / a) ^ 2 = (Real.cos χ / a) ^ 2 := by
          rw [div_pow, div_pow, sq_abs]
        have hs2 : (|Real.sin χ| / b) ^ 2 = (Real.sin χ / b) ^ 2 := by
          rw [div_pow, div_pow, sq_abs]
        simp only [D]
        nlinarith
      have hstep2 : |Real.sin χ| * |Real.cos χ| / (a * b) =
          (|Real.cos χ| / a) * (|Real.sin χ| / b) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff (hpos χ).le
    linarith
  exact ⟨hsmooth, hperiodic, hpos, hslope, hcentred⟩

end OMA_mo_478233_Aux

theorem OMA.solution : type_of% @OMA.S_mo_478233.main := by
  constructor
  · intro ρ hρ g α hg hα0 hα1
    exact OMA_mo_478233_Aux.rollsDown_polarShape hρ hg hα0 hα1
  · intro a b hb hba hflat
    have hadm := OMA_mo_478233_Aux.admissible_ellipseRadius hb hba hflat
    have heq := OMA_mo_478233_Aux.ellipse_eq_polarShape hb hba
    refine ⟨fun z r => OMA_mo_478233_Aux.ellipse_ne_closedBall hb hba z r, hadm, heq, ?_⟩
    intro g α hg hα0 hα1
    rw [heq]
    exact OMA_mo_478233_Aux.rollsDown_polarShape hadm hg hα0 hα1
