import OMAStatements.S_mo_403352
import Mathlib
open MeasureTheory Filter Topology in
theorem OMA.mo403352_bound (d : ℕ) (c u : ℝ) (hc : 0 ≤ c) (hcd : c < d) (hu : 0 ≤ u) :
    (max 0 (1 - u / d)) ^ (((d:ℝ) - c) / 2) ≤ Real.exp (c / 2) * Real.exp (-u / 2) := by
  have hd : (0:ℝ) < d := lt_of_le_of_lt hc hcd
  have he : 0 < ((d:ℝ) - c) / 2 := by linarith
  rcases le_or_gt (d:ℝ) u with h | h
  · have : max 0 (1 - u / d) = 0 := by
      apply max_eq_left
      rw [sub_nonpos, le_div_iff₀ hd]; linarith
    rw [this, Real.zero_rpow he.ne']
    positivity
  · have hpos : 0 < 1 - u / d := by rw [sub_pos, div_lt_one hd]; exact h
    rw [max_eq_right hpos.le, Real.rpow_def_of_pos hpos, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hl : Real.log (1 - u / d) ≤ -(u / d) := by
      have := Real.log_le_sub_one_of_pos hpos; linarith
    have h1 : Real.log (1 - u / d) * (((d:ℝ) - c) / 2) ≤ -(u / d) * (((d:ℝ) - c) / 2) :=
      mul_le_mul_of_nonneg_right hl he.le
    have h2 : -(u / d) * (((d:ℝ) - c) / 2) = -u / 2 + c * (u / d) / 2 := by
      field_simp; ring
    have h3 : c * (u / d) ≤ c := by
      have : u / d ≤ 1 := by rw [div_le_one hd]; exact h.le
      nlinarith [div_nonneg hu hd.le]
    linarith

open MeasureTheory Filter Topology in
theorem OMA.mo403352_lim (c u : ℝ) :
    Tendsto (fun d : ℕ => (max 0 (1 - u / d)) ^ (((d:ℝ) - c) / 2)) atTop
      (𝓝 (Real.exp (-u / 2))) := by
  have t1 : Tendsto (fun d : ℕ => ((1 + (-u) / (d:ℝ)) ^ (d:ℝ)) ^ (1/2:ℝ)) atTop
      (𝓝 (Real.exp (-u) ^ (1/2:ℝ))) :=
    ((Real.tendsto_one_add_div_rpow_exp (-u)).comp tendsto_natCast_atTop_atTop).rpow_const
      (Or.inl (Real.exp_pos _).ne')
  have t0 : Tendsto (fun d : ℕ => 1 + (-u) / (d:ℝ)) atTop (𝓝 1) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (-u)).const_add 1
    simpa using this
  have t2 : Tendsto (fun d : ℕ => (1 + (-u) / (d:ℝ)) ^ (-c/2)) atTop (𝓝 ((1:ℝ) ^ (-c/2))) :=
    t0.rpow_const (Or.inl one_ne_zero)
  have t3 := t1.mul t2
  rw [Real.one_rpow, mul_one, ← Real.exp_mul] at t3
  have e1 : -u * (1/2) = -u / 2 := by ring
  rw [e1] at t3
  apply t3.congr'
  have ev : ∀ᶠ d : ℕ in atTop, |u| < d := by
    obtain ⟨n, hn⟩ := exists_nat_gt |u|
    exact eventually_atTop.2 ⟨n, fun m hm => lt_of_lt_of_le hn (by exact_mod_cast hm)⟩
  filter_upwards [ev] with d hd
  have hd0 : (0:ℝ) < d := lt_of_le_of_lt (abs_nonneg u) hd
  have hpos : 0 < 1 + (-u) / (d:ℝ) := by
    have : u / d < 1 := by rw [div_lt_one hd0]; exact lt_of_le_of_lt (le_abs_self u) hd
    rw [neg_div]; linarith
  have hb : max 0 (1 - u / d) = 1 + (-u) / (d:ℝ) := by
    rw [max_eq_right (by rw [neg_div] at hpos; linarith)]; ring
  show _ = _
  rw [hb, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
  congr 1; ring

open MeasureTheory Filter Topology in
theorem OMA.mo403352_dct (F : ℕ → ℝ × ℝ → ℝ) (f1 g1 f2 g2 : ℝ → ℝ) (C : ℝ)
    (hmeas : ∀ d, AEStronglyMeasurable (F d) volume)
    (hf1 : Integrable f1) (hg1 : Integrable g1)
    (hb : ∀ᶠ d in atTop, ∀ p : ℝ × ℝ, ‖F d p‖ ≤ C * (f1 p.1 * g1 p.2))
    (hl : ∀ p : ℝ × ℝ, Tendsto (fun d => F d p) atTop (𝓝 (f2 p.1 * g2 p.2))) :
    Tendsto (fun d => ∫ p, F d p) atTop (𝓝 ((∫ x, f2 x) * (∫ y, g2 y))) := by
  rw [← integral_prod_mul]
  exact tendsto_integral_filter_of_dominated_convergence (fun p => C * (f1 p.1 * g1 p.2))
    (Eventually.of_forall hmeas) (hb.mono fun d hd => Eventually.of_forall hd)
    ((hf1.mul_prod hg1).const_mul C) (Eventually.of_forall hl)

theorem OMA.mo403352_gd (x : ℝ) : OMA.S_mo_403352.gaussianDensity x =
    Real.exp (-x^2/2) / Real.sqrt (2 * Real.pi) := rfl

theorem OMA.mo403352_gd2 (x y : ℝ) :
    OMA.S_mo_403352.gaussianDensity x * OMA.S_mo_403352.gaussianDensity y =
    1 / (2 * Real.pi) * Real.exp (-(x^2 + y^2)/2) := by
  rw [OMA.mo403352_gd, OMA.mo403352_gd]
  have h1 : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have h2 : Real.exp (-(x^2 + y^2)/2) = Real.exp (-x^2/2) * Real.exp (-y^2/2) := by
    rw [← Real.exp_add]; ring_nf
  rw [h2, div_mul_div_comm, h1]; ring

theorem OMA.mo403352_gint : MeasureTheory.Integrable (fun x : ℝ => Real.exp (-x^2/2)) := by
  have := integrable_exp_neg_mul_sq (b := 1/2) (by norm_num)
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only; ring_nf

theorem OMA.mo403352_g2int : MeasureTheory.Integrable (fun x : ℝ => x^2 * Real.exp (-x^2/2)) := by
  have := integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (s := 2) (by norm_num) (by norm_num)
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]; ring_nf

theorem OMA.mo403352_int (h : ℝ → ℝ) (hh : Measurable h)
    (hi : MeasureTheory.Integrable (fun x => h x ^ 2 * OMA.S_mo_403352.gaussianDensity x)) :
    MeasureTheory.Integrable (fun x => h x ^ 2 * Real.exp (-x^2/2)) ∧
    MeasureTheory.Integrable (fun x => |h x| * Real.exp (-x^2/2)) ∧
    MeasureTheory.Integrable (fun x => |x * h x| * Real.exp (-x^2/2)) := by
  have h0 : MeasureTheory.Integrable (fun x => h x ^ 2 * Real.exp (-x^2/2)) := by
    have := hi.const_mul (Real.sqrt (2 * Real.pi))
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [OMA.mo403352_gd]
    have : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    field_simp
  refine ⟨h0, ?_, ?_⟩
  · refine (h0.add OMA.mo403352_gint).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)]
    have e := Real.exp_pos (-x^2/2)
    have : |h x| ≤ h x ^ 2 + 1 := by nlinarith [abs_nonneg (h x), sq_abs (h x)]
    simp only [Pi.add_apply]
    nlinarith
  · refine (h0.add OMA.mo403352_g2int).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)]
    have e := Real.exp_pos (-x^2/2)
    have : |x * h x| ≤ h x ^ 2 + x ^ 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg (h x), sq_abs (h x), abs_nonneg x, sq_abs x]
    simp only [Pi.add_apply]
    nlinarith

theorem OMA.mo403352_k0 (d : ℕ) (x y : ℝ) : OMA.S_mo_403352.kernel d 0 x y =
    ((d:ℝ) - 2) / (2 * Real.pi * d) * (max 0 (1 - (x^2 + y^2) / d)) ^ (((d:ℝ) - 4) / 2) := by
  simp [OMA.S_mo_403352.kernel]

open Filter Topology in
theorem OMA.mo403352_coef (a : ℝ) :
    Tendsto (fun d : ℕ => ((d:ℝ) - a) / d) atTop (𝓝 1) := by
  have := (tendsto_const_div_atTop_nhds_zero_nat a).const_sub 1
  rw [sub_zero] at this
  apply this.congr'
  filter_upwards [eventually_gt_atTop 0] with d hd
  have : (d:ℝ) ≠ 0 := by positivity
  field_simp

theorem OMA.mo403352_c0 (d : ℕ) (hd : 2 ≤ d) :
    |((d:ℝ) - 2) / (2 * Real.pi * d)| ≤ 1 := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp := Real.pi_gt_three
  rw [abs_of_nonneg (div_nonneg (by linarith) (by positivity)), div_le_one (by positivity)]
  nlinarith

open MeasureTheory Filter Topology in
theorem OMA.mo403352_claim2 (h : ℝ → ℝ) (hh : Measurable h)
    (hi : Integrable (fun x => h x ^ 2 * OMA.S_mo_403352.gaussianDensity x)) :
    Tendsto (fun d : ℕ => OMA.S_mo_403352.correlation d h 0) atTop
      (𝓝 ((∫ x : ℝ, h x * OMA.S_mo_403352.gaussianDensity x)^2)) := by
  obtain ⟨_, i1, _⟩ := OMA.mo403352_int h hh hi
  have hc : ∀ d : ℕ, OMA.S_mo_403352.correlation d h 0 =
      ∫ p : ℝ × ℝ, h p.1 * h p.2 * OMA.S_mo_403352.kernel d 0 p.1 p.2 := by
    intro d; simp [OMA.S_mo_403352.correlation, OMA.S_mo_403352.spherical]
  simp only [hc, sq]
  apply OMA.mo403352_dct _ (fun x => |h x| * Real.exp (-x^2/2)) (fun x => |h x| * Real.exp (-x^2/2))
    _ _ (Real.exp (4/2))
  · intro d
    apply Measurable.aestronglyMeasurable
    simp only [OMA.S_mo_403352.kernel]
    fun_prop
  · exact i1
  · exact i1
  · filter_upwards [eventually_ge_atTop 5] with d hd p
    rw [OMA.mo403352_k0, Real.norm_eq_abs]
    have hd' : (4:ℝ) < d := by exact_mod_cast hd
    have hb := OMA.mo403352_bound d 4 (p.1^2 + p.2^2) (by norm_num) hd' (by positivity)
    have hc := OMA.mo403352_c0 d (by omega)
    have hM : 0 ≤ (max 0 (1 - (p.1^2 + p.2^2) / d)) ^ (((d:ℝ) - 4) / 2) :=
      Real.rpow_nonneg (le_max_left _ _) _
    have hE : Real.exp (-(p.1^2 + p.2^2)/2) = Real.exp (-p.1^2/2) * Real.exp (-p.2^2/2) := by
      rw [← Real.exp_add]; ring_nf
    rw [hE] at hb
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hM]
    have := mul_le_mul hc hb hM zero_le_one
    have hpos : 0 ≤ |h p.1| * |h p.2| := by positivity
    calc |h p.1| * |h p.2| * (|((d:ℝ) - 2) / (2 * Real.pi * d)| *
          (max 0 (1 - (p.1^2 + p.2^2) / d)) ^ (((d:ℝ) - 4) / 2))
        ≤ |h p.1| * |h p.2| * (1 * (Real.exp (4/2) * (Real.exp (-p.1^2/2) * Real.exp (-p.2^2/2)))) :=
          mul_le_mul_of_nonneg_left this hpos
      _ = _ := by ring
  · intro p
    have e1 : h p.1 * OMA.S_mo_403352.gaussianDensity p.1 * (h p.2 * OMA.S_mo_403352.gaussianDensity p.2)
        = h p.1 * h p.2 * (1 / (2 * Real.pi) * Real.exp (-(p.1^2 + p.2^2)/2)) := by
      rw [← OMA.mo403352_gd2]; ring
    rw [e1]
    simp only [OMA.mo403352_k0]
    apply Tendsto.const_mul
    have t1 : Tendsto (fun d : ℕ => ((d:ℝ) - 2) / (2 * Real.pi * d)) atTop (𝓝 (1 / (2 * Real.pi))) := by
      have := (OMA.mo403352_coef 2).div_const (2 * Real.pi)
      refine this.congr' (Eventually.of_forall fun d => ?_)
      simp only; rw [div_div, mul_comm (d:ℝ)]
    have t2 := OMA.mo403352_lim 4 (p.1^2 + p.2^2)
    exact t1.mul t2

theorem OMA.mo403352_gdint : ∫ x : ℝ, OMA.S_mo_403352.gaussianDensity x = 1 := by
  simp only [OMA.mo403352_gd]
  rw [MeasureTheory.integral_div]
  have := integral_gaussian (1/2)
  have e : (fun x : ℝ => Real.exp (-x^2/2)) = fun x => Real.exp (-(1/2) * x^2) := by
    funext x; ring_nf
  rw [e, this]
  have : Real.pi / (1/2) = 2 * Real.pi := by ring
  rw [this, div_self (by positivity)]

open MeasureTheory Filter Topology in
theorem OMA.mo403352_claim4 (h : ℝ → ℝ) (hh : Measurable h)
    (hi : Integrable (fun x => h x ^ 2 * OMA.S_mo_403352.gaussianDensity x)) :
    Tendsto (fun d : ℕ => OMA.S_mo_403352.correlation d h 1) atTop
      (𝓝 (∫ x : ℝ, h x ^ 2 * OMA.S_mo_403352.gaussianDensity x)) := by
  obtain ⟨i0, _, _⟩ := OMA.mo403352_int h hh hi
  have hc : ∀ d : ℕ, OMA.S_mo_403352.correlation d h 1 =
      ∫ p : ℝ × ℝ, h p.1 ^ 2 * OMA.S_mo_403352.kernel d 0 p.1 p.2 := by
    intro d; simp [OMA.S_mo_403352.correlation, OMA.S_mo_403352.sphericalDiagonal]
  simp only [hc]
  have e : (∫ x : ℝ, h x ^ 2 * OMA.S_mo_403352.gaussianDensity x) =
      (∫ x : ℝ, h x ^ 2 * OMA.S_mo_403352.gaussianDensity x) *
        ∫ y : ℝ, OMA.S_mo_403352.gaussianDensity y := by
    rw [OMA.mo403352_gdint, mul_one]
  rw [e]
  apply OMA.mo403352_dct _ (fun x => h x ^ 2 * Real.exp (-x^2/2)) (fun x => Real.exp (-x^2/2))
    _ _ (Real.exp (4/2))
  · intro d
    apply Measurable.aestronglyMeasurable
    simp only [OMA.S_mo_403352.kernel]
    fun_prop
  · exact i0
  · exact OMA.mo403352_gint
  · filter_upwards [eventually_ge_atTop 5] with d hd p
    rw [OMA.mo403352_k0, Real.norm_eq_abs]
    have hd' : (4:ℝ) < d := by exact_mod_cast hd
    have hb := OMA.mo403352_bound d 4 (p.1^2 + p.2^2) (by norm_num) hd' (by positivity)
    have hc := OMA.mo403352_c0 d (by omega)
    have hM : 0 ≤ (max 0 (1 - (p.1^2 + p.2^2) / d)) ^ (((d:ℝ) - 4) / 2) :=
      Real.rpow_nonneg (le_max_left _ _) _
    have hE : Real.exp (-(p.1^2 + p.2^2)/2) = Real.exp (-p.1^2/2) * Real.exp (-p.2^2/2) := by
      rw [← Real.exp_add]; ring_nf
    rw [hE] at hb
    rw [abs_mul, abs_mul, abs_of_nonneg hM, abs_of_nonneg (sq_nonneg _)]
    have := mul_le_mul hc hb hM zero_le_one
    have hpos : 0 ≤ h p.1 ^ 2 := by positivity
    calc h p.1 ^ 2 * (|((d:ℝ) - 2) / (2 * Real.pi * d)| *
          (max 0 (1 - (p.1^2 + p.2^2) / d)) ^ (((d:ℝ) - 4) / 2))
        ≤ h p.1 ^ 2 * (1 * (Real.exp (4/2) * (Real.exp (-p.1^2/2) * Real.exp (-p.2^2/2)))) :=
          mul_le_mul_of_nonneg_left this hpos
      _ = _ := by ring
  · intro p
    have e1 : h p.1 ^ 2 * OMA.S_mo_403352.gaussianDensity p.1 * OMA.S_mo_403352.gaussianDensity p.2
        = h p.1 ^ 2 * (1 / (2 * Real.pi) * Real.exp (-(p.1^2 + p.2^2)/2)) := by
      rw [← OMA.mo403352_gd2]; ring
    rw [e1]
    simp only [OMA.mo403352_k0]
    apply Tendsto.const_mul
    have t1 : Tendsto (fun d : ℕ => ((d:ℝ) - 2) / (2 * Real.pi * d)) atTop (𝓝 (1 / (2 * Real.pi))) := by
      have := (OMA.mo403352_coef 2).div_const (2 * Real.pi)
      refine this.congr' (Eventually.of_forall fun d => ?_)
      simp only; rw [div_div, mul_comm (d:ℝ)]
    have t2 := OMA.mo403352_lim 4 (p.1^2 + p.2^2)
    exact t1.mul t2

theorem OMA.mo403352_w (d : ℕ) (c u : ℝ) (hc0 : 0 ≤ c) (hc : c < d) :
    OMA.S_mo_403352.weight d c u = (max 0 (1 - u / d)) ^ (((d:ℝ) - c) / 2) := by
  simp only [OMA.S_mo_403352.weight]
  have he : 0 < ((d:ℝ) - c) / 2 := by linarith
  have hd : (0:ℝ) < d := by linarith
  split_ifs with h
  · rw [max_eq_right]; rw [sub_nonneg, div_le_one hd]; exact h.le
  · rw [max_eq_left, Real.zero_rpow he.ne']
    push_neg at h
    rw [sub_nonpos, le_div_iff₀ hd]; linarith

open MeasureTheory Filter Topology in
theorem OMA.mo403352_claim3 (h : ℝ → ℝ) (hh : Measurable h)
    (hi : Integrable (fun x => h x ^ 2 * OMA.S_mo_403352.gaussianDensity x)) :
    Tendsto (fun d : ℕ => ∫ p : ℝ×ℝ, h p.1 * h p.2 * (((d:ℝ)-2)/(2*Real.pi*(d:ℝ)) *
        (((d:ℝ)-4)/(d:ℝ)) * p.1 * p.2 * OMA.S_mo_403352.weight d 6 (p.1^2+p.2^2))) atTop
      (𝓝 ((∫ x : ℝ, x * h x * OMA.S_mo_403352.gaussianDensity x)^2)) := by
  obtain ⟨_, _, i2⟩ := OMA.mo403352_int h hh hi
  rw [sq]
  apply OMA.mo403352_dct _ (fun x => |x * h x| * Real.exp (-x^2/2))
    (fun x => |x * h x| * Real.exp (-x^2/2)) _ _ (Real.exp (6/2))
  · intro d
    apply Measurable.aestronglyMeasurable
    simp only [OMA.S_mo_403352.weight]
    apply Measurable.mul (by fun_prop)
    apply Measurable.mul (by fun_prop)
    refine Measurable.ite ?_ (by fun_prop) measurable_const
    exact measurableSet_lt (by fun_prop) measurable_const
  · exact i2
  · exact i2
  · filter_upwards [eventually_ge_atTop 7] with d hd p
    have hd' : (6:ℝ) < d := by exact_mod_cast hd
    rw [OMA.mo403352_w d 6 _ (by norm_num) hd', Real.norm_eq_abs]
    have hb := OMA.mo403352_bound d 6 (p.1^2 + p.2^2) (by norm_num) hd' (by positivity)
    have hc := OMA.mo403352_c0 d (by omega)
    have hc2 : |((d:ℝ) - 4) / d| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (by linarith) (by positivity)), div_le_one (by linarith)]
      linarith
    have hM : 0 ≤ (max 0 (1 - (p.1^2 + p.2^2) / d)) ^ (((d:ℝ) - 6) / 2) :=
      Real.rpow_nonneg (le_max_left _ _) _
    have hE : Real.exp (-(p.1^2 + p.2^2)/2) = Real.exp (-p.1^2/2) * Real.exp (-p.2^2/2) := by
      rw [← Real.exp_add]; ring_nf
    rw [hE] at hb
    have e2 : h p.1 * h p.2 * (((d:ℝ) - 2) / (2 * Real.pi * d) * (((d:ℝ) - 4) / d) * p.1 * p.2 *
        (max 0 (1 - (p.1^2 + p.2^2) / d)) ^ (((d:ℝ) - 6) / 2)) =
        (p.1 * h p.1) * (p.2 * h p.2) * ((((d:ℝ) - 2) / (2 * Real.pi * d) * (((d:ℝ) - 4) / d)) *
        (max 0 (1 - (p.1^2 + p.2^2) / d)) ^ (((d:ℝ) - 6) / 2)) := by ring
    rw [e2]
    simp only [abs_mul, abs_of_nonneg hM]
    have h12 : |((d:ℝ) - 2) / (2 * Real.pi * d)| * |((d:ℝ) - 4) / d| ≤ 1 :=
      by nlinarith [abs_nonneg (((d:ℝ) - 2) / (2 * Real.pi * d)), abs_nonneg (((d:ℝ) - 4) / d)]
    have := mul_le_mul h12 hb hM zero_le_one
    have hpos : 0 ≤ |p.1| * |h p.1| * (|p.2| * |h p.2|) := by positivity
    calc _ ≤ |p.1| * |h p.1| * (|p.2| * |h p.2|) * (1 * (Real.exp (6/2) * (Real.exp (-p.1^2/2) * Real.exp (-p.2^2/2)))) :=
          mul_le_mul_of_nonneg_left this hpos
      _ = _ := by ring
  · intro p
    have e1 : p.1 * h p.1 * OMA.S_mo_403352.gaussianDensity p.1 * (p.2 * h p.2 * OMA.S_mo_403352.gaussianDensity p.2)
        = h p.1 * h p.2 * (1 / (2 * Real.pi) * 1 * p.1 * p.2 * Real.exp (-(p.1^2 + p.2^2)/2)) := by
      rw [show (1 / (2 * Real.pi) * 1 * p.1 * p.2 * Real.exp (-(p.1^2 + p.2^2)/2)) =
        p.1 * p.2 * (1 / (2 * Real.pi) * Real.exp (-(p.1^2 + p.2^2)/2)) by ring, ← OMA.mo403352_gd2]
      ring
    rw [e1]
    apply Tendsto.const_mul
    have t1 : Tendsto (fun d : ℕ => ((d:ℝ) - 2) / (2 * Real.pi * d)) atTop (𝓝 (1 / (2 * Real.pi))) := by
      have := (OMA.mo403352_coef 2).div_const (2 * Real.pi)
      refine this.congr' (Eventually.of_forall fun d => ?_)
      simp only; rw [div_div, mul_comm (d:ℝ)]
    have t2 := OMA.mo403352_lim 6 (p.1^2 + p.2^2)
    have t3 := (((t1.mul (OMA.mo403352_coef 4)).mul_const p.1).mul_const p.2).mul t2
    apply t3.congr'
    filter_upwards [eventually_ge_atTop 7] with d hd
    have hd' : (6:ℝ) < d := by exact_mod_cast hd
    rw [OMA.mo403352_w d 6 _ (by norm_num) hd']

open Filter Topology in
theorem OMA.mo403352_G (a : ℝ) (ha : 2 ≤ a) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (max 0 t) ^ a) (a * (max 0 t) ^ (a - 1)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have e : (fun t : ℝ => (max 0 t) ^ a) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [eventually_lt_nhds ht] with s hs
      rw [max_eq_left hs.le, Real.zero_rpow (by linarith)]
    rw [max_eq_left ht.le, Real.zero_rpow (by linarith), mul_zero]
    exact (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq e
  · rw [max_self, Real.zero_rpow (by linarith), mul_zero, hasDerivAt_iff_isLittleO]
    simp only [max_self, Real.zero_rpow (show a ≠ 0 by linarith), sub_zero, smul_zero]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun s : ℝ => s ^ 2) ?_
      (Asymptotics.isLittleO_pow_id (by norm_num))
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) one_pos] with s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    have h0 : 0 ≤ max 0 s := le_max_left _ _
    have h1 : max 0 s ≤ 1 := max_le zero_le_one (le_trans (le_abs_self s) hs.le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg h0 _)]
    calc (max 0 s) ^ a ≤ (max 0 s) ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_ge' h0 h1 (by norm_num) ha
      _ = (max 0 s) ^ (2:ℕ) := by rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      _ ≤ |s ^ 2| := by
        rw [abs_of_nonneg (sq_nonneg s), ← sq_abs s]
        apply pow_le_pow_left₀ h0
        exact max_le (abs_nonneg s) (le_abs_self s)
  · have e : (fun t : ℝ => (max 0 t) ^ a) =ᶠ[𝓝 t] fun s => s ^ a := by
      filter_upwards [eventually_gt_nhds ht] with s hs
      rw [max_eq_right hs.le]
    rw [max_eq_right ht.le]
    exact (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).congr_of_eventuallyEq e

noncomputable def OMA.mo403352_KD (d : ℕ) (q x y : ℝ) : ℝ :=
  ((d:ℝ) - 2) * q / (2 * Real.pi * d * Real.sqrt (1 - q^2) ^ 3) *
      (max 0 (1 - (x^2 - 2*q*x*y + y^2) / ((d:ℝ) * (1 - q^2)))) ^ (((d:ℝ) - 4) / 2) +
    ((d:ℝ) - 2) / (2 * Real.pi * d * Real.sqrt (1 - q^2)) *
      ((((d:ℝ) - 4) / 2) * (max 0 (1 - (x^2 - 2*q*x*y + y^2) / ((d:ℝ) * (1 - q^2)))) ^ (((d:ℝ) - 4) / 2 - 1) *
        ((2 * x * y * ((d:ℝ) * (1 - q^2)) - 2 * d * q * (x^2 - 2*q*x*y + y^2)) / ((d:ℝ) * (1 - q^2))^2))

theorem OMA.mo403352_kd (d : ℕ) (hd : 8 ≤ d) (q x y : ℝ) (hq : |q| < 1) :
    HasDerivAt (fun q => OMA.S_mo_403352.kernel d q x y) (OMA.mo403352_KD d q x y) q := by
  have hd' : (8:ℝ) ≤ d := by exact_mod_cast hd
  have hq2 : 0 < 1 - q^2 := by
    have : q^2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg q]
    linarith
  have hs : 0 < Real.sqrt (1 - q^2) := Real.sqrt_pos.2 hq2
  have hss : Real.sqrt (1 - q^2) ^ 2 = 1 - q^2 := Real.sq_sqrt hq2.le
  have h1 : HasDerivAt (fun q : ℝ => 1 - q^2) (-(2*q)) q := by
    refine ((hasDerivAt_pow 2 q).const_sub 1).congr_deriv ?_; push_cast; ring
  have h2 := (h1.sqrt hq2.ne').const_mul (2 * Real.pi * (d:ℝ))
  have hA := (hasDerivAt_const q ((d:ℝ) - 2)).div h2 (by positivity)
  have hN : HasDerivAt (fun q : ℝ => x^2 - 2*q*x*y + y^2) (-(2*x*y)) q := by
    have := ((((hasDerivAt_id q).const_mul (2:ℝ)).mul_const x).mul_const y).const_sub (x^2)
    exact (this.add_const (y^2)).congr_deriv (by ring)
  have hDn : HasDerivAt (fun q : ℝ => (d:ℝ) * (1 - q^2)) ((d:ℝ) * (-(2*q))) q := h1.const_mul _
  have hf := (hasDerivAt_const q (1:ℝ)).sub (hN.div hDn (by positivity))
  have hG := (OMA.mo403352_G (((d:ℝ) - 4) / 2) (by linarith) _).comp q hf
  have := hA.mul hG
  refine HasDerivAt.congr_deriv (f := fun q => OMA.S_mo_403352.kernel d q x y) this ?_
  unfold OMA.mo403352_KD
  simp only [Function.comp, Pi.div_apply, Pi.sub_apply, Pi.mul_apply]
  have hs3 : Real.sqrt (1 - q^2) ^ 3 = Real.sqrt (1 - q^2) * (1 - q^2) := by
    rw [pow_succ, hss]; ring
  rw [hs3]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hd0 : (0:ℝ) < d := by linarith
  generalize (max 0 (1 - (x^2 - 2*q*x*y + y^2) / ((d:ℝ) * (1 - q^2)))) ^ (((d:ℝ) - 4) / 2) = M1
  generalize (max 0 (1 - (x^2 - 2*q*x*y + y^2) / ((d:ℝ) * (1 - q^2)))) ^ (((d:ℝ) - 4) / 2 - 1) = M2
  have hsne : Real.sqrt (1 - q^2) ≠ 0 := hs.ne'
  have hq2' : 1 - q^2 ≠ 0 := hq2.ne'
  field_simp
  rw [hss]
  ring

theorem OMA.mo403352_xy (x y : ℝ) : |2 * x * y| ≤ x^2 + y^2 := by
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]

theorem OMA.mo403352_kdb (d : ℕ) (hd : 8 ≤ d) (q x y : ℝ) (hq : |q| < 1/2) :
    |OMA.mo403352_KD d q x y| ≤
      (1 + 3 * d) * Real.exp d * (Real.exp (-x^2/2) * Real.exp (-y^2/2)) := by
  have hd' : (8:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  have hpi := Real.pi_gt_three
  have hqa : -(1/2) < q ∧ q < 1/2 := abs_lt.1 hq
  have hq2 : 3/4 ≤ 1 - q^2 := by nlinarith
  have hs2 : Real.sqrt (1 - q^2) ^ 2 = 1 - q^2 := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ Real.sqrt (1 - q^2) := Real.sqrt_nonneg _
  have hs : 3/4 ≤ Real.sqrt (1 - q^2) := by nlinarith
  set s := Real.sqrt (1 - q^2) with hsdef
  set N := x^2 - 2*q*x*y + y^2 with hN
  set Dn := (d:ℝ) * (1 - q^2) with hDn
  have hDn1 : 3 * d / 4 ≤ Dn := by rw [hDn]; nlinarith
  have hDn2 : Dn ≤ d := by rw [hDn]; nlinarith
  have hNr : (x^2 + y^2) / 2 ≤ N := by
    rw [hN]
    rcases le_total 0 q with h0 | h0
    · nlinarith [sq_nonneg (x - y), mul_nonneg h0 (sq_nonneg (x - y))]
    · nlinarith [sq_nonneg (x + y), mul_nonneg (neg_nonneg.2 h0) (sq_nonneg (x + y))]
  have hEpos : 0 < Real.exp (-x^2/2) * Real.exp (-y^2/2) := by positivity
  have hRpos : 0 ≤ (1 + 3 * (d:ℝ)) * Real.exp d * (Real.exp (-x^2/2) * Real.exp (-y^2/2)) := by
    positivity
  set a : ℝ := ((d:ℝ) - 4) / 2 with ha
  have ha1 : 0 < a - 1 := by rw [ha]; linarith
  unfold OMA.mo403352_KD
  rw [← hsdef, ← hN, ← hDn, ← ha]
  rcases le_or_gt (1 - N / Dn) 0 with hf | hf
  · rw [max_eq_left hf, Real.zero_rpow (by linarith), Real.zero_rpow ha1.ne']
    simpa using hRpos
  · have hNlt : N < Dn := by
      have hDpos : 0 < Dn := by linarith
      rw [sub_pos, div_lt_one hDpos] at hf; exact hf
    have hM0 : 0 ≤ max 0 (1 - N / Dn) := le_max_left _ _
    have hM1 : max 0 (1 - N / Dn) ≤ 1 := by
      apply max_le zero_le_one
      have : 0 ≤ N / Dn := div_nonneg (by linarith [sq_nonneg x, sq_nonneg y]) (by linarith)
      linarith
    have hP1 : (max 0 (1 - N / Dn)) ^ a ≤ 1 := Real.rpow_le_one hM0 hM1 (by linarith)
    have hP2 : (max 0 (1 - N / Dn)) ^ (a - 1) ≤ 1 := Real.rpow_le_one hM0 hM1 (by linarith)
    have hP1' : 0 ≤ (max 0 (1 - N / Dn)) ^ a := Real.rpow_nonneg hM0 _
    have hP2' : 0 ≤ (max 0 (1 - N / Dn)) ^ (a - 1) := Real.rpow_nonneg hM0 _
    have hexp : 1 ≤ Real.exp d * (Real.exp (-x^2/2) * Real.exp (-y^2/2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.one_le_exp
      linarith
    have hc1 : |((d:ℝ) - 2) * q / (2 * Real.pi * d * s ^ 3)| ≤ 1 := by
      rw [abs_div, abs_of_pos (show (0:ℝ) < 2 * Real.pi * d * s ^ 3 by positivity),
        div_le_one (by positivity), abs_mul, abs_of_pos (show (0:ℝ) < d - 2 by linarith)]
      have hs3 : (3/4:ℝ)^3 ≤ s ^ 3 := pow_le_pow_left₀ (by norm_num) hs 3
      have hps : 3 * (3/4:ℝ)^3 ≤ Real.pi * s ^ 3 :=
        mul_le_mul hpi.le hs3 (by norm_num) (by linarith)
      have h1 : ((d:ℝ) - 2) * |q| ≤ ((d:ℝ) - 2) * (1/2) :=
        mul_le_mul_of_nonneg_left hq.le (by linarith)
      have h2 : (d:ℝ) * (1/2) ≤ (d:ℝ) * (2 * (Real.pi * s ^ 3)) :=
        mul_le_mul_of_nonneg_left (by norm_num at hps ⊢; linarith) hd0.le
      have e : 2 * Real.pi * d * s ^ 3 = (d:ℝ) * (2 * (Real.pi * s ^ 3)) := by ring
      rw [e]; linarith
    have hc2 : |((d:ℝ) - 2) / (2 * Real.pi * d * s)| ≤ 1 := by
      rw [abs_div, abs_of_pos (show (0:ℝ) < 2 * Real.pi * d * s by positivity),
        div_le_one (by positivity), abs_of_pos (show (0:ℝ) < d - 2 by linarith)]
      have hps : 3 * (3/4:ℝ) ≤ Real.pi * s := mul_le_mul hpi.le hs (by norm_num) (by linarith)
      have h2 : (d:ℝ) * 1 ≤ (d:ℝ) * (2 * (Real.pi * s)) :=
        mul_le_mul_of_nonneg_left (by linarith) hd0.le
      have e : 2 * Real.pi * d * s = (d:ℝ) * (2 * (Real.pi * s)) := by ring
      rw [e]; linarith
    have hfp : |(2 * x * y * Dn - 2 * d * q * N) / Dn ^ 2| ≤ 4 := by
      have hDpos : 0 < Dn := by linarith
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < Dn ^ 2), div_le_iff₀ (by positivity)]
      have hxy : |2 * x * y| ≤ x^2 + y^2 := by
        exact OMA.mo403352_xy x y
      have hN0 : 0 ≤ N := by linarith [sq_nonneg x, sq_nonneg y]
      have e1 : |2 * x * y * Dn - 2 * d * q * N| ≤ |2 * x * y| * Dn + 2 * d * |q| * N := by
        refine (abs_sub _ _).trans (le_of_eq ?_)
        rw [abs_mul _ Dn, abs_of_pos hDpos, abs_mul _ N, abs_of_nonneg hN0, abs_mul _ q,
          abs_mul 2 (d:ℝ), abs_two, Nat.abs_cast]
      have t1 : |2 * x * y| * Dn ≤ (2 * Dn) * Dn :=
        mul_le_mul_of_nonneg_right (by linarith) hDpos.le
      have t2 : 2 * (d:ℝ) * |q| * N ≤ 2 * d * (1/2) * Dn :=
        mul_le_mul (mul_le_mul_of_nonneg_left hq.le (by positivity)) hNlt.le hN0 (by positivity)
      have t3 : 2 * (d:ℝ) * (1/2) * Dn ≤ (4/3 * Dn) * Dn :=
        mul_le_mul_of_nonneg_right (by linarith) hDpos.le
      nlinarith
    calc _ ≤ |((d:ℝ) - 2) * q / (2 * Real.pi * d * s ^ 3)| * |(max 0 (1 - N / Dn)) ^ a| +
          |((d:ℝ) - 2) / (2 * Real.pi * d * s)| * (|a| * |(max 0 (1 - N / Dn)) ^ (a - 1)| *
            |(2 * x * y * Dn - 2 * d * q * N) / Dn ^ 2|) := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
      _ ≤ 1 * 1 + 1 * (a * 1 * 4) := by
          rw [abs_of_nonneg hP1', abs_of_nonneg hP2', abs_of_pos (by linarith : 0 < a)]
          exact add_le_add (mul_le_mul hc1 hP1 hP1' zero_le_one)
            (mul_le_mul hc2 (mul_le_mul (mul_le_mul le_rfl hP2 hP2' (by linarith)) hfp
              (abs_nonneg _) (by linarith)) (mul_nonneg (mul_nonneg (by linarith) hP2') (abs_nonneg _)) zero_le_one)
      _ ≤ (1 + 3 * d) * 1 := by rw [ha]; linarith
      _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hexp (by linarith)

theorem OMA.mo403352_kd0 (d : ℕ) (hd : 8 ≤ d) (x y : ℝ) :
    OMA.mo403352_KD d 0 x y = ((d:ℝ) - 2) / (2 * Real.pi * d) * (((d:ℝ) - 4) / d) * x * y *
      OMA.S_mo_403352.weight d 6 (x^2 + y^2) := by
  have hd' : (8:ℝ) ≤ d := by exact_mod_cast hd
  rw [OMA.mo403352_w d 6 _ (by norm_num) (by linarith)]
  unfold OMA.mo403352_KD
  have e : ((d:ℝ) - 4) / 2 - 1 = ((d:ℝ) - 6) / 2 := by ring
  rw [e]
  simp only [zero_mul, mul_zero, zero_div, sub_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Real.sqrt_one, mul_one]
  generalize (max 0 (1 - (x^2 + y^2) / (d:ℝ))) ^ (((d:ℝ) - 6) / 2) = M
  have hd0 : (d:ℝ) ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

open MeasureTheory Filter Topology in
theorem OMA.mo403352_claim1 (h : ℝ → ℝ) (hh : Measurable h)
    (hi : Integrable (fun x => h x ^ 2 * OMA.S_mo_403352.gaussianDensity x))
    (d : ℕ) (hd : 8 ≤ d) :
    HasDerivAt (OMA.S_mo_403352.correlation d h)
      (∫ p : ℝ×ℝ, h p.1 * h p.2 * (((d:ℝ)-2)/(2*Real.pi*(d:ℝ)) *
        (((d:ℝ)-4)/(d:ℝ)) * p.1 * p.2 * OMA.S_mo_403352.weight d 6 (p.1^2+p.2^2))) 0 := by
  obtain ⟨_, i1, _⟩ := OMA.mo403352_int h hh hi
  have hd' : (8:ℝ) ≤ d := by exact_mod_cast hd
  set E : ℝ → ℝ := fun x => |h x| * Real.exp (-x^2/2) with hE
  have bint : Integrable (fun p : ℝ × ℝ => (1 + 3 * (d:ℝ)) * Real.exp d * (E p.1 * E p.2)) :=
    (i1.mul_prod i1).const_mul _
  have b0int : Integrable (fun p : ℝ × ℝ => Real.exp (4/2) * (E p.1 * E p.2)) :=
    (i1.mul_prod i1).const_mul _
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun q (p : ℝ × ℝ) => h p.1 * h p.2 * OMA.S_mo_403352.kernel d q p.1 p.2)
    (F' := fun q (p : ℝ × ℝ) => h p.1 * h p.2 * OMA.mo403352_KD d q p.1 p.2) (x₀ := 0)
    (bound := fun p => (1 + 3 * (d:ℝ)) * Real.exp d * (E p.1 * E p.2))
    (Metric.ball_mem_nhds 0 (by norm_num : (0:ℝ) < 1/2))
    (Eventually.of_forall fun q => by
      apply Measurable.aestronglyMeasurable
      simp only [OMA.S_mo_403352.kernel]
      fun_prop)
    (by
      refine b0int.mono' (by
        apply Measurable.aestronglyMeasurable
        simp only [OMA.S_mo_403352.kernel]
        fun_prop) (Eventually.of_forall fun p => ?_)
      rw [OMA.mo403352_k0, Real.norm_eq_abs]
      have hd5 : (4:ℝ) < d := by linarith
      have hb := OMA.mo403352_bound d 4 (p.1^2 + p.2^2) (by norm_num) hd5 (by positivity)
      have hc := OMA.mo403352_c0 d (by omega)
      have hM : 0 ≤ (max 0 (1 - (p.1^2 + p.2^2) / d)) ^ (((d:ℝ) - 4) / 2) :=
        Real.rpow_nonneg (le_max_left _ _) _
      have hEx : Real.exp (-(p.1^2 + p.2^2)/2) = Real.exp (-p.1^2/2) * Real.exp (-p.2^2/2) := by
        rw [← Real.exp_add]; ring_nf
      rw [hEx] at hb
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hM]
      have := mul_le_mul hc hb hM zero_le_one
      have hpos : 0 ≤ |h p.1| * |h p.2| := by positivity
      calc |h p.1| * |h p.2| * (|((d:ℝ) - 2) / (2 * Real.pi * d)| *
            (max 0 (1 - (p.1^2 + p.2^2) / d)) ^ (((d:ℝ) - 4) / 2))
          ≤ |h p.1| * |h p.2| * (1 * (Real.exp (4/2) * (Real.exp (-p.1^2/2) * Real.exp (-p.2^2/2)))) :=
            mul_le_mul_of_nonneg_left this hpos
        _ = _ := by simp only [hE]; ring)
    (by
      apply Measurable.aestronglyMeasurable
      simp only [OMA.mo403352_KD]
      fun_prop)
    (Eventually.of_forall fun p q hq => by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hq
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hb := OMA.mo403352_kdb d hd q p.1 p.2 hq
      have hpos : 0 ≤ |h p.1| * |h p.2| := by positivity
      calc |h p.1| * |h p.2| * |OMA.mo403352_KD d q p.1 p.2|
          ≤ |h p.1| * |h p.2| * ((1 + 3 * d) * Real.exp d * (Real.exp (-p.1^2/2) * Real.exp (-p.2^2/2))) :=
            mul_le_mul_of_nonneg_left hb hpos
        _ = _ := by simp only [hE]; ring)
    bint
    (Eventually.of_forall fun p q hq => by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hq
      exact (OMA.mo403352_kd d hd q p.1 p.2 (by linarith)).const_mul (h p.1 * h p.2))
  have e1 : (∫ p : ℝ × ℝ, h p.1 * h p.2 * OMA.mo403352_KD d 0 p.1 p.2) =
      ∫ p : ℝ×ℝ, h p.1 * h p.2 * (((d:ℝ)-2)/(2*Real.pi*(d:ℝ)) *
        (((d:ℝ)-4)/(d:ℝ)) * p.1 * p.2 * OMA.S_mo_403352.weight d 6 (p.1^2+p.2^2)) := by
    congr 1; funext p; rw [OMA.mo403352_kd0 d hd]
  rw [← e1]
  refine key.2.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1/2)] with q hq
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hq
  have h1 : q ≠ 1 := by intro h; rw [h] at hq; norm_num at hq
  have h2 : q ≠ -1 := by intro h; rw [h] at hq; norm_num at hq
  simp only [OMA.S_mo_403352.correlation, h1, h2, if_false, OMA.S_mo_403352.spherical]

open MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_403352.main := by
  intro h hh hi
  refine ⟨fun d hd => OMA.mo403352_claim1 h hh hi d hd, OMA.mo403352_claim2 h hh hi, ?_,
    OMA.mo403352_claim4 h hh hi⟩
  refine (OMA.mo403352_claim3 h hh hi).congr' ?_
  filter_upwards [eventually_ge_atTop 8] with d hd
  exact ((OMA.mo403352_claim1 h hh hi d hd).deriv).symm
