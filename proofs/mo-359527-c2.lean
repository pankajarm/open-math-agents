import OMAStatements.S_mo_359527_c2
import Mathlib

open Set Filter Topology MeasureTheory

namespace OMA.P_mo_359527_c2

open OMA.S_mo_359527_c2

theorem wr_deriv {p q : ℝ → ℝ} {w l : ℂ} {u u' v v' : ℝ → ℂ} (hu : IsSolution p q w u u')
    (hv : IsSolution p q l v v') {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (wronskian p u u' v v') ((w - l) * (u x * v x)) (Ici 0) x := by
  obtain ⟨h1, h2⟩ := hu x hx
  obtain ⟨h3, h4⟩ := hv x hx
  have := (h1.mul h4).sub (h2.mul h3)
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_) ?_
  · ring
  · simp only [wronskian, Pi.sub_apply, Pi.mul_apply]; ring
  · simp only [wronskian, Pi.sub_apply, Pi.mul_apply]; ring

theorem sol_cont {p q : ℝ → ℝ} {w : ℂ} {u u' : ℝ → ℂ} (hu : IsSolution p q w u u') :
    ContinuousOn u (Ici 0) := fun x hx => (hu x hx).1.continuousWithinAt

theorem wr_int {p q : ℝ → ℝ} {w l : ℂ} {u u' v v' : ℝ → ℂ} (hu : IsSolution p q w u u')
    (hv : IsSolution p q l v v') {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (w - l) * ∫ y in a..b, u y * v y = wronskian p u u' v v' b - wronskian p u u' v v' a := by
  rw [← intervalIntegral.integral_const_mul]
  have hsub : Icc a b ⊆ Ici 0 := fun t ht => ha.trans ht.1
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
  · exact fun t ht => ((wr_deriv hu hv (hsub ht)).continuousWithinAt).mono hsub
  · exact fun t ht => (wr_deriv hu hv (ha.trans ht.1.le)).hasDerivAt
      (Ici_mem_nhds (ha.trans_lt ht.1))
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_const.mul (((sol_cont hu).mono hsub).mul ((sol_cont hv).mono hsub))

theorem main_id {p q : ℝ → ℝ} {z lam : ℂ} {φ φ' χ χ' θ θ' : ℝ → ℂ} (hz : z ≠ lam)
    (hφ : IsSolution p q z φ φ') (hχ : IsSolution p q z χ χ') (hθ : IsSolution p q lam θ θ')
    (h0 : φ 0 = θ 0) (h1 : (p 0 : ℂ) * φ' 0 = (p 0 : ℂ) * θ' 0)
    (hW : wronskian p φ φ' χ χ' 0 = 1) {x b : ℝ} (hx : 0 < x) (hb : x ≤ b) :
    truncated φ χ θ x b =
          θ' x / (z - lam) + φ' x * wronskian p χ χ' θ θ' b / (z - lam) := by
  have hz' : z - lam ≠ 0 := sub_ne_zero.2 hz
  have dφ := (hφ x hx.le).1.hasDerivAt (Ici_mem_nhds hx)
  have dχ := (hχ x hx.le).1.hasDerivAt (Ici_mem_nhds hx)
  have hWx : wronskian p φ φ' χ χ' x = 1 := by
    have := wr_int hφ hχ le_rfl hx.le
    rw [sub_self, zero_mul, hW] at this
    exact (sub_eq_zero.1 this.symm)
  have e1 := wr_int hφ hθ le_rfl hx.le
  have e2 := wr_int hχ hθ hx.le hb
  have hW0 : wronskian p φ φ' θ θ' 0 = 0 := by
    simp only [wronskian]
    linear_combination (p 0 * θ' 0) * h0 - θ 0 * h1
  rw [hW0, sub_zero] at e1
  have i1 : ∫ y in (0:ℝ)..x, deriv (fun s => green φ χ s y) x * θ y
      = χ' x * ∫ y in (0:ℝ)..x, φ y * θ y := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    have : ∀ᵐ y : ℝ, y ≠ x := by simp [ae_iff]
    filter_upwards [this] with y hy hm
    rw [uIoc_of_le hx.le] at hm
    have hlt : y < x := lt_of_le_of_ne hm.2 hy
    have : (fun s => green φ χ s y) =ᶠ[𝓝 x] fun s => χ s * φ y := by
      filter_upwards [Ioi_mem_nhds hlt] with s hs
      simp [green, not_le.2 (mem_Ioi.1 hs)]
    rw [this.deriv_eq, (dχ.mul_const _).deriv, mul_assoc]
  have i2 : ∫ y in x..b, deriv (fun s => green φ χ s y) x * θ y
      = φ' x * ∫ y in x..b, χ y * θ y := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    refine Eventually.of_forall fun y hm => ?_
    rw [uIoc_of_le hb] at hm
    have : (fun s => green φ χ s y) =ᶠ[𝓝 x] fun s => φ s * χ y := by
      filter_upwards [Iio_mem_nhds hm.1] with s hs
      simp [green, (mem_Iio.1 hs).le]
    rw [this.deriv_eq, (dφ.mul_const _).deriv, mul_assoc]
  have c1 : IntervalIntegrable (fun y => deriv (fun s => green φ χ s y) x * θ y) volume 0 x := by
    have hs : uIcc 0 x ⊆ Ici 0 := by rw [uIcc_of_le hx.le]; exact fun t ht => ht.1
    have : IntervalIntegrable (fun y => χ' x * (φ y * θ y)) volume 0 x :=
      (continuousOn_const.mul (((sol_cont hφ).mono hs).mul ((sol_cont hθ).mono hs))).intervalIntegrable
    refine this.congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    have : ∀ᵐ y : ℝ, y ≠ x := by simp [ae_iff]
    filter_upwards [this] with y hy hm
    rw [uIoc_of_le hx.le] at hm
    have hlt : y < x := lt_of_le_of_ne hm.2 hy
    have : (fun s => green φ χ s y) =ᶠ[𝓝 x] fun s => χ s * φ y := by
      filter_upwards [Ioi_mem_nhds hlt] with s hs
      simp [green, not_le.2 (mem_Ioi.1 hs)]
    rw [this.deriv_eq, (dχ.mul_const _).deriv, mul_assoc]
  have c2 : IntervalIntegrable (fun y => deriv (fun s => green φ χ s y) x * θ y) volume x b := by
    have hs : uIcc x b ⊆ Ici 0 := by rw [uIcc_of_le hb]; exact fun t ht => hx.le.trans ht.1
    have : IntervalIntegrable (fun y => φ' x * (χ y * θ y)) volume x b :=
      (continuousOn_const.mul (((sol_cont hχ).mono hs).mul ((sol_cont hθ).mono hs))).intervalIntegrable
    refine this.congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    refine Eventually.of_forall fun y hm => ?_
    rw [uIoc_of_le hb] at hm
    have : (fun s => green φ χ s y) =ᶠ[𝓝 x] fun s => φ s * χ y := by
      filter_upwards [Iio_mem_nhds hm.1] with s hs
      simp [green, (mem_Iio.1 hs).le]
    rw [this.deriv_eq, (dφ.mul_const _).deriv, mul_assoc]
  rw [truncated, ← intervalIntegral.integral_add_adjacent_intervals c1 c2, i1, i2, ← add_div,
    eq_div_iff hz']
  have : wronskian p φ φ' χ χ' x = (p x : ℂ) * (φ x * χ' x - φ' x * χ x) := rfl
  rw [this] at hWx
  simp only [wronskian] at e1 e2 ⊢
  linear_combination χ' x * e1 + φ' x * e2 + θ' x * hWx

theorem main_iff {p q : ℝ → ℝ} {z lam : ℂ} {φ φ' χ χ' θ θ' : ℝ → ℂ} (hz : z ≠ lam)
    (hφ : IsSolution p q z φ φ') (hχ : IsSolution p q z χ χ') (hθ : IsSolution p q lam θ θ')
    (h0 : φ 0 = θ 0) (h1 : (p 0 : ℂ) * φ' 0 = (p 0 : ℂ) * θ' 0)
    (hW : wronskian p φ φ' χ χ' 0 = 1) {x : ℝ} (hx : 0 < x) :
    Tendsto (truncated φ χ θ x) atTop (𝓝 (θ' x / (z - lam))) ↔
          φ' x = 0 ∨ Tendsto (wronskian p χ χ' θ θ') atTop (𝓝 0) := by
  have hz' : z - lam ≠ 0 := sub_ne_zero.2 hz
  have key : ∀ᶠ b in atTop, truncated φ χ θ x b =
      θ' x / (z - lam) + φ' x * wronskian p χ χ' θ θ' b / (z - lam) :=
    (eventually_ge_atTop x).mono fun b hb => main_id hz hφ hχ hθ h0 h1 hW hx hb
  rw [tendsto_congr' key]
  constructor
  · intro h
    by_cases hp : φ' x = 0
    · exact Or.inl hp
    · right
      have := (h.sub_const (θ' x / (z - lam))).const_mul ((z - lam) / φ' x)
      rw [sub_self, mul_zero] at this
      refine this.congr fun b => ?_
      field_simp
      ring
  · rintro (h | h)
    · simp [h]
    · have := ((h.const_mul (φ' x)).div_const (z - lam)).const_add (θ' x / (z - lam))
      simpa using this

theorem free_exp (κ : ℂ) (x : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (κ * t))
    (κ * Complex.exp (κ * x)) x := by
  have h : HasDerivAt (fun t : ℝ => κ * (t : ℂ)) κ x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul κ
  simpa [mul_comm] using h.cexp

theorem free_sinh {κ : ℂ} (hκ : κ ≠ 0) :
    IsSolution (fun _ => 1) (fun _ => 0) (-κ ^ 2) (fun t => Complex.sinh (κ * t) / κ)
      (fun t => Complex.cosh (κ * t)) := by
  intro x _
  have h1 := free_exp κ x
  have h2 := free_exp (-κ) x
  constructor
  · refine ((((h1.sub h2).div_const 2).div_const κ).hasDerivWithinAt.congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_) ?_
    · simp only [Complex.cosh, neg_mul]; field_simp; ring_nf
    · simp [Complex.sinh]
    · simp [Complex.sinh]
  · refine ((((h1.add h2).div_const 2)).hasDerivWithinAt.congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_) ?_
    · simp only [Complex.sinh, neg_mul]; push_cast; field_simp; ring_nf
    · simp [Complex.cosh]
    · simp [Complex.cosh]

theorem free_chi (κ : ℂ) :
    IsSolution (fun _ => 1) (fun _ => 0) (-κ ^ 2) (fun t => -Complex.exp (-κ * t))
      (fun t => κ * Complex.exp (-κ * t)) := by
  intro x _
  have h2 := free_exp (-κ) x
  constructor
  · exact h2.neg.hasDerivWithinAt.congr_deriv (by ring)
  · refine ((h2.const_mul κ).hasDerivWithinAt.congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_) ?_
    · push_cast; ring
    · simp
    · simp

theorem free_sin {μ : ℝ} (hμ : 0 < μ) :
    IsSolution (fun _ => 1) (fun _ => 0) ((μ : ℂ) ^ 2) (fun t => Complex.sin (μ * t) / μ)
      (fun t => Complex.cos (μ * t)) := by
  have hI : Complex.I * μ ≠ 0 := by simp [hμ.ne']
  have h := free_sinh hI
  have e0 : -(Complex.I * μ) ^ 2 = (μ : ℂ) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
  have e1 : (fun t : ℝ => Complex.sinh (Complex.I * μ * t) / (Complex.I * μ)) =
      fun t : ℝ => Complex.sin (μ * t) / μ := by
    funext t
    rw [show Complex.I * (μ : ℂ) * t = (μ * t : ℂ) * Complex.I by ring, Complex.sinh_mul_I]
    have : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
    field_simp
  have e2 : (fun t : ℝ => Complex.cosh (Complex.I * μ * t)) = fun t : ℝ => Complex.cos (μ * t) := by
    funext t
    rw [show Complex.I * (μ : ℂ) * t = (μ * t : ℂ) * Complex.I by ring, Complex.cosh_mul_I]
  rwa [e0, e1, e2] at h

theorem part2 (κ : ℂ) (μ : ℝ) (hκ : 0 < κ.re) (hμ : 0 < μ) (x : ℝ) (hx : 0 < x) :
      Tendsto (truncated (fun t => Complex.sinh (κ * t) / κ) (fun t => -Complex.exp (-κ * t))
        (fun t => Complex.sin (μ * t) / μ) x) atTop
        (𝓝 (Complex.cos (μ * x) / (-κ ^ 2 - (μ : ℂ) ^ 2))) := by
  have hk0 : κ ≠ 0 := by rintro rfl; simp at hκ
  have hμ0 : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  have hz : -κ ^ 2 ≠ (μ : ℂ) ^ 2 := by
    intro h
    have : (κ - Complex.I * μ) * (κ + Complex.I * μ) = 0 := by
      linear_combination -h - (μ:ℂ)^2 * Complex.I_sq
    rcases mul_eq_zero.1 this with h | h
    · have := congrArg Complex.re h; simp at this; linarith
    · have := congrArg Complex.re h; simp at this; linarith
  refine (main_iff hz (free_sinh hk0) (free_chi κ) (free_sin hμ) (by simp) (by simp)
    (by simp [wronskian]) hx).2 (Or.inr ?_)
  have he : Tendsto (fun b : ℝ => Real.exp (-κ.re * b) * (1 + ‖κ‖ / μ)) atTop (𝓝 0) := by
    have : Tendsto (fun b : ℝ => Real.exp (-κ.re * b)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    simpa using this.mul_const (1 + ‖κ‖ / μ)
  refine squeeze_zero_norm (fun b => ?_) he
  have n1 : ‖Complex.exp (-κ * b)‖ = Real.exp (-κ.re * b) := by
    rw [Complex.norm_exp]; simp
  have n2 : ‖Complex.cos (μ * b)‖ ≤ 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, Complex.norm_real]; exact Real.abs_cos_le_one _
  have n3 : ‖Complex.sin (μ * b)‖ ≤ 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, Complex.norm_real]; exact Real.abs_sin_le_one _
  have : wronskian (fun _ => 1) (fun t => -Complex.exp (-κ * t)) (fun t => κ * Complex.exp (-κ * t))
      (fun t => Complex.sin (μ * t) / μ) (fun t => Complex.cos (μ * t)) b =
      -Complex.exp (-κ * b) * (Complex.cos (μ * b) + κ * Complex.sin (μ * b) / μ) := by
    simp only [wronskian]; push_cast; ring
  rw [this, norm_mul, norm_neg, n1]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add n2 ?_)) (Real.exp_pos _).le
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hμ.le]
  gcongr
  exact mul_le_of_le_one_right (norm_nonneg _) n3

theorem part3 (x : ℝ) (hx : 0 < x) (l : ℂ) :
      ¬ Tendsto (truncated (fun t => Complex.sinh t) (fun t => -Complex.exp (-t))
        (fun t => Complex.sinh (2 * t) / 2) x) atTop (𝓝 l) := by
  intro h
  have s1 := free_sinh (κ := 1) one_ne_zero
  have s2 := free_chi 1
  have s3 := free_sinh (κ := 2) two_ne_zero
  have a1 : (fun t : ℝ => Complex.sinh (1 * t) / 1) = fun t : ℝ => Complex.sinh t := by simp
  have a2 : (fun t : ℝ => -Complex.exp (-1 * t)) = fun t : ℝ => -Complex.exp (-t) := by simp
  rw [a1] at s1
  rw [a2] at s2
  have key : ∀ b : ℝ, x ≤ b → _ := fun b hb => main_id (by norm_num) s1 s2 s3 (by simp) (by simp)
    (by simp [wronskian]) hx hb
  have hc : Complex.cosh x ≠ 0 := by
    rw [← Complex.ofReal_cosh]; exact_mod_cast (Real.cosh_pos x).ne'
  have h2 := (h.sub_const (Complex.cosh (2 * x) / (-1 ^ 2 - -2 ^ 2))).const_mul
    ((-1 ^ 2 - -2 ^ 2) / Complex.cosh x)
  have h3 := h2.norm
  have h4 : Tendsto (fun b : ℝ => Real.exp b / 4) atTop atTop :=
    Real.tendsto_exp_atTop.atTop_div_const (by norm_num)
  refine not_tendsto_atTop_of_tendsto_nhds h3 (tendsto_atTop_mono' _ ?_ h4)
  filter_upwards [eventually_ge_atTop x] with b hb
  rw [key b hb]
  have : ((-1 ^ 2 - -2 ^ 2) / Complex.cosh x * (Complex.cosh (2 * x) / (-1 ^ 2 - -2 ^ 2) +
      Complex.cosh (1 * x) * wronskian (fun _ => 1) (fun t => -Complex.exp (-t))
        (fun t => 1 * Complex.exp (-1 * t)) (fun t => Complex.sinh (2 * t) / 2)
        (fun t => Complex.cosh (2 * t)) b / (-1 ^ 2 - -2 ^ 2) -
      Complex.cosh (2 * x) / (-1 ^ 2 - -2 ^ 2)) : ℂ) =
      ((-(Real.exp (-b) * (Real.cosh (2 * b) + Real.sinh (2 * b) / 2)) : ℝ) : ℂ) := by
    simp only [wronskian]
    push_cast
    rw [one_mul]
    field_simp
    norm_num
    ring
  rw [this, Complex.norm_real, norm_neg]
  have hs : 0 ≤ Real.sinh (2 * b) := Real.sinh_nonneg_iff.2 (by linarith)
  have hc2 : Real.exp (2 * b) / 2 ≤ Real.cosh (2 * b) := by
    rw [Real.cosh_eq]; have := Real.exp_pos (-(2 * b)); linarith
  have he : Real.exp (-b) * Real.exp (2 * b) = Real.exp b := by rw [← Real.exp_add]; ring_nf
  refine le_trans ?_ (le_abs_self _)
  have := mul_le_mul_of_nonneg_left (add_le_add hc2 (div_nonneg hs (by norm_num : (0:ℝ) ≤ 2)))
    (Real.exp_pos (-b)).le
  have hb := Real.exp_pos b
  nlinarith

end OMA.P_mo_359527_c2

open OMA.P_mo_359527_c2
theorem OMA.solution : type_of% @OMA.S_mo_359527_c2.main :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ hz hφ hχ hθ h0 h1 hW _ hx =>
    ⟨fun _ hb => main_id hz hφ hχ hθ h0 h1 hW hx hb, main_iff hz hφ hχ hθ h0 h1 hW hx⟩, part2, part3⟩
