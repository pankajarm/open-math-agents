import OMAStatements.S_mo_214816_c2
import Mathlib

namespace P214816
open OMA.S_mo_214816_c2 InnerProductSpace MeasureTheory Filter Topology
open scoped ContDiff

/-- Directional derivative. -/
noncomputable def D (e : ℂ) (h : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ h z e

lemma D_cd {h : ℂ → ℝ} {n m : WithTop ℕ∞} (hh : ContDiff ℝ n h) (e : ℂ) (hm : m + 1 ≤ n) : ContDiff ℝ m (D e h) :=
  (hh.fderiv_right hm).clm_apply contDiff_const

lemma lap {h : ℂ → ℝ} (hh : ContDiff ℝ 2 h) (z : ℂ) :
    Laplacian.laplacian h z = D 1 (D 1 h) z + D Complex.I (D Complex.I h) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ h) z :=
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) z
  have key : ∀ e, D e (D e h) z = fderiv ℝ (fderiv ℝ h) z e e := by
    intro e
    have : HasFDerivAt (D e h) ((ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ (fderiv ℝ h) z)) z :=
      (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp z hd.hasFDerivAt
    show fderiv ℝ (D e h) z e = _
    rw [this.fderiv]; rfl
  rw [laplacian_eq_iteratedFDeriv_complexPlane, key, key]
  simp [iteratedFDeriv_two_apply]

lemma D_cs {u : ℂ → ℝ} (h : HasCompactSupport u) (e : ℂ) : HasCompactSupport (D e u) := by
  have := h.fderiv (𝕜 := ℝ)
  exact this.comp_left (g := fun L : ℂ →L[ℝ] ℝ => L e) rfl

lemma ibp {a b : ℂ → ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (hs : HasCompactSupport b) (e : ℂ) :
    ∫ z, a z * D e b z = - ∫ z, D e a z * b z := by
  have ca := (D_cd (m := 0) ha e (by norm_num)).continuous
  have cb := (D_cd (m := 0) hb e (by norm_num)).continuous
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((ca.mul hb.continuous).integrable_of_hasCompactSupport hs.mul_left)
    ((ha.continuous.mul cb).integrable_of_hasCompactSupport (D_cs hs e).mul_left)
    ((ha.continuous.mul hb.continuous).integrable_of_hasCompactSupport hs.mul_left)
    (fun x _ => ha.differentiable (by norm_num) x) (fun x _ => hb.differentiable (by norm_num) x)

lemma lap_cont {h : ℂ → ℝ} (hh : ContDiff ℝ 2 h) : Continuous (Laplacian.laplacian h) := by
  have : Laplacian.laplacian h = fun z => D 1 (D 1 h) z + D Complex.I (D Complex.I h) z := funext (lap hh)
  rw [this]
  exact ((D_cd (m := 0) (D_cd (m := 1) hh 1 (by norm_num)) 1 (by norm_num)).continuous).add
    ((D_cd (m := 0) (D_cd (m := 1) hh Complex.I (by norm_num)) Complex.I (by norm_num)).continuous)

lemma lap_cs {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (h : HasCompactSupport u) :
    HasCompactSupport (Laplacian.laplacian u) := by
  have : Laplacian.laplacian u = fun z => D 1 (D 1 u) z + D Complex.I (D Complex.I u) z := funext (lap hu)
  rw [this]
  exact (D_cs (D_cs h _) _).add (D_cs (D_cs h _) _)

lemma green {h u : ℂ → ℝ} (hh : ContDiff ℝ 2 h) (hu : ContDiff ℝ 2 u) (hs : HasCompactSupport u) :
    ∫ z, h z * Laplacian.laplacian u z = ∫ z, Laplacian.laplacian h z * u z := by
  have one : ∀ e, ∫ z, h z * D e (D e u) z = ∫ z, D e (D e h) z * u z := by
    intro e
    rw [ibp (hh.of_le (by norm_num)) (D_cd hu e (by norm_num)) (D_cs hs e) e,
      ibp (D_cd hh e (by norm_num)) (hu.of_le (by norm_num)) hs e, neg_neg]
  have c1 : ∀ e, Continuous (D e (D e u)) := fun e =>
    (D_cd (m := 0) (D_cd (m := 1) hu e (by norm_num)) e (by norm_num)).continuous
  have c2 : ∀ e, Continuous (D e (D e h)) := fun e =>
    (D_cd (m := 0) (D_cd (m := 1) hh e (by norm_num)) e (by norm_num)).continuous
  have i1 : ∀ e, Integrable fun z => h z * D e (D e u) z := fun e =>
    (hh.continuous.mul (c1 e)).integrable_of_hasCompactSupport (D_cs (D_cs hs e) e).mul_left
  have i2 : ∀ e, Integrable fun z => D e (D e h) z * u z := fun e =>
    ((c2 e).mul hu.continuous).integrable_of_hasCompactSupport hs.mul_left
  simp only [lap hh, lap hu, mul_add, add_mul]
  rw [integral_add (i1 _) (i1 _), integral_add (i2 _) (i2 _), one, one]

/-- Regularized logarithm. -/
noncomputable def Lg (ε : ℝ) (z : ℂ) : ℝ := 1 / 2 * Real.log (z.re ^ 2 + z.im ^ 2 + ε ^ 2)

lemma re_cd : ContDiff ℝ ω (fun z : ℂ => z.re) := Complex.reCLM.contDiff
lemma im_cd : ContDiff ℝ ω (fun z : ℂ => z.im) := Complex.imCLM.contDiff

lemma Lg_cd {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 2 (Lg ε) := by
  have h1 : ContDiff ℝ 2 (fun z : ℂ => z.re ^ 2 + z.im ^ 2 + ε ^ 2) :=
    (((re_cd.of_le le_top).pow 2).add ((im_cd.of_le le_top).pow 2)).add contDiff_const
  exact contDiff_const.mul (h1.log fun z => by positivity)

lemma den (ε : ℝ) (z : ℂ) : HasFDerivAt (fun z : ℂ => z.re ^ 2 + z.im ^ 2 + ε ^ 2)
    ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z := by
  have a : HasFDerivAt (fun z : ℂ => z.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have b : HasFDerivAt (fun z : ℂ => z.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have := ((a.pow 2).add (b.pow 2)).add_const (ε ^ 2)
  convert! this using 1
  ext v; simp

lemma Lg_D {ε : ℝ} (hε : 0 < ε) (e : ℂ) :
    D e (Lg ε) = fun z => (z.re * e.re + z.im * e.im) * (z.re ^ 2 + z.im ^ 2 + ε ^ 2)⁻¹ := by
  funext z
  have hp : z.re ^ 2 + z.im ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have := ((den ε z).log hp).const_mul (1 / 2)
  show fderiv ℝ (Lg ε) z e = _
  rw [show fderiv ℝ (Lg ε) z = _ from this.fderiv]
  simp; ring

lemma Lg_lap {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    Laplacian.laplacian (Lg ε) z = 2 * ε ^ 2 / (z.re ^ 2 + z.im ^ 2 + ε ^ 2) ^ 2 := by
  have hp : z.re ^ 2 + z.im ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have a : HasFDerivAt (fun z : ℂ => z.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have b : HasFDerivAt (fun z : ℂ => z.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have hi := (hasDerivAt_inv hp).comp_hasFDerivAt z (den ε z)
  have e1 : D 1 (D 1 (Lg ε)) z = (z.re ^ 2 + z.im ^ 2 + ε ^ 2)⁻¹
      - 2 * z.re ^ 2 * ((z.re ^ 2 + z.im ^ 2 + ε ^ 2) ^ 2)⁻¹ := by
    have h := a.mul hi
    have h2 : D 1 (Lg ε) = (fun z : ℂ => z.re) * ((fun x : ℝ => x⁻¹) ∘ fun z : ℂ => z.re ^ 2 + z.im ^ 2 + ε ^ 2) := by
      rw [Lg_D hε]; funext w; simp
    rw [h2]
    show fderiv ℝ _ z 1 = _
    rw [h.fderiv]; simp; ring
  have e2 : D Complex.I (D Complex.I (Lg ε)) z = (z.re ^ 2 + z.im ^ 2 + ε ^ 2)⁻¹
      - 2 * z.im ^ 2 * ((z.re ^ 2 + z.im ^ 2 + ε ^ 2) ^ 2)⁻¹ := by
    have h := b.mul hi
    have h2 : D Complex.I (Lg ε) = (fun z : ℂ => z.im) * ((fun x : ℝ => x⁻¹) ∘ fun z : ℂ => z.re ^ 2 + z.im ^ 2 + ε ^ 2) := by
      rw [Lg_D hε]; funext w; simp
    rw [h2]
    show fderiv ℝ _ z Complex.I = _
    rw [h.fderiv]; simp; ring
  rw [lap (Lg_cd hε), e1, e2]
  field_simp; ring

lemma nsq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

lemma abs_log_le {r : ℝ} (h : 0 < r) : |Real.log r| ≤ r⁻¹ + r := by
  have h1 := Real.log_le_sub_one_of_pos h
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.2 h)
  rw [Real.log_inv] at h2
  have := inv_pos.2 h
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma log_li : LocallyIntegrable (fun z : ℂ => |Real.log ‖z‖|) := by
  have h1 : LocallyIntegrable (fun z : ℂ => ‖z‖⁻¹) := by
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by simp) (by simp) ?_ (by fun_prop)
    filter_upwards with z
    simp [Real.rpow_neg_one]
  have h2 : LocallyIntegrable (fun z : ℂ => ‖z‖) := continuous_norm.locallyIntegrable
  refine (h1.add h2).mono (continuous_abs.comp_aestronglyMeasurable
    (Real.measurable_log.comp measurable_norm).aestronglyMeasurable) ?_
  filter_upwards with z
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have := abs_log_le (norm_pos_iff.2 hz)
    have p : 0 ≤ ‖z‖⁻¹ + ‖z‖ := by positivity
    simpa [abs_of_nonneg p] using this

/-- The profile `2/(1+|w|²)²`. -/
noncomputable def P (w : ℂ) : ℝ := 2 / (‖w‖ ^ 2 + 1) ^ 2

lemma radial_deriv (x : ℝ) : HasDerivAt (fun y : ℝ => -(y ^ 2 + 1)⁻¹) (x * (2 / (x ^ 2 + 1) ^ 2)) x := by
  have h : x ^ 2 + 1 ≠ 0 := by positivity
  have := (((hasDerivAt_pow 2 x).add_const 1).inv h).neg
  convert! this using 1
  simp; field_simp

lemma radial_tendsto : Tendsto (fun y : ℝ => -(y ^ 2 + 1)⁻¹) atTop (𝓝 0) := by
  have : Tendsto (fun y : ℝ => y ^ 2 + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)
  simpa using this.inv_tendsto_atTop.neg

lemma radial_int : IntegrableOn (fun x : ℝ => x * (2 / (x ^ 2 + 1) ^ 2)) (Set.Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun x _ => radial_deriv x)
    (fun x hx => mul_nonneg (le_of_lt hx) (by positivity)) radial_tendsto

lemma P_int : Integrable P := by
  have := (integrable_fun_norm_addHaar (volume : Measure ℂ) (f := fun y : ℝ => 2 / (y ^ 2 + 1) ^ 2)).2 (by
    simpa using radial_int)
  exact this

lemma P_val : ∫ w, P w = 2 * Real.pi := by
  have h := integral_fun_norm_addHaar (volume : Measure ℂ) (fun y : ℝ => 2 / (y ^ 2 + 1) ^ 2)
  have h2 := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x (_ : x ∈ Set.Ici (0:ℝ)) => radial_deriv x)
    radial_int radial_tendsto
  have h3 : (volume : Measure ℂ).real (Metric.ball 0 1) = Real.pi := by
    simp [Measure.real, Complex.volume_ball]
  show ∫ w : ℂ, 2 / (‖w‖ ^ 2 + 1) ^ 2 = _
  rw [h, h3]
  simp only [Complex.finrank_real_complex, Nat.add_one_sub_one, pow_one, smul_eq_mul, h2]
  norm_num

lemma rhs_lim {u : ℂ → ℝ} (hu : Continuous u) (hs : HasCompactSupport u) :
    Tendsto (fun ε : ℝ => ∫ z, Laplacian.laplacian (Lg ε) z * u z) (𝓝[>] 0) (𝓝 (2 * Real.pi * u 0)) := by
  obtain ⟨C, hC⟩ := hu.bounded_above_of_compact_support hs
  have e : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∫ w, P w * u (ε • w) = ∫ z, Laplacian.laplacian (Lg ε) z * u z := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε : 0 < ε := hε
    have := Measure.integral_comp_smul (volume : Measure ℂ) (fun z => Laplacian.laplacian (Lg ε) z * u z) ε
    rw [Complex.finrank_real_complex, abs_of_pos (by positivity), smul_eq_mul] at this
    have h2 : ∫ z, Laplacian.laplacian (Lg ε) z * u z
        = ε ^ 2 * ∫ x, Laplacian.laplacian (Lg ε) (ε • x) * u (ε • x) := by
      rw [this]; field_simp
    rw [h2, ← integral_const_mul]
    congr 1; funext w
    rw [Lg_lap hε, P, nsq]
    have h3 : (ε • w).re ^ 2 + (ε • w).im ^ 2 + ε ^ 2 = ε ^ 2 * (w.re ^ 2 + w.im ^ 2 + 1) := by
      simp; ring
    rw [h3]
    have : w.re ^ 2 + w.im ^ 2 + 1 ≠ 0 := by positivity
    field_simp
  refine Tendsto.congr' e ?_
  rw [← P_val, ← integral_mul_const]
  refine tendsto_integral_filter_of_dominated_convergence (fun w => P w * C) ?_ ?_ (P_int.mul_const C) ?_
  · filter_upwards with ε
    exact (P_int.aestronglyMeasurable).mul (hu.comp (continuous_const_smul ε)).aestronglyMeasurable
  · filter_upwards with ε
    filter_upwards with w
    have : 0 ≤ P w := by unfold P; positivity
    rw [norm_mul, Real.norm_of_nonneg this]
    exact mul_le_mul_of_nonneg_left (hC _) this
  · filter_upwards with w
    have h1 : Tendsto (fun ε : ℝ => u (ε • w)) (𝓝 0) (𝓝 (u ((0 : ℝ) • w))) :=
      (hu.comp (continuous_id.smul continuous_const)).tendsto 0
    rw [zero_smul] at h1
    exact (h1.mono_left nhdsWithin_le_nhds).const_mul _

lemma lhs_lim {v : ℂ → ℝ} (hv : Continuous v) (hs : HasCompactSupport v) :
    Tendsto (fun ε : ℝ => ∫ z, Lg ε z * v z) (𝓝[>] 0) (𝓝 (∫ z, Real.log ‖z‖ * v z)) := by
  have hz : ∀ᵐ z : ℂ, z ≠ 0 := by simp [ae_iff]
  have c : Continuous fun z : ℂ => 1 / 2 * Real.log (‖z‖ ^ 2 + 1) :=
    continuous_const.mul (Continuous.log (by fun_prop) fun z => by positivity)
  have hL : ∀ z : ℂ, z ≠ 0 → Real.log ‖z‖ = 1 / 2 * Real.log (‖z‖ ^ 2) := fun z _ => by
    rw [Real.log_pow]; push_cast; ring
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => (|Real.log ‖z‖| + 1 / 2 * Real.log (‖z‖ ^ 2 + 1)) * |v z|) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ((Lg_cd hε).continuous.mul hv).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
    filter_upwards [hz] with z hz
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have p : 0 < ‖z‖ ^ 2 := by have := norm_pos_iff.2 hz; positivity
    have e1 : ε ^ 2 ≤ 1 := by nlinarith [hε.1, hε.2]
    unfold Lg
    rw [← nsq]
    have l1 : Real.log (‖z‖ ^ 2) ≤ Real.log (‖z‖ ^ 2 + ε ^ 2) := Real.log_le_log p (by nlinarith [sq_nonneg ε])
    have l2 : Real.log (‖z‖ ^ 2 + ε ^ 2) ≤ Real.log (‖z‖ ^ 2 + 1) := Real.log_le_log (by positivity) (by linarith)
    have l3 : 0 ≤ Real.log (‖z‖ ^ 2 + 1) := Real.log_nonneg (by linarith)
    have l4 := hL z hz
    have l5 := neg_abs_le (Real.log ‖z‖)
    have l6 := abs_nonneg (Real.log ‖z‖)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have h1 : LocallyIntegrable fun z : ℂ => |Real.log ‖z‖| + 1 / 2 * Real.log (‖z‖ ^ 2 + 1) :=
      log_li.add c.locallyIntegrable
    exact h1.integrable_smul_right_of_hasCompactSupport hv.abs (hs.comp_left (g := fun x : ℝ => |x|) abs_zero)
  · filter_upwards [hz] with z hz
    have p : 0 < ‖z‖ ^ 2 := by have := norm_pos_iff.2 hz; positivity
    rw [hL z hz]
    refine Tendsto.mul_const _ ?_
    have h1 : ContinuousAt (fun ε : ℝ => 1 / 2 * Real.log (‖z‖ ^ 2 + ε ^ 2)) 0 :=
      continuousAt_const.mul (ContinuousAt.log (by fun_prop) (by simp; exact hz))
    have h2 := h1.tendsto
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h2
    refine (h2.mono_left nhdsWithin_le_nhds).congr fun ε => ?_
    unfold Lg; rw [nsq]

lemma log_green {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (hs : HasCompactSupport u) :
    ∫ z, Real.log ‖z‖ * Laplacian.laplacian u z = 2 * Real.pi * u 0 := by
  refine tendsto_nhds_unique (lhs_lim (lap_cont hu) (lap_cs hu hs)) ((rhs_lim hu.continuous hs).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (green (Lg_cd hε) hu hs).symm

lemma log_density (β : ℝ) (f : ℂ → ℝ) {z : ℂ} (hz : z ≠ 0) :
    Real.log (density β f z) = 2 * (β - 1) * Real.log ‖z‖ + f z := by
  have h := norm_pos_iff.2 hz
  rw [density, Real.log_mul (Real.rpow_pos_of_pos h _).ne' (Real.exp_pos _).ne', Real.log_rpow h, Real.log_exp]

lemma density_pos (β : ℝ) (f : ℂ → ℝ) {z : ℂ} (hz : z ≠ 0) : 0 < density β f z :=
  mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 hz) _) (Real.exp_pos _)

lemma curv (β : ℝ) (f : ℂ → ℝ) (hf : ContDiff ℝ 2 f) {z : ℂ} (hz : z ≠ 0) :
    curvature β f z * density β f z = -(1 / 2) * Laplacian.laplacian f z := by
  rw [curvature, div_mul_cancel₀ _ (density_pos β f hz).ne']
  congr 1
  have ha : HarmonicAt (fun w : ℂ => Real.log ‖w‖) z :=
    AnalyticAt.harmonicAt_log_norm (f := fun w : ℂ => w) analyticAt_id hz
  have e : (fun w => Real.log (density β f w)) =ᶠ[𝓝 z] ((2 * (β - 1)) • fun w : ℂ => Real.log ‖w‖) + f := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    rw [log_density β f hw]; rfl
  have hs : ContDiffAt ℝ 2 ((2 * (β - 1)) • fun w : ℂ => Real.log ‖w‖) z :=
    (contDiffAt_const (c := 2 * (β - 1))).mul ha.1
  rw [(laplacian_congr_nhds e).eq_of_nhds, hs.laplacian_add hf.contDiffAt,
    laplacian_smul _ ha.1, ha.2.eq_of_nhds]
  simp

lemma ae_ne : ∀ᵐ z : ℂ, z ≠ 0 := by simp [ae_iff]

lemma part1 (β : ℝ) (f : ℂ → ℝ) (hf : ContDiff ℝ 2 f) (u : ℂ → ℝ) (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) :
    ricci β f u = (∫ z, curvature β f z * density β f z * u z) + 2 * Real.pi * (1 - β) * u 0 := by
  have hu2 : ContDiff ℝ 2 u := contDiff_infty.1 hu 2
  have cv := lap_cont hu2
  have sv := lap_cs hu2 hs
  have i1 : Integrable fun z => Real.log ‖z‖ * Laplacian.laplacian u z := by
    have : LocallyIntegrable (fun z : ℂ => Real.log ‖z‖) := by
      refine log_li.mono (Real.measurable_log.comp measurable_norm).aestronglyMeasurable ?_
      filter_upwards with z; simp
    exact this.integrable_smul_right_of_hasCompactSupport cv sv
  have i2 : Integrable fun z => f z * Laplacian.laplacian u z :=
    (hf.continuous.mul cv).integrable_of_hasCompactSupport sv.mul_left
  have e1 : ricci β f u = ∫ z, ((1 - β) * (Real.log ‖z‖ * Laplacian.laplacian u z)
      + -(1 / 2) * (f z * Laplacian.laplacian u z)) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_ne] with z hz
    rw [log_density β f hz]; ring
  have e2 : ∫ z, curvature β f z * density β f z * u z = ∫ z, -(1 / 2) * (Laplacian.laplacian f z * u z) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_ne] with z hz
    rw [curv β f hf hz]; ring
  rw [e1, e2, integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, log_green hu2 hs, green hf hu2 hs]
  ring

end P214816

open OMA.S_mo_214816_c2 P214816 InnerProductSpace MeasureTheory Filter Topology in
open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_214816_c2.main := by
  intro β f hβ hf
  refine ⟨part1 β f hf, fun K => ⟨fun h u hu hs => ?_, fun h => ?_⟩⟩
  · rw [part1 β f hf u hu hs, ← integral_const_mul]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_ne] with z hz
    rw [h z hz]; ring
  · have cg : ∀ z : ℂ, z ≠ 0 → ContinuousAt (density β f) z := fun z hz =>
      (continuousAt_id.norm.rpow_const (Or.inl (norm_ne_zero_iff.2 hz))).mul hf.continuous.rexp.continuousAt
    let q : ℂ → ℝ := fun z => -(1 / 2) * Laplacian.laplacian f z - K * density β f z
    have cq : ∀ z : ℂ, z ≠ 0 → ContinuousAt q z := fun z hz =>
      (continuousAt_const.mul (lap_cont hf).continuousAt).sub (continuousAt_const.mul (cg z hz))
    have cq' : ContinuousOn q {0}ᶜ := fun z hz => (cq z hz).continuousWithinAt
    have hae := IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := (volume : Measure ℂ))
      (isOpen_compl_singleton (x := (0 : ℂ))) (f := q)
      (cq'.locallyIntegrableOn isOpen_compl_singleton.measurableSet) (by
        intro u hu hs ht
        have h1 := h u hu hs
        rw [part1 β f hf u hu hs] at h1
        have h1 := add_right_cancel h1
        have c1 : Continuous fun z => density β f z * u z := by
          refine continuous_of_tsupport fun z hz => ?_
          have : z ∈ tsupport u := closure_mono (Function.support_mul_subset_right _ _) hz
          exact (cg z (ht this)).mul hu.continuous.continuousAt
        have i1 : Integrable fun z => density β f z * u z := c1.integrable_of_hasCompactSupport hs.mul_left
        have i2 : Integrable fun z => -(1 / 2) * Laplacian.laplacian f z * u z :=
          ((continuous_const.mul (lap_cont hf)).mul hu.continuous).integrable_of_hasCompactSupport hs.mul_left
        have e2 : ∫ z, curvature β f z * density β f z * u z = ∫ z, -(1 / 2) * Laplacian.laplacian f z * u z := by
          refine integral_congr_ae ?_
          filter_upwards [ae_ne] with z hz
          rw [curv β f hf hz]
        rw [e2] at h1
        have e3 : ∀ z, u z • q z = -(1 / 2) * Laplacian.laplacian f z * u z - K * (density β f z * u z) := by
          intro z; simp only [q, smul_eq_mul]; ring
        simp only [e3]
        rw [integral_sub i2 (i1.const_mul K), integral_const_mul, h1, sub_self])
    intro z hz
    have hq : q z = 0 := by
      by_contra hne
      have ev : ∀ᶠ w in 𝓝 z, q w ≠ 0 ∧ w ≠ 0 := ((cq z hz).eventually_ne hne).and (isOpen_ne.mem_nhds hz)
      have : ∃ᵐ w : ℂ, q w ≠ 0 ∧ w ≠ 0 := by
        rw [frequently_ae_iff]
        exact (Measure.measure_pos_of_mem_nhds volume ev).ne'
      obtain ⟨w, hw, hw'⟩ := (this.and_eventually hae).exists
      exact hw.1 (hw' hw.2)
    have h2 := curv β f hf hz
    have h3 : curvature β f z * density β f z = K * density β f z := by
      rw [h2]; exact sub_eq_zero.1 hq
    exact mul_right_cancel₀ (density_pos β f hz).ne' h3
