import OMAStatements.S_mo_302541
import Mathlib

open MeasureTheory Set Topology
open scoped ContDiff

namespace M302541
open OMA.S_mo_302541

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Om : Set E := Metric.ball 0 1
lemma om_open : IsOpen Om := Metric.isOpen_ball
lemma cyl_open (T : ℝ) : IsOpen (cyl Om T) := isOpen_Ioo.prod om_open
lemma cyl_meas (T : ℝ) : MeasurableSet (cyl Om T) := (cyl_open T).measurableSet

lemma om_conn : IsConnected Om := (convex_ball (0:E) 1).isConnected ⟨0, by simp⟩
lemma om_bdd : Bornology.IsBounded Om := Metric.isBounded_ball

lemma om_smooth : HasSmoothBoundary Om := by
  intro p hp
  rw [frontier_ball (0:E) one_ne_zero] at hp
  have hp1 : ‖p‖ = 1 := by simpa using hp
  refine ⟨univ, Filter.univ_mem, fun x => ‖x‖ ^ 2 - 1, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_norm_sq ℝ).sub contDiff_const
  · simp [hp1]
  · intro h
    have h1 : HasFDerivAt (fun x : E => ‖x‖ ^ 2 - 1) (2 • innerSL ℝ p) p :=
      ((hasStrictFDerivAt_norm_sq p).hasFDerivAt).sub_const 1
    rw [h1.fderiv] at h
    have := congrArg (fun L : E →L[ℝ] ℝ => L p) h
    simp [hp1] at this
  · ext x
    simp only [Om, Metric.mem_ball, dist_zero_right, mem_inter_iff, mem_univ, and_true, true_and,
      mem_setOf_eq]
    constructor
    · intro hx; nlinarith [norm_nonneg x]
    · intro hx; nlinarith [norm_nonneg x]

/-- product of a continuous-on-O function with a continuous function supported in O -/
lemma cont_mul {V : Type*} [TopologicalSpace V] {O : Set V} (hO : IsOpen O) {f ψ : V → ℝ}
    (hf : ContinuousOn f O) (hψ : Continuous ψ) (hs : tsupport ψ ⊆ O) :
    Continuous (fun z => f z * ψ z) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ O
  · exact (hf.continuousAt (hO.mem_nhds hx)).mul hψ.continuousAt
  · have hx' : x ∉ tsupport ψ := fun h => hx (hs h)
    have h0 : (fun z => f z * ψ z) =ᶠ[𝓝 x] fun _ => 0 := by
      have : ∀ᶠ z in 𝓝 x, z ∈ (tsupport ψ)ᶜ := (isClosed_tsupport ψ).isOpen_compl.mem_nhds hx'
      filter_upwards [this] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
    exact (continuousAt_const).congr h0.symm

lemma integrable_mul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasureSpace V]
    [BorelSpace V] [FiniteDimensional ℝ V] [IsLocallyFiniteMeasure (volume : Measure V)]
    {O : Set V} (hO : IsOpen O) {f ψ : V → ℝ}
    (hf : ContinuousOn f O) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ O) :
    Integrable (fun z => f z * ψ z) := by
  apply (cont_mul hO hf hψ hs).integrable_of_hasCompactSupport
  exact hc.mul_left

lemma weak_of_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasureSpace V]
    [BorelSpace V] [FiniteDimensional ℝ V] [(volume : Measure V).IsAddHaarMeasure]
    {O : Set V} (hO : IsOpen O) (v : V) {f g : V → ℝ} (hf : ContDiffOn ℝ 1 f O)
    (hg : ∀ z ∈ O, g z = fderiv ℝ f z v) : IsWeakDeriv O v f g := by
  intro φ hφ hc hs
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hd : ContinuousOn (fun z => fderiv ℝ f z v) O :=
    (hf.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const
  have hφ' : Continuous (fun z => fderiv ℝ φ z v) :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hs' : tsupport (fun z => fderiv ℝ φ z v) ⊆ O := by
    refine subset_trans ?_ hs
    refine subset_trans ?_ (tsupport_fderiv_subset ℝ (f := φ))
    apply closure_mono
    intro z hz
    simp only [Function.mem_support] at hz ⊢
    intro h0; apply hz; rw [h0]; rfl
  have hc' : HasCompactSupport (fun z => fderiv ℝ φ z v) := by
    apply hc.mono'
    intro z hz
    apply support_fderiv_subset ℝ (f := φ)
    simp only [Function.mem_support] at hz ⊢
    intro h0; apply hz; rw [h0]; rfl
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure V))
    (f := f) (g := φ) (v := v)
    (integrable_mul hO hd hφ.continuous hc hs)
    (integrable_mul hO hf.continuousOn hφ' hc' hs')
    (integrable_mul hO hf.continuousOn hφ.continuous hc hs)
    (fun x hx => (hf.differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds (hs hx)))
    (fun x _ => (hφ1.differentiable one_ne_zero).differentiableAt)
  have e1 : ∫ z in O, f z * fderiv ℝ φ z v = ∫ z, f z * fderiv ℝ φ z v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have : z ∉ tsupport (fun z => fderiv ℝ φ z v) := fun h => hz (hs' h)
    rw [image_eq_zero_of_notMem_tsupport this, mul_zero]
  have e2 : ∫ z in O, g z * φ z = ∫ z, fderiv ℝ f z v * φ z := by
    rw [setIntegral_congr_fun hO.measurableSet (fun z hz => by rw [hg z hz])]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have : z ∉ tsupport φ := fun h => hz (hs h)
    rw [image_eq_zero_of_notMem_tsupport this, mul_zero]
  rw [e1, e2, key]

/-- Petrovskii for the triangular matrix -/
noncomputable def amat (b : ℝ × E → ℝ) : Fin 2 → Fin 2 → ℝ × E → ℝ :=
  fun i j z => if i = j then 1 else if i = 0 then b z else 0

lemma petrovskii (T : ℝ) (b : ℝ × E → ℝ) : IsPetrovskii Om T (amat b) := by
  refine ⟨1, one_pos, Filter.Eventually.of_forall ?_⟩
  intro z ξ lam h
  rw [Matrix.det_fin_two] at h
  simp [amat] at h
  have : lam = -(‖ξ‖ ^ 2 : ℝ) := by
    have h2 : (lam + (‖ξ‖ ^ 2 : ℝ)) = 0 := by
      push_cast
      exact h
    linear_combination h2
  rw [this, Complex.neg_re, Complex.ofReal_re]
  linarith
instance : (volume : Measure (ℝ × E)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

instance : IsFiniteMeasure (volume.restrict Om : Measure E) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact Metric.isBounded_ball.measure_lt_top⟩

lemma cyl_fin (T : ℝ) : volume (cyl Om T) < ⊤ :=
  (Bornology.IsBounded.prod (Metric.isBounded_Ioo 0 T) Metric.isBounded_ball).measure_lt_top

instance (T : ℝ) : IsFiniteMeasure (volume.restrict (cyl Om T)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact cyl_fin T⟩

noncomputable def q (z : ℝ × E) : ℝ := z.1 + ‖z.2‖ ^ 2
noncomputable def bfun (z : ℝ × E) : ℝ := Real.log (q z)

lemma q_pos {T : ℝ} {z : ℝ × E} (hz : z ∈ cyl Om T) : 0 < q z := by
  have := hz.1.1
  unfold q; positivity

lemma q_lt {T : ℝ} {z : ℝ × E} (hz : z ∈ cyl Om T) : q z < T + 1 := by
  have h1 := hz.1.2
  have h2 : ‖z.2‖ < 1 := by simpa [Om] using hz.2
  unfold q; nlinarith [norm_nonneg z.2]

lemma norm_lt {T : ℝ} {z : ℝ × E} (hz : z ∈ cyl Om T) : ‖z.2‖ < 1 := by simpa [Om] using hz.2

lemma q_contDiff : ContDiff ℝ ∞ q := by
  unfold q
  exact contDiff_fst.add ((contDiff_norm_sq ℝ).comp contDiff_snd)

noncomputable def qd (z : ℝ × E) : ℝ × E →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ E + (2 • innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ ℝ E)

lemma q_hasFDerivAt (z : ℝ × E) : HasFDerivAt q (qd z) z := by
  unfold q qd
  exact hasFDerivAt_fst.add
    (((hasStrictFDerivAt_norm_sq z.2).hasFDerivAt).comp z hasFDerivAt_snd)

lemma qd_t (z : ℝ × E) : qd z (1, 0) = 1 := by simp [qd]
lemma qd_x (z : ℝ × E) (k : Fin 3) : qd z (0, e k) = 2 * z.2 k := by
  simp [qd, e, EuclideanSpace.inner_single_right]

noncomputable def ck (k : Fin 3) : ℝ × E →L[ℝ] ℝ :=
  (EuclideanSpace.proj k).comp (ContinuousLinearMap.snd ℝ ℝ E)

lemma ck_apply (k : Fin 3) (z : ℝ × E) : ck k z = z.2 k := rfl
lemma ck_e (k l : Fin 3) : ck k (0, e l) = if k = l then 1 else 0 := by
  simp [ck, e]

noncomputable def bt (z : ℝ × E) : ℝ := 1 / q z
noncomputable def bk (k : Fin 3) (z : ℝ × E) : ℝ := 2 * z.2 k / q z
noncomputable def bkl (k l : Fin 3) (z : ℝ × E) : ℝ :=
  2 * (if k = l then 1 else 0) / q z - 4 * z.2 k * z.2 l / (q z) ^ 2

lemma b_fderiv_t {z : ℝ × E} (hz : q z ≠ 0) : fderiv ℝ bfun z (1, 0) = bt z := by
  have h := (q_hasFDerivAt z).log hz
  have : fderiv ℝ bfun z = (q z)⁻¹ • qd z := h.fderiv
  rw [this]; simp [qd_t, bt]

lemma b_fderiv_x {z : ℝ × E} (hz : q z ≠ 0) (k : Fin 3) : fderiv ℝ bfun z (0, e k) = bk k z := by
  have h := (q_hasFDerivAt z).log hz
  have : fderiv ℝ bfun z = (q z)⁻¹ • qd z := h.fderiv
  rw [this]; simp [qd_x, bk]; field_simp

lemma bk_fderiv_x {z : ℝ × E} (hz : q z ≠ 0) (k l : Fin 3) :
    fderiv ℝ (bk k) z (0, e l) = bkl k l z := by
  have hc : HasFDerivAt (fun z : ℝ × E => 2 * z.2 k) ((2:ℝ) • ck k) z :=
    ((ck k).hasFDerivAt).const_mul 2
  have hi : HasFDerivAt (fun z : ℝ × E => (q z)⁻¹) _ z :=
    (hasFDerivAt_inv hz).comp z (q_hasFDerivAt z)
  have h := hc.mul hi
  have e0 : bk k = fun z : ℝ × E => 2 * z.2 k * (q z)⁻¹ := by
    funext z; simp [bk, div_eq_mul_inv]
  rw [e0]
  have h' : HasFDerivAt (fun z : ℝ × E => 2 * z.2 k * (q z)⁻¹) _ z := h
  rw [h'.fderiv]
  simp [qd_x, ck_e, bkl]
  split_ifs <;> field_simp <;> try ring

lemma b_contDiffOn (T : ℝ) : ContDiffOn ℝ 1 bfun (cyl Om T) :=
  (q_contDiff.contDiffOn.log (fun z hz => (q_pos hz).ne')).of_le (by exact_mod_cast le_top)

lemma ck_contDiff (k : Fin 3) : ContDiff ℝ ∞ (fun z : ℝ × E => z.2 k) := (ck k).contDiff

lemma bk_contDiffOn (T : ℝ) (k : Fin 3) : ContDiffOn ℝ 1 (bk k) (cyl Om T) :=
  (((contDiff_const.mul (ck_contDiff k)).contDiffOn).div q_contDiff.contDiffOn
    (fun z hz => (q_pos hz).ne')).of_le (by exact_mod_cast le_top)

lemma q_contOn (T : ℝ) : ContinuousOn q (cyl Om T) := q_contDiff.continuous.continuousOn

lemma bt_contOn (T : ℝ) : ContinuousOn bt (cyl Om T) :=
  continuousOn_const.div (q_contOn T) (fun z hz => (q_pos hz).ne')

lemma bkl_contOn (T : ℝ) (k l : Fin 3) : ContinuousOn (bkl k l) (cyl Om T) := by
  have hk : ∀ k : Fin 3, ContinuousOn (fun z : ℝ × E => z.2 k) (cyl Om T) :=
    fun k => (ck_contDiff k).continuous.continuousOn
  unfold bkl
  exact (continuousOn_const.div (q_contOn T) (fun z hz => (q_pos hz).ne')).sub
    (((continuousOn_const.mul (hk k)).mul (hk l)).div ((q_contOn T).pow 2)
      (fun z hz => pow_ne_zero 2 (q_pos hz).ne'))

lemma coord_le (x : E) (k : Fin 3) : |x k| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x k

/-- pointwise bounds by `K / q` -/
lemma b_bound {T : ℝ} (hT : 0 < T) {z : ℝ × E} (hz : z ∈ cyl Om T) :
    ‖bfun z‖ ≤ ((T + 1) ^ 2 + 6) * ‖bt z‖ := by
  have hq := q_pos hz
  have hq2 := q_lt hz
  have h1 : |Real.log (q z)| ≤ q z + 1 / q z := by
    rw [abs_le]
    constructor
    · have := Real.log_le_sub_one_of_pos (one_div_pos.mpr hq)
      rw [one_div, Real.log_inv] at this
      rw [one_div]; linarith
    · have := Real.log_le_sub_one_of_pos hq
      have : 0 < 1 / q z := one_div_pos.mpr hq
      linarith
  have h2 : q z ≤ (T + 1) ^ 2 * (1 / q z) := by
    rw [mul_one_div, le_div_iff₀ hq]; nlinarith
  have h3 : 0 < 1 / q z := one_div_pos.mpr hq
  simp only [bfun, bt, Real.norm_eq_abs, abs_of_pos h3]
  nlinarith

lemma bk_bound {T : ℝ} (hT : 0 < T) {z : ℝ × E} (hz : z ∈ cyl Om T) (k : Fin 3) :
    ‖bk k z‖ ≤ ((T + 1) ^ 2 + 6) * ‖bt z‖ := by
  have hq := q_pos hz
  have h3 : 0 < 1 / q z := one_div_pos.mpr hq
  have hx := coord_le z.2 k
  have hn := norm_lt hz
  simp only [bk, bt, Real.norm_eq_abs, abs_of_pos h3, abs_div, abs_mul, abs_of_pos hq]
  rw [div_le_iff₀ hq]
  have : ((T + 1) ^ 2 + 6) * (1 / q z) * q z = (T + 1) ^ 2 + 6 := by field_simp
  rw [this]
  norm_num
  nlinarith [sq_nonneg (T + 1)]

lemma bkl_bound {T : ℝ} (hT : 0 < T) {z : ℝ × E} (hz : z ∈ cyl Om T) (k l : Fin 3) :
    ‖bkl k l z‖ ≤ ((T + 1) ^ 2 + 6) * ‖bt z‖ := by
  have hq := q_pos hz
  have h3 : 0 < 1 / q z := one_div_pos.mpr hq
  have hxk := coord_le z.2 k
  have hxl := coord_le z.2 l
  have hn : ‖z.2‖ ^ 2 ≤ q z := by unfold q; linarith [hz.1.1]
  have hkl : |z.2 k * z.2 l| ≤ q z := by
    rw [abs_mul]
    calc |z.2 k| * |z.2 l| ≤ ‖z.2‖ * ‖z.2‖ :=
          mul_le_mul hxk hxl (abs_nonneg _) (norm_nonneg _)
      _ ≤ q z := by nlinarith
  have e1 : bkl k l z = (2 * (if k = l then 1 else 0) - 4 * (z.2 k * z.2 l) / q z) * (1 / q z) := by
    unfold bkl; field_simp
  have h4 : |4 * (z.2 k * z.2 l) / q z| ≤ 4 := by
    rw [abs_div, abs_mul, abs_of_pos hq, div_le_iff₀ hq]
    have : |(4:ℝ)| = 4 := by norm_num
    rw [this]; linarith
  have h5 : |(2:ℝ) * (if k = l then 1 else 0)| ≤ 2 := by
    split_ifs <;> norm_num
  simp only [bt, Real.norm_eq_abs, abs_of_pos h3]
  rw [e1, abs_mul, abs_of_pos h3]
  apply mul_le_mul_of_nonneg_right _ h3.le
  calc _ ≤ |(2:ℝ) * (if k = l then 1 else 0)| + |4 * (z.2 k * z.2 l) / q z| := abs_sub _ _
    _ ≤ 2 + 4 := add_le_add h5 h4
    _ ≤ _ := by nlinarith [sq_nonneg (T + 1)]

lemma null_axis : ∀ᵐ z : ℝ × E ∂(volume : Measure (ℝ × E)), z.2 ≠ 0 := by
  rw [ae_iff]
  have : {z : ℝ × E | ¬ z.2 ≠ 0} = (univ : Set ℝ) ×ˢ ({0} : Set E) := by
    ext z; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod]
  simp

lemma amgm {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    1 / (t + r ^ 2) ^ 2 ≤ t ^ (-(3/4) : ℝ) * r ^ (-(5/2) : ℝ) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 3/8) (w₂ := 5/8) (p₁ := t) (p₂ := r ^ 2)
    (by norm_num) (by norm_num) ht.le (by positivity) (by norm_num)
  have hA : 0 < t ^ ((3:ℝ)/8) := Real.rpow_pos_of_pos ht _
  have hB : 0 < (r ^ 2) ^ ((5:ℝ)/8) := Real.rpow_pos_of_pos (by positivity) _
  have h1 : t ^ ((3:ℝ)/8) * (r ^ 2) ^ ((5:ℝ)/8) ≤ t + r ^ 2 := by nlinarith [sq_nonneg r]
  have h2 : (t ^ ((3:ℝ)/8) * (r ^ 2) ^ ((5:ℝ)/8)) ^ 2 ≤ (t + r ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have eA : (t ^ ((3:ℝ)/8)) ^ 2 = t ^ ((3:ℝ)/4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
  have eB : ((r ^ 2) ^ ((5:ℝ)/8)) ^ 2 = r ^ ((5:ℝ)/2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast r 2,
      ← Real.rpow_mul hr.le]; norm_num
  rw [mul_pow, eA, eB] at h2
  rw [Real.rpow_neg ht.le, Real.rpow_neg hr.le, ← mul_inv, one_div]
  exact inv_anti₀ (by positivity) h2

lemma int_t (T : ℝ) (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => t ^ (-(3/4) : ℝ)) (Ioo 0 T) := by
  have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) (r := -(3/4)) (by norm_num)
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp this

lemma int_x : IntegrableOn (fun x : E => ‖x‖ ^ (-(5/2) : ℝ)) Om := by
  have h := integrable_fun_norm_addHaar (volume : Measure E) (F := ℝ)
    (f := (Iio (1:ℝ)).indicator (fun y : ℝ => y ^ (-(5/2) : ℝ)))
  have e1 : (fun x : E => (Iio (1:ℝ)).indicator (fun y : ℝ => y ^ (-(5/2) : ℝ)) ‖x‖) =
      Om.indicator (fun x : E => ‖x‖ ^ (-(5/2) : ℝ)) := by
    funext x
    by_cases hx : ‖x‖ < 1
    · rw [indicator_of_mem (by simpa using hx), indicator_of_mem (by simpa [Om] using hx)]
    · rw [indicator_of_notMem (by simpa using hx), indicator_of_notMem (by simpa [Om] using hx)]
  rw [e1, integrable_indicator_iff Metric.isOpen_ball.measurableSet] at h
  rw [h]
  have h2 : IntegrableOn (fun y : ℝ => y ^ (-(1/2) : ℝ)) (Ioo 0 1) := by
    have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(1/2)) (by norm_num)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp this
  have h3 : Integrable ((Ioo (0:ℝ) 1).indicator (fun y : ℝ => y ^ (-(1/2) : ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr h2
  refine (h3.integrableOn (s := Ioi 0)).congr_fun ?_ measurableSet_Ioi
  intro y hy
  have hy0 : (0:ℝ) < y := hy
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  have e3 : (3 - 1 : ℕ) = 2 := rfl
  rw [e3]
  by_cases h1 : y < 1
  · have hm : y ∈ Ioo (0:ℝ) 1 := ⟨hy0, h1⟩
    have hm2 : y ∈ Iio (1:ℝ) := h1
    rw [indicator_of_mem hm, indicator_of_mem hm2]
    rw [← Real.rpow_natCast, ← Real.rpow_add hy0]; norm_num
  · have hm : y ∉ Ioo (0:ℝ) 1 := fun h => h1 h.2
    have hm2 : y ∉ Iio (1:ℝ) := h1
    rw [indicator_of_notMem hm, indicator_of_notMem hm2]
    simp

lemma restrict_cyl (T : ℝ) : (volume.restrict (cyl Om T) : Measure (ℝ × E)) =
    ((volume.restrict (Ioo 0 T) : Measure ℝ).prod (volume.restrict Om : Measure E)) := by
  rw [Measure.prod_restrict]; rfl

lemma bt_memLp (T : ℝ) (hT : 0 < T) : MemLp bt 2 (volume.restrict (cyl Om T)) := by
  have hm : AEStronglyMeasurable bt (volume.restrict (cyl Om T)) :=
    (bt_contOn T).aestronglyMeasurable (cyl_meas T)
  rw [memLp_two_iff_integrable_sq hm]
  have hH : Integrable (fun z : ℝ × E => z.1 ^ (-(3/4) : ℝ) * ‖z.2‖ ^ (-(5/2) : ℝ))
      (volume.restrict (cyl Om T)) := by
    rw [restrict_cyl]
    exact Integrable.mul_prod (int_t T hT) int_x
  refine hH.mono' (hm.pow 2) ?_
  have h0 : ∀ᵐ z : ℝ × E ∂(volume.restrict (cyl Om T)), z.2 ≠ 0 :=
    ae_restrict_of_ae null_axis
  filter_upwards [h0, ae_restrict_mem (cyl_meas T)] with z hz0 hz
  have ht : 0 < z.1 := hz.1.1
  have hr : 0 < ‖z.2‖ := norm_pos_iff.mpr hz0
  have := amgm ht hr
  simp only [bt, q, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity), div_pow, one_pow]
  exact this

lemma memLp_of_bound {T : ℝ} (hT : 0 < T) {f : ℝ × E → ℝ} (hc : ContinuousOn f (cyl Om T))
    (hb : ∀ z ∈ cyl Om T, ‖f z‖ ≤ ((T + 1) ^ 2 + 6) * ‖bt z‖) :
    MemLp f 2 (volume.restrict (cyl Om T)) :=
  (bt_memLp T hT).of_le_mul (hc.aestronglyMeasurable (cyl_meas T))
    ((ae_restrict_mem (cyl_meas T)).mono hb)

lemma b_sobolev (T : ℝ) (hT : 0 < T) :
    IsParabolicSobolev Om T bfun bt bk bkl where
  memLp := memLp_of_bound hT (b_contDiffOn T).continuousOn (fun z hz => b_bound hT hz)
  memLp_t := memLp_of_bound hT (bt_contOn T) (fun z hz => by
    have : (1:ℝ) ≤ (T + 1) ^ 2 + 6 := by nlinarith [sq_nonneg (T + 1)]
    nlinarith [norm_nonneg (bt z)])
  memLp_grad k := memLp_of_bound hT (bk_contDiffOn T k).continuousOn (fun z hz => bk_bound hT hz k)
  memLp_hess k l := memLp_of_bound hT (bkl_contOn T k l) (fun z hz => bkl_bound hT hz k l)
  weak_t := weak_of_smooth (cyl_open T) _ (b_contDiffOn T)
    (fun z hz => (b_fderiv_t (q_pos hz).ne').symm)
  weak_grad k := weak_of_smooth (cyl_open T) _ (b_contDiffOn T)
    (fun z hz => (b_fderiv_x (q_pos hz).ne' k).symm)
  weak_hess k l := weak_of_smooth (cyl_open T) _ (bk_contDiffOn T k)
    (fun z hz => (bk_fderiv_x (q_pos hz).ne' k l).symm)

lemma const_sobolev (T : ℝ) (c : ℝ) :
    IsParabolicSobolev Om T (fun _ => c) (fun _ => 0) (fun _ _ => 0) (fun _ _ _ => 0) where
  memLp := memLp_const c
  memLp_t := memLp_const 0
  memLp_grad _ := memLp_const 0
  memLp_hess _ _ := memLp_const 0
  weak_t := weak_of_smooth (cyl_open T) _ contDiffOn_const (fun z _ => by simp)
  weak_grad _ := weak_of_smooth (cyl_open T) _ contDiffOn_const (fun z _ => by simp)
  weak_hess _ _ := weak_of_smooth (cyl_open T) _ contDiffOn_const (fun z _ => by simp)

lemma amat_class (T : ℝ) (hT : 0 < T) (i j : Fin 2) :
    ∃ at' Da D2a, IsParabolicSobolev Om T (amat bfun i j) at' Da D2a := by
  by_cases hij : i = j
  · rw [show amat bfun i j = fun _ => (1:ℝ) from by funext z; simp [amat, hij]]
    exact ⟨_, _, _, const_sobolev T 1⟩
  · by_cases hi : i = 0
    · subst hi
      rw [show amat bfun 0 j = bfun from by funext z; simp [amat, hij]]
      exact ⟨_, _, _, b_sobolev T hT⟩
    · rw [show amat bfun i j = fun _ => (0:ℝ) from by funext z; simp [amat, hij, hi]]
      exact ⟨_, _, _, const_sobolev T 0⟩

/-! ### test functions -/

noncomputable def P (θ : ℝ → ℝ) (F : E → ℝ) : ℝ × E → ℝ := fun z => θ z.1 * F z.2
noncomputable def Dk (F : E → ℝ) (k : Fin 3) : E → ℝ := fun x => fderiv ℝ F x (e k)
noncomputable def Lap (F : E → ℝ) : E → ℝ := fun x => ∑ k, Dk (Dk F k) k x

lemma P_contDiff {θ : ℝ → ℝ} {F : E → ℝ} (hθ : ContDiff ℝ ∞ θ) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (P θ F) := (hθ.comp contDiff_fst).mul (hF.comp contDiff_snd)

lemma P_hasFDerivAt {θ : ℝ → ℝ} {F : E → ℝ} (hθ : Differentiable ℝ θ) (hF : Differentiable ℝ F)
    (z : ℝ × E) : HasFDerivAt (P θ F)
      (θ z.1 • (fderiv ℝ F z.2).comp (ContinuousLinearMap.snd ℝ ℝ E) +
        F z.2 • (fderiv ℝ θ z.1).comp (ContinuousLinearMap.fst ℝ ℝ E)) z := by
  have h1 : HasFDerivAt (fun z : ℝ × E => θ z.1) _ z :=
    (hθ z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : ℝ × E => F z.2) _ z :=
    (hF z.2).hasFDerivAt.comp z hasFDerivAt_snd
  exact h1.mul h2

lemma P_fderiv_x {θ : ℝ → ℝ} {F : E → ℝ} (hθ : Differentiable ℝ θ) (hF : Differentiable ℝ F)
    (z : ℝ × E) (k : Fin 3) : fderiv ℝ (P θ F) z (0, e k) = P θ (Dk F k) z := by
  rw [(P_hasFDerivAt hθ hF z).fderiv]; simp [P, Dk]

lemma P_fderiv_t {θ : ℝ → ℝ} {F : E → ℝ} (hθ : Differentiable ℝ θ) (hF : Differentiable ℝ F)
    (z : ℝ × E) : fderiv ℝ (P θ F) z (1, 0) = P (deriv θ) F z := by
  rw [(P_hasFDerivAt hθ hF z).fderiv]; simp [P, mul_comm]

lemma Dk_contDiff {F : E → ℝ} (hF : ContDiff ℝ ∞ F) (k : Fin 3) : ContDiff ℝ ∞ (Dk F k) :=
  (hF.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

lemma Lap_contDiff {F : E → ℝ} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (Lap F) :=
  ContDiff.sum (fun k _ => Dk_contDiff (Dk_contDiff hF k) k)

lemma Dk_zero {F : E → ℝ} {r : ℝ} (h0 : ∀ x, r < ‖x‖ → F x = 0) (k : Fin 3) :
    ∀ x, r < ‖x‖ → Dk F k x = 0 := by
  intro x hx
  have ho : IsOpen {y : E | r < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have : F =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
    filter_upwards [ho.mem_nhds hx] with y hy using h0 y hy
  simp [Dk, this.fderiv_eq]

lemma Lap_zero {F : E → ℝ} {r : ℝ} (h0 : ∀ x, r < ‖x‖ → F x = 0) :
    ∀ x, r < ‖x‖ → Lap F x = 0 := by
  intro x hx
  simp [Lap, Dk_zero (Dk_zero h0 _) _ x hx]

lemma bdd_of_zero_out {F : E → ℝ} {r : ℝ} (hF : Continuous F) (h0 : ∀ x, r < ‖x‖ → F x = 0) :
    ∃ C, ∀ x, ‖F x‖ ≤ C := by
  have hc : HasCompactSupport F :=
    HasCompactSupport.intro (isCompact_closedBall (0:E) r) (fun x hx => h0 x (by simpa using hx))
  exact hc.exists_bound_of_continuous hF

lemma deriv_zero_of_const {Θ : ℝ → ℝ} {c : ℝ} {s : Set ℝ} (hs : IsOpen s) (h : ∀ t ∈ s, Θ t = c)
    {t : ℝ} (ht : t ∈ s) : deriv Θ t = 0 := by
  have : Θ =ᶠ[𝓝 t] fun _ => c := by
    filter_upwards [hs.mem_nhds ht] with y hy using h y hy
  rw [this.deriv_eq]; simp

lemma P_support {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {θ : ℝ → ℝ} {F : E → ℝ}
    (h1 : ∀ t, t < ε ^ 2 / 2 → θ t = 0) (h2 : ∀ t, ε ^ 2 < t → θ t = 0)
    (h0 : ∀ x, ε < ‖x‖ → F x = 0) :
    HasCompactSupport (P θ F) ∧ tsupport (P θ F) ⊆ cyl Om 1 := by
  have hsub : Function.support (P θ F) ⊆ Icc (ε ^ 2 / 2) (ε ^ 2) ×ˢ Metric.closedBall (0:E) ε := by
    intro z hz
    simp only [Function.mem_support, P] at hz
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_contra hc; exact hz (by rw [h1 _ (not_le.mp hc), zero_mul])
    · by_contra hc; exact hz (by rw [h2 _ (not_le.mp hc), zero_mul])
    · by_contra hc
      exact hz (by rw [h0 _ (by simpa using hc), mul_zero])
  have hK : IsCompact (Icc (ε ^ 2 / 2) (ε ^ 2) ×ˢ Metric.closedBall (0:E) ε) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hts : tsupport (P θ F) ⊆ Icc (ε ^ 2 / 2) (ε ^ 2) ×ˢ Metric.closedBall (0:E) ε :=
    closure_minimal hsub hK.isClosed
  refine ⟨hK.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans ?_⟩
  intro z hz
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have := hz.1.1; nlinarith
  · have := hz.1.2; nlinarith
  · have : ‖z.2‖ ≤ ε := by simpa using hz.2
    simp only [Om, Metric.mem_ball, dist_zero_right]; linarith

lemma int_mul {f ψ : ℝ × E → ℝ} (hf : MemLp f 2 (volume.restrict (cyl Om 1)))
    (hψ : Continuous ψ) (hb : ∃ C, ∀ z, ‖ψ z‖ ≤ C) :
    Integrable (fun z => f z * ψ z) (volume.restrict (cyl Om 1)) := by
  obtain ⟨C, hC⟩ := hb
  exact (hf.integrable (by norm_num)).mul_bdd hψ.aestronglyMeasurable
    (Filter.Eventually.of_forall hC)

lemma key_identity {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {Θ : ℝ → ℝ} {g : E → ℝ}
    (hΘ : ContDiff ℝ ∞ Θ) (hΘ1 : ∀ t, t < ε ^ 2 / 2 → Θ t = 1) (hΘ0 : ∀ t, ε ^ 2 < t → Θ t = 0)
    (hΘb : ∀ t, |Θ t| ≤ 1) (hg : ContDiff ℝ ∞ g) (hg0 : ∀ x, ε < ‖x‖ → g x = 0)
    {u₀ : Fin 2 → E → ℝ} {u ut : Fin 2 → ℝ × E → ℝ} {Du : Fin 2 → Fin 3 → ℝ × E → ℝ}
    {D2u : Fin 2 → Fin 3 → Fin 3 → ℝ × E → ℝ}
    (S : IsSolution Om 1 (amat bfun) u₀ u ut Du D2u) :
    ∫ z in cyl Om 1, ut 1 z * (P (deriv Θ) g z + P Θ (Lap g) z) =
      - ∫ x in Om, u₀ 1 x * (Θ 0 * Lap g x) := by
  obtain ⟨hΘd, hθ'⟩ := contDiff_infty_iff_deriv.mp hΘ
  have hθd : Differentiable ℝ (deriv Θ) := hθ'.differentiable (by simp)
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hθ1 : ∀ t, t < ε ^ 2 / 2 → deriv Θ t = 0 := fun t ht =>
    deriv_zero_of_const isOpen_Iio (fun s hs => hΘ1 s hs) (show t ∈ Iio (ε ^ 2 / 2) from ht)
  have hθ2 : ∀ t, ε ^ 2 < t → deriv Θ t = 0 := fun t ht =>
    deriv_zero_of_const isOpen_Ioi (fun s hs => hΘ0 s hs) (show t ∈ Ioi (ε ^ 2) from ht)
  have Sb := S.sobolev 1
  -- spatial integrations by parts
  have hk : ∀ k : Fin 3, ∫ z in cyl Om 1, u 1 z * P (deriv Θ) (Dk (Dk g k) k) z =
      ∫ z in cyl Om 1, D2u 1 k k z * P (deriv Θ) g z := by
    intro k
    have hG := Dk_contDiff hg k
    obtain ⟨c1, s1⟩ := P_support hε hε1 hθ1 hθ2 (Dk_zero hg0 k)
    obtain ⟨c2, s2⟩ := P_support hε hε1 hθ1 hθ2 hg0
    have A := Sb.weak_grad k (P (deriv Θ) (Dk g k)) (P_contDiff hθ' hG) c1 s1
    have B := Sb.weak_hess k k (P (deriv Θ) g) (P_contDiff hθ' hg) c2 s2
    simp only [P_fderiv_x hθd (hG.differentiable (by simp))] at A
    simp only [P_fderiv_x hθd hgd] at B
    rw [A, B, neg_neg]
  have hL := Lap_contDiff hg
  have I := S.initial 1 (P Θ (Lap g)) (P_contDiff hΘ hL) ⟨(ε ^ 2 + 1) / 2, by nlinarith, by
    intro t x ht
    have : ε ^ 2 < t := by nlinarith
    simp [P, hΘ0 t this]⟩
  simp only [P_fderiv_t hΘd (hL.differentiable (by simp))] at I
  have eq1 : ∀ᵐ z ∂(volume.restrict (cyl Om 1)), ut 1 z = ∑ k, D2u 1 k k z := by
    filter_upwards [S.equation 1] with z hz
    rw [hz]; simp [Fin.sum_univ_two, amat]
  -- integrability
  have bθg : ∃ C, ∀ z, ‖P (deriv Θ) g z‖ ≤ C :=
    (P_support hε hε1 hθ1 hθ2 hg0).1.exists_bound_of_continuous (P_contDiff hθ' hg).continuous
  have bθL : ∀ k, ∃ C, ∀ z, ‖P (deriv Θ) (Dk (Dk g k) k) z‖ ≤ C := fun k =>
    (P_support hε hε1 hθ1 hθ2 (Dk_zero (Dk_zero hg0 k) k)).1.exists_bound_of_continuous
      (P_contDiff hθ' (Dk_contDiff (Dk_contDiff hg k) k)).continuous
  have bΘL : ∃ C, ∀ z, ‖P Θ (Lap g) z‖ ≤ C := by
    obtain ⟨C, hC⟩ := bdd_of_zero_out hL.continuous (Lap_zero hg0)
    refine ⟨C, fun z => ?_⟩
    have h1 := hC z.2
    have h2 := hΘb z.1
    simp only [P, norm_mul, Real.norm_eq_abs] at h1 ⊢
    calc |Θ z.1| * |Lap g z.2| ≤ 1 * C := mul_le_mul h2 h1 (abs_nonneg _) zero_le_one
      _ = C := one_mul C
  have bθLap : ∃ C, ∀ z, ‖P (deriv Θ) (Lap g) z‖ ≤ C :=
    (P_support hε hε1 hθ1 hθ2 (Lap_zero hg0)).1.exists_bound_of_continuous
      (P_contDiff hθ' hL).continuous
  have i1 := int_mul Sb.memLp (P_contDiff hθ' hL).continuous bθLap
  have i2 := int_mul Sb.memLp_t (P_contDiff hΘ hL).continuous bΘL
  have i3 := int_mul Sb.memLp_t (P_contDiff hθ' hg).continuous bθg
  have i4 : ∀ k, Integrable (fun z => u 1 z * P (deriv Θ) (Dk (Dk g k) k) z)
      (volume.restrict (cyl Om 1)) := fun k =>
    int_mul Sb.memLp (P_contDiff hθ' (Dk_contDiff (Dk_contDiff hg k) k)).continuous (bθL k)
  have i5 : ∀ k, Integrable (fun z => D2u 1 k k z * P (deriv Θ) g z)
      (volume.restrict (cyl Om 1)) := fun k =>
    int_mul (Sb.memLp_hess k k) (P_contDiff hθ' hg).continuous bθg
  rw [integral_add i1 i2] at I
  -- ∫ u Θ' Lap g = ∫ ut Θ' g
  have e2 : ∫ z in cyl Om 1, u 1 z * P (deriv Θ) (Lap g) z =
      ∫ z in cyl Om 1, ut 1 z * P (deriv Θ) g z := by
    have a1 : ∀ z, u 1 z * P (deriv Θ) (Lap g) z =
        ∑ k, u 1 z * P (deriv Θ) (Dk (Dk g k) k) z := by
      intro z; simp only [P, Lap, Finset.mul_sum]
    have a2 : ∀ᵐ z ∂(volume.restrict (cyl Om 1)), ut 1 z * P (deriv Θ) g z =
        ∑ k, D2u 1 k k z * P (deriv Θ) g z := by
      filter_upwards [eq1] with z hz
      rw [hz, Finset.sum_mul]
    rw [integral_congr_ae a2]
    simp only [a1]
    rw [integral_finset_sum _ (fun k _ => i4 k), integral_finset_sum _ (fun k _ => i5 k)]
    exact Finset.sum_congr rfl (fun k _ => hk k)
  have e3 : ∫ z in cyl Om 1, ut 1 z * (P (deriv Θ) g z + P Θ (Lap g) z) =
      (∫ z in cyl Om 1, ut 1 z * P (deriv Θ) g z) + ∫ z in cyl Om 1, ut 1 z * P Θ (Lap g) z := by
    rw [← integral_add i3 i2]
    congr 1; funext z; ring
  rw [e3, ← e2, I]
  rfl

/-! ### volumes -/

noncomputable def V : ℝ := (volume (Metric.ball (0:E) 1)).toReal

lemma V_pos : 0 < V := by
  unfold V
  exact ENNReal.toReal_pos (Metric.measure_ball_pos volume (0:E) one_pos).ne'
    (Metric.isBounded_ball.measure_lt_top).ne

lemma vol_cball {r : ℝ} (hr : 0 ≤ r) : (volume (Metric.closedBall (0:E) r)).toReal = r ^ 3 * V := by
  rw [Measure.addHaar_closedBall volume (0:E) hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp [V]

lemma int_le_ball {F : E → ℝ} {c r : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) (hF : ∀ x, F x ≤ c)
    (h0 : ∀ x, r < ‖x‖ → F x ≤ 0) : ∫ x in Om, F x ≤ c * (r ^ 3 * V) := by
  by_cases hi : Integrable F (volume.restrict Om)
  · have hfin : volume (Metric.closedBall (0:E) r) ≠ ⊤ :=
      (Metric.isBounded_closedBall.measure_lt_top).ne
    have hi2 : Integrable ((Metric.closedBall (0:E) r).indicator (fun _ => c))
        (volume.restrict Om) :=
      (integrable_const c).indicator Metric.isClosed_closedBall.measurableSet
    have h1 : ∫ x in Om, F x ≤ ∫ x in Om, (Metric.closedBall (0:E) r).indicator (fun _ => c) x := by
      apply integral_mono hi hi2
      intro x
      by_cases hx : x ∈ Metric.closedBall (0:E) r
      · rw [indicator_of_mem hx]; exact hF x
      · rw [indicator_of_notMem hx]; exact h0 x (by simpa using hx)
    rw [integral_indicator_const _ Metric.isClosed_closedBall.measurableSet] at h1
    have h2 : (volume.restrict Om).real (Metric.closedBall (0:E) r) ≤ r ^ 3 * V := by
      rw [← vol_cball hr]
      exact ENNReal.toReal_mono hfin (Measure.restrict_le_self _)
    calc ∫ x in Om, F x ≤ (volume.restrict Om).real (Metric.closedBall (0:E) r) • c := h1
      _ = c * (volume.restrict Om).real (Metric.closedBall (0:E) r) := by rw [smul_eq_mul, mul_comm]
      _ ≤ c * (r ^ 3 * V) := mul_le_mul_of_nonneg_left h2 hc
  · rw [integral_undef hi]
    have := V_pos
    positivity

lemma int_ge_ball {F : E → ℝ} {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hi : Integrable F (volume.restrict Om)) (hF : ∀ x, 0 ≤ F x)
    (h1 : ∀ x, ‖x‖ ≤ r → 1 ≤ F x) : r ^ 3 * V ≤ ∫ x in Om, F x := by
  have hi2 : Integrable ((Metric.closedBall (0:E) r).indicator (fun _ => (1:ℝ)))
      (volume.restrict Om) :=
    (integrable_const 1).indicator Metric.isClosed_closedBall.measurableSet
  have h2 : ∫ x in Om, (Metric.closedBall (0:E) r).indicator (fun _ => (1:ℝ)) x ≤ ∫ x in Om, F x := by
    apply integral_mono hi2 hi
    intro x
    by_cases hx : x ∈ Metric.closedBall (0:E) r
    · rw [indicator_of_mem hx]; exact h1 x (by simpa using hx)
    · rw [indicator_of_notMem hx]; exact hF x
  rw [integral_indicator_const _ Metric.isClosed_closedBall.measurableSet] at h2
  have h3 : (volume.restrict Om).real (Metric.closedBall (0:E) r) = r ^ 3 * V := by
    rw [← vol_cball hr, Measure.real,
      Measure.restrict_apply Metric.isClosed_closedBall.measurableSet]
    congr 2
    apply inter_eq_left.mpr
    intro x hx
    have : ‖x‖ ≤ r := by simpa using hx
    simp only [Om, Metric.mem_ball, dist_zero_right]; linarith
  rw [h3] at h2
  simpa using h2

/-! ### the estimate -/

noncomputable def J (u ut : Fin 2 → ℝ × E → ℝ) (Du : Fin 2 → Fin 3 → ℝ × E → ℝ)
    (D2u : Fin 2 → Fin 3 → Fin 3 → ℝ × E → ℝ) (i : Fin 2) (z : ℝ × E) : ℝ :=
  u i z ^ 2 + ut i z ^ 2 + ∑ k, Du i k z ^ 2 + ∑ k, ∑ l, D2u i k l z ^ 2

lemma J_nonneg (u ut : Fin 2 → ℝ × E → ℝ) (Du : Fin 2 → Fin 3 → ℝ × E → ℝ)
    (D2u : Fin 2 → Fin 3 → Fin 3 → ℝ × E → ℝ) (i : Fin 2) (z : ℝ × E) : 0 ≤ J u ut Du D2u i z := by
  unfold J
  have h1 : 0 ≤ ∑ k, Du i k z ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have h2 : 0 ≤ ∑ k, ∑ l, D2u i k l z ^ 2 :=
    Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun l _ => sq_nonneg _))
  positivity

lemma J_int {u₀ : Fin 2 → E → ℝ} {u ut : Fin 2 → ℝ × E → ℝ} {Du : Fin 2 → Fin 3 → ℝ × E → ℝ}
    {D2u : Fin 2 → Fin 3 → Fin 3 → ℝ × E → ℝ}
    (S : IsSolution Om 1 (amat bfun) u₀ u ut Du D2u) (i : Fin 2) :
    Integrable (J u ut Du D2u i) (volume.restrict (cyl Om 1)) := by
  have Sb := S.sobolev i
  unfold J
  exact ((Sb.memLp.integrable_sq.add Sb.memLp_t.integrable_sq).add
    (integrable_finsetSum _ (fun k _ => (Sb.memLp_grad k).integrable_sq))).add
    (integrable_finsetSum _ (fun k _ => integrable_finsetSum _
      (fun l _ => (Sb.memLp_hess k l).integrable_sq)))

lemma vol_S {ε : ℝ} (hε : 0 < ε) :
    (volume (Icc (0:ℝ) (ε ^ 2) ×ˢ Metric.closedBall (0:E) ε)).toReal = ε ^ 5 * V := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, vol_cball hε.le,
    Real.volume_Icc, ENNReal.toReal_ofReal (by rw [sub_zero]; positivity)]
  ring

lemma estimate {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {Θ : ℝ → ℝ} {g : E → ℝ}
    (hΘ : ContDiff ℝ ∞ Θ) (hΘ1 : ∀ t, t < ε ^ 2 / 2 → Θ t = 1) (hΘ0 : ∀ t, ε ^ 2 < t → Θ t = 0)
    (hg : ContDiff ℝ ∞ g) (hg0 : ∀ x, ε < ‖x‖ → g x = 0)
    {K B s CN : ℝ} (hK : ∀ z, |P (deriv Θ) g z + P Θ (Lap g) z| ≤ K) (hB : 0 < B)
    (hlog : Real.log (2 * ε ^ 2) ≤ -B) (hs : 0 < s)
    {u₀ : Fin 2 → E → ℝ} {u ut : Fin 2 → ℝ × E → ℝ} {Du : Fin 2 → Fin 3 → ℝ × E → ℝ}
    {D2u : Fin 2 → Fin 3 → Fin 3 → ℝ × E → ℝ}
    (S : IsSolution Om 1 (amat bfun) u₀ u ut Du D2u)
    (hest : ∑ i, ∫ z in cyl Om 1, J u ut Du D2u i z ≤ CN) :
    |∫ z in cyl Om 1, ut 1 z * (P (deriv Θ) g z + P Θ (Lap g) z)| ≤
      (1 / (2 * B)) * (6 * s * CN + K ^ 2 * (ε ^ 5 * V) / s) := by
  obtain ⟨hΘd, hθ'⟩ := contDiff_infty_iff_deriv.mp hΘ
  have hL := Lap_contDiff hg
  set ψ : ℝ × E → ℝ := fun z => P (deriv Θ) g z + P Θ (Lap g) z with hψ
  have hψc : Continuous ψ := ((P_contDiff hθ' hg).add (P_contDiff hΘ hL)).continuous
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK 0)
  set Sε : Set (ℝ × E) := Icc (0:ℝ) (ε ^ 2) ×ˢ Metric.closedBall (0:E) ε with hSε
  have hSm : MeasurableSet Sε := measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet
  set R : ℝ × E → ℝ := fun z =>
    (1 / (2 * B)) * (s * (6 * J u ut Du D2u 0 z) + Sε.indicator (fun _ => K ^ 2) z / s) with hR
  have hRi : Integrable R (volume.restrict (cyl Om 1)) := by
    apply Integrable.const_mul
    exact (((J_int S 0).const_mul 6).const_mul s).add
      (((integrable_const (K ^ 2)).indicator hSm).div_const s)
  have eq0 : ∀ᵐ z ∂(volume.restrict (cyl Om 1)),
      ut 0 z = (∑ k, D2u 0 k k z) + bfun z * ∑ k, D2u 1 k k z := by
    filter_upwards [S.equation 0] with z hz
    rw [hz]; simp [Fin.sum_univ_two, amat]
  have eq1 : ∀ᵐ z ∂(volume.restrict (cyl Om 1)), ut 1 z = ∑ k, D2u 1 k k z := by
    filter_upwards [S.equation 1] with z hz
    rw [hz]; simp [Fin.sum_univ_two, amat]
  have hpt : ∀ᵐ z ∂(volume.restrict (cyl Om 1)), ‖ut 1 z * ψ z‖ ≤ R z := by
    filter_upwards [eq0, eq1, ae_restrict_mem (cyl_meas 1)] with z h0 h1 hz
    have hJ := J_nonneg u ut Du D2u 0 z
    have hind : 0 ≤ Sε.indicator (fun _ => K ^ 2) z := indicator_nonneg (fun _ _ => sq_nonneg K) z
    have hRnn : 0 ≤ R z := by
      simp only [hR]
      have : 0 ≤ Sε.indicator (fun _ => K ^ 2) z / s := div_nonneg hind hs.le
      positivity
    by_cases hz0 : ψ z = 0
    · rw [hz0, mul_zero, norm_zero]; exact hRnn
    · -- z lies in the small box
      have hzt : z.1 ≤ ε ^ 2 := by
        by_contra hc
        have hc' : ε ^ 2 < z.1 := not_le.mp hc
        apply hz0
        have d0 : deriv Θ z.1 = 0 :=
          deriv_zero_of_const isOpen_Ioi (fun s hs => hΘ0 s hs) (show z.1 ∈ Ioi (ε ^ 2) from hc')
        simp [hψ, P, d0, hΘ0 _ hc']
      have hzx : ‖z.2‖ ≤ ε := by
        by_contra hc
        have hc' : ε < ‖z.2‖ := not_le.mp hc
        apply hz0
        simp [hψ, P, hg0 _ hc', Lap_zero hg0 _ hc']
      have hzS : z ∈ Sε := ⟨⟨hz.1.1.le, hzt⟩, by simpa using hzx⟩
      have hq := q_pos hz
      have hq2 : q z ≤ 2 * ε ^ 2 := by
        unfold q; nlinarith [norm_nonneg z.2]
      have hb : B ≤ |bfun z| := by
        have : Real.log (q z) ≤ -B := le_trans (Real.log_le_log hq hq2) hlog
        unfold bfun
        rw [abs_of_nonpos (by linarith)]; linarith
      have hbw : bfun z * ut 1 z = ut 0 z - ∑ k, D2u 0 k k z := by rw [h0, h1]; ring
      set w := ut 1 z with hw
      set D0 := ut 0 z - ∑ k, D2u 0 k k z with hD0
      have hD0J : D0 ^ 2 ≤ 6 * J u ut Du D2u 0 z := by
        simp only [hD0, J, Fin.sum_univ_three]
        nlinarith [sq_nonneg (ut 0 z + D2u 0 0 0 z), sq_nonneg (ut 0 z + D2u 0 1 1 z),
          sq_nonneg (ut 0 z + D2u 0 2 2 z), sq_nonneg (D2u 0 0 0 z - D2u 0 1 1 z),
          sq_nonneg (D2u 0 0 0 z - D2u 0 2 2 z), sq_nonneg (D2u 0 1 1 z - D2u 0 2 2 z),
          sq_nonneg (u 0 z), sq_nonneg (Du 0 0 z), sq_nonneg (Du 0 1 z), sq_nonneg (Du 0 2 z),
          sq_nonneg (D2u 0 0 1 z), sq_nonneg (D2u 0 0 2 z), sq_nonneg (D2u 0 1 0 z),
          sq_nonneg (D2u 0 1 2 z), sq_nonneg (D2u 0 2 0 z), sq_nonneg (D2u 0 2 1 z),
          sq_nonneg (ut 0 z), sq_nonneg (D2u 0 0 0 z), sq_nonneg (D2u 0 1 1 z),
          sq_nonneg (D2u 0 2 2 z)]
      have hψK : ψ z ^ 2 ≤ K ^ 2 := by
        have := hK z
        rw [← sq_abs (ψ z)]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
      have hwB : B * |w| ≤ |D0| := by
        rw [← hbw, abs_mul]
        exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
      have h2 : 2 * |D0| * |ψ z| ≤ s * D0 ^ 2 + ψ z ^ 2 / s := by
        have e : s * D0 ^ 2 + ψ z ^ 2 / s - 2 * |D0| * |ψ z| = (s * |D0| - |ψ z|) ^ 2 / s := by
          field_simp
          rw [← sq_abs D0, ← sq_abs (ψ z)]; ring
        have : 0 ≤ (s * |D0| - |ψ z|) ^ 2 / s := by positivity
        linarith
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [hR]
      rw [indicator_of_mem hzS]
      have h3 : |w| * |ψ z| ≤ (1 / (2 * B)) * (2 * |D0| * |ψ z|) := by
        have : |w| ≤ |D0| / B := by rw [le_div_iff₀ hB]; linarith
        calc |w| * |ψ z| ≤ |D0| / B * |ψ z| := mul_le_mul_of_nonneg_right this (abs_nonneg _)
          _ = (1 / (2 * B)) * (2 * |D0| * |ψ z|) := by field_simp
      refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have h4 : ψ z ^ 2 / s ≤ K ^ 2 / s := div_le_div_of_nonneg_right hψK hs.le
      nlinarith
  have hmain := norm_integral_le_of_norm_le hRi hpt
  rw [Real.norm_eq_abs] at hmain
  refine hmain.trans ?_
  simp only [hR]
  rw [integral_const_mul, integral_add (((J_int S 0).const_mul 6).const_mul s)
    (((integrable_const (K ^ 2)).indicator hSm).div_const s), integral_const_mul,
    integral_const_mul, integral_div, integral_indicator_const _ hSm]
  have hJ0 : ∫ z in cyl Om 1, J u ut Du D2u 0 z ≤ CN := by
    rw [Fin.sum_univ_two] at hest
    have : 0 ≤ ∫ z in cyl Om 1, J u ut Du D2u 1 z :=
      integral_nonneg (fun z => J_nonneg u ut Du D2u 1 z)
    linarith
  have hvol : (volume.restrict (cyl Om 1)).real Sε ≤ ε ^ 5 * V := by
    rw [← vol_S hε]
    exact ENNReal.toReal_mono
      ((Bornology.IsBounded.prod (Metric.isBounded_Icc 0 (ε ^ 2))
        Metric.isBounded_closedBall).measure_lt_top).ne (Measure.restrict_le_self _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have t1 : s * (6 * ∫ z in cyl Om 1, J u ut Du D2u 0 z) ≤ 6 * s * CN := by nlinarith
  have t2 : (volume.restrict (cyl Om 1)).real Sε • K ^ 2 / s ≤ K ^ 2 * (ε ^ 5 * V) / s := by
    apply div_le_div_of_nonneg_right _ hs.le
    rw [smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hvol (sq_nonneg K)
  linarith

/-! ### concrete test functions -/

noncomputable def Sc (a c : ℝ) (F : E → ℝ) : E → ℝ := fun x => a * F (c • x)

lemma Sc_contDiff {F : E → ℝ} (hF : ContDiff ℝ ∞ F) (a c : ℝ) : ContDiff ℝ ∞ (Sc a c F) :=
  contDiff_const.mul (hF.comp (contDiff_id.const_smul c))

lemma Sc_zero {F : E → ℝ} {r ε : ℝ} (hε : 0 < ε) (a : ℝ) (h0 : ∀ x, r < ‖x‖ → F x = 0) :
    ∀ x, r * ε < ‖x‖ → Sc a ε⁻¹ F x = 0 := by
  intro x hx
  have : r < ‖ε⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε), inv_mul_eq_div, lt_div_iff₀ hε]
    exact hx
  simp [Sc, h0 _ this]

lemma Dk_scale {F : E → ℝ} (hF : Differentiable ℝ F) (a c : ℝ) (k : Fin 3) :
    Dk (Sc a c F) k = Sc (a * c) c (Dk F k) := by
  funext x
  have h : HasFDerivAt (fun x : E => F (c • x))
      ((fderiv ℝ F (c • x)).comp (c • ContinuousLinearMap.id ℝ E)) x :=
    (hF (c • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul c)
  have h2 : HasFDerivAt (Sc a c F) _ x := h.const_mul a
  simp only [Dk, Sc, h2.fderiv]
  simp
  ring

lemma Lap_scale {F : E → ℝ} (hF : ContDiff ℝ ∞ F) (a c : ℝ) :
    Lap (Sc a c F) = Sc (a * c * c) c (Lap F) := by
  funext x
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  have hd : ∀ k, Differentiable ℝ (Dk F k) := fun k => (Dk_contDiff hF k).differentiable (by simp)
  simp only [Lap, Dk_scale hFd, Dk_scale (hd _)]
  simp only [Sc, Lap, Finset.mul_sum]

noncomputable def hb : ContDiffBump (0:E) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
noncomputable def chi : ContDiffBump (0:E) := ⟨1/2, 1, by norm_num, by norm_num⟩
noncomputable def p0 : E →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
noncomputable def g1 : E → ℝ := fun x => (p0 x) ^ 2 * chi x
noncomputable def Th1 : ℝ → ℝ := fun s => Real.smoothTransition (2 - 2 * s)

lemma p0_apply (x : E) : p0 x = x 0 := rfl

lemma g1_contDiff : ContDiff ℝ ∞ g1 := (p0.contDiff.pow 2).mul chi.contDiff

lemma g1_zero : ∀ x, 1 < ‖x‖ → g1 x = 0 := by
  intro x hx
  have : chi x = 0 := chi.zero_of_le_dist (by rw [dist_zero_right]; exact hx.le)
  simp [g1, this]

lemma g1_le (x : E) : |g1 x| ≤ 1 := by
  by_cases hx : 1 < ‖x‖
  · rw [g1_zero x hx]; simp
  · have h1 : |p0 x| ≤ 1 := (coord_le x 0).trans (not_lt.mp hx)
    have h2 : 0 ≤ chi x := chi.nonneg
    have h3 : chi x ≤ 1 := chi.le_one
    unfold g1
    rw [abs_mul, abs_pow, abs_of_nonneg h2]
    have : |p0 x| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) h1
    nlinarith [sq_nonneg (|p0 x|)]

lemma hb_zero : ∀ x, 1 / 2 < ‖x‖ → hb x = 0 := by
  intro x hx
  exact hb.zero_of_le_dist (by rw [dist_zero_right]; exact hx.le)

lemma Lap_g1 : ∀ x : E, ‖x‖ < 1 / 2 → Lap g1 x = 2 := by
  have hU : IsOpen (Metric.ball (0:E) (1/2)) := Metric.isOpen_ball
  have hg : ∀ y ∈ Metric.ball (0:E) (1/2), g1 y = (p0 y) ^ 2 := by
    intro y hy
    have : chi y = 1 := chi.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simp [g1, this]
  have h1 : ∀ k, ∀ y ∈ Metric.ball (0:E) (1/2), Dk g1 k y = 2 * p0 y * p0 (e k) := by
    intro k y hy
    have ev : g1 =ᶠ[𝓝 y] fun x => (p0 x) ^ 2 := by
      filter_upwards [hU.mem_nhds hy] with x hx using hg x hx
    have hd : HasFDerivAt (fun x : E => (p0 x) ^ 2) _ y := (p0.hasFDerivAt (x := y)).pow 2
    simp only [Dk, ev.fderiv_eq, hd.fderiv]
    simp
    try ring
  have h2 : ∀ k, ∀ x ∈ Metric.ball (0:E) (1/2), Dk (Dk g1 k) k x = 2 * p0 (e k) * p0 (e k) := by
    intro k x hx
    have ev : Dk g1 k =ᶠ[𝓝 x] fun y => 2 * p0 y * p0 (e k) := by
      filter_upwards [hU.mem_nhds hx] with y hy using h1 k y hy
    have hd : HasFDerivAt (fun y : E => 2 * p0 y * p0 (e k)) _ x :=
      ((p0.hasFDerivAt (x := x)).const_mul 2).mul_const (p0 (e k))
    simp only [Dk, ev.fderiv_eq, hd.fderiv]
    simp
    try ring
  intro x hx
  have hx' : x ∈ Metric.ball (0:E) (1/2) := by simpa using hx
  simp only [Lap, h2 _ x hx', Fin.sum_univ_three]
  simp [p0_apply, e]

lemma Th1_contDiff : ContDiff ℝ ∞ Th1 :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

lemma Th1_one {s : ℝ} (hs : s ≤ 1 / 2) : Th1 s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma Th1_zero {s : ℝ} (hs : 1 ≤ s) : Th1 s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma Th1_abs (s : ℝ) : |Th1 s| ≤ 1 := by
  unfold Th1
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

lemma Th1_deriv_bdd : ∃ C, ∀ s, |deriv Th1 s| ≤ C := by
  obtain ⟨_, hc⟩ := contDiff_infty_iff_deriv.mp Th1_contDiff
  have hcs : HasCompactSupport (deriv Th1) := by
    apply HasCompactSupport.intro (isCompact_Icc (a := (1:ℝ)/2) (b := 1))
    intro s hs
    by_cases h : s < 1 / 2
    · exact deriv_zero_of_const isOpen_Iio (fun t ht => Th1_one (le_of_lt ht))
        (show s ∈ Iio ((1:ℝ)/2) from h)
    · have h2 : 1 < s := by
        by_contra h3
        exact hs ⟨not_lt.mp h, not_lt.mp h3⟩
      exact deriv_zero_of_const isOpen_Ioi (fun t ht => Th1_zero (le_of_lt ht))
        (show s ∈ Ioi (1:ℝ) from h2)
  obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuous hc.continuous
  exact ⟨C, fun s => by simpa using hC s⟩

lemma isH1_smooth {F : E → ℝ} {r : ℝ} (hF : ContDiff ℝ ∞ F) (h0 : ∀ x, r < ‖x‖ → F x = 0) :
    IsH1 Om F (Dk F) where
  memLp := by
    have hc : HasCompactSupport F :=
      HasCompactSupport.intro (isCompact_closedBall (0:E) r) (fun x hx => h0 x (by simpa using hx))
    exact (hF.continuous.memLp_of_hasCompactSupport hc).restrict Om
  memLp_grad k := by
    have hc : HasCompactSupport (Dk F k) :=
      HasCompactSupport.intro (isCompact_closedBall (0:E) r)
        (fun x hx => Dk_zero h0 k x (by simpa using hx))
    exact ((Dk_contDiff hF k).continuous.memLp_of_hasCompactSupport hc).restrict Om
  weak_grad k := weak_of_smooth om_open (e k) (hF.contDiffOn.of_le (by exact_mod_cast le_top))
    (fun _ _ => rfl)

lemma contra_setup (C : ℝ) : ∃ (u₀ : Fin 2 → E → ℝ) (Du₀ : Fin 2 → Fin 3 → E → ℝ),
    (∀ i, IsH1 Om (u₀ i) (Du₀ i)) ∧
    ∀ (u ut : Fin 2 → ℝ × E → ℝ) (Du : Fin 2 → Fin 3 → ℝ × E → ℝ)
      (D2u : Fin 2 → Fin 3 → Fin 3 → ℝ × E → ℝ),
      IsSolution Om 1 (amat bfun) u₀ u ut Du D2u →
      ¬ (∑ i, ∫ z in cyl Om 1, (u i z ^ 2 + ut i z ^ 2 + ∑ k, Du i k z ^ 2 +
            ∑ k, ∑ l, D2u i k l z ^ 2) ≤
          C * ∑ i, ∫ x in Om, (u₀ i x ^ 2 + ∑ k, Du₀ i k x ^ 2)) := by
  have hbC : ContDiff ℝ ∞ (hb : E → ℝ) := hb.contDiff
  -- constants
  have hM : ∃ M, 0 ≤ M ∧ ∀ k x, |Dk hb k x| ≤ M := by
    have : ∀ k, ∃ c, ∀ x, ‖Dk hb k x‖ ≤ c := fun k =>
      bdd_of_zero_out (Dk_contDiff hbC k).continuous (Dk_zero hb_zero k)
    choose c hc using this
    have hc0 : ∀ k, 0 ≤ c k := fun k => (norm_nonneg _).trans (hc k 0)
    refine ⟨c 0 + c 1 + c 2, by linarith [hc0 0, hc0 1, hc0 2], fun k x => ?_⟩
    have := hc k x
    rw [Real.norm_eq_abs] at this
    have h3 : c k ≤ c 0 + c 1 + c 2 := by
      have := Finset.single_le_sum (fun i _ => hc0 i) (Finset.mem_univ k)
      rw [Fin.sum_univ_three] at this
      exact this
    linarith
  obtain ⟨M, hM0, hM⟩ := hM
  obtain ⟨KΘ, hKΘ⟩ := Th1_deriv_bdd
  obtain ⟨KL, hKL⟩ := bdd_of_zero_out (Lap_contDiff g1_contDiff).continuous (Lap_zero g1_zero)
  have hKΘ0 : 0 ≤ KΘ := (abs_nonneg _).trans (hKΘ 0)
  have hKL0 : 0 ≤ KL := (norm_nonneg _).trans (hKL 0)
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  set X := 6 * C' * (1 + 3 * M ^ 2) + (KΘ + KL) ^ 2 with hX
  have hX0 : 0 ≤ X := by positivity
  set R := 16 * X + 1 with hR
  have hR1 : 1 ≤ R := by linarith
  set ε := Real.exp (-R) / 2 with hεdef
  have hexp1 : Real.exp (-R) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp0 : 0 < Real.exp (-R) := Real.exp_pos _
  have hε : 0 < ε := by positivity
  have hεh : ε ≤ 1 / 2 := by rw [hεdef]; linarith
  have hε1 : ε < 1 := by linarith
  have hlog : Real.log (2 * ε ^ 2) ≤ -R := by
    have h1 : 2 * ε ^ 2 ≤ Real.exp (-R) := by rw [hεdef]; nlinarith
    calc Real.log (2 * ε ^ 2) ≤ Real.log (Real.exp (-R)) := Real.log_le_log (by positivity) h1
      _ = -R := Real.log_exp _
  -- data
  set hε' : E → ℝ := Sc 1 ε⁻¹ hb with hhε
  have hhC : ContDiff ℝ ∞ hε' := Sc_contDiff hbC 1 ε⁻¹
  have hh0 : ∀ x, 1 / 2 * ε < ‖x‖ → hε' x = 0 := Sc_zero hε 1 hb_zero
  have hhD : ∀ k, Dk hε' k = Sc ε⁻¹ ε⁻¹ (Dk hb k) := fun k => by
    rw [hhε, Dk_scale (hbC.differentiable (by simp)), one_mul]
  refine ⟨fun i => if i = 1 then hε' else fun _ => 0,
    fun i k => Dk (if i = 1 then hε' else fun _ => 0) k, ?_, ?_⟩
  · intro i
    by_cases hi : i = 1
    · simp only [hi, if_true]; exact isH1_smooth hhC hh0
    · simp only [hi, if_false]
      exact isH1_smooth (r := 0) contDiff_const (fun _ _ => rfl)
  intro u ut Du D2u S est
  -- test functions
  set Θ : ℝ → ℝ := fun t => Th1 (t / ε ^ 2) with hΘdef
  set g : E → ℝ := Sc (ε ^ 2) ε⁻¹ g1 with hgdef
  have hε2 : 0 < ε ^ 2 := by positivity
  have hΘ : ContDiff ℝ ∞ Θ := Th1_contDiff.comp (contDiff_id.div_const _)
  have hΘ1 : ∀ t, t < ε ^ 2 / 2 → Θ t = 1 := fun t ht =>
    Th1_one (by rw [div_le_iff₀ hε2]; linarith)
  have hΘ0 : ∀ t, ε ^ 2 < t → Θ t = 0 := fun t ht =>
    Th1_zero (by rw [le_div_iff₀ hε2]; linarith)
  have hΘb : ∀ t, |Θ t| ≤ 1 := fun t => Th1_abs _
  have hg : ContDiff ℝ ∞ g := Sc_contDiff g1_contDiff _ _
  have hg0 : ∀ x, ε < ‖x‖ → g x = 0 := fun x hx =>
    Sc_zero hε (ε ^ 2) g1_zero x (by linarith)
  have hLap : Lap g = fun x => Lap g1 (ε⁻¹ • x) := by
    rw [hgdef, Lap_scale g1_contDiff]
    funext x
    simp only [Sc]
    have : ε ^ 2 * ε⁻¹ * ε⁻¹ = 1 := by field_simp
    rw [this, one_mul]
  have hΘ'eq : ∀ t, deriv Θ t = deriv Th1 (t / ε ^ 2) * (1 / ε ^ 2) := by
    intro t
    have hd : DifferentiableAt ℝ Th1 (t / ε ^ 2) :=
      (Th1_contDiff.differentiable (by simp)) _
    have := hd.hasDerivAt.comp t ((hasDerivAt_id t).div_const (ε ^ 2))
    exact this.deriv
  have hK : ∀ z, |P (deriv Θ) g z + P Θ (Lap g) z| ≤ KΘ + KL := by
    intro z
    have a1 : |P (deriv Θ) g z| ≤ KΘ := by
      simp only [P, hΘ'eq, hgdef, Sc]
      have e1 : deriv Th1 (z.1 / ε ^ 2) * (1 / ε ^ 2) * (ε ^ 2 * g1 (ε⁻¹ • z.2)) =
          deriv Th1 (z.1 / ε ^ 2) * g1 (ε⁻¹ • z.2) := by field_simp
      rw [e1, abs_mul]
      calc _ ≤ KΘ * 1 := mul_le_mul (hKΘ _) (g1_le _) (abs_nonneg _) hKΘ0
        _ = KΘ := mul_one _
    have a2 : |P Θ (Lap g) z| ≤ KL := by
      simp only [P, hLap]
      rw [abs_mul]
      have := hKL (ε⁻¹ • z.2)
      rw [Real.norm_eq_abs] at this
      calc _ ≤ 1 * KL := mul_le_mul (hΘb _) this (abs_nonneg _) zero_le_one
        _ = KL := one_mul _
    exact (abs_add_le _ _).trans (add_le_add a1 a2)
  have key := key_identity hε hε1 hΘ hΘ1 hΘ0 hΘb hg hg0 S
  -- the size of the data
  have hN : ∑ i : Fin 2, ∫ x in Om, ((if i = 1 then hε' else fun _ => 0) x ^ 2 +
      ∑ k, Dk (if i = 1 then hε' else fun _ => 0) k x ^ 2) ≤ (1 + 3 * M ^ 2) * ε * V := by
    have hz : Dk (fun _ : E => (0:ℝ)) = fun _ _ => 0 := by
      funext k x; simp [Dk]
    simp only [Fin.sum_univ_two, Fin.isValue, zero_ne_one, if_false, if_true, hz]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      add_zero, integral_zero, zero_add]
    have hb1 := int_le_ball (F := fun x => hε' x ^ 2 + ∑ k, Dk hε' k x ^ 2)
      (c := 1 + 3 * (M / ε) ^ 2) (r := ε) hε.le (by positivity) (by
        intro x
        have h1 : hε' x ^ 2 ≤ 1 := by
          have h0 : 0 ≤ hε' x := by simp only [hhε, Sc, one_mul]; exact hb.nonneg
          have h1 : hε' x ≤ 1 := by simp only [hhε, Sc, one_mul]; exact hb.le_one
          nlinarith
        have h2 : ∀ k, Dk hε' k x ^ 2 ≤ (M / ε) ^ 2 := by
          intro k
          rw [hhD k, ← sq_abs]
          apply pow_le_pow_left₀ (abs_nonneg _)
          simp only [Sc]
          rw [abs_mul, abs_of_pos (inv_pos.mpr hε), inv_mul_eq_div]
          exact div_le_div_of_nonneg_right (hM k _) hε.le
        rw [Fin.sum_univ_three]
        linarith [h2 0, h2 1, h2 2]) (by
        intro x hx
        have hx' : 1 / 2 * ε < ‖x‖ := by linarith
        have e1 : hε' x = 0 := hh0 x hx'
        have e2 : ∀ k, Dk hε' k x = 0 := fun k => Dk_zero hh0 k x hx'
        simp [e1, e2])
    refine hb1.trans ?_
    have hV := V_pos
    have e : (1 + 3 * (M / ε) ^ 2) * (ε ^ 3 * V) = (ε ^ 2 + 3 * M ^ 2) * ε * V := by
      field_simp
    rw [e]
    have : ε ^ 2 ≤ 1 := by nlinarith
    have hεV : 0 ≤ ε * V := by positivity
    nlinarith
  have hN0 : 0 ≤ ∑ i : Fin 2, ∫ x in Om, ((if i = 1 then hε' else fun _ => 0) x ^ 2 +
      ∑ k, Dk (if i = 1 then hε' else fun _ => 0) k x ^ 2) :=
    Finset.sum_nonneg (fun i _ => integral_nonneg (fun x => by
      have : 0 ≤ ∑ k, Dk (if i = 1 then hε' else fun _ => 0) k x ^ 2 :=
        Finset.sum_nonneg (fun k _ => sq_nonneg _)
      positivity))
  have hest : ∑ i, ∫ z in cyl Om 1, J u ut Du D2u i z ≤ C' * ((1 + 3 * M ^ 2) * ε * V) := by
    refine le_trans est ?_
    calc _ ≤ C' * _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hN0
      _ ≤ _ := mul_le_mul_of_nonneg_left hN hC'0
  have hE := estimate hε hε1 hΘ hΘ1 hΘ0 hg hg0 hK (by linarith : (0:ℝ) < R) hlog hε2 S hest
  rw [key] at hE
  -- lower bound
  have hlow : ε ^ 3 * V / 32 ≤ ∫ x in Om, (if (1 : Fin 2) = 1 then hε' else fun _ => 0) x *
      (Θ 0 * Lap g x) := by
    have e1 : ∀ x, (if (1 : Fin 2) = 1 then hε' else fun _ => 0) x * (Θ 0 * Lap g x) =
        2 * hε' x := by
      intro x
      have hΘ00 : Θ 0 = 1 := hΘ1 0 (by positivity)
      simp only [if_true, hΘ00, one_mul, hLap]
      by_cases hx : ‖ε⁻¹ • x‖ < 1 / 2
      · rw [Lap_g1 _ hx]; ring
      · have : hε' x = 0 := by
          simp only [hhε, Sc, one_mul]
          exact hb.zero_of_le_dist (by rw [dist_zero_right]; exact not_lt.mp hx)
        rw [this]; ring
    have e2 : ∫ x in Om, (if (1 : Fin 2) = 1 then hε' else fun _ => 0) x * (Θ 0 * Lap g x) =
        ∫ x in Om, 2 * hε' x := integral_congr_ae (Filter.Eventually.of_forall e1)
    rw [e2, integral_const_mul]
    have hi : Integrable hε' (volume.restrict Om) :=
      ((isH1_smooth hhC hh0).memLp).integrable (by norm_num)
    have := int_ge_ball (F := hε') (r := ε / 4) (by positivity) (by linarith) hi
      (fun x => by simp only [hhε, Sc, one_mul]; exact hb.nonneg)
      (fun x hx => by
        simp only [hhε, Sc, one_mul]
        refine le_of_eq (hb.one_of_mem_closedBall ?_).symm
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hε), inv_mul_le_iff₀ hε]
        show ‖x‖ ≤ ε * (1 / 4)
        linarith)
    have hV := V_pos
    nlinarith
  rw [abs_neg] at hE
  have hpos : 0 < ε ^ 3 * V := by have := V_pos; positivity
  have h1 := hlow.trans ((le_abs_self _).trans hE)
  have e : 1 / (2 * R) * (6 * ε ^ 2 * (C' * ((1 + 3 * M ^ 2) * ε * V)) +
      (KΘ + KL) ^ 2 * (ε ^ 5 * V) / ε ^ 2) = (ε ^ 3 * V) * X / (2 * R) := by
    rw [hX]; field_simp
  rw [e, le_div_iff₀ (by linarith)] at h1
  nlinarith

end M302541

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_302541.main) := by
  intro h
  obtain ⟨C, hC⟩ := h 3 (by norm_num) le_rfl M302541.Om M302541.om_open M302541.om_conn
    M302541.om_bdd M302541.om_smooth 1 one_pos 2 (M302541.amat M302541.bfun)
    (M302541.amat_class 1 one_pos) (M302541.petrovskii 1 M302541.bfun)
  obtain ⟨u₀, Du₀, hH, hno⟩ := M302541.contra_setup C
  obtain ⟨⟨u, ut, Du, D2u, S, est⟩, -⟩ := hC u₀ Du₀ hH
  exact hno u ut Du D2u S est
