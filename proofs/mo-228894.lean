import OMAStatements.S_mo_228894
import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open OMA.S_mo_228894

namespace OMA_H_S

noncomputable def A : ℝ → ℝ := dslope Real.arsinh 0
noncomputable def B : ℝ → ℝ := dslope Real.sinh 0
noncomputable def F : FieldFn := fun t x => 1 + x * A ((t-1)*x)
noncomputable def G : FieldFn := fun t z => (z-1) * B ((t-1)*(z-1))

lemma mulA (y : ℝ) : y * A y = Real.arsinh y := by
  have := sub_smul_dslope Real.arsinh 0 y
  simpa [A] using this

lemma mulB (y : ℝ) : y * B y = Real.sinh y := by
  have := sub_smul_dslope Real.sinh 0 y
  simpa [B] using this

lemma A0 : A 0 = 1 := by
  have h := (Real.hasDerivAt_arsinh 0).deriv
  simp [A, dslope_same, h]

lemma B0 : B 0 = 1 := by
  simp [B, dslope_same]

lemma an_arsinh (y : ℝ) : AnalyticAt ℝ Real.arsinh y := by
  have h1 : (0:ℝ) < 1 + y^2 := by positivity
  have h2 : AnalyticAt ℝ (fun y : ℝ => Real.sqrt (1 + y^2)) y := by
    have hb : AnalyticAt ℝ (fun y : ℝ => 1 + y^2) y := analyticAt_const.add (analyticAt_id.pow 2)
    have hs : AnalyticAt ℝ Real.sqrt (1 + y^2) := by
      have : AnalyticAt ℝ (fun z : ℝ => Real.exp (Real.log z / 2)) (1+y^2) :=
        ((analyticAt_log h1).div_const).rexp
      apply this.congr
      filter_upwards [lt_mem_nhds h1] with z hz
      rw [← Real.log_sqrt hz.le, Real.exp_log (Real.sqrt_pos.2 hz)]
    exact hs.comp_of_eq hb rfl
  have h3 : 0 < y + Real.sqrt (1 + y^2) := by
    have := Real.exp_pos (Real.arsinh y)
    rwa [Real.exp_arsinh] at this
  have := (analyticAt_log h3).comp_of_eq (analyticAt_id.add h2) rfl
  exact this

lemma an_dslope (f : ℝ → ℝ) (hf : ∀ y, AnalyticAt ℝ f y) (y : ℝ) : AnalyticAt ℝ (dslope f 0) y := by
  rcases eq_or_ne y 0 with rfl | hy
  · obtain ⟨p, hp⟩ := hf 0
    exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
  · have : AnalyticAt ℝ (fun z => (f z - f 0) / z) y :=
      ((hf y).sub analyticAt_const).div analyticAt_id hy
    apply this.congr
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz
    rw [dslope_of_ne _ hz, slope_def_field, sub_zero]

lemma anA (y : ℝ) : AnalyticAt ℝ A y := an_dslope _ an_arsinh y
lemma anB (y : ℝ) : AnalyticAt ℝ B y := an_dslope _ (fun _ => Real.analyticAt_sinh) y

lemma jF : joint F := by
  intro p
  have h1 : AnalyticAt ℝ (fun q : ℝ × ℝ => (q.1-1)*q.2) p :=
    (analyticAt_fst.sub analyticAt_const).mul analyticAt_snd
  exact analyticAt_const.add (analyticAt_snd.mul ((anA _).comp_of_eq h1 rfl))

lemma jG : joint G := by
  intro p
  have h1 : AnalyticAt ℝ (fun q : ℝ × ℝ => (q.1-1)*(q.2-1)) p :=
    (analyticAt_fst.sub analyticAt_const).mul (analyticAt_snd.sub analyticAt_const)
  exact (analyticAt_snd.sub analyticAt_const).mul ((anB _).comp_of_eq h1 rfl)

lemma GF (t x : ℝ) : G t (F t x) = x := by
  unfold G F
  rw [add_sub_cancel_left]
  rcases eq_or_ne (t-1) 0 with hs | hs
  · simp [hs, A0, B0]
  · apply mul_left_cancel₀ hs
    rw [← mul_assoc, mulB]
    have : (t-1) * (x * A ((t-1)*x)) = Real.arsinh ((t-1)*x) := by
      rw [← mul_assoc, mulA]
    rw [this, Real.sinh_arsinh]

lemma FG (t z : ℝ) : F t (G t z) = z := by
  unfold G F
  have key : (z-1) * B ((t-1)*(z-1)) * A ((t-1)*((z-1) * B ((t-1)*(z-1)))) = z - 1 := by
    rcases eq_or_ne (t-1) 0 with hs | hs
    · simp [hs, A0, B0]
    · apply mul_left_cancel₀ hs
      have h1 : (t-1)*((z-1) * B ((t-1)*(z-1))) = Real.sinh ((t-1)*(z-1)) := by
        rw [← mul_assoc, mulB]
      rw [← mul_assoc (t-1), h1, mulA, Real.arsinh_sinh]
  rw [key]; ring

noncomputable def D (t x : ℝ) : ℝ := (Real.sqrt (1 + ((t-1)*x)^2))⁻¹

lemma derivF (t x : ℝ) : HasDerivAt (fun y => F t y) (D t x) x := by
  rcases eq_or_ne (t-1) 0 with hs | hs
  · have : (fun y => F t y) = fun y => 1 + y := by
      funext y; simp [F, hs, A0]
    rw [this]
    simpa [D, hs] using (hasDerivAt_id x).const_add 1
  · have : (fun y => F t y) = fun y => 1 + Real.arsinh ((t-1)*y) / (t-1) := by
      funext y
      unfold F
      rw [← mulA]; field_simp
    rw [this]
    have h := (((hasDerivAt_id x).const_mul (t-1)).arsinh.div_const (t-1)).const_add 1
    simp only [id_eq, mul_one] at h
    refine h.congr_deriv ?_
    unfold D
    rw [smul_eq_mul]; field_simp

lemma alongF (t x : ℝ) : along (0,1) F t x = D t x := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => F q.1 q.2) (fderiv ℝ (fun q : ℝ × ℝ => F q.1 q.2) (t,x)) (t,x) :=
    (jF (t,x)).differentiableAt.hasFDerivAt
  have h2 : HasDerivAt (fun y : ℝ => ((t,y) : ℝ × ℝ)) (0,1) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  have h3 := h1.comp_hasDerivAt x h2
  exact h3.unique (derivF t x)

lemma j_along (v : ℝ × ℝ) (H : FieldFn) (h : joint H) : joint (along v H) := by
  intro p
  have h1 : AnalyticAt ℝ (fderiv ℝ (fun q : ℝ × ℝ => H q.1 q.2)) p := (h p).fderiv
  exact ((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp_of_eq h1 rfl

lemma j_compG (H : FieldFn) (h : joint H) : joint (fun t z => H t (G t z)) := by
  intro p
  have h1 : AnalyticAt ℝ (fun q : ℝ × ℝ => ((q.1, G q.1 q.2) : ℝ × ℝ)) p :=
    analyticAt_fst.prod (jG p)
  exact (h (p.1, G p.1 p.2)).comp_of_eq h1 rfl

lemma Dpos (t x : ℝ) : 0 < D t x ∧ D t x ≤ 1 := by
  have h : 1 ≤ Real.sqrt (1 + ((t-1)*x)^2) :=
    Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))
  exact ⟨inv_pos.2 (by linarith), inv_le_one_of_one_le₀ h⟩

lemma Asmall (x y : ℝ) : |x * A (y*x)| ≤ |x| := by
  rw [abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rcases eq_or_ne (y*x) 0 with h | h
  · simp [h, A0]
  · have h1 : |Real.arsinh (y*x)| ≤ |y*x| := by
      have := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.arsinh) (C := 1) (s := Set.univ)
        (fun z _ => (Real.hasDerivAt_arsinh z).differentiableAt)
        (fun z _ => by
          rw [(Real.hasDerivAt_arsinh z).deriv, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))))
        convex_univ (Set.mem_univ 0) (Set.mem_univ (y*x))
      simpa using this
    rw [← mulA, abs_mul] at h1
    exact le_of_mul_le_mul_left (by simpa using h1) (abs_pos.2 h)

lemma dens (t x : ℝ) : density F G t x =
    F t (Real.sqrt t * x) * (D t (Real.sqrt t * x))^2 := by
  unfold density diffusion
  simp only [GF, alongF]

lemma dbound (t x : ℝ) : |density F G t x| ≤ 1 + Real.sqrt t * |x| := by
  rw [dens, abs_mul]
  have h1 : |F t (Real.sqrt t * x)| ≤ 1 + Real.sqrt t * |x| := by
    unfold F
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]
    have := Asmall (Real.sqrt t * x) (t-1)
    rw [abs_mul (Real.sqrt t), abs_of_nonneg (Real.sqrt_nonneg t)] at this
    linarith
  have h2 : |D t (Real.sqrt t * x) ^ 2| ≤ 1 := by
    have := Dpos t (Real.sqrt t * x)
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ this.1.le this.2
  have := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  simpa using this

lemma contD : Continuous (fun p : ℝ × ℝ => D p.1 p.2) := by
  unfold D
  refine Continuous.inv₀ (by fun_prop) (fun p => ?_)
  exact (Real.sqrt_pos.2 (by positivity)).ne'

lemma contF : Continuous (fun p : ℝ × ℝ => F p.1 p.2) :=
  continuous_iff_continuousAt.2 (fun p => (jF p).continuousAt)

lemma contdens (t : ℝ) : Continuous (density F G t) := by
  have : density F G t = fun x => F t (Real.sqrt t * x) * (D t (Real.sqrt t * x))^2 :=
    funext (dens t)
  rw [this]
  have h1 : Continuous (fun x : ℝ => ((t, Real.sqrt t * x) : ℝ × ℝ)) := by fun_prop
  exact (contF.comp h1).mul ((contD.comp h1).pow 2)

lemma contdens2 (x : ℝ) : Continuous (fun t => density F G t x) := by
  have : (fun t => density F G t x) = fun t => F t (Real.sqrt t * x) * (D t (Real.sqrt t * x))^2 :=
    funext (fun t => dens t x)
  rw [this]
  have h1 : Continuous (fun t : ℝ => ((t, Real.sqrt t * x) : ℝ × ℝ)) := by fun_prop
  exact (contF.comp h1).mul ((contD.comp h1).pow 2)

lemma intabs : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) := by
  have := (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  exact this.abs

lemma intdens (t : ℝ) : Integrable (density F G t) (gaussianReal 0 1) := by
  refine Integrable.mono' ((integrable_const 1).add (intabs.const_mul (Real.sqrt t)))
    (contdens t).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  exact dbound t x

lemma contmean : Continuous (meanDensity F G) := by
  rw [continuous_iff_continuousAt]
  intro t0
  apply continuousAt_of_dominated (bound := fun x => 1 + Real.sqrt (|t0|+1) * |x|)
  · exact Eventually.of_forall fun t => (contdens t).aestronglyMeasurable
  · have : ∀ᶠ t in 𝓝 t0, t < |t0| + 1 :=
      gt_mem_nhds (lt_of_le_of_lt (le_abs_self _) (lt_add_one _))
    filter_upwards [this] with t ht
    refine Eventually.of_forall fun x => ?_
    refine (dbound t x).trans ?_
    have := Real.sqrt_le_sqrt ht.le
    nlinarith [abs_nonneg x]
  · exact (integrable_const 1).add (intabs.const_mul _)
  · exact Eventually.of_forall fun x => (contdens2 x).continuousAt

noncomputable def Phi (u : ℝ) : ℝ := ∫ x, (1 + u * x^2)⁻¹ ∂(gaussianReal 0 1)
noncomputable def M (n : ℕ) : ℝ := ∫ x, (x^2)^n ∂(gaussianReal 0 1)

lemma intM (n : ℕ) : Integrable (fun x : ℝ => (x^2)^n) (gaussianReal 0 1) := by
  have := (memLp_id_gaussianReal (μ := 0) (v := 1) ((2*n : ℕ))).integrable_norm_pow'
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp [pow_mul]

lemma intinv (u : ℝ) (hu : 0 ≤ u) : Integrable (fun x : ℝ => (1 + u * x^2)⁻¹) (gaussianReal 0 1) := by
  refine Integrable.mono' (integrable_const 1) (by fun_prop) (Eventually.of_forall fun x => ?_)
  have : 1 ≤ 1 + u * x^2 := le_add_of_nonneg_right (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (by linarith))]
  exact inv_le_one_of_one_le₀ this

lemma mean_eq (t : ℝ) (ht : 0 ≤ t) : meanDensity F G t = Phi ((t-1)^2 * t) := by
  have hu : 0 ≤ (t-1)^2 * t := by positivity
  set odd : ℝ → ℝ := fun x => (Real.sqrt t * x * A ((t-1) * (Real.sqrt t * x))) * (1 + (t-1)^2*t * x^2)⁻¹ with hodd
  have hsplit : ∀ x, density F G t x = (1 + (t-1)^2*t * x^2)⁻¹ + odd x := by
    intro x
    have hD : (D t (Real.sqrt t * x))^2 = (1 + (t-1)^2*t * x^2)⁻¹ := by
      unfold D
      rw [inv_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow, Real.sq_sqrt ht, mul_assoc]
    rw [dens, hD, hodd]; unfold F; ring
  have hio : Integrable odd (gaussianReal 0 1) := by
    have := (intdens t).sub (intinv _ hu)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp [hsplit x]
  have hAeven : ∀ y, A (-y) = A y := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · apply mul_left_cancel₀ (neg_ne_zero.2 hy)
      rw [mulA, Real.arsinh_neg, ← mulA]; ring
  have h0 : ∫ x, odd x ∂(gaussianReal 0 1) = 0 := by
    have hmap : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
      rw [gaussianReal_map_neg, neg_zero]
    have h1 : ∫ x, odd x ∂(gaussianReal 0 1) = ∫ x, odd (-x) ∂(gaussianReal 0 1) := by
      have := (MeasurableEquiv.neg ℝ).measurableEmbedding.integral_map (μ := gaussianReal 0 1) odd
      have e : ((MeasurableEquiv.neg ℝ) : ℝ → ℝ) = fun x => -x := rfl
      rw [e, hmap] at this
      exact this
    have h2 : ∀ x, odd (-x) = - odd x := by
      intro x
      simp only [hodd, mul_neg, hAeven, neg_sq, neg_mul]
    simp only [h2, integral_neg] at h1
    linarith
  unfold meanDensity Phi
  simp only [hsplit]
  rw [integral_add (intinv _ hu) hio, h0, add_zero]

lemma expand (u : ℝ) (hu : 0 ≤ u) (n : ℕ) :
    |Phi u - ∑ k ∈ Finset.range n, (-u)^k * M k| ≤ u^n * M n := by
  have hs : Integrable (fun x : ℝ => ∑ k ∈ Finset.range n, (-u)^k * (x^2)^k) (gaussianReal 0 1) :=
    integrable_finsetSum _ (fun k _ => (intM k).const_mul _)
  have e : ∑ k ∈ Finset.range n, (-u)^k * M k
      = ∫ x, ∑ k ∈ Finset.range n, (-u)^k * (x^2)^k ∂(gaussianReal 0 1) := by
    rw [integral_finsetSum _ (fun k _ => (intM k).const_mul _)]
    simp only [integral_const_mul, M]
  rw [e, Phi, ← integral_sub (intinv u hu) hs, M, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((intM n).const_mul _) (Eventually.of_forall fun x => ?_)
  have h1 : 1 ≤ 1 + u * x^2 := le_add_of_nonneg_right (by positivity)
  have hne : (-(u*x^2)) ≠ 1 := by
    intro h; linarith
  have key : (1 + u * x^2)⁻¹ - ∑ k ∈ Finset.range n, (-u)^k * (x^2)^k
      = (-(u*x^2))^n * (1 + u * x^2)⁻¹ := by
    have hg := geom_sum_mul_neg (-(u*x^2)) n
    have : ∑ k ∈ Finset.range n, (-u)^k * (x^2)^k = ∑ k ∈ Finset.range n, (-(u*x^2))^k := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← mul_pow, neg_mul]
    rw [this]
    rw [sub_neg_eq_add] at hg
    have h0 : (1 + u * x^2) ≠ 0 := by positivity
    field_simp
    linear_combination -hg
  rw [key, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ u*x^2),
    Real.norm_of_nonneg (inv_nonneg.2 (by linarith : (0:ℝ) ≤ 1 + u*x^2)), mul_pow]
  exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ h1)

lemma polyzero (Q : Polynomial ℝ) (N : ℕ) (hd : Q.natDegree ≤ N)
    (h : (fun v => Q.eval v) =O[𝓝 0] fun v : ℝ => v^(N+1)) : Q = 0 := by
  by_contra hQ
  obtain ⟨R, hR, hnd⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hQ 0
  rw [map_zero, sub_zero] at hR hnd
  set m := Q.rootMultiplicity 0
  have hR0 : R.eval 0 ≠ 0 := by
    intro h0
    apply hnd
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, h0]
  have hmN : m ≤ N := by
    have hRne : R ≠ 0 := by
      intro h0; apply hR0; simp [h0]
    have := congrArg Polynomial.natDegree hR
    rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hRne, Polynomial.natDegree_X_pow] at this
    omega
  obtain ⟨c, hc⟩ := h.bound
  have h1 : ∀ᶠ v in 𝓝[≠] (0:ℝ), ‖R.eval v‖ ≤ c * ‖v^(N+1-m)‖ := by
    filter_upwards [nhdsWithin_le_nhds hc, self_mem_nhdsWithin] with v hv hv0
    have hv0' : v ≠ 0 := hv0
    have e : v^(N+1) = v^m * v^(N+1-m) := by
      rw [← pow_add]; congr 1; omega
    rw [hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, e, norm_mul, norm_mul] at hv
    have : 0 < ‖v^m‖ := norm_pos_iff.2 (pow_ne_zero _ hv0')
    apply le_of_mul_le_mul_left _ this
    linarith [show ‖v^m‖ * (c * ‖v^(N+1-m)‖) = c * (‖v^m‖ * ‖v^(N+1-m)‖) by ring]
  have h2 : Tendsto (fun v : ℝ => c * ‖v^(N+1-m)‖) (𝓝[≠] 0) (𝓝 0) := by
    have : Continuous (fun v : ℝ => c * ‖v^(N+1-m)‖) := by fun_prop
    have t := this.tendsto 0
    rw [zero_pow (by omega), norm_zero, mul_zero] at t
    exact t.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun v => R.eval v) (𝓝[≠] (0:ℝ)) (𝓝 0) := squeeze_zero_norm' h1 h2
  have h4 : Tendsto (fun v => R.eval v) (𝓝[≠] (0:ℝ)) (𝓝 (R.eval 0)) :=
    (R.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  exact hR0 (tendsto_nhds_unique h4 h3)

lemma notan (g : ℝ → ℝ) (hg : AnalyticAt ℝ g 0) (he : g =ᶠ[𝓝 0] fun v => Phi (v^2)) : False := by
  obtain ⟨p, hp⟩ := hg
  have hcoef : ∀ n, p.coeff (2*n) = (-1)^n * M n := by
    intro n
    set Q : Polynomial ℝ := (∑ j ∈ Finset.range (2*n+1), Polynomial.C (p.coeff j) * Polynomial.X^j)
      - ∑ k ∈ Finset.range (n+1), Polynomial.C ((-1)^k * M k) * Polynomial.X^(2*k) with hQ
    have hQ0 : Q = 0 := by
      apply polyzero Q (2*n)
      · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_)
          refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
          rw [Finset.mem_range] at hj; omega
        · refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_)
          refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
          rw [Finset.mem_range] at hj; omega
      · have h1 : (fun v => g v - ∑ j ∈ Finset.range (2*n+1), p.coeff j * v^j)
            =O[𝓝 0] fun v : ℝ => v^(2*n+1) := by
          have := hp.isBigO_sub_partialSum_pow (2*n+1)
          simp only [zero_add] at this
          have e : ∀ y, p.partialSum (2*n+1) y = ∑ j ∈ Finset.range (2*n+1), p.coeff j * y^j := by
            intro y
            unfold FormalMultilinearSeries.partialSum
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [p.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]
          simp only [e] at this
          refine this.trans (IsBigO.of_bound 1 (Eventually.of_forall fun v => ?_))
          simp
        have h2 : (fun v => g v - ∑ k ∈ Finset.range (n+1), ((-1)^k * M k) * v^(2*k))
            =O[𝓝 0] fun v : ℝ => v^(2*n+1) := by
          have a : (fun v => g v - ∑ k ∈ Finset.range (n+1), ((-1)^k * M k) * v^(2*k))
              =O[𝓝 0] fun v : ℝ => v^(2*(n+1)) := by
            refine IsBigO.of_bound (M (n+1)) ?_
            filter_upwards [he] with v hv
            have := expand (v^2) (sq_nonneg v) (n+1)
            have e : ∑ k ∈ Finset.range (n+1), ((-1)^k * M k) * v^(2*k)
                = ∑ k ∈ Finset.range (n+1), (-(v^2))^k * M k := by
              refine Finset.sum_congr rfl (fun k _ => ?_)
              rw [neg_pow (v^2), pow_mul]; ring
            rw [hv, e, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by
              rw [pow_mul]; positivity : (0:ℝ) ≤ v^(2*(n+1))), mul_comm, pow_mul]
            exact this
          refine a.trans ?_
          have : (fun v : ℝ => v^(2*(n+1))) = fun v => v^(2*n+1) * v := by
            funext v; rw [← pow_succ]; rfl
          rw [this]
          have o : (fun v : ℝ => v) =O[𝓝 0] fun _ : ℝ => (1:ℝ) :=
            (continuous_id.tendsto (0:ℝ)).isBigO_one ℝ
          simpa using (isBigO_refl (fun v : ℝ => v^(2*n+1)) (𝓝 0)).mul o
        refine (h2.sub h1).congr_left (fun v => ?_)
        simp only [hQ, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        ring
    have := congrArg (fun q => Polynomial.coeff q (2*n)) hQ0
    simp only [hQ, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at this
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (by omega))] at this
    have e : ∑ k ∈ Finset.range (n+1), (if 2*n = 2*k then (-1:ℝ)^k * M k else 0) = (-1)^n * M n := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hb
        rw [if_neg (by omega)]
      · intro h; simp at h
    rw [e] at this
    linarith
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.radius_pos
  have hr0' : (0:ℝ) < r := by exact_mod_cast hr0
  obtain ⟨C, _, hC⟩ := p.norm_mul_pow_le_of_lt_radius hr
  set a : ℝ := 2 / r with ha
  have ha0 : 0 < a := by positivity
  set δ := (gaussianReal 0 1).real (Set.Ici a) with hδ
  have hδ0 : 0 < δ := by
    have h1 : gaussianReal 0 1 (Set.Ici a) ≠ 0 := by
      intro h
      have := gaussianReal_absolutelyContinuous' (0:ℝ) (v := 1) one_ne_zero h
      simp at this
    exact ENNReal.toReal_pos h1 (measure_ne_top _ _)
  have hM : ∀ n, (a^2)^n * δ ≤ M n := by
    intro n
    have h1 : ∫ x, (Set.Ici a).indicator (fun _ => (a^2)^n) x ∂(gaussianReal 0 1) ≤ M n := by
      refine integral_mono ((integrable_const _).indicator measurableSet_Ici) (intM n) (fun x => ?_)
      by_cases hx : x ∈ Set.Ici a
      · rw [Set.indicator_of_mem hx]
        exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ ha0.le hx 2) n
      · rw [Set.indicator_of_notMem hx]; positivity
    rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_comm] at h1
    exact h1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C/δ) (by norm_num : (1:ℝ) < 4)
  have h1 := hC (2*n)
  rw [p.norm_apply_eq_norm_coef, hcoef, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h1
  have h2 : (4:ℝ)^n * δ ≤ C := by
    have e : (a^2)^n * (r:ℝ)^(2*n) = 4^n := by
      rw [pow_mul, ← mul_pow, ← mul_pow, ha, div_mul_cancel₀ _ hr0'.ne']; norm_num
    calc (4:ℝ)^n * δ = ((a^2)^n * δ) * (r:ℝ)^(2*n) := by rw [← e]; ring
      _ ≤ ‖M n‖ * (r:ℝ)^(2*n) :=
          mul_le_mul_of_nonneg_right ((hM n).trans (Real.le_norm_self _)) (by positivity)
      _ ≤ C := h1
  rw [div_lt_iff₀ hδ0] at hn
  linarith

lemma final : ¬ AnalyticAt ℝ (expectedIntegral F G) 1 := by
  intro h
  have hm : AnalyticAt ℝ (meanDensity F G) 1 := by
    have : deriv (expectedIntegral F G) = meanDensity F G := by
      funext T
      exact (contmean.integral_hasStrictDerivAt 0 T).hasDerivAt.deriv
    rw [← this]; exact h.deriv
  set q : ℝ → ℝ := fun h => h * Real.sqrt (1+h) with hq
  have qan : AnalyticAt ℝ q 0 := by
    have hs : AnalyticAt ℝ Real.sqrt (1+0) := by
      have h1 : (0:ℝ) < 1+0 := by norm_num
      have : AnalyticAt ℝ (fun z : ℝ => Real.exp (Real.log z / 2)) (1+0) :=
        ((analyticAt_log h1).div_const).rexp
      apply this.congr
      filter_upwards [lt_mem_nhds h1] with z hz
      rw [← Real.log_sqrt hz.le, Real.exp_log (Real.sqrt_pos.2 hz)]
    exact analyticAt_id.mul (hs.comp_of_eq (analyticAt_const.add analyticAt_id) rfl)
  have qd : HasDerivAt q 1 0 := by
    have h1 : HasDerivAt (fun h : ℝ => Real.sqrt (1+h)) (1 / (2 * Real.sqrt (1+0))) 0 :=
      ((hasDerivAt_id (0:ℝ)).const_add 1).sqrt (by norm_num)
    have h2 := (hasDerivAt_id (0:ℝ)).mul h1
    refine h2.congr_deriv ?_
    simp
  have qs : HasStrictDerivAt q 1 0 := by
    have := qan.hasStrictDerivAt
    rwa [qd.deriv] at this
  have qf := qs.hasStrictFDerivAt_equiv (one_ne_zero)
  set e := qf.toOpenPartialHomeomorph q with he
  have ecoe : (e : ℝ → ℝ) = q := qf.toOpenPartialHomeomorph_coe
  have h0s : (0:ℝ) ∈ e.source := qf.mem_toOpenPartialHomeomorph_source
  have q0 : q 0 = 0 := by simp [hq]
  have h0t : (0:ℝ) ∈ e.target := by
    have := e.map_source h0s
    rwa [ecoe, q0] at this
  have s0 : e.symm 0 = 0 := by
    have := e.left_inv h0s
    rwa [ecoe, q0] at this
  have kan : AnalyticAt ℝ e.symm 0 := by
    refine e.analyticAt_symm (i := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 1 one_ne_zero)) h0t ?_ ?_
    · rw [s0, ecoe]; exact qan
    · rw [s0, ecoe]; exact qf.hasFDerivAt.fderiv
  set g : ℝ → ℝ := fun v => meanDensity F G (1 + e.symm v) with hg
  have gan : AnalyticAt ℝ g 0 := by
    have h1 : AnalyticAt ℝ (fun v => 1 + e.symm v) 0 := analyticAt_const.add kan
    exact hm.comp_of_eq h1 (by simp [s0])
  apply notan g gan
  have k0 : Tendsto e.symm (𝓝 0) (𝓝 0) := by
    have := kan.continuousAt.tendsto
    rwa [s0] at this
  have h1 : ∀ᶠ v in 𝓝 (0:ℝ), -1 < e.symm v := k0.eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 0))
  have h2 : ∀ᶠ v in 𝓝 (0:ℝ), v ∈ e.target := e.open_target.mem_nhds h0t
  filter_upwards [h1, h2] with v hv hvt
  have hr := e.right_inv hvt
  rw [ecoe] at hr
  have h3 : 0 ≤ 1 + e.symm v := by linarith
  simp only [hg]
  rw [mean_eq _ h3]
  congr 1
  have : v^2 = (q (e.symm v))^2 := by rw [hr]
  rw [this, hq]
  simp only
  rw [mul_pow, Real.sq_sqrt h3, add_sub_cancel_left]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_228894.main := by
  open OMA_H_S in
  refine ⟨F, G, by simp [F], jF, jG, GF, FG, ?_, ?_, ?_, dbound, intdens, contmean, final⟩
  · have e : drift F G = fun t z => along (1,0) F t (G t z) + along (0,1) (along (0,1) F) t (G t z) / 2 := rfl
    rw [e]
    intro p
    exact (j_compG _ (j_along _ _ jF) p).add ((j_compG _ (j_along _ _ (j_along _ _ jF)) p).div_const)
  · exact j_compG _ (j_along _ _ jF)
  · intro t z
    unfold diffusion
    rw [alongF]
    exact Dpos _ _
