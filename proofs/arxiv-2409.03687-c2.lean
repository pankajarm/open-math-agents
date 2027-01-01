import OMAStatements.S_arxiv_2409_03687_c2
import Mathlib

namespace KentC2409

open Filter Topology Set BoundedContinuousFunction

abbrev B := ℝ →ᵇ ℂ

/-- The average `(1/T) ∫_1^T f`. -/
noncomputable def avg (T : ℝ) : B →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => (∫ t in (1 : ℝ)..T, f t) / T
      map_add' := fun f g => by
        simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]
        rw [intervalIntegral.integral_add (f.continuous.intervalIntegrable _ _)
          (g.continuous.intervalIntegrable _ _), add_div]
      map_smul' := fun c f => by
        simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul, RingHom.id_apply]
        rw [intervalIntegral.integral_const_mul, mul_div_assoc] }
    (|T - 1| / |T|) fun f => by
      change ‖(∫ t in (1 : ℝ)..T, f t) / (T : ℂ)‖ ≤ _
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_mul_eq_mul_div, mul_comm]
      gcongr
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => f.norm_coe_le_norm t

lemma avg_apply (T : ℝ) (f : B) : avg T f = (∫ t in (1 : ℝ)..T, f t) / T := rfl

lemma avg_le {T : ℝ} (hT : 1 ≤ T) (f : B) : ‖avg T f‖ ≤ ‖f‖ := by
  refine (LinearMap.mkContinuous_norm_le' _ _ |> fun h => ((avg T).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))).trans ?_
  refine mul_le_of_le_one_left (norm_nonneg _) (max_le ?_ zero_le_one)
  rw [abs_of_nonneg (by linarith), abs_of_pos (by linarith), div_le_one (by linarith)]
  linarith

def HasMean (f : B) (L : ℂ) : Prop := Tendsto (fun T => avg T f) atTop (𝓝 L)

lemma closed_mean : IsClosed {f : B | ∃ L, HasMean f L} := by
  refine isClosed_of_closure_subset fun f hf => ?_
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨g, ⟨L, hL⟩, hg⟩ := Metric.mem_closure_iff.1 hf (ε / 3) (by linarith)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hL.cauchySeq (ε / 3) (by linarith)
  refine ⟨max N 1, fun m hm n hn => ?_⟩
  have h : ∀ m ≥ max N 1, dist (avg m f) (avg m g) < ε / 3 := fun m hm => by
    rw [dist_eq_norm, ← map_sub]
    refine (avg_le ((le_max_right _ _).trans hm) _).trans_lt ?_
    rwa [← dist_eq_norm]
  have h1 := h m hm
  have h2 := h n hn
  have h3 := hN m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
  have h4 := dist_triangle4 (avg m f) (avg m g) (avg n g) (avg n f)
  rw [dist_comm (avg n g)] at h4
  linarith

lemma mean_tsum (f : ℕ → B) (L : ℕ → ℂ) (hf : Summable fun n => ‖f n‖) (h : ∀ n, HasMean (f n) (L n)) :
    HasMean (∑' n, f n) (∑' n, L n) := by
  have h1 : (fun T => avg T (∑' n, f n)) = fun T => ∑' n, avg T (f n) := by
    funext T; exact (avg T).map_tsum hf.of_norm
  unfold HasMean
  rw [h1]
  refine tendsto_tsum_of_dominated_convergence hf h ?_
  filter_upwards [eventually_ge_atTop 1] with T hT n using avg_le hT _

lemma mean_smul (c : ℂ) {f : B} {L : ℂ} (h : HasMean f L) : HasMean (c • f) (c * L) := by
  unfold HasMean
  simp only [map_smul, smul_eq_mul]
  exact h.const_mul c

/-- Characters. -/
noncomputable def e (l : ℝ) : B :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t : ℝ => Complex.exp ((l * t : ℝ) * Complex.I))
    (by fun_prop) 1 fun t => by rw [Complex.norm_exp_ofReal_mul_I]

lemma e_apply (l t : ℝ) : e l t = Complex.exp ((l * t : ℝ) * Complex.I) := rfl

lemma norm_e (l : ℝ) : ‖e l‖ ≤ 1 :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one _

lemma e_mul (a b : ℝ) : e a * e b = e (a + b) := by
  ext t
  rw [BoundedContinuousFunction.mul_apply, e_apply, e_apply, e_apply, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma mean_e (l : ℝ) : HasMean (e l) (if l = 0 then 1 else 0) := by
  unfold HasMean
  simp only [avg_apply]
  split_ifs with h
  · subst h
    have h1 : Tendsto (fun T : ℝ => ((1 - T⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((1 - 0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp (tendsto_inv_atTop_zero.const_sub 1)
    rw [sub_zero, Complex.ofReal_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    have : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    simp only [e_apply, zero_mul, Complex.ofReal_zero, Complex.exp_zero, intervalIntegral.integral_const]
    rw [Complex.real_smul]
    push_cast
    field_simp
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun T : ℝ => 2 / |l| * T⁻¹) atTop (𝓝 (2 / |l| * 0)) :=
      tendsto_inv_atTop_zero.const_mul _
    rw [mul_zero] at h1
    refine squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) ?_ h1
    filter_upwards [eventually_gt_atTop 0] with T hT
    have hc : (l : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    have h2 : ∀ t : ℝ, e l t = Complex.exp ((l : ℂ) * Complex.I * t) := fun t => by
      rw [e_apply]; congr 1; push_cast; ring
    simp only [h2]
    rw [integral_exp_mul_complex hc, norm_div, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hT, ← div_eq_mul_inv]
    gcongr
    rw [← h2, ← h2]
    refine (norm_sub_le _ _).trans ?_
    rw [e_apply, e_apply, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
    norm_num

/-- Uniform closure of the trigonometric polynomials. -/
noncomputable def AP : Subalgebra ℂ B := (Algebra.adjoin ℂ (range e)).topologicalClosure

lemma e_mem (l : ℝ) : e l ∈ AP :=
  Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin ⟨l, rfl⟩)

lemma AP_mean (f : B) (hf : f ∈ AP) : ∃ L, HasMean f L := by
  have h1 : (Algebra.adjoin ℂ (range e) : Set B) ⊆ {f : B | ∃ L, HasMean f L} := by
    intro g hg
    have h2 : Subalgebra.toSubmodule (Algebra.adjoin ℂ (range e)) = Submodule.span ℂ (range e) := by
      apply Algebra.adjoin_eq_span_of_subset
      have h3 : Submonoid.closure (range e) ≤
          { carrier := range e
            mul_mem' := by
              rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
              exact ⟨a + b, (e_mul a b).symm⟩
            one_mem' := ⟨0, by ext t; simp [e_apply]⟩ } := Submonoid.closure_le.2 fun _ h => h
      exact fun x hx => Submodule.subset_span (h3 hx)
    have h4 : g ∈ Submodule.span ℂ (range e) := by rw [← h2]; exact hg
    induction h4 using Submodule.span_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact ⟨_, mean_e l⟩
    | zero => exact ⟨0, by unfold HasMean; simp⟩
    | add x y hx hy ihx ihy =>
      obtain ⟨a, ha⟩ := ihx (by rw [← h2] at hx; exact hx)
      obtain ⟨b, hb⟩ := ihy (by rw [← h2] at hy; exact hy)
      exact ⟨a + b, by unfold HasMean; simp only [map_add]; exact ha.add hb⟩
    | smul c x hx ih =>
      obtain ⟨a, ha⟩ := ih (by rw [← h2] at hx; exact hx)
      exact ⟨c * a, mean_smul c ha⟩
  exact closure_minimal h1 closed_mean hf

lemma AP_closed : IsClosed (AP : Set B) := Subalgebra.isClosed_topologicalClosure _

variable (c : ℕ → ℂ)

lemma summ_norm (hc : Summable fun n => ‖c n‖) (l : ℕ → ℝ) : Summable fun n => ‖c n • e (l n)‖ :=
  hc.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
    rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_e _)

lemma mem_AP (hc : Summable fun n => ‖c n‖) (l : ℕ → ℝ) : ∑' n, c n • e (l n) ∈ AP :=
  AP_closed.mem_of_tendsto (summ_norm c hc l).of_norm.hasSum
    (Eventually.of_forall fun _ => sum_mem fun _ _ => AP.smul_mem (e_mem _) _)

lemma tsum_apply' (hc : Summable fun n => ‖c n‖) (l : ℕ → ℝ) (t : ℝ) :
    (∑' n, c n • e (l n) : B) t = ∑' n, c n * Complex.exp ((l n * t : ℝ) * Complex.I) :=
  (evalCLM ℂ t).map_tsum (summ_norm c hc l).of_norm

/-- The Dirichlet series `∑ c n n^{-it}` and its conjugate. -/
noncomputable def F : B := ∑' n : ℕ, c n • e (-Real.log n)
noncomputable def G : B := ∑' n : ℕ, (starRingEnd ℂ (c n)) • e (Real.log n)

lemma conj_summ (hc : Summable fun n => ‖c n‖) : Summable fun n => ‖starRingEnd ℂ (c n)‖ := by
  simpa using hc

lemma G_apply (hc : Summable fun n => ‖c n‖) (t : ℝ) : G c t = starRingEnd ℂ (F c t) := by
  unfold F G
  rw [tsum_apply' c hc, tsum_apply' _ (conj_summ c hc), Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 2; push_cast; ring

lemma N_apply (hc : Summable fun n => ‖c n‖) (t : ℝ) : (F c * G c) t = ((‖F c t‖ ^ 2 : ℝ) : ℂ) := by
  rw [BoundedContinuousFunction.mul_apply, G_apply c hc, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma mean_sq (hc : Summable fun n => ‖c n‖) (h0 : c 0 = 0) :
    HasMean (F c * G c) (∑' n, ((‖c n‖ ^ 2 : ℝ) : ℂ)) := by
  have hF := (summ_norm c hc fun n => -Real.log n).of_norm
  have hG := (summ_norm _ (conj_summ c hc) fun n => Real.log n).of_norm
  have h1 : F c * G c = ∑' n : ℕ, c n • (e (-Real.log n) * G c) := by
    unfold F
    rw [← hF.tsum_mul_right]
    simp only [smul_mul_assoc]
  rw [h1]
  refine mean_tsum _ _ ?_ fun n => ?_
  · refine (hc.mul_right ‖G c‖).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (norm_nonneg _)
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_e _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [h0]; unfold HasMean; simp
  have h2 : ((‖c n‖ ^ 2 : ℝ) : ℂ) = c n * starRingEnd ℂ (c n) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h2]
  apply mean_smul
  have h3 : e (-Real.log n) * G c = ∑' m : ℕ, starRingEnd ℂ (c m) • e (-Real.log n + Real.log m) := by
    unfold G
    rw [← hG.tsum_mul_left]
    simp only [mul_smul_comm, e_mul]
  have h4 : starRingEnd ℂ (c n) = ∑' m : ℕ, starRingEnd ℂ (c m) * (if -Real.log n + Real.log m = 0 then 1 else 0) := by
    rw [tsum_eq_single n]
    · simp
    · intro m hm
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simp [h0]
      · rw [if_neg, mul_zero]
        intro h
        have h5 : Real.log m = Real.log n := by linarith
        have h6 := Real.log_injOn_pos (Set.mem_Ioi.2 (by exact_mod_cast hm0 : (0 : ℝ) < m))
          (Set.mem_Ioi.2 (by exact_mod_cast hn : (0 : ℝ) < n)) h5
        exact hm (by exact_mod_cast h6)
  rw [h3, h4]
  exact mean_tsum _ _ (summ_norm _ (conj_summ c hc) _) fun m => mean_smul _ (mean_e _)

lemma aeval_apply (N : B) (r : ℝ → ℝ) (hN : ∀ t, N t = (r t : ℂ)) (p : Polynomial ℝ) (t : ℝ) :
    (Polynomial.aeval N p : B) t = ((p.eval (r t) : ℝ) : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.pow_apply, hN]
    simp [BoundedContinuousFunction.algebraMap_apply]

lemma mean_pow (hc : Summable fun n => ‖c n‖) (s : ℂ) (hs : 0 < s.re) :
    ∃ H : B, (∀ t, H t = ((‖F c t‖ ^ 2 : ℝ) : ℂ) ^ s) ∧ ∃ L, HasMean H L := by
  set N := F c * G c with hNdef
  have hN : N ∈ AP := AP.mul_mem (mem_AP c hc _) (mem_AP _ (conj_summ c hc) _)
  have hr : ∀ t, ‖F c t‖ ^ 2 ∈ Icc 0 ‖N‖ := fun t => ⟨by positivity, by
    have := N.norm_coe_le_norm t
    rwa [N_apply c hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this⟩
  have hcont : Continuous fun x : ℝ => (x : ℂ) ^ s := Complex.continuous_ofReal_cpow_const hs
  let H : B := BoundedContinuousFunction.ofNormedAddCommGroup (fun t => ((‖F c t‖ ^ 2 : ℝ) : ℂ) ^ s)
    (hcont.comp ((F c).continuous.norm.pow 2)) (‖N‖ ^ s.re) fun t => by
      rw [Complex.norm_cpow_eq_rpow_re_of_nonneg (hr t).1 hs.ne']
      exact Real.rpow_le_rpow (hr t).1 (hr t).2 hs.le
  refine ⟨H, fun t => rfl, AP_mean H ?_⟩
  rw [← SetLike.mem_coe, ← AP_closed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 ‖N‖ (fun x : ℝ => ((x : ℂ) ^ s).re)
    (Complex.continuous_re.comp hcont).continuousOn (ε / 4) (by linarith)
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 ‖N‖ (fun x : ℝ => ((x : ℂ) ^ s).im)
    (Complex.continuous_im.comp hcont).continuousOn (ε / 4) (by linarith)
  have hmem : ∀ p : Polynomial ℝ, (Polynomial.aeval N p : B) ∈ AP := by
    intro p
    have : Polynomial.aeval N p = ((Polynomial.aeval (⟨N, hN⟩ : AP) (p.map (algebraMap ℝ ℂ)) : AP) : B) := by
      rw [← Subalgebra.val_apply, ← Polynomial.aeval_algHom_apply, Polynomial.aeval_map_algebraMap]
      rfl
    rw [this]; exact Subtype.property _
  refine ⟨Polynomial.aeval N p + Complex.I • Polynomial.aeval N q,
    AP.add_mem (hmem p) (AP.smul_mem (hmem q) _), ?_⟩
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (by linarith : (0 : ℝ) ≤ ε / 2)).2 fun t => ?_)
    (by linarith : ε / 2 < ε)
  have h1 := hp _ (hr t)
  have h2 := hq _ (hr t)
  rw [BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply,
    aeval_apply N (fun t => ‖F c t‖ ^ 2) (N_apply c hc), aeval_apply N (fun t => ‖F c t‖ ^ 2) (N_apply c hc),
    dist_comm, dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h3 : H t = ((‖F c t‖ ^ 2 : ℝ) : ℂ) ^ s := rfl
  rw [h3]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, smul_eq_mul, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  simp only [zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add]
  linarith

/-! Dirichlet series of the convolution powers of the logarithm. -/

noncomputable def logC : ArithmeticFunction ℂ := ⟨fun n => (Real.log n : ℂ), by simp⟩

lemma logC_pow (k n : ℕ) : (logC ^ k) n = (((ArithmeticFunction.log ^ k) n : ℝ) : ℂ) := by
  induction k generalizing n with
  | zero => by_cases h : n = 1 <;> simp [ArithmeticFunction.one_apply, h]
  | succ k ih =>
    rw [pow_succ, pow_succ, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ih]; rfl

lemma summ_log {z : ℂ} (hz : 1 < z.re) : LSeriesSummable (fun n => logC n) z ∧
    LSeries (fun n => logC n) z = -deriv riemannZeta z := by
  have h1 : LSeries.abscissaOfAbsConv 1 < z.re := by
    rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast hz
  have h2 : (fun n => logC n) = LSeries.logMul 1 := by
    funext n; simp [logC, LSeries.logMul, Complex.natCast_log]
  rw [h2]
  refine ⟨LSeriesSummable_logMul_of_lt_re h1, ?_⟩
  have h3 : deriv riemannZeta z = deriv (LSeries 1) z := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
    exact (LSeries_one_eq_riemannZeta hw).symm
  rw [h3, LSeries_deriv h1, neg_neg]

lemma summ_pow {z : ℂ} (hz : 1 < z.re) (k : ℕ) : LSeriesSummable (fun n => (logC ^ k) n) z ∧
    LSeries (fun n => (logC ^ k) n) z = (-deriv riemannZeta z) ^ k := by
  induction k with
  | zero =>
    have h : (fun n => ((logC ^ 0 : ArithmeticFunction ℂ)) n) = LSeries.delta := by
      funext n; simp [ArithmeticFunction.one_apply, LSeries.delta]
    rw [h, LSeries_delta]
    refine ⟨?_, by simp⟩
    refine summable_of_ne_finset_zero (s := {1}) fun n hn => ?_
    simp only [Finset.mem_singleton] at hn
    by_cases h0 : n = 0
    · simp [h0]
    · rw [LSeries.term_of_ne_zero h0]; simp [LSeries.delta, hn]
  | succ k ih =>
    rw [pow_succ logC]
    exact ⟨ArithmeticFunction.LSeriesSummable_mul ih.1 (summ_log hz).1, by
      rw [ArithmeticFunction.LSeries_mul' ih.1 (summ_log hz).1, ih.2, (summ_log hz).2, pow_succ]⟩

/-- Coefficients on the vertical line with real part `σ`. -/
noncomputable def coef (σ : ℝ) (k n : ℕ) : ℂ := LSeries.term (fun n => (logC ^ k) n) σ n

lemma coef_zero (σ : ℝ) (k : ℕ) : coef σ k 0 = 0 := by simp [coef]

lemma coef_norm (σ : ℝ) (k n : ℕ) : ‖coef σ k n‖ ^ 2 =
    (ArithmeticFunction.log ^ k) n ^ 2 / (n : ℝ) ^ (2 * σ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [coef]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    unfold coef
    rw [LSeries.term_of_ne_zero hn.ne', logC_pow, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs,
      Complex.norm_natCast_cpow_of_pos hn, Complex.ofReal_re]
    have h : ((n : ℝ) ^ σ) ^ 2 = (n : ℝ) ^ (2 * σ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; congr 1; push_cast; ring
    rw [h]

lemma coef_summ {σ : ℝ} (hσ : 1 < σ) (k : ℕ) : Summable fun n => ‖coef σ k n‖ :=
  (summ_pow (z := σ) (by simpa using hσ) k).1.norm

lemma F_coef {σ : ℝ} (hσ : 1 < σ) (k : ℕ) (t : ℝ) :
    F (coef σ k) t = (-deriv riemannZeta (σ + t * Complex.I)) ^ k := by
  rw [← (summ_pow (z := σ + t * Complex.I) (by simpa using hσ) k).2]
  unfold F LSeries
  rw [tsum_apply' _ (coef_summ hσ k)]
  refine tsum_congr fun n => ?_
  unfold coef
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [LSeries.term_of_ne_zero hn.ne', LSeries.term_of_ne_zero hn.ne', Complex.cpow_add _ _ hn', div_mul_eq_div_div,
      div_eq_mul_inv (_ / _) ((n : ℂ) ^ ((t : ℂ) * Complex.I))]
    congr 1
    rw [Complex.cpow_def_of_ne_zero hn', ← Complex.exp_neg, ← Complex.natCast_log]
    congr 1; push_cast; ring

end KentC2409

open OMA.S_arxiv_2409_03687_c2 KentC2409 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2409_03687_c2.main := by
  intro σ hσ
  refine ⟨fun s hs => ?_, fun k => ⟨?_, ?_⟩⟩
  · obtain ⟨H, hH, L, hL⟩ := mean_pow (coef σ 1) (coef_summ hσ 1) s hs
    refine ⟨L, hL.congr fun T => ?_⟩
    rw [avg_apply]
    unfold zetaDerivMean
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [hH, F_coef hσ, pow_one, norm_neg]
    have h0 := norm_nonneg (deriv riemannZeta (σ + t * Complex.I))
    set x := ‖deriv riemannZeta (σ + t * Complex.I)‖
    rw [Complex.cpow_ofNat_mul, sq, sq, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg h0 h0]
  · have h1 := coef_summ hσ k
    have h2 : Summable fun n => ‖coef σ k n‖ ^ 2 := by
      refine (h1.mul_left (∑' n, ‖coef σ k n‖)).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (h1.le_tsum n fun _ _ => norm_nonneg _) (norm_nonneg _)
    exact h2.congr fun n => coef_norm σ k n
  · have h := mean_sq (coef σ k) (coef_summ hσ k) (coef_zero σ k)
    simp only [coef_norm] at h
    rw [Complex.ofReal_tsum]
    refine h.congr fun T => ?_
    rw [avg_apply]
    unfold zetaDerivMean
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [N_apply _ (coef_summ hσ k), F_coef hσ, norm_pow, norm_neg]
    rw [show (2 * (k : ℂ)) = ((2 * k : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast]
    push_cast
    ring
