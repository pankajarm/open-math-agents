import OMAStatements.S_arxiv_2512_05786_c2
import Mathlib

namespace RevHam

open OMA.S_arxiv_2512_05786_c2

/-- local analytic primitive of a real-analytic function -/
lemma local_prim {f : ℝ → ℝ} {x0 : ℝ} (hf : AnalyticAt ℝ f x0) :
    ∃ G : ℝ → ℝ, AnalyticAt ℝ G x0 ∧ ∀ᶠ x in nhds x0, HasDerivAt G (f x) x := by
  obtain ⟨p, hp⟩ := hf
  let c : ℕ → ℂ := fun n => ((p.coeff n : ℝ) : ℂ)
  let q := FormalMultilinearSeries.ofScalars ℂ c
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.radius_pos
  have hr0' : 0 < r := by exact_mod_cast hr0
  obtain ⟨C, _, hC⟩ := p.norm_mul_pow_le_of_lt_radius hr
  have hq : (r : ENNReal) ≤ q.radius := by
    refine q.le_radius_of_bound C fun n => ?_
    have : ‖q n‖ = ‖p n‖ := by
      rw [FormalMultilinearSeries.ofScalars_norm, FormalMultilinearSeries.norm_apply_eq_norm_coef]
      exact Complex.norm_real _
    rw [this]; exact hC n
  have hq0 : 0 < q.radius := lt_of_lt_of_le (by exact_mod_cast hr0') hq
  have hqs := q.hasFPowerSeriesOnBall hq0
  have hd : DifferentiableOn ℂ q.sum (Metric.ball (0:ℂ) r) := by
    intro z hz
    refine (hqs.analyticAt_of_mem ?_).differentiableAt.differentiableWithinAt
    rw [Metric.mem_eball, edist_dist]
    refine lt_of_lt_of_le ?_ hq
    rw [Metric.mem_ball] at hz
    rw [← ENNReal.ofReal_coe_nnreal]; exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hr0')).2 hz
  obtain ⟨G, hG⟩ := hd.isExactOn_ball
  have hGd : DifferentiableOn ℂ G (Metric.ball (0:ℂ) r) := fun z hz => (hG z hz).differentiableAt.differentiableWithinAt
  have hGa : AnalyticAt ℂ G ((0:ℝ):ℂ) := by
    rw [Complex.ofReal_zero]
    exact hGd.analyticAt (Metric.ball_mem_nhds _ (by exact_mod_cast hr0'))
  refine ⟨fun x => (G ((x - x0 : ℝ) : ℂ)).re, ?_, ?_⟩
  · have h1 : AnalyticAt ℝ (fun x : ℝ => (G (x : ℂ)).re) (x0 - x0) := by rw [sub_self]; exact hGa.re_ofReal
    exact h1.comp (f := fun x : ℝ => x - x0) (analyticAt_id.sub analyticAt_const)
  · have h1 : ∀ᶠ y : ℝ in nhds 0, HasSum (fun n => p n fun _ => y) (f (x0 + y)) := hp.eventually_hasSum
    have h2 : ∀ᶠ y : ℝ in nhds 0, |y| < r := by
      have := Metric.ball_mem_nhds (0:ℝ) (show (0:ℝ) < r by exact_mod_cast hr0')
      filter_upwards [this] with y hy; simpa using hy
    have ht : Filter.Tendsto (fun x : ℝ => x - x0) (nhds x0) (nhds 0) := by
      have : Filter.Tendsto (fun x : ℝ => x - x0) (nhds x0) (nhds (x0 - x0)) := (by fun_prop : Continuous fun x : ℝ => x - x0).tendsto _
      rwa [sub_self] at this
    filter_upwards [ht.eventually h1, ht.eventually h2] with x hx1 hx2
    set y := x - x0 with hy
    rw [show x0 + y = x by rw [hy]; ring] at hx1
    have hmem : ((y : ℝ) : ℂ) ∈ Metric.ball (0:ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real]; exact hx2
    have h3 : HasSum (fun n => q n fun _ => ((y : ℝ) : ℂ)) ((f x : ℝ) : ℂ) := by
      have := hx1.mapL Complex.ofRealCLM
      refine this.congr_fun fun n => ?_
      rw [FormalMultilinearSeries.ofScalars_apply_eq, FormalMultilinearSeries.apply_eq_pow_smul_coeff]
      simp [c, mul_comm]
    have h4 : q.sum ((y : ℝ) : ℂ) = ((f x : ℝ) : ℂ) := h3.tsum_eq
    have h5 := hG _ hmem
    rw [h4] at h5
    have h6 : HasDerivAt (fun x : ℝ => x - x0) 1 x := (hasDerivAt_id x).sub_const x0
    have h7 : HasDerivAt (fun t : ℝ => (G (t : ℂ)).re) (f x) y := by simpa using h5.real_of_complex
    have h8 := h7.comp (h := fun x : ℝ => x - x0) x h6
    rw [mul_one] at h8; exact h8

lemma prim {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) :
    ∃ F : ℝ → ℝ, AnalyticOnNhd ℝ F Set.univ ∧ ∀ x, HasDerivAt F (f x) x := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x trivial).continuousAt
  have hF : ∀ x, HasDerivAt (fun x => ∫ t in (0:ℝ)..x, f t) (f x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  refine ⟨_, fun x0 _ => ?_, hF⟩
  obtain ⟨G, hG, hGd⟩ := local_prim (hf x0 trivial)
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff_ball.1 hGd
  have h1 : AnalyticAt ℝ (fun x => G x + ((∫ t in (0:ℝ)..x0, f t) - G x0)) x0 := hG.add analyticAt_const
  refine h1.congr ?_
  filter_upwards [Metric.ball_mem_nhds x0 he] with x hx
  have h2 : ∀ y ∈ Metric.ball x0 e, HasDerivWithinAt (fun x => (∫ t in (0:ℝ)..x, f t) - G x) 0 (Metric.ball x0 e) y := by
    intro y hy
    have := ((hF y).sub (hball y hy)).hasDerivWithinAt (s := Metric.ball x0 e)
    rwa [sub_self] at this
  have h3 := (convex_ball x0 e).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) h2 (by simp)
    (Metric.mem_ball_self he) hx
  rw [zero_mul] at h3
  have h4 := norm_le_zero_iff.1 h3
  linarith

/-- inverse of an analytic function with positive derivative -/
lemma inv {f f' : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) (hd : ∀ x, HasDerivAt f (f' x) x) (hp : ∀ x, 0 < f' x) :
    IsOpen (Set.range f) ∧ Function.Injective f ∧
      ∃ g : ℝ → ℝ, AnalyticOnNhd ℝ g (Set.range f) ∧ ∀ x, g (f x) = x := by
  have hs : ∀ x, HasStrictDerivAt f (f' x) x := fun x => by
    have := (hf x trivial).hasStrictDerivAt; rwa [(hd x).deriv] at this
  have hinj : Function.Injective f := (strictMono_of_hasDerivAt_pos hd hp).injective
  have hopen : IsOpenMap f := isOpenMap_of_hasStrictDerivAt hs fun x => (hp x).ne'
  have hc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hemb : Topology.IsOpenEmbedding f := .of_continuous_injective_isOpenMap hc hinj hopen
  refine ⟨hemb.isOpen_range, hinj, (hemb.toOpenPartialHomeomorph f).symm, ?_, fun x => ?_⟩
  · rintro _ ⟨x, rfl⟩
    refine (hemb.toOpenPartialHomeomorph f).analyticAt_symm' (a := x)
      (i := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (f' x) (hp x).ne')) (by simp) (hf x trivial) ?_
    change fderiv ℝ f x = _
    rw [(hd x).hasFDerivAt.fderiv]; ext; simp
  · exact (hemb.toOpenPartialHomeomorph f).left_inv (by simp)

lemma ham (a b c : ℝ → ℝ) (ha : AnalyticOnNhd ℝ a Set.univ) (hb : AnalyticOnNhd ℝ b Set.univ)
    (hc : AnalyticOnNhd ℝ c Set.univ) (hpos : ∀ u, 0 < a u) :
    GloballyHamiltonian (fun z => (a z.1 * z.2, b z.1 + c z.1 * z.2 ^ 2)) := by
  obtain ⟨L, hL, hLd⟩ := prim (f := fun u => -(c u / a u)) fun u _ => ((hc u trivial).div (ha u trivial) (hpos u).ne').neg
  set m : ℝ → ℝ := fun u => Real.exp (L u) with hm
  have hma : AnalyticOnNhd ℝ m Set.univ := fun u _ => (hL u trivial).rexp
  have hmd : ∀ u, HasDerivAt m (m u * -(c u / a u)) u := fun u => (hLd u).exp
  have hm0 : ∀ u, 0 < m u := fun u => Real.exp_pos _
  obtain ⟨φ, hφ, hφd⟩ := prim (f := fun u => m u / a u) fun u _ => (hma u trivial).div (ha u trivial) (hpos u).ne'
  obtain ⟨Φ, hΦ, hΦd⟩ := prim (f := fun u => m u ^ 2 * b u / a u) fun u _ =>
    (((hma u trivial).pow 2).mul (hb u trivial)).div (ha u trivial) (hpos u).ne'
  obtain ⟨hop, hinj, g, hg, hgf⟩ := inv hφ hφd fun u => div_pos (hm0 u) (hpos u)
  let h : ℝ × ℝ → ℝ × ℝ := fun z => (φ z.1, m z.1 * z.2)
  have hh : ∀ z : ℝ × ℝ, HasFDerivAt h (((m z.1 / a z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (m z.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + z.2 • ((m z.1 * -(c z.1 / a z.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ))) z := by
    intro z
    have h1 : HasFDerivAt (fun z : ℝ × ℝ => z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
    have h2 : HasFDerivAt (fun z : ℝ × ℝ => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
    exact ((hφd z.1).comp_hasFDerivAt z h1).prodMk (((hmd z.1).comp_hasFDerivAt z h1).mul h2)
  let W : ℝ → ℝ := fun q => Φ (g q)
  have hW : AnalyticOnNhd ℝ W (Set.range φ) := fun q hq => (hΦ (g q) trivial).comp (hg q hq)
  -- derivative of `W`
  have hWd : ∀ u, HasDerivAt W (m u * b u) (φ u) := by
    intro u
    have h1 : HasDerivAt W (deriv W (φ u)) (φ u) := (hW _ ⟨u, rfl⟩).differentiableAt.hasDerivAt
    have h2 := h1.comp u (hφd u)
    have h3 : W ∘ φ = Φ := by funext x; simp [W, hgf]
    rw [h3] at h2
    have h4 := h2.unique (hΦd u)
    have h5 : deriv W (φ u) = m u * b u := by
      have := (hm0 u).ne'; have := (hpos u).ne'
      field_simp at h4; exact h4
    rwa [h5] at h1
  let H : ℝ × ℝ → ℝ := fun y => y.2 ^ 2 / 2 - W y.1
  have hHd : ∀ z : ℝ × ℝ, HasFDerivAt H ((m z.1 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ -
      (m z.1 * b z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) (h z) := by
    intro z
    have h1 : HasFDerivAt (fun z : ℝ × ℝ => z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (h z) := hasFDerivAt_fst
    have h2 : HasFDerivAt (fun z : ℝ × ℝ => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (h z) := hasFDerivAt_snd
    have h3 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) (m z.1 * z.2) (m z.1 * z.2) := by
      have := ((hasDerivAt_id (m z.1 * z.2)).pow 2).div_const 2
      simpa using this
    have h4 : HasFDerivAt (fun y : ℝ × ℝ => y.2 ^ 2 / 2) ((m z.1 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (h z) :=
      HasDerivAt.comp_hasFDerivAt (h₂ := fun t : ℝ => t ^ 2 / 2) (h z) h3 h2
    exact h4.sub (HasDerivAt.comp_hasFDerivAt (h₂ := W) (h z) (hWd z.1) h1)
  refine ⟨{y | y.1 ∈ Set.range φ}, h, H, W, hop.preimage continuous_fst, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, fun _ => rfl, ?_⟩
  · intro z _; exact ⟨z.1, rfl⟩
  · intro z _ w _ hzw
    have e1 : z.1 = w.1 := hinj (congrArg Prod.fst hzw)
    have e2 : m z.1 * z.2 = m w.1 * w.2 := congrArg Prod.snd hzw
    rw [e1] at e2
    exact Prod.ext e1 (mul_left_cancel₀ (hm0 _).ne' e2)
  · rintro ⟨q, p⟩ ⟨u, hu⟩
    refine ⟨(u, p / m u), trivial, Prod.ext hu ?_⟩
    change m u * (p / m u) = p
    field_simp [(hm0 u).ne']
  · intro z _
    exact ((hφ z.1 trivial).comp analyticAt_fst).prod (((hma z.1 trivial).comp analyticAt_fst).mul analyticAt_snd)
  · intro z
    rw [(hh z).fderiv]
    have k1 := (div_pos (hm0 z.1) (hpos z.1)).ne'
    have k2 := (hm0 z.1).ne'
    constructor
    · intro v w hvw
      have e1 : m z.1 / a z.1 * v.1 = m z.1 / a z.1 * w.1 := by simpa using congrArg Prod.fst hvw
      have e2 : m z.1 * v.2 + z.2 * ((m z.1 * -(c z.1 / a z.1)) * v.1) =
          m z.1 * w.2 + z.2 * ((m z.1 * -(c z.1 / a z.1)) * w.1) := by simpa using congrArg Prod.snd hvw
      have e3 := mul_left_cancel₀ k1 e1
      rw [e3] at e2
      exact Prod.ext e3 (mul_left_cancel₀ k2 (add_right_cancel e2))
    · intro y
      refine ⟨(y.1 / (m z.1 / a z.1), (y.2 - z.2 * ((m z.1 * -(c z.1 / a z.1)) * (y.1 / (m z.1 / a z.1)))) / m z.1), ?_⟩
      refine Prod.ext ?_ ?_
      · change m z.1 / a z.1 * (y.1 / (m z.1 / a z.1)) = y.1
        exact mul_div_cancel₀ _ k1
      · change m z.1 * ((y.2 - z.2 * ((m z.1 * -(c z.1 / a z.1)) * (y.1 / (m z.1 / a z.1)))) / m z.1) +
          z.2 * ((m z.1 * -(c z.1 / a z.1)) * (y.1 / (m z.1 / a z.1))) = y.2
        rw [mul_div_cancel₀ _ k2]; ring
  · intro z; simp [h, R]
  · intro y hy
    exact ((analyticAt_snd.pow 2).div_const).sub ((hW y.1 hy).comp analyticAt_fst)
  · intro z
    rw [(hh z).fderiv, (hHd z).fderiv]
    have k := (hpos z.1).ne'
    refine Prod.ext ?_ ?_
    · simp; field_simp
    · simp; field_simp; ring

end RevHam

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_05786_c2.main := by
  intro a b c ha hb hc hpos
  exact ⟨fun z => by simp [OMA.S_arxiv_2512_05786_c2.R], RevHam.ham a b c ha hb hc hpos⟩
