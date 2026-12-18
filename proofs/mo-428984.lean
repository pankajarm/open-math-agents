import OMAStatements.S_mo_428984

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace OMA.P_mo_428984

open OMA.S_mo_428984

private lemma eq_const_of_deriv_zero {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0))
    (hd : ∀ t > 0, HasDerivAt f 0 t) : ∀ t ≥ 0, f t = f 0 := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rfl
  · have hanti : AntitoneOn f (Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0) hc
        (fun x hx => by rw [interior_Ici] at hx; exact (hd x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [interior_Ici] at hx; rw [(hd x hx).deriv])
    have hmono : MonotoneOn f (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) hc
        (fun x hx => by rw [interior_Ici] at hx; exact (hd x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [interior_Ici] at hx; rw [(hd x hx).deriv])
    exact le_antisymm (hanti Set.self_mem_Ici ht ht) (hmono Set.self_mem_Ici ht ht)

private lemma moment_zero (μ : Measure Sphere) (v : E) :
    moment μ 0 v = μ.real univ := by
  simp [moment, Measure.real]

private lemma mass_const {μ : ℝ → Measure Sphere} (heat : HeatFlow μ) :
    ∀ t ≥ 0, μ t univ = μ 0 univ := by
  have hreal : ∀ t ≥ 0, (μ t).real univ = (μ 0).real univ := by
    apply eq_const_of_deriv_zero
    · simpa [Measure.real] using heat.continuous (fun _ => 1) continuous_const
    · intro t ht
      have h := heat.equation 0 0 t ht
      simp only [moment_zero, CharP.cast_eq_zero, zero_mul, sub_self] at h
      exact h
  intro t ht
  haveI : IsFiniteMeasure (μ t) := heat.finite t ht
  haveI : IsFiniteMeasure (μ 0) := heat.finite 0 le_rfl
  have h1 := hreal t ht
  rw [Measure.real, Measure.real] at h1
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (μ t) univ) (measure_ne_top (μ 0) univ)).mp h1

private lemma moment_one_zero {μ : ℝ → Measure Sphere} (heat : HeatFlow μ)
    (h0 : ∀ v : E, moment (μ 0) 1 v = 0) :
    ∀ t ≥ 0, ∀ v : E, moment (μ t) 1 v = 0 := by
  intro t ht v
  let g : ℝ → ℝ := fun s => Real.exp (2 * s) * moment (μ s) 1 v
  have hg_cont : ContinuousOn g (Ici 0) := by
    refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
    have hc : Continuous (fun x : Sphere => ⟪v, (x : E)⟫_ℝ ^ 1) :=
      ((continuous_const.inner continuous_subtype_val).pow 1)
    exact heat.continuous _ hc
  have hg_deriv : ∀ s > 0, HasDerivAt g 0 s := by
    intro s hs
    have h1 : HasDerivAt (fun u : ℝ => Real.exp (2 * u)) (Real.exp (2 * s) * 2) s :=
      (Real.hasDerivAt_exp (2 * s)).comp s (by simpa using (hasDerivAt_id s).const_mul 2)
    have h2 := heat.equation 1 v s hs
    refine (h1.mul h2).congr_deriv ?_
    norm_num
    ring
  have hg_eq := eq_const_of_deriv_zero hg_cont hg_deriv t ht
  dsimp [g] at hg_eq
  rw [h0 v, mul_zero] at hg_eq
  exact (mul_eq_zero.mp hg_eq).resolve_left (Real.exp_pos _).ne'

private lemma moment_two_decay {μ : ℝ → Measure Sphere} (heat : HeatFlow μ) :
    ∀ t ≥ 0, ∀ v : E,
      moment (μ t) 2 v - ‖v‖ ^ 2 * (μ 0).real univ / 3 =
        Real.exp (-6 * t) * (moment (μ 0) 2 v - ‖v‖ ^ 2 * (μ 0).real univ / 3) := by
  intro t ht v
  set m := (μ 0).real univ
  have hm : ∀ s ≥ 0, moment (μ s) 0 v = m := fun s hs => by
    rw [moment_zero, Measure.real, mass_const heat s hs, ← Measure.real]
  let g : ℝ → ℝ := fun s => Real.exp (6 * s) * (moment (μ s) 2 v - ‖v‖ ^ 2 * m / 3)
  have hg_cont : ContinuousOn g (Ici 0) := by
    refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
    have hc : Continuous (fun x : Sphere => ⟪v, (x : E)⟫_ℝ ^ 2) :=
      ((continuous_const.inner continuous_subtype_val).pow 2)
    exact (heat.continuous _ hc).sub continuousOn_const
  have hg_deriv : ∀ s > 0, HasDerivAt g 0 s := by
    intro s hs
    have h1 : HasDerivAt (fun u : ℝ => Real.exp (6 * u)) (Real.exp (6 * s) * 6) s :=
      (Real.hasDerivAt_exp (6 * s)).comp s (by simpa using (hasDerivAt_id s).const_mul 6)
    have h2 := (heat.equation 2 v s hs).sub_const (‖v‖ ^ 2 * m / 3)
    rw [hm s hs.le] at h2
    refine (h1.mul h2).congr_deriv ?_
    norm_num
    ring
  have hg_eq := eq_const_of_deriv_zero hg_cont hg_deriv t ht
  dsimp [g] at hg_eq
  simp only [mul_zero, Real.exp_zero, one_mul] at hg_eq
  have hinv : Real.exp (-6 * t) * Real.exp (6 * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc
    moment (μ t) 2 v - ‖v‖ ^ 2 * m / 3
        = Real.exp (-6 * t) * (Real.exp (6 * t) * (moment (μ t) 2 v - ‖v‖ ^ 2 * m / 3)) := by
      rw [← mul_assoc, hinv, one_mul]
    _ = Real.exp (-6 * t) * (moment (μ 0) 2 v - ‖v‖ ^ 2 * m / 3) := by rw [hg_eq]

private lemma minkowski_preserved {μ : ℝ → Measure Sphere} (heat : HeatFlow μ)
    (h0 : MinkowskiConditions (μ 0)) : ∀ t ≥ 0, MinkowskiConditions (μ t) := by
  intro t ht
  refine ⟨moment_one_zero heat h0.1 t ht, ?_⟩
  intro v hv
  have hpos0 : 0 < (μ 0) {x : Sphere | ⟪v, (x : E)⟫_ℝ ≠ 0} := h0.2 v hv
  haveI : IsFiniteMeasure (μ 0) := heat.finite 0 le_rfl
  haveI : IsFiniteMeasure (μ t) := heat.finite t ht
  have hm0_pos : 0 < (μ 0).real univ := by
    rw [Measure.real]
    have hlt : 0 < (μ 0) univ := lt_of_lt_of_le hpos0 (measure_mono (subset_univ _))
    exact ENNReal.toReal_pos hlt.ne' (measure_ne_top (μ 0) univ)
  have hmom0_pos : 0 < moment (μ 0) 2 v := by
    unfold moment
    have hint : Integrable (fun x : Sphere => ⟪v, (x : E)⟫_ℝ ^ 2) (μ 0) :=
      ((continuous_const.inner continuous_subtype_val).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) hint]
    have hsupp : Function.support (fun x : Sphere => ⟪v, (x : E)⟫_ℝ ^ 2) =
        {x : Sphere | ⟪v, (x : E)⟫_ℝ ≠ 0} := by
      ext x; simp [Function.mem_support]
    rw [hsupp]
    exact hpos0
  have hmomt_pos : 0 < moment (μ t) 2 v := by
    have hdec := moment_two_decay heat t ht v
    have hexp_pos : 0 < Real.exp (-6 * t) := Real.exp_pos _
    have hexp_le : Real.exp (-6 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hterm : 0 < ‖v‖ ^ 2 * (μ 0).real univ / 3 := by positivity
    have hrew : moment (μ t) 2 v =
        Real.exp (-6 * t) * moment (μ 0) 2 v + (1 - Real.exp (-6 * t)) * (‖v‖ ^ 2 * (μ 0).real univ / 3) := by
      linarith
    rw [hrew]
    have h1 : 0 < Real.exp (-6 * t) * moment (μ 0) 2 v := mul_pos hexp_pos hmom0_pos
    have h2 : 0 ≤ (1 - Real.exp (-6 * t)) * (‖v‖ ^ 2 * (μ 0).real univ / 3) :=
      mul_nonneg (by linarith) hterm.le
    linarith
  by_contra hnot
  have hzero : (μ t) {x : Sphere | ⟪v, (x : E)⟫_ℝ ≠ 0} = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hnot)
  have hae : (fun x : Sphere => ⟪v, (x : E)⟫_ℝ ^ 2) =ᵐ[μ t] (fun _ => 0) := by
    rw [Filter.EventuallyEq, ae_iff]
    have heq : {x : Sphere | ¬ ⟪v, (x : E)⟫_ℝ ^ 2 = 0} = {x : Sphere | ⟪v, (x : E)⟫_ℝ ≠ 0} := by
      ext x; simp
    rw [heq]
    exact hzero
  have hmom0 : moment (μ t) 2 v = 0 := by
    unfold moment
    rw [integral_congr_ae hae, integral_zero]
  linarith

private lemma ode_tendsto {y w : ℝ → ℝ} {c L : ℝ} (hc : 0 < c)
    (hy_cont : ContinuousOn y (Ici 0))
    (hode : ∀ t > 0, HasDerivAt y (c * w t - c * y t) t)
    (hw : Tendsto w atTop (𝓝 L)) :
    Tendsto y atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hw ⊢
  intro ε hε
  rcases hw (ε / 2) (by linarith) with ⟨T₀, hT₀⟩
  let T := max T₀ 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbound : ∀ t ≥ T, |y t - L| ≤ Real.exp (-c * (t - T)) * |y T - L| + ε / 2 := by
    intro t ht
    -- Upper bound: g(s) = exp(c s) * (y s - L - ε/2) is antitone on [T, ∞)
    have hupper : y t - L - ε / 2 ≤ Real.exp (-c * (t - T)) * (y T - L - ε / 2) := by
      let g : ℝ → ℝ := fun s => Real.exp (c * s) * (y s - (L + ε / 2))
      have hg_deriv : ∀ s > 0, HasDerivAt g (c * Real.exp (c * s) * (w s - L - ε / 2)) s := by
        intro s hs
        have h1 : HasDerivAt (fun u => Real.exp (c * u)) (Real.exp (c * s) * c) s :=
          (Real.hasDerivAt_exp (c * s)).comp s (by simpa using (hasDerivAt_id s).const_mul c)
        have h2 := (hode s hs).sub_const (L + ε / 2)
        refine (h1.mul h2).congr_deriv ?_
        ring
      have hanti : AntitoneOn g (Ici T) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici T)
        · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
            ((hy_cont.mono (Ici_subset_Ici.mpr hT_pos.le)).sub continuousOn_const))
        · intro s hs
          rw [interior_Ici] at hs
          exact (hg_deriv s (hT_pos.trans hs)).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [interior_Ici] at hs
          rw [(hg_deriv s (hT_pos.trans hs)).deriv]
          have hws : w s - L ≤ ε / 2 := by
            have := hT₀ s ((le_max_left T₀ 1).trans hs.le)
            rw [Real.dist_eq, abs_lt] at this
            linarith
          have hpos : 0 ≤ c * Real.exp (c * s) := by positivity
          nlinarith
      have hle := hanti (Set.self_mem_Ici) ht ht
      dsimp [g] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-c * t)).le
      have h1 : Real.exp (-c * t) * (Real.exp (c * t) * (y t - (L + ε / 2))) = y t - L - ε / 2 := by
        rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
      have h2 : Real.exp (-c * t) * (Real.exp (c * T) * (y T - (L + ε / 2))) =
          Real.exp (-c * (t - T)) * (y T - L - ε / 2) := by
        rw [← mul_assoc, ← Real.exp_add]
        have he : -c * t + c * T = -c * (t - T) := by ring
        rw [he]; ring
      linarith
    have hlower : Real.exp (-c * (t - T)) * (y T - L + ε / 2) ≤ y t - L + ε / 2 := by
      let g : ℝ → ℝ := fun s => Real.exp (c * s) * (y s - (L - ε / 2))
      have hg_deriv : ∀ s > 0, HasDerivAt g (c * Real.exp (c * s) * (w s - L + ε / 2)) s := by
        intro s hs
        have h1 : HasDerivAt (fun u => Real.exp (c * u)) (Real.exp (c * s) * c) s :=
          (Real.hasDerivAt_exp (c * s)).comp s (by simpa using (hasDerivAt_id s).const_mul c)
        have h2 := (hode s hs).sub_const (L - ε / 2)
        refine (h1.mul h2).congr_deriv ?_
        ring
      have hmono : MonotoneOn g (Ici T) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici T)
        · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
            ((hy_cont.mono (Ici_subset_Ici.mpr hT_pos.le)).sub continuousOn_const))
        · intro s hs
          rw [interior_Ici] at hs
          exact (hg_deriv s (hT_pos.trans hs)).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [interior_Ici] at hs
          rw [(hg_deriv s (hT_pos.trans hs)).deriv]
          have hws : -(ε / 2) ≤ w s - L := by
            have := hT₀ s ((le_max_left T₀ 1).trans hs.le)
            rw [Real.dist_eq, abs_lt] at this
            linarith
          have hpos : 0 ≤ c * Real.exp (c * s) := by positivity
          nlinarith
      have hle := hmono (Set.self_mem_Ici) ht ht
      dsimp [g] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-c * t)).le
      have h1 : Real.exp (-c * t) * (Real.exp (c * t) * (y t - (L - ε / 2))) = y t - L + ε / 2 := by
        rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
      have h2 : Real.exp (-c * t) * (Real.exp (c * T) * (y T - (L - ε / 2))) =
          Real.exp (-c * (t - T)) * (y T - L + ε / 2) := by
        rw [← mul_assoc, ← Real.exp_add]
        have he : -c * t + c * T = -c * (t - T) := by ring
        rw [he]; ring
      linarith
    have hexp_pos : 0 < Real.exp (-c * (t - T)) := Real.exp_pos _
    have hexp_le : Real.exp (-c * (t - T)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [abs_le]
    constructor
    · have : -|y T - L| ≤ y T - L := neg_abs_le _
      nlinarith
    · have : y T - L ≤ |y T - L| := le_abs_self _
      nlinarith
  have htend : Tendsto (fun t : ℝ => Real.exp (-c * (t - T)) * |y T - L|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -c * (t - T)) atTop atBot := by
      have : (fun t : ℝ => -c * (t - T)) = fun t => (-c) * t + c * T := by ext t; ring
      rw [this]
      exact (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id).atBot_add tendsto_const_nhds
    simpa using (Real.tendsto_exp_atBot.comp h1).mul_const |y T - L|
  rcases (Metric.tendsto_atTop.mp htend (ε / 2) (by linarith)) with ⟨T₁, hT₁⟩
  refine ⟨max T T₁, fun t ht => ?_⟩
  rw [Real.dist_eq]
  have h1 := hbound t ((le_max_left T T₁).trans ht)
  have h2 := hT₁ t ((le_max_right T T₁).trans ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  linarith

private lemma moment_tendsto {μ : ℝ → Measure Sphere} (heat : HeatFlow μ)
    (h0 : MinkowskiConditions (μ 0)) :
    ∀ (n : ℕ) (v : E), Tendsto (fun t => moment (μ t) n v) atTop
      (𝓝 (roundMoment ((μ 0).real univ) v n)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v
    match n with
    | 0 =>
      have heq : ∀ᶠ t in atTop, moment (μ t) 0 v = (μ 0).real univ := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [moment_zero, Measure.real, mass_const heat t ht, ← Measure.real]
      exact tendsto_const_nhds.congr' (heq.mono fun _ h => h.symm)
    | 1 =>
      have heq : ∀ᶠ t in atTop, moment (μ t) 1 v = 0 := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact moment_one_zero heat h0.1 t ht v
      exact tendsto_const_nhds.congr' (heq.mono fun _ h => h.symm)
    | n + 2 =>
      let c : ℝ := ((n : ℝ) + 2) * ((n : ℝ) + 3)
      have hc : 0 < c := by positivity
      let w : ℝ → ℝ := fun t => ((n : ℝ) + 1) * ‖v‖ ^ 2 / ((n : ℝ) + 3) * moment (μ t) n v
      have hw : Tendsto w atTop (𝓝 (roundMoment ((μ 0).real univ) v (n + 2))) := by
        dsimp [w, roundMoment]
        exact (ih n (by omega) v).const_mul _
      have hy_cont : ContinuousOn (fun t => moment (μ t) (n + 2) v) (Ici 0) :=
        heat.continuous _ ((continuous_const.inner continuous_subtype_val).pow (n + 2))
      apply ode_tendsto hc hy_cont _ hw
      intro t ht
      have h := heat.equation (n + 2) v t ht
      refine h.congr_deriv ?_
      dsimp [c, w]
      have h3 : (n : ℝ) + 3 ≠ 0 := by positivity
      push_cast
      field_simp [h3]
      ring

private lemma sphere_embedding_frontier (K : ConvexBody E)
    (hint : (interior (K : Set E)).Nonempty) :
    ∃ e : Sphere → E, Topology.IsEmbedding e ∧ range e = frontier (K : Set E) := by
  rcases hint with ⟨p₀, hp₀⟩
  rcases Metric.isOpen_iff.mp isOpen_interior p₀ hp₀ with ⟨r, hr, hball⟩
  have hballK : Metric.ball p₀ r ⊆ (K : Set E) := hball.trans interior_subset
  have hK_bdd : Bornology.IsBounded (K : Set E) := K.isCompact.isBounded
  rcases hK_bdd.subset_closedBall p₀ with ⟨R, hRK⟩
  have hu_norm : ∀ u : Sphere, ‖(u : E)‖ = 1 := fun u => by
    have h := u.property
    simp only [Metric.mem_sphere, dist_zero_right] at h
    exact h
  let ρ : Sphere → ℝ := fun u => sSup {s : ℝ | 0 ≤ s ∧ p₀ + s • (u : E) ∈ (K : Set E)}
  have hmem_s : ∀ u : Sphere, 0 ≤ r / 2 ∧ p₀ + (r / 2) • (u : E) ∈ (K : Set E) := by
    intro u
    refine ⟨by linarith, hballK ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by linarith), hu_norm u, mul_one]
    linarith
  have hbdd_s : ∀ u : Sphere, BddAbove {s : ℝ | 0 ≤ s ∧ p₀ + s • (u : E) ∈ (K : Set E)} := by
    intro u
    refine ⟨R, fun s hs => ?_⟩
    have h1 := hRK hs.2
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs.1, hu_norm u, mul_one] at h1
    exact h1
  have hρ_pos : ∀ u : Sphere, r / 2 ≤ ρ u :=
    fun u => le_csSup (hbdd_s u) (hmem_s u)
  have hρ_mem : ∀ u : Sphere, p₀ + ρ u • (u : E) ∈ (K : Set E) := by
    intro u
    have hclosed : IsClosed {s : ℝ | 0 ≤ s ∧ p₀ + s • (u : E) ∈ (K : Set E)} :=
      isClosed_Ici.inter (K.isCompact.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const)))
    exact (hclosed.csSup_mem ⟨r / 2, hmem_s u⟩ (hbdd_s u)).2
  have hρ_frontier : ∀ u : Sphere, p₀ + ρ u • (u : E) ∈ frontier (K : Set E) := by
    intro u
    rw [frontier, K.isCompact.isClosed.closure_eq]
    refine ⟨hρ_mem u, ?_⟩
    intro hint_u
    rcases Metric.isOpen_iff.mp isOpen_interior _ hint_u with ⟨ε, hε, hεball⟩
    have hmem' : p₀ + (ρ u + ε / 2) • (u : E) ∈ (K : Set E) := by
      apply interior_subset
      apply hεball
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : p₀ + (ρ u + ε / 2) • (u : E) - (p₀ + ρ u • (u : E)) = (ε / 2) • (u : E) := by
        rw [add_smul]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hu_norm u, mul_one]
      linarith
    have hle := le_csSup (hbdd_s u) ⟨by linarith [hρ_pos u], hmem'⟩
    linarith
  have hρ_ray : ∀ (u : Sphere) (s : ℝ), 0 ≤ s → s < ρ u → p₀ + s • (u : E) ∈ interior (K : Set E) := by
    intro u s hs hlt
    have hρp : 0 < ρ u := by linarith [hρ_pos u]
    let t : ℝ := s / ρ u
    have ht0 : 0 ≤ t := div_nonneg hs hρp.le
    have ht1 : t < 1 := (div_lt_one hρp).mpr hlt
    have h1t : 0 < 1 - t := by linarith
    have hsub : Metric.ball (p₀ + s • (u : E)) ((1 - t) * r) ⊆ (K : Set E) := by
      intro x hx
      rw [Metric.mem_ball, dist_eq_norm] at hx
      let y : E := p₀ + (1 - t)⁻¹ • (x - (p₀ + s • (u : E)))
      have hy : y ∈ (K : Set E) := by
        apply hballK
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr h1t)]
        rw [inv_mul_lt_iff₀ h1t]
        exact hx
      have hconv : x = (1 - t) • y + t • (p₀ + ρ u • (u : E)) := by
        have hts : t * ρ u = s := div_mul_cancel₀ s hρp.ne'
        dsimp [y]
        rw [smul_add, smul_smul, mul_inv_cancel₀ h1t.ne', one_smul, smul_add, smul_smul, hts]
        module
      rw [hconv]
      exact K.convex hy (hρ_mem u) h1t.le ht0 (by ring)
    exact mem_interior.mpr ⟨_, hsub, Metric.isOpen_ball, Metric.mem_ball_self (by positivity)⟩
  have hu_norm : ∀ u : Sphere, ‖(u : E)‖ = 1 := fun u => by
    simpa [Metric.mem_sphere, dist_zero_right] using u.property
  let e : Sphere → E := fun u => p₀ + ρ u • (u : E)
  have he_inj : Function.Injective e := by
    intro u₁ u₂ heq
    have h1 : ρ u₁ • (u₁ : E) = ρ u₂ • (u₂ : E) := add_left_cancel heq
    have hnorm : ρ u₁ = ρ u₂ := by
      have := congrArg norm h1
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by linarith [hρ_pos u₁]), abs_of_pos (by linarith [hρ_pos u₂]),
        hu_norm u₁, hu_norm u₂, mul_one, mul_one] at this
      exact this
    rw [hnorm] at h1
    exact Subtype.ext (smul_right_injective E (by linarith [hρ_pos u₂] : ρ u₂ ≠ 0) h1)
  have he_range : range e = frontier (K : Set E) := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩; exact hρ_frontier u
    · intro hx
      have hxK : x ∈ (K : Set E) := by
        rw [frontier, K.isCompact.isClosed.closure_eq] at hx
        exact hx.1
      have hx_ne : x - p₀ ≠ 0 := by
        intro h0
        have : x = p₀ := sub_eq_zero.mp h0
        rw [this] at hx
        exact hx.2 hp₀
      let d : ℝ := ‖x - p₀‖
      have hd : 0 < d := norm_pos_iff.mpr hx_ne
      let u : Sphere := ⟨d⁻¹ • (x - p₀), by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hd), inv_mul_cancel₀ hd.ne']⟩
      have hxu : x = p₀ + d • (u : E) := by
        dsimp [u]
        rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
        abel
      have hd_le : d ≤ ρ u := le_csSup (hbdd_s u) ⟨hd.le, hxu ▸ hxK⟩
      have hd_eq : d = ρ u := by
        rcases eq_or_lt_of_le hd_le with h | hlt
        · exact h
        · exfalso
          exact hx.2 (hxu ▸ hρ_ray u d hd.le hlt)
      exact ⟨u, by dsimp [e]; rw [← hd_eq, ← hxu]⟩
  have he_cont : Continuous e := by
    -- Continuity of ρ follows from closed graph + compactness of [0, R]
    have hρ_cont : Continuous ρ := by
      rw [continuous_iff_continuousAt]
      intro u
      by_contra hnot
      -- Even simpler: show ρ is continuous via limsup/liminf or closed graph of e!
      have hclosed_graph : IsClosed {p : Sphere × E | e p.1 = p.2} := by
        -- e u = x ↔ x ∈ frontier K ∧ ∃ s > 0, x = p₀ + s • u
        have hchar : {p : Sphere × E | e p.1 = p.2} =
            {p : Sphere × E | p.2 ∈ frontier (K : Set E) ∧
              ‖p.2 - p₀‖ • (p.1 : E) = p.2 - p₀} := by
          ext ⟨v, x⟩
          simp only [mem_setOf_eq]
          constructor
          · rintro rfl
            refine ⟨hρ_frontier v, ?_⟩
            dsimp [e]
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_pos (by linarith [hρ_pos v]), hu_norm v, mul_one]
          · rintro ⟨hx, hdir⟩
            have hx_eq : x ∈ range e := he_range.symm ▸ hx
            rcases hx_eq with ⟨w, rfl⟩
            have hdir' : ρ w • (v : E) = ρ w • (w : E) := by
              dsimp [e] at hdir
              rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
                abs_of_pos (by linarith [hρ_pos w]), hu_norm w, mul_one] at hdir
              exact hdir
            have hvw : v = w :=
              Subtype.ext (smul_right_injective E (by linarith [hρ_pos w] : ρ w ≠ 0) hdir')
            rw [hvw]
        rw [hchar]
        refine (isClosed_frontier.preimage continuous_snd).inter ?_
        exact isClosed_eq
          ((continuous_snd.sub continuous_const).norm.smul (continuous_subtype_val.comp continuous_fst))
          (continuous_snd.sub continuous_const)
      -- Closed graph into compact space (K : Set E) implies Continuous e!
      have he_cont' : Continuous e := by
        rw [continuous_iff_isClosed]
        intro C hC
        have hcomp : IsCompact ((K : Set E) ∩ C) := K.isCompact.inter_right hC
        have hproj : e ⁻¹' C = Prod.fst '' ({p : Sphere × E | e p.1 = p.2} ∩ (univ ×ˢ ((K : Set E) ∩ C))) := by
          ext v
          simp only [mem_preimage, mem_image, mem_inter_iff, mem_setOf_eq, mem_prod, mem_univ, true_and]
          constructor
          · intro hv; exact ⟨(v, e v), ⟨rfl, hρ_mem v, hv⟩, rfl⟩
          · rintro ⟨⟨v', x⟩, ⟨h1, _, hx⟩, h2⟩
            dsimp only at h1 h2
            subst h2
            rw [h1]
            exact hx
        rw [hproj]
        exact (isCompact_univ.prod hcomp |>.inter_left hclosed_graph).image continuous_fst |>.isClosed
      have hρ_eq : ρ = fun v => ‖e v - p₀‖ := by
        ext v; dsimp [e]
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith [hρ_pos v]), hu_norm v, mul_one]
      rw [hρ_eq] at hnot
      exact hnot ((he_cont'.sub continuous_const).norm.continuousAt)
    exact continuous_const.add (hρ_cont.smul continuous_subtype_val)
  have he_emb : Topology.IsEmbedding e := by
    refine ⟨⟨TopologicalSpace.ext_iff.mpr fun s => ?_⟩, he_inj⟩
    constructor
    · intro hs
      have hc : IsClosed (e '' sᶜ) := he_cont.isClosedMap _ hs.isClosed_compl
      rw [isOpen_induced_iff]
      refine ⟨(e '' sᶜ)ᶜ, hc.isOpen_compl, ?_⟩
      ext u
      simp only [mem_preimage, mem_compl_iff, mem_image]
      constructor
      · intro hu
        by_contra hsu
        exact hu ⟨u, hsu, rfl⟩
      · rintro hu ⟨v, hv, hve⟩
        exact hv (he_inj hve ▸ hu)
    · intro hs
      rw [isOpen_induced_iff] at hs
      rcases hs with ⟨t, ht, rfl⟩
      exact ht.preimage he_cont
  exact ⟨e, he_emb, he_range⟩

end OMA.P_mo_428984

theorem OMA.solution : type_of% @OMA.S_mo_428984.main := by
  intro minkowski μ heat K₀ initial
  have hmink0 : OMA.S_mo_428984.MinkowskiConditions (μ 0) :=
    (minkowski.characterization (μ 0) (heat.finite 0 le_rfl)).mp ⟨K₀, initial⟩
  have hmink : ∀ t ≥ 0, OMA.S_mo_428984.MinkowskiConditions (μ t) :=
    OMA.P_mo_428984.minkowski_preserved heat hmink0
  have hex : ∀ t : ℝ, 0 ≤ t → ∃ K : ConvexBody OMA.S_mo_428984.E,
      OMA.S_mo_428984.Realizes K (μ t) :=
    fun t ht => (minkowski.characterization (μ t) (heat.finite t ht)).mpr (hmink t ht)
  let K : ℝ → ConvexBody OMA.S_mo_428984.E := fun t =>
    if h : 0 < t then Classical.choose (hex t h.le) else K₀
  have hK0 : K 0 = K₀ := by simp [K]
  have hKreal : ∀ t ≥ 0, OMA.S_mo_428984.Realizes (K t) (μ t) := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | hpos
    · simpa [K] using initial
    · dsimp [K]
      rw [dif_pos hpos]
      exact Classical.choose_spec (hex t hpos.le)
  refine ⟨K, hK0, hKreal, ?_, ?_, ?_,
    OMA.P_mo_428984.mass_const heat,
    OMA.P_mo_428984.moment_two_decay heat,
    OMA.P_mo_428984.moment_tendsto heat hmink0⟩
  · intro t ht
    exact OMA.P_mo_428984.sphere_embedding_frontier (K t) (hKreal t ht).1
  · intro t ht L hL
    exact minkowski.uniqueness (μ t) (K t) L (heat.finite t ht) (hKreal t ht) hL
  · intro f hf N hN
    have heq : EqOn (fun t => ∫ x, f (N t x) ∂OMA.S_mo_428984.boundaryArea (K t))
        (fun t => ∫ y, f y ∂μ t) (Ici 0) := by
      intro t ht
      dsimp only
      rw [← (hN t ht).2]
      exact (integral_map (hN t ht).1.aemeasurable hf.aestronglyMeasurable).symm
    exact (heat.continuous f hf).congr heq
