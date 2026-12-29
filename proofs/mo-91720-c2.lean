import OMAStatements.S_mo_91720_c2
import Mathlib

namespace OMA.P_mo_91720_c2

open OMA.S_mo_91720_c2 Filter Topology

/-- A function with negative derivative at `a` is smaller just to the right of `a`. -/
theorem neg_right {F : ℝ → ℝ} {d a : ℝ} (h : HasDerivAt F d a) (hd : d < 0) :
    ∃ η > 0, ∀ y ∈ Set.Ioo a (a + η), F y < F a := by
  have h1 := hasDerivAt_iff_tendsto_slope.1 h
  have h2 : ∀ᶠ y in 𝓝[≠] a, slope F a y < 0 := h1.eventually (gt_mem_nhds hd)
  have h3 : ∀ᶠ y in 𝓝[>] a, slope F a y < 0 :=
    h2.filter_mono (nhdsWithin_mono _ (fun y hy => ne_of_gt hy))
  rcases (mem_nhdsGT_iff_exists_Ioo_subset).1 h3 with ⟨b, hb, hsub⟩
  refine ⟨b - a, sub_pos.2 hb, fun y hy => ?_⟩
  have hs : slope F a y < 0 := hsub ⟨hy.1, by linarith [hy.2]⟩
  rw [slope_def_field] at hs
  have hpos : 0 < y - a := sub_pos.2 hy.1
  by_contra hcon
  have := div_nonneg (sub_nonneg.2 (not_lt.1 hcon)) hpos.le
  linarith

/-- First and second derivative exist for a `C^2` function. -/
theorem cd2 {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v) :
    Differentiable ℝ v ∧ Differentiable ℝ (deriv v) := by
  have h2 : ContDiff ℝ (1 + 1) v := by simpa [one_add_one_eq_two] using hv
  have h3 := contDiff_succ_iff_deriv.1 h2
  exact ⟨h3.1, h3.2.2.differentiable (by norm_num)⟩

/-- Time test: at a minimum over `[0, t0]` attained at `t0 > 0` the derivative is `≤ 0`. -/
theorem time_test {f : ℝ → ℝ} {d t0 : ℝ} (hf : HasDerivAt f d t0) (ht0 : 0 < t0)
    (hmin : ∀ s ∈ Set.Icc 0 t0, f t0 ≤ f s) : d ≤ 0 := by
  by_contra hcon
  push Not at hcon
  have hF : HasDerivAt (fun s => f (t0 - s)) (-d) 0 := by
    have := HasDerivAt.comp_const_sub t0 0 (by simpa using hf)
    simpa using this
  obtain ⟨η, hη, hlt⟩ := neg_right hF (by linarith)
  have hm : min (η / 2) t0 ∈ Set.Ioo (0:ℝ) (0 + η) := by
    constructor
    · exact lt_min (by linarith) ht0
    · have := min_le_left (η / 2) t0; linarith
  have h1 := hlt _ hm
  have h2 := hmin (t0 - min (η / 2) t0)
    ⟨by have := min_le_right (η / 2) t0; linarith, by have := hm.1; linarith⟩
  simp only [sub_zero] at h1
  linarith

/-- Second derivative test from the right. -/
theorem second_right {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {a δ : ℝ} (hδ : 0 < δ)
    (hmin : ∀ y ∈ Set.Icc a (a + δ), g a ≤ g y) (h1 : deriv g a = 0) :
    0 ≤ deriv (deriv g) a := by
  by_contra hneg
  push Not at hneg
  obtain ⟨hd1, hd2⟩ := cd2 hg
  obtain ⟨η, hη, hlt⟩ := neg_right (hd2 a).hasDerivAt hneg
  rw [h1] at hlt
  set b := a + min (η / 2) δ with hb
  have hpos : 0 < min (η / 2) δ := lt_min (by linarith) hδ
  have hle1 : min (η / 2) δ ≤ η / 2 := min_le_left _ _
  have hle2 : min (η / 2) δ ≤ δ := min_le_right _ _
  have hanti : StrictAntiOn g (Set.Icc a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc a b) hd1.continuous.continuousOn
    intro y hy
    rw [interior_Icc] at hy
    exact hlt y ⟨hy.1, by linarith [hy.2]⟩
  have h2 : g b < g a :=
    hanti ⟨le_refl a, by linarith⟩ ⟨by linarith, le_refl b⟩ (by linarith)
  have h3 := hmin b ⟨by linarith, by linarith⟩
  linarith

/-- Second derivative test from the left. -/
theorem second_left {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {a δ : ℝ} (hδ : 0 < δ)
    (hmin : ∀ y ∈ Set.Icc (a - δ) a, g a ≤ g y) (h1 : deriv g a = 0) :
    0 ≤ deriv (deriv g) a := by
  have hc : ContDiff ℝ 2 (fun s => g (-s)) := hg.comp contDiff_neg
  have hd : deriv (fun s => g (-s)) = fun s => -deriv g (-s) := by
    funext s; exact deriv_comp_neg g s
  have hdd : deriv (deriv (fun s => g (-s))) (-a) = deriv (deriv g) a := by
    rw [hd]
    have h := deriv_comp_neg (fun z => -deriv g z) (-a)
    simp only [neg_neg] at h
    rw [h, deriv.fun_neg]
    simp
  have := second_right (g := fun s => g (-s)) hc (a := -a) hδ
    (by
      intro y hy
      simp only [neg_neg]
      exact hmin (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩)
    (by rw [hd]; simp [h1])
  rwa [hdd] at this

/-- Derivative of `E * v + r`. -/
theorem d_comb {v r : ℝ → ℝ} (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r) (E : ℝ) :
    deriv (fun z => E * v z + r z) = fun z => E * deriv v z + deriv r z := by
  funext z
  have h1 : DifferentiableAt ℝ v z := (cd2 hv).1 z
  have h2 : DifferentiableAt ℝ r z := (cd2 hr).1 z
  rw [deriv_fun_add (h1.const_mul E) h2, deriv_const_mul _ h1]

/-- Second derivative of `E * v + r`. -/
theorem dd_comb {v r : ℝ → ℝ} (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r) (E z : ℝ) :
    deriv (deriv (fun z => E * v z + r z)) z = E * deriv (deriv v) z + deriv (deriv r) z := by
  rw [d_comb hv hr]
  have h1 : DifferentiableAt ℝ (deriv v) z := (cd2 hv).2 z
  have h2 : DifferentiableAt ℝ (deriv r) z := (cd2 hr).2 z
  rw [deriv_fun_add (h1.const_mul E) h2, deriv_const_mul _ h1]

theorem dt_eq {u : P → ℝ} (hu : Differentiable ℝ u) (p : P) :
    dt u p = fderiv ℝ u p (1, 0, 0) := by
  have h : HasDerivAt (fun t : ℝ => ((t, p.2) : P)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have := (hu (p.1, p.2)).hasFDerivAt.comp_hasDerivAt p.1 h
  exact this.deriv

theorem dx_eq {u : P → ℝ} (hu : Differentiable ℝ u) (p : P) :
    dx u p = fderiv ℝ u p (0, 1, 0) := by
  have h : HasDerivAt (fun x : ℝ => ((p.1, x, p.2.2) : P)) (0, 1, 0) p.2.1 :=
    (hasDerivAt_const p.2.1 p.1).prodMk
      ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2))
  have := (hu (p.1, p.2.1, p.2.2)).hasFDerivAt.comp_hasDerivAt p.2.1 h
  exact this.deriv

theorem dy_eq {u : P → ℝ} (hu : Differentiable ℝ u) (p : P) :
    dy u p = fderiv ℝ u p (0, 0, 1) := by
  have h : HasDerivAt (fun y : ℝ => ((p.1, p.2.1, y) : P)) (0, 0, 1) p.2.2 :=
    (hasDerivAt_const p.2.2 p.1).prodMk
      ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2))
  have := (hu (p.1, p.2.1, p.2.2)).hasFDerivAt.comp_hasDerivAt p.2.2 h
  exact this.deriv

end OMA.P_mo_91720_c2

theorem OMA.solution : type_of% @OMA.S_mo_91720_c2.main := by
  intro q k u hq hk hC hK hu hslice hxx _ _ hyy hgrow hpde hneu hinit
  obtain ⟨C, hC⟩ := hC
  obtain ⟨K, hK⟩ := hK
  have hud : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hfd : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by norm_num)
  have hdt : Continuous (OMA.S_mo_91720_c2.dt u) := by
    have : OMA.S_mo_91720_c2.dt u = fun p => fderiv ℝ u p (1, 0, 0) :=
      funext (OMA.P_mo_91720_c2.dt_eq hud)
    rw [this]; exact hfd.clm_apply continuous_const
  have hdx : Continuous (OMA.S_mo_91720_c2.dx u) := by
    have : OMA.S_mo_91720_c2.dx u = fun p => fderiv ℝ u p (0, 1, 0) :=
      funext (OMA.P_mo_91720_c2.dx_eq hud)
    rw [this]; exact hfd.clm_apply continuous_const
  have hdy : Continuous (OMA.S_mo_91720_c2.dy u) := by
    have : OMA.S_mo_91720_c2.dy u = fun p => fderiv ℝ u p (0, 0, 1) :=
      funext (OMA.P_mo_91720_c2.dy_eq hud)
    rw [this]; exact hfd.clm_apply continuous_const
  -- the differential inequality on the closed strip
  have hpde' : ∀ t x y : ℝ, 0 < t → y ∈ Set.Icc (0:ℝ) 1 →
      0 ≤ OMA.S_mo_91720_c2.dt u (t, x, y) - OMA.S_mo_91720_c2.dx (OMA.S_mo_91720_c2.dx u) (t, x, y)
        - OMA.S_mo_91720_c2.dy (OMA.S_mo_91720_c2.dy u) (t, x, y)
        + (q (x, y)).1 * OMA.S_mo_91720_c2.dx u (t, x, y)
        + (q (x, y)).2 * OMA.S_mo_91720_c2.dy u (t, x, y) - k (t, x, y) * u (t, x, y) := by
    intro t x y ht hy
    have hcl : IsClosed {y : ℝ | 0 ≤ OMA.S_mo_91720_c2.dt u (t, x, y)
        - OMA.S_mo_91720_c2.dx (OMA.S_mo_91720_c2.dx u) (t, x, y)
        - OMA.S_mo_91720_c2.dy (OMA.S_mo_91720_c2.dy u) (t, x, y)
        + (q (x, y)).1 * OMA.S_mo_91720_c2.dx u (t, x, y)
        + (q (x, y)).2 * OMA.S_mo_91720_c2.dy u (t, x, y) - k (t, x, y) * u (t, x, y)} := by
      have hι : Continuous (fun y : ℝ => ((t, x, y) : OMA.S_mo_91720_c2.P)) := by fun_prop
      have hι2 : Continuous (fun y : ℝ => ((x, y) : ℝ × ℝ)) := by fun_prop
      have c1 := hdt.comp hι
      have c2 := hxx.comp hι
      have c3 := hyy.comp hι
      have c4 := hdx.comp hι
      have c5 := hdy.comp hι
      have c6 := hk.comp hι
      have c7 := hud.continuous.comp hι
      have c8 := hq.comp hι2
      exact isClosed_le continuous_const
        ((((c1.sub c2).sub c3).add (c8.fst.mul c4)).add (c8.snd.mul c5) |>.sub (c6.mul c7))
    have hsub : Set.Ioo (0:ℝ) 1 ⊆ {y : ℝ | 0 ≤ OMA.S_mo_91720_c2.dt u (t, x, y)
        - OMA.S_mo_91720_c2.dx (OMA.S_mo_91720_c2.dx u) (t, x, y)
        - OMA.S_mo_91720_c2.dy (OMA.S_mo_91720_c2.dy u) (t, x, y)
        + (q (x, y)).1 * OMA.S_mo_91720_c2.dx u (t, x, y)
        + (q (x, y)).2 * OMA.S_mo_91720_c2.dy u (t, x, y) - k (t, x, y) * u (t, x, y)} :=
      fun y hy => hpde t x y ht hy
    have h3 := hcl.closure_subset_iff.2 hsub
    rw [closure_Ioo (by norm_num)] at h3
    exact h3 hy
  intro t1 x1 y1 ht1 hy1
  by_contra hlt
  push Not at hlt
  obtain ⟨M, hM⟩ := hgrow t1
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = max K 0 + 1 := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by rw [hlam]; have := le_max_right K 0; linarith
  have hlamK : ∀ p, k p + 1 ≤ lam := fun p => by
    rw [hlam]; have := le_max_left K 0; have := hK p; linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = C ^ 2 + 3 := ⟨_, rfl⟩
  have hApos : 0 < A := by rw [hA]; positivity
  have hE1 : 0 < Real.exp (-lam * t1) := Real.exp_pos _
  have hq1 : 0 < x1 ^ 2 + A := by positivity
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ,
      ε = (-(Real.exp (-lam * t1) * u (t1, x1, y1))) / (2 * (x1 ^ 2 + A)) := ⟨_, rfl⟩
  have hneg1 : Real.exp (-lam * t1) * u (t1, x1, y1) < 0 := mul_neg_of_pos_of_neg hE1 hlt
  have hε : 0 < ε := by
    rw [hεdef]; apply div_pos (by linarith) (by positivity)
  have hεeq : ε * (x1 ^ 2 + A) = -(Real.exp (-lam * t1) * u (t1, x1, y1)) / 2 := by
    rw [hεdef]; field_simp
  obtain ⟨W, hW⟩ : ∃ W : OMA.S_mo_91720_c2.P → ℝ,
      ∀ p, W p = Real.exp (-lam * p.1) * u p + ε * (p.2.1 ^ 2 + A) := ⟨_, fun _ => rfl⟩
  have hWc : Continuous W := by
    have : W = fun p => Real.exp (-lam * p.1) * u p + ε * (p.2.1 ^ 2 + A) := funext hW
    rw [this]
    have := hud.continuous
    fun_prop
  have hW1 : W (t1, x1, y1) < 0 := by rw [hW]; simp only; linarith
  obtain ⟨M', hM'⟩ : ∃ M' : ℝ, M' = max M 0 := ⟨_, rfl⟩
  have hM'0 : 0 ≤ M' := by rw [hM']; exact le_max_right _ _
  have hMM' : M ≤ M' := by rw [hM']; exact le_max_left _ _
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = |x1| + M' / ε + 1 := ⟨_, rfl⟩
  have hdivnn : 0 ≤ M' / ε := div_nonneg hM'0 hε.le
  have hR1 : 1 ≤ R := by rw [hR]; have := abs_nonneg x1; linarith
  have hRx : |x1| ≤ R := by rw [hR]; linarith
  have hRM : M' < ε * R ^ 2 := by
    have h1 : M' / ε < R := by rw [hR]; have := abs_nonneg x1; linarith
    have h2 : M' < ε * R := by
      have := (div_lt_iff₀ hε).1 h1; linarith
    nlinarith
  have hS : IsCompact (Set.Icc (0:ℝ) t1 ×ˢ (Set.Icc (-R) R ×ˢ Set.Icc (0:ℝ) 1)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hmem1 : ((t1, x1, y1) : OMA.S_mo_91720_c2.P) ∈
      Set.Icc (0:ℝ) t1 ×ˢ (Set.Icc (-R) R ×ˢ Set.Icc (0:ℝ) 1) :=
    ⟨⟨ht1, le_refl _⟩, abs_le.1 hRx, hy1⟩
  obtain ⟨p0, hp0S, hp0min⟩ := hS.exists_isMinOn ⟨_, hmem1⟩ hWc.continuousOn
  obtain ⟨t0, x0, y0⟩ := p0
  obtain ⟨ht0S, hx0S, hy0S⟩ := hp0S
  simp only at ht0S hx0S hy0S
  have hW0 : W (t0, x0, y0) < 0 := lt_of_le_of_lt (hp0min hmem1) hW1
  have hglob : ∀ t x y : ℝ, t ∈ Set.Icc 0 t1 → y ∈ Set.Icc (0:ℝ) 1 →
      W (t0, x0, y0) ≤ W (t, x, y) := by
    intro t x y ht hy
    by_cases hx : |x| ≤ R
    · exact hp0min (show ((t, x, y) : OMA.S_mo_91720_c2.P) ∈ _ from ⟨ht, abs_le.1 hx, hy⟩)
    · push Not at hx
      have h1 : -M' ≤ u (t, x, y) := by have := hM t x y ht hy; linarith
      have he0 : 0 < Real.exp (-lam * t) := Real.exp_pos _
      have he1 : Real.exp (-lam * t) ≤ 1 := by
        apply Real.exp_le_one_iff.2
        have := mul_nonneg hlam0.le ht.1
        linarith
      have h2 : -M' ≤ Real.exp (-lam * t) * u (t, x, y) := by
        have := mul_nonneg he0.le (by linarith : 0 ≤ u (t, x, y) + M')
        nlinarith
      have h3 : R ^ 2 ≤ x ^ 2 := by
        have : R ^ 2 ≤ |x| ^ 2 := by nlinarith
        rwa [sq_abs] at this
      have h4 : 0 ≤ W (t, x, y) := by
        rw [hW]; simp only
        nlinarith
      linarith
  -- the minimum is not at time zero
  have ht0 : 0 < t0 := by
    rcases eq_or_lt_of_le ht0S.1 with h | h
    · exfalso
      have h1 := hinit x0 y0 hy0S
      have : 0 < W (t0, x0, y0) := by
        rw [hW, ← h]; simp only [mul_zero, Real.exp_zero, one_mul]
        have : 0 < ε * (x0 ^ 2 + A) := by positivity
        linarith
      linarith
    · exact h
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = Real.exp (-lam * t0) := ⟨_, rfl⟩
  have hE : 0 < E := by rw [hEdef]; exact Real.exp_pos _
  -- time
  have hT : E * (OMA.S_mo_91720_c2.dt u (t0, x0, y0) - lam * u (t0, x0, y0)) ≤ 0 := by
    have hsl : DifferentiableAt ℝ (fun t : ℝ => u (t, x0, y0)) t0 := by fun_prop
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-lam * t)) (Real.exp (-lam * t0) * (-lam)) t0 := by
      simpa using ((hasDerivAt_id t0).const_mul (-lam)).exp
    have h2 : HasDerivAt (fun t : ℝ => u (t, x0, y0)) (OMA.S_mo_91720_c2.dt u (t0, x0, y0)) t0 :=
      hsl.hasDerivAt
    have h3 : HasDerivAt (fun t : ℝ => W (t, x0, y0))
        (Real.exp (-lam * t0) * (-lam) * u (t0, x0, y0)
          + Real.exp (-lam * t0) * OMA.S_mo_91720_c2.dt u (t0, x0, y0)) t0 := by
      have : (fun t : ℝ => W (t, x0, y0))
          = fun t => Real.exp (-lam * t) * u (t, x0, y0) + ε * (x0 ^ 2 + A) := by
        funext t; rw [hW]
      rw [this]
      exact (h1.mul h2).add_const _
    have h4 := OMA.P_mo_91720_c2.time_test h3 ht0
      (fun s hs => hglob s x0 y0 ⟨hs.1, le_trans hs.2 ht0S.2⟩ hy0S)
    rw [hEdef]; linarith
  -- the x direction
  have hvx : ContDiff ℝ 2 (fun x : ℝ => u (t0, x, y0)) :=
    (hslice t0).comp (by fun_prop : ContDiff ℝ 2 (fun x : ℝ => ((x, y0) : ℝ × ℝ)))
  have hrx : ContDiff ℝ 2 (fun x : ℝ => ε * (x ^ 2 + A)) := by fun_prop
  have hgx : (fun x : ℝ => W (t0, x, y0))
      = fun x => E * (fun x : ℝ => u (t0, x, y0)) x + (fun x : ℝ => ε * (x ^ 2 + A)) x := by
    funext x; rw [hW, hEdef]
  have hgxc : ContDiff ℝ 2 (fun x : ℝ => W (t0, x, y0)) := by
    rw [hgx]; exact (contDiff_const.mul hvx).add hrx
  have hr1 : deriv (fun x : ℝ => ε * (x ^ 2 + A)) = fun x => ε * (2 * x) := by
    funext x; simp
  have hr2 : deriv (deriv (fun x : ℝ => ε * (x ^ 2 + A))) x0 = ε * 2 := by
    rw [hr1]; simp
  have hminx : IsLocalMin (fun x : ℝ => W (t0, x, y0)) x0 :=
    Filter.Eventually.of_forall (fun x => hglob t0 x y0 ht0S hy0S)
  have hX1 : E * OMA.S_mo_91720_c2.dx u (t0, x0, y0) + ε * (2 * x0) = 0 := by
    have h := hminx.deriv_eq_zero
    rw [hgx, OMA.P_mo_91720_c2.d_comb hvx hrx, hr1] at h
    exact h
  have hX2 : 0 ≤ E * OMA.S_mo_91720_c2.dx (OMA.S_mo_91720_c2.dx u) (t0, x0, y0) + ε * 2 := by
    have h := OMA.P_mo_91720_c2.second_right hgxc (a := x0) (δ := 1) one_pos
      (fun x _ => hglob t0 x y0 ht0S hy0S) hminx.deriv_eq_zero
    rw [hgx, OMA.P_mo_91720_c2.dd_comb hvx hrx, hr2] at h
    exact h
  -- the y direction
  have hvy : ContDiff ℝ 2 (fun y : ℝ => u (t0, x0, y)) :=
    (hslice t0).comp (by fun_prop : ContDiff ℝ 2 (fun y : ℝ => ((x0, y) : ℝ × ℝ)))
  have hry : ContDiff ℝ 2 (fun _ : ℝ => ε * (x0 ^ 2 + A)) := contDiff_const
  have hgy : (fun y : ℝ => W (t0, x0, y))
      = fun y => E * (fun y : ℝ => u (t0, x0, y)) y + (fun _ : ℝ => ε * (x0 ^ 2 + A)) y := by
    funext y; rw [hW, hEdef]
  have hgyc : ContDiff ℝ 2 (fun y : ℝ => W (t0, x0, y)) := by
    rw [hgy]; exact (contDiff_const.mul hvy).add hry
  have hdgy : deriv (fun y : ℝ => W (t0, x0, y)) y0
      = E * OMA.S_mo_91720_c2.dy u (t0, x0, y0) := by
    rw [hgy, OMA.P_mo_91720_c2.d_comb hvy hry]; simp only [deriv_const, add_zero]; rfl
  have hddgy : deriv (deriv (fun y : ℝ => W (t0, x0, y))) y0
      = E * OMA.S_mo_91720_c2.dy (OMA.S_mo_91720_c2.dy u) (t0, x0, y0) := by
    have hz : deriv (deriv (fun _ : ℝ => ε * (x0 ^ 2 + A))) y0 = 0 := by simp
    rw [hgy, OMA.P_mo_91720_c2.dd_comb hvy hry, hz, add_zero]; rfl
  have hY1 : OMA.S_mo_91720_c2.dy u (t0, x0, y0) = 0 := by
    rcases eq_or_lt_of_le hy0S.1 with h | h
    · rw [← h]; exact (hneu t0 x0).1
    rcases eq_or_lt_of_le hy0S.2 with h' | h'
    · rw [h']; exact (hneu t0 x0).2
    · have hloc : IsLocalMin (fun y : ℝ => W (t0, x0, y)) y0 := by
        have : Set.Icc (0:ℝ) 1 ∈ nhds y0 := Icc_mem_nhds h h'
        exact Filter.mem_of_superset this (fun y hy => hglob t0 x0 y ht0S hy)
      have h2 := hloc.deriv_eq_zero
      rw [hdgy] at h2
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd h3 hE.ne'
      · exact h3
  have hdgy0 : deriv (fun y : ℝ => W (t0, x0, y)) y0 = 0 := by rw [hdgy, hY1, mul_zero]
  have hY2 : 0 ≤ E * OMA.S_mo_91720_c2.dy (OMA.S_mo_91720_c2.dy u) (t0, x0, y0) := by
    rw [← hddgy]
    rcases eq_or_lt_of_le hy0S.2 with h' | h'
    · exact OMA.P_mo_91720_c2.second_left hgyc (a := y0) (δ := 1) one_pos
        (fun y hy => hglob t0 x0 y ht0S ⟨by linarith [hy.1], by linarith [hy.2]⟩) hdgy0
    · exact OMA.P_mo_91720_c2.second_right hgyc (a := y0) (δ := 1 - y0) (by linarith)
        (fun y hy => hglob t0 x0 y ht0S ⟨by linarith [hy.1, hy0S.1], by linarith [hy.2]⟩) hdgy0
  -- conclusion
  have hP := hpde' t0 x0 y0 ht0 hy0S
  have hW0' : E * u (t0, x0, y0) + ε * (x0 ^ 2 + A) < 0 := by
    have := hW0; rw [hW, ← hEdef] at this; exact this
  have hq1b : |(q (x0, y0)).1| ≤ C := by
    have := norm_fst_le (q (x0, y0))
    rw [Real.norm_eq_abs] at this
    exact le_trans this (hC _)
  have hkb := hlamK (t0, x0, y0)
  have hPE := mul_nonneg hE.le hP
  rw [hY1] at hPE
  have hEu : E * u (t0, x0, y0) < 0 := by
    have : 0 < ε * (x0 ^ 2 + A) := by positivity
    linarith
  have e1 : (lam - k (t0, x0, y0)) * (E * u (t0, x0, y0)) ≤ E * u (t0, x0, y0) := by
    have := mul_nonpos_of_nonneg_of_nonpos
      (by linarith : 0 ≤ lam - k (t0, x0, y0) - 1) hEu.le
    linarith
  have e2 : -(2 * ε) * ((q (x0, y0)).1 * x0) ≤ ε * (C ^ 2 + x0 ^ 2) := by
    have h1 : -((q (x0, y0)).1 * x0) ≤ |(q (x0, y0)).1| * |x0| := by
      rw [← abs_mul]; exact neg_le_abs _
    have h2 : |(q (x0, y0)).1| * |x0| ≤ C * |x0| :=
      mul_le_mul_of_nonneg_right hq1b (abs_nonneg _)
    have h3 : 2 * (C * |x0|) ≤ C ^ 2 + x0 ^ 2 := by
      have := sq_nonneg (C - |x0|)
      have h4 : |x0| ^ 2 = x0 ^ 2 := sq_abs x0
      linarith
    have h5 : -((q (x0, y0)).1 * x0) ≤ (C ^ 2 + x0 ^ 2) / 2 := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ 2 * ε)
    linarith
  have hqd : (q (x0, y0)).1 * (E * OMA.S_mo_91720_c2.dx u (t0, x0, y0))
      = -(2 * ε) * ((q (x0, y0)).1 * x0) := by
    have : E * OMA.S_mo_91720_c2.dx u (t0, x0, y0) = -(ε * (2 * x0)) := by linarith
    rw [this]; ring
  have hexp : E * (OMA.S_mo_91720_c2.dt u (t0, x0, y0)
        - OMA.S_mo_91720_c2.dx (OMA.S_mo_91720_c2.dx u) (t0, x0, y0)
        - OMA.S_mo_91720_c2.dy (OMA.S_mo_91720_c2.dy u) (t0, x0, y0)
        + (q (x0, y0)).1 * OMA.S_mo_91720_c2.dx u (t0, x0, y0)
        + (q (x0, y0)).2 * 0 - k (t0, x0, y0) * u (t0, x0, y0))
      = E * (OMA.S_mo_91720_c2.dt u (t0, x0, y0) - lam * u (t0, x0, y0))
        - (E * OMA.S_mo_91720_c2.dx (OMA.S_mo_91720_c2.dx u) (t0, x0, y0) + ε * 2)
        - E * OMA.S_mo_91720_c2.dy (OMA.S_mo_91720_c2.dy u) (t0, x0, y0)
        + (q (x0, y0)).1 * (E * OMA.S_mo_91720_c2.dx u (t0, x0, y0))
        + (lam - k (t0, x0, y0)) * (E * u (t0, x0, y0)) + ε * 2 := by ring
  rw [hexp, hqd] at hPE
  rw [hA] at hW0'
  linarith
