import OMAStatements.S_mo_455109
import Mathlib


namespace OMA.S_mo_455109

theorem aux_d2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    (∀ z, HasDerivAt f (deriv f z) z) ∧ (∀ z, HasDerivAt (deriv f) (deriv (deriv f) z) z) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hf
  obtain ⟨h1, -, h2⟩ := hf
  exact ⟨fun z => (h1 z).hasDerivAt, fun z => ((h2.differentiable (by norm_num)) z).hasDerivAt⟩

theorem aux_fwd_const (B V f : ℝ → ℝ) (c y : ℝ) :
    forward B V (fun z => c * f z) y = c * forward B V f y := by
  unfold forward
  have e1 : (fun z => B z * (c * f z)) = fun z => c * (B z * f z) := funext fun z => by ring
  have e2 : (fun z => V z * (c * f z)) = fun z => c * (V z * f z) := funext fun z => by ring
  rw [e1, e2, deriv_const_mul_field', deriv_const_mul_field', deriv_const_mul_field']
  ring

theorem aux_bridge (b v r P : ℝ → ℝ) (hb : ContDiff ℝ 2 b) (hv : ContDiff ℝ 2 v)
    (hr : ContDiff ℝ 2 r) (hP : ContDiff ℝ 2 P) (hP0 : ∀ z, P z ≠ 0) (x : ℝ) :
    forward (fun z => b z + v z * deriv P z / P z) v (fun z => r z * P z) x =
      forward b v r x * P x + r x * -generator b v P x := by
  obtain ⟨hb1, -⟩ := aux_d2 hb
  obtain ⟨hv1, hv2⟩ := aux_d2 hv
  obtain ⟨hr1, hr2⟩ := aux_d2 hr
  obtain ⟨hP1, hP2⟩ := aux_d2 hP
  unfold forward generator
  have e1 : (fun z => (b z + v z * deriv P z / P z) * (r z * P z)) =
      fun z => b z * r z * P z + v z * r z * deriv P z := funext fun z => by
    have := hP0 z
    field_simp
  have e2 : deriv (fun z => v z * (r z * P z)) =
      fun z => deriv v z * (r z * P z) + v z * (deriv r z * P z + r z * deriv P z) :=
    funext fun z => ((hv1 z).mul ((hr1 z).mul (hP1 z))).deriv
  have e3 : deriv (fun z => v z * r z) = fun z => deriv v z * r z + v z * deriv r z :=
    funext fun z => ((hv1 z).mul (hr1 z)).deriv
  have d1 := ((((hb1 x).mul (hr1 x)).mul (hP1 x)).add (((hv1 x).mul (hr1 x)).mul (hP2 x))).deriv
  have d2 := (((hv2 x).mul ((hr1 x).mul (hP1 x))).add ((hv1 x).mul (((hr2 x).mul (hP1 x)).add
      ((hr1 x).mul (hP2 x))))).deriv
  have d3 := ((hb1 x).mul (hr1 x)).deriv
  have d4 := (((hv2 x).mul (hr1 x)).add ((hv1 x).mul (hr2 x))).deriv
  simp only [Pi.mul_def, Pi.add_def] at d1 d2 d3 d4
  rw [e1, e2, e3, d1, d2, d3, d4]
  ring

theorem aux_reverse (b v r P : ℝ → ℝ) (hb : ContDiff ℝ 2 b) (hv : ContDiff ℝ 2 v)
    (hr : ContDiff ℝ 2 r) (hP : ContDiff ℝ 2 P) (hr0 : ∀ z, r z ≠ 0) (x : ℝ) :
    -forward (fun z => -b z + deriv (fun z => v z * r z) z / r z) v (fun z => r z * P z) x =
      forward b v r x * P x + r x * -generator b v P x := by
  obtain ⟨hb1, -⟩ := aux_d2 hb
  obtain ⟨hv1, hv2⟩ := aux_d2 hv
  obtain ⟨hr1, hr2⟩ := aux_d2 hr
  obtain ⟨hP1, hP2⟩ := aux_d2 hP
  unfold forward generator
  have e3 : deriv (fun z => v z * r z) = fun z => deriv v z * r z + v z * deriv r z :=
    funext fun z => ((hv1 z).mul (hr1 z)).deriv
  have e1 : (fun z => (-b z + deriv (fun z => v z * r z) z / r z) * (r z * P z)) =
      fun z => -(b z * r z * P z) + (deriv v z * r z + v z * deriv r z) * P z :=
    funext fun z => by
      rw [e3]
      have := hr0 z
      field_simp
  have e2 : deriv (fun z => v z * (r z * P z)) =
      fun z => deriv v z * (r z * P z) + v z * (deriv r z * P z + r z * deriv P z) :=
    funext fun z => ((hv1 z).mul ((hr1 z).mul (hP1 z))).deriv
  have d1 := ((((hb1 x).mul (hr1 x)).mul (hP1 x)).neg.add
      ((((hv2 x).mul (hr1 x)).add ((hv1 x).mul (hr2 x))).mul (hP1 x))).deriv
  have d2 := (((hv2 x).mul ((hr1 x).mul (hP1 x))).add ((hv1 x).mul (((hr2 x).mul (hP1 x)).add
      ((hr1 x).mul (hP2 x))))).deriv
  have d3 := ((hb1 x).mul (hr1 x)).deriv
  have d4 := (((hv2 x).mul (hr1 x)).add ((hv1 x).mul (hr2 x))).deriv
  simp only [Pi.mul_def, Pi.add_def, Pi.neg_def] at d1 d2 d3 d4
  rw [e1, e2, e3, d1, d2, d3, d4]
  ring

end OMA.S_mo_455109

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_455109.main := by
  intro b a r p h δ t hδ ht hr hp hmk μ _ K _ hm hK
  have htu : t + δ > t := by linarith
  refine ⟨?_, ?_⟩
  · have hrm : Measurable (r t) := (h.marginal_smooth t ht).continuous.measurable
    have hF : Measurable (fun z : ℝ × ℝ =>
        ENNReal.ofReal (OMA.S_mo_455109.lagDensity r p δ t z.1 z.2)) :=
      ((hrm.comp measurable_fst).mul hmk).ennreal_ofReal
    ext s hs
    rw [Measure.compProd_apply hs, withDensity_apply _ hs, hm,
      lintegral_withDensity_eq_lintegral_mul _ hrm.ennreal_ofReal
        (Kernel.measurable_kernel_prodMk_left hs),
      Measure.volume_eq_prod, ← lintegral_indicator hs,
      lintegral_prod _ (hF.indicator hs).aemeasurable]
    congr 1
    funext x
    simp only [Pi.mul_apply]
    rw [hK x, withDensity_apply _ (measurable_prodMk_left hs), ← lintegral_indicator
      (measurable_prodMk_left hs), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    funext y
    by_cases hxy : (x, y) ∈ s
    · have : y ∈ Prod.mk x ⁻¹' s := hxy
      rw [Set.indicator_of_mem hxy, Set.indicator_of_mem this, OMA.S_mo_455109.lagDensity,
        ENNReal.ofReal_mul (hr x).le]
    · have : y ∉ Prod.mk x ⁻¹' s := hxy
      rw [Set.indicator_of_notMem hxy, Set.indicator_of_notMem this, mul_zero]
  · intro x y
    have hF := (h.time_regular t ht (t + δ) htu x y).hasFDerivAt
    have path : HasDerivAt (fun s : ℝ => (s, s + δ)) ((1 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_id' t).prodMk ((hasDerivAt_id' t).add_const δ)
    have path1 : HasDerivAt (fun s : ℝ => (s, t + δ)) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t (t + δ))
    have path2 : HasDerivAt (fun s : ℝ => (t, s)) ((0 : ℝ), (1 : ℝ)) (t + δ) :=
      (hasDerivAt_const (t + δ) t).prodMk (hasDerivAt_id' (t + δ))
    have g := hF.comp_hasDerivAt t path
    have g1 := (hF.comp_hasDerivAt t path1).deriv
    have g2 := (hF.comp_hasDerivAt (t + δ) path2).deriv
    rw [show ((1 : ℝ), (1 : ℝ)) = ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) by simp, map_add,
      ← g1, ← g2, Function.comp_def, Function.comp_def] at g
    simp only [Function.comp_def] at g
    rw [h.kernel_backward t ht (t + δ) htu x y, h.kernel_forward t ht (t + δ) htu x y] at g
    have H := (h.marginal_forward t ht x).mul g
    have hb := h.drift_smooth t ht
    have hv := h.variance_smooth t ht
    have hrs := h.marginal_smooth t ht
    have hPs := h.kernel_smooth t ht (t + δ) htu y
    have K1 := OMA.S_mo_455109.aux_bridge (b t) (OMA.S_mo_455109.variance a t) (r t)
      (fun z => p (t, t + δ) z y) hb hv hrs hPs (fun z => (hp z y).ne') x
    have K2 := OMA.S_mo_455109.aux_reverse (b t) (OMA.S_mo_455109.variance a t) (r t)
      (fun z => p (t, t + δ) z y) hb hv hrs hPs (fun z => (hr z).ne') x
    have K3 := OMA.S_mo_455109.aux_fwd_const (b (t + δ)) (OMA.S_mo_455109.variance a (t + δ))
      (fun z => p (t, t + δ) x z) (r t x) y
    refine ⟨?_, ?_⟩
    · refine HasDerivAt.congr_deriv H ?_
      rw [show OMA.S_mo_455109.lagDensity r p δ t x = fun z => r t x * p (t, t + δ) x z from rfl,
        show (fun z => OMA.S_mo_455109.lagDensity r p δ t z y) = fun z => r t z * p (t, t + δ) z y
          from rfl]
      rw [show OMA.S_mo_455109.bridgeDrift b a p δ t y = fun z => b t z +
        OMA.S_mo_455109.variance a t z * deriv (fun z => p (t, t + δ) z y) z / p (t, t + δ) z y
          from rfl]
      rw [K1, K3]
      ring
    · refine HasDerivAt.congr_deriv H ?_
      rw [show OMA.S_mo_455109.lagDensity r p δ t x = fun z => r t x * p (t, t + δ) x z from rfl,
        show (fun z => OMA.S_mo_455109.lagDensity r p δ t z y) = fun z => r t z * p (t, t + δ) z y
          from rfl]
      rw [show OMA.S_mo_455109.reverseDrift b a r t = fun z => -b t z +
        deriv (fun z => OMA.S_mo_455109.variance a t z * r t z) z / r t z from rfl]
      rw [K2, K3]
      ring
