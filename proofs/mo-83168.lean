import OMAStatements.S_mo_83168
import Mathlib

open MeasureTheory Set in
theorem OMA.S83168.polar_vol (T : Set (ℝ × ℝ)) (S : Set ℝ) (hS : MeasurableSet S)
    (hSsub : S ⊆ Ioo (-Real.pi) Real.pi) (hTm : MeasurableSet T)
    (hT : ∀ r t : ℝ, 0 < r → t ∈ Ioo (-Real.pi) Real.pi →
      ((r * Real.cos t, r * Real.sin t) ∈ T ↔ r < 1 ∧ t ∈ S)) :
    volume T = ENNReal.ofReal (1 / 2) * volume S := by
  have h1 : volume T = ∫⁻ p, T.indicator 1 p := (lintegral_indicator_one hTm).symm
  rw [h1, ← lintegral_comp_polarCoord_symm]
  have h2 : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • T.indicator 1 (polarCoord.symm p) =
      (Ioo (0 : ℝ) 1 ×ˢ S).indicator (fun p => ENNReal.ofReal p.1) p := by
    intro p hp
    rw [polarCoord_target] at hp
    obtain ⟨hp1, hp2⟩ := hp
    have key := hT p.1 p.2 hp1 hp2
    rw [polarCoord_symm_apply]
    by_cases hm : p.1 < 1 ∧ p.2 ∈ S
    · rw [indicator_of_mem (key.2 hm), indicator_of_mem (show p ∈ Ioo (0 : ℝ) 1 ×ˢ S from
        ⟨⟨hp1, hm.1⟩, hm.2⟩)]
      simp
    · rw [indicator_of_notMem (fun h => hm (key.1 h)), indicator_of_notMem]
      · simp
      · rintro ⟨⟨_, h3⟩, h4⟩
        exact hm ⟨h3, h4⟩
  rw [setLIntegral_congr_fun (polarCoord.open_target.measurableSet) h2]
  rw [lintegral_indicator (measurableSet_Ioo.prod hS)]
  rw [Measure.restrict_restrict (measurableSet_Ioo.prod hS)]
  have h3 : (Ioo (0 : ℝ) 1 ×ˢ S) ∩ polarCoord.target = Ioo (0 : ℝ) 1 ×ˢ S := by
    apply inter_eq_left.mpr
    rw [polarCoord_target]
    rintro p ⟨⟨h1, _⟩, h2⟩
    exact ⟨h1, hSsub h2⟩
  rw [h3, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have h4 := lintegral_prod_mul (μ := volume.restrict (Ioo (0 : ℝ) 1)) (ν := volume.restrict S)
    (f := fun r : ℝ => ENNReal.ofReal r) (g := fun _ => 1)
    (by fun_prop) aemeasurable_const
  simp only [mul_one] at h4
  rw [h4]
  rw [setLIntegral_one]
  congr 1
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    simp
  · exact (continuous_id.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hx.1.le

open MeasureTheory Set in
theorem OMA.S83168.sector (θ : ℝ) (h0 : 0 < θ) (hθ : θ < Real.pi) :
    volume {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 < 1 ∧ 0 ≤ y.2 ∧
      0 ≤ Real.sin θ * y.1 - Real.cos θ * y.2} = ENNReal.ofReal (1 / 2) * ENNReal.ofReal θ := by
  rw [OMA.S83168.polar_vol _ (Icc 0 θ) measurableSet_Icc]
  · rw [Real.volume_Icc]; simp
  · intro t ht; exact ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
  · have m1 : MeasurableSet {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 < 1} :=
      measurableSet_lt (by fun_prop) (by fun_prop)
    have m2 : MeasurableSet {y : ℝ × ℝ | 0 ≤ y.2} :=
      measurableSet_le (by fun_prop) (by fun_prop)
    have m3 : MeasurableSet {y : ℝ × ℝ | 0 ≤ Real.sin θ * y.1 - Real.cos θ * y.2} :=
      measurableSet_le (by fun_prop) (by fun_prop)
    exact m1.inter (m2.inter m3)
  · intro r t hr ht
    simp only [mem_setOf_eq, mem_Icc]
    have e1 : (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 = r ^ 2 := by
      have := Real.sin_sq_add_cos_sq t
      nlinarith [this]
    have e2 : Real.sin θ * (r * Real.cos t) - Real.cos θ * (r * Real.sin t) =
        r * Real.sin (θ - t) := by
      rw [Real.sin_sub]; ring
    rw [e1, e2]
    have hr1 : r ^ 2 < 1 ↔ r < 1 := by
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
    have hs : 0 ≤ r * Real.sin t ↔ 0 ≤ t := by
      constructor
      · intro h
        by_contra hneg
        rw [not_le] at hneg
        have := Real.sin_neg_of_neg_of_neg_pi_lt hneg ht.1
        nlinarith
      · intro h
        exact mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi h ht.2.le)
    rw [hr1, hs]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      by_contra hneg
      rw [not_le] at hneg
      have := Real.sin_neg_of_neg_of_neg_pi_lt (x := θ - t) (by linarith)
        (by linarith [ht.2])
      nlinarith
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      exact mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith))

open MeasureTheory Set in
theorem OMA.S83168.disc :
    volume {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 < 1} =
      ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 * Real.pi) := by
  rw [OMA.S83168.polar_vol _ (Ioo (-Real.pi) Real.pi) measurableSet_Ioo subset_rfl]
  · rw [Real.volume_Ioo]; congr 2; ring
  · exact measurableSet_lt (by fun_prop) (by fun_prop)
  · intro r t hr ht
    simp only [mem_setOf_eq]
    have e1 : (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 = r ^ 2 := by
      have := Real.sin_sq_add_cos_sq t
      nlinarith [this]
    rw [e1]
    constructor
    · intro h; exact ⟨by nlinarith, ht⟩
    · rintro ⟨h, _⟩; nlinarith

open OMA.S_mo_83168 in
noncomputable def OMA.S83168.u : Fin 2 → H 3 := fun i =>
  if i = 0 then
    ⟨WithLp.toLp 2 ![1 / Real.sqrt 6, 1 / Real.sqrt 6, -2 / Real.sqrt 6], by
      simp [H, sumFun, Fin.sum_univ_three]; ring⟩
  else
    ⟨WithLp.toLp 2 ![1 / Real.sqrt 2, -1 / Real.sqrt 2, 0], by
      simp [H, sumFun, Fin.sum_univ_three]; ring⟩

open OMA.S_mo_83168 in
theorem OMA.S83168.u_on : Orthonormal ℝ OMA.S83168.u := by
  rw [orthonormal_iff_ite]
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have p6 : 0 < Real.sqrt 6 := by positivity
  have p2 : 0 < Real.sqrt 2 := by positivity
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [OMA.S83168.u, Submodule.coe_inner, PiLp.inner_apply, Fin.sum_univ_three]
  · left
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [Fin.sum_univ_three]
    field_simp
    nlinarith
  · ring
  · ring
  · left
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [Fin.sum_univ_three]
    field_simp
    nlinarith

open OMA.S_mo_83168 in
theorem OMA.S83168.u_span : ⊤ ≤ Submodule.span ℝ (Set.range OMA.S83168.u) := by
  intro x _
  have hs : (x : EuclideanSpace ℝ (Fin 3)) 0 + (x : EuclideanSpace ℝ (Fin 3)) 1 +
      (x : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
    have := x.2
    simpa [H, sumFun, Fin.sum_univ_three] using this
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have p6 : 0 < Real.sqrt 6 := by positivity
  have p2 : 0 < Real.sqrt 2 := by positivity
  have hx : x = (((x : EuclideanSpace ℝ (Fin 3)) 0 + (x : EuclideanSpace ℝ (Fin 3)) 1 -
      2 * (x : EuclideanSpace ℝ (Fin 3)) 2) / Real.sqrt 6) • OMA.S83168.u 0 +
      (((x : EuclideanSpace ℝ (Fin 3)) 0 - (x : EuclideanSpace ℝ (Fin 3)) 1) / Real.sqrt 2) •
        OMA.S83168.u 1 := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [OMA.S83168.u] <;> field_simp <;> (try simp only [h6, h2]) <;> linarith
  rw [hx]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

open OMA.S_mo_83168 in
noncomputable def OMA.S83168.bas : OrthonormalBasis (Fin 2) ℝ (H 3) :=
  OrthonormalBasis.mk OMA.S83168.u_on OMA.S83168.u_span

open OMA.S_mo_83168 in
noncomputable def OMA.S83168.F : ℝ × ℝ ≃ᵐ H 3 :=
  (MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))).trans
    OMA.S83168.bas.measurableEquiv.symm

open MeasureTheory in
theorem OMA.S83168.F_mp : MeasurePreserving OMA.S83168.F volume volume :=
  (((volume_preserving_finTwoArrow ℝ).symm).trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm).trans
    OMA.S83168.bas.measurePreserving_measurableEquiv.symm

theorem OMA.S83168.F_apply (y : ℝ × ℝ) :
    OMA.S83168.F y = y.1 • OMA.S83168.u 0 + y.2 • OMA.S83168.u 1 := by
  show OMA.S83168.bas.repr.symm _ = _
  rw [← OMA.S83168.bas.sum_repr_symm]
  simp [OMA.S83168.bas, Fin.sum_univ_two]

theorem OMA.S83168.F_norm (y : ℝ × ℝ) :
    ‖OMA.S83168.F y‖ = Real.sqrt (y.1 ^ 2 + y.2 ^ 2) := by
  show ‖OMA.S83168.bas.repr.symm _‖ = _
  rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]

open OMA.S_mo_83168 in
noncomputable def OMA.S83168.pt (a b c : ℝ) (h : a + b + c = 0) : H 3 :=
  ⟨WithLp.toLp 2 ![a, b, c], by simp [H, sumFun, Fin.sum_univ_three]; linarith⟩

open OMA.S_mo_83168 in
theorem OMA.S83168.det_eq (a b c : ℝ) (h : a + b + c = 0) (x : H 3) :
    (detMat 3 (fun _ => OMA.S83168.pt a b c h) x).det =
      (x : EuclideanSpace ℝ (Fin 3)) 0 * (c - b) + (x : EuclideanSpace ℝ (Fin 3)) 1 * (a - c) +
        (x : EuclideanSpace ℝ (Fin 3)) 2 * (b - a) := by
  simp [detMat, Matrix.det_fin_three, OMA.S83168.pt]
  ring

open OMA.S_mo_83168 in
theorem OMA.S83168.pt_lam (z0 z1 z2 : ℤ) :
    OMA.S83168.pt ((z0 : ℝ) - (z0 + z1 + z2) / 3) ((z1 : ℝ) - (z0 + z1 + z2) / 3)
      ((z2 : ℝ) - (z0 + z1 + z2) / 3) (by ring) ∈ Lam 3 := by
  refine ⟨![z0, z1, z2], ?_⟩
  ext i
  fin_cases i <;> simp [OMA.S83168.pt, Fin.sum_univ_three]

theorem OMA.S83168.F_coord (y : ℝ × ℝ) :
    ((OMA.S83168.F y : EuclideanSpace ℝ (Fin 3)) 0 = y.1 / Real.sqrt 6 + y.2 / Real.sqrt 2) ∧
    ((OMA.S83168.F y : EuclideanSpace ℝ (Fin 3)) 1 = y.1 / Real.sqrt 6 - y.2 / Real.sqrt 2) ∧
    ((OMA.S83168.F y : EuclideanSpace ℝ (Fin 3)) 2 = -2 * y.1 / Real.sqrt 6) := by
  rw [OMA.S83168.F_apply]
  simp [OMA.S83168.u]
  refine ⟨by ring, by ring, by ring⟩

open OMA.S_mo_83168 MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83168.main) := by
  intro hmain
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have p2 : 0 < Real.sqrt 2 := by positivity
  have p3 : 0 < Real.sqrt 3 := by positivity
  set θ := Real.arccos (11 / 14) with hθdef
  have hcos : Real.cos θ = 11 / 14 := Real.cos_arccos (by norm_num) (by norm_num)
  have hsin : Real.sin θ = 5 * Real.sqrt 3 / 14 := by
    rw [Real.sin_arccos]
    have h75 : (5 * Real.sqrt 3 / 14) ^ 2 = 75 / 196 := by
      rw [div_pow, mul_pow, h3]; norm_num
    rw [show (1 - (11 / 14 : ℝ) ^ 2) = (5 * Real.sqrt 3 / 14) ^ 2 by rw [h75]; norm_num]
    exact Real.sqrt_sq (by positivity)
  have hθ0 : 0 < θ := Real.arccos_pos.mpr (by norm_num)
  have hθπ : θ < Real.pi := Real.arccos_lt_pi.mpr (by norm_num)
  set P1 := OMA.S83168.pt (((0 : ℤ) : ℝ) - (((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) + ((1 : ℤ) : ℝ)) / 3)
    (((0 : ℤ) : ℝ) - (((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) + ((1 : ℤ) : ℝ)) / 3)
    (((1 : ℤ) : ℝ) - (((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) + ((1 : ℤ) : ℝ)) / 3) (by ring) with hP1
  set P2 := OMA.S83168.pt (((8 : ℤ) : ℝ) - (((8 : ℤ) : ℝ) + ((3 : ℤ) : ℝ) + ((0 : ℤ) : ℝ)) / 3)
    (((3 : ℤ) : ℝ) - (((8 : ℤ) : ℝ) + ((3 : ℤ) : ℝ) + ((0 : ℤ) : ℝ)) / 3)
    (((0 : ℤ) : ℝ) - (((8 : ℤ) : ℝ) + ((3 : ℤ) : ℝ) + ((0 : ℤ) : ℝ)) / 3) (by ring) with hP2
  have hC : IsIntPolyCone 3 (halfSpace 3 (fun _ => P1) true ∩ halfSpace 3 (fun _ => P2) true) :=
    IsIntPolyCone.inter (IsIntPolyCone.half _ (fun _ => OMA.S83168.pt_lam 0 0 1) true)
      (IsIntPolyCone.half _ (fun _ => OMA.S83168.pt_lam 8 3 0) true)
  obtain ⟨q, hq⟩ := hmain 3 (by norm_num) _ hC
  have d1 : ∀ y : ℝ × ℝ, (detMat 3 (fun _ => P1) (OMA.S83168.F y)).det = Real.sqrt 2 * y.2 := by
    intro y
    rw [hP1, OMA.S83168.det_eq, (OMA.S83168.F_coord y).1, (OMA.S83168.F_coord y).2.1,
      (OMA.S83168.F_coord y).2.2]
    push_cast
    field_simp
    rw [h2]
    ring
  have d2 : ∀ y : ℝ × ℝ, (detMat 3 (fun _ => P2) (OMA.S83168.F y)).det =
      (14 / Real.sqrt 2) * (Real.sin θ * y.1 - Real.cos θ * y.2) := by
    intro y
    rw [hP2, OMA.S83168.det_eq, (OMA.S83168.F_coord y).1, (OMA.S83168.F_coord y).2.1,
      (OMA.S83168.F_coord y).2.2, hsin, hcos, h6]
    push_cast
    field_simp
    linear_combination (-15 * y.1) * h3
  have e1 : OMA.S83168.F ⁻¹' ((halfSpace 3 (fun _ => P1) true ∩ halfSpace 3 (fun _ => P2) true) ∩
      Metric.ball 0 1) = {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 < 1 ∧ 0 ≤ y.2 ∧
        0 ≤ Real.sin θ * y.1 - Real.cos θ * y.2} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_inter_iff, halfSpace, Set.mem_setOf_eq, if_true,
      one_mul, d1, d2, Metric.mem_ball, dist_zero_right, OMA.S83168.F_norm]
    rw [Real.sqrt_lt' (by norm_num), one_pow, mul_nonneg_iff_of_pos_left p2,
      mul_nonneg_iff_of_pos_left (by positivity)]
    tauto
  have e2 : OMA.S83168.F ⁻¹' (Metric.ball 0 1) = {y : ℝ × ℝ | y.1 ^ 2 + y.2 ^ 2 < 1} := by
    ext y
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, OMA.S83168.F_norm,
      Set.mem_setOf_eq]
    rw [Real.sqrt_lt' (by norm_num), one_pow]
  have v1 := OMA.S83168.F_mp.measure_preimage_equiv
    ((halfSpace 3 (fun _ => P1) true ∩ halfSpace 3 (fun _ => P2) true) ∩ Metric.ball 0 1)
  have v2 := OMA.S83168.F_mp.measure_preimage_equiv (Metric.ball (0 : H 3) 1)
  rw [e1, OMA.S83168.sector θ hθ0 hθπ] at v1
  rw [e2, OMA.S83168.disc] at v2
  unfold solidAngle at hq
  rw [← v1, ← v2] at hq
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal hθ0.le, ENNReal.toReal_ofReal (by positivity)] at hq
  have hθq : θ = ((2 * q : ℚ) : ℝ) * Real.pi := by
    have hpi := Real.pi_pos
    field_simp at hq
    push_cast
    linarith
  have hn := niven ⟨2 * q, hθq⟩ ⟨11 / 14, by rw [hcos]; norm_num⟩
  rw [hcos] at hn
  norm_num at hn
