import OMAStatements.S_mo_36108

namespace OMA.P_mo_36108

open OMA.S_mo_36108

noncomputable def mkEuc1 (a b : ℝ) : Euc 1 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

noncomputable def mkEuc2 (a b c : ℝ) : Euc 2 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![a, b, c]

lemma norm_mkEuc1_cos_sin (t : ℝ) : ‖mkEuc1 (Real.cos t) (Real.sin t)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [mkEuc1, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

lemma norm_mkEuc2_e2 : ‖mkEuc2 0 0 1‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [mkEuc2, Fin.sum_univ_three]

lemma norm_mkEuc2_e0 : ‖mkEuc2 1 0 0‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [mkEuc2, Fin.sum_univ_three]

noncomputable def y0 : Sphere 1 :=
  ⟨mkEuc1 1 0, by
    rw [Metric.mem_sphere, dist_zero_right]
    simpa [Real.cos_zero, Real.sin_zero] using norm_mkEuc1_cos_sin 0⟩

noncomputable def p0 : Sphere 2 :=
  ⟨mkEuc2 0 0 1, by rw [Metric.mem_sphere, dist_zero_right]; exact norm_mkEuc2_e2⟩

noncomputable def p1 : Sphere 2 :=
  ⟨mkEuc2 1 0 0, by rw [Metric.mem_sphere, dist_zero_right]; exact norm_mkEuc2_e0⟩

noncomputable def fConst : SphereMap 2 1 := ContinuousMap.const _ y0

noncomputable def HMap (x : Euc 2) : Euc 1 :=
  mkEuc1 (Real.cos (x 0)) (Real.sin (x 0))

lemma contDiff_HMap : ContDiff ℝ 1 HMap := by
  have h0 : ContDiff ℝ 1 (fun x : Euc 2 => x 0) :=
    (EuclideanSpace.proj (0 : Fin 3) : Euc 2 →L[ℝ] ℝ).contDiff
  have hcos : ContDiff ℝ 1 (fun x : Euc 2 => Real.cos (x 0)) := Real.contDiff_cos.comp h0
  have hsin : ContDiff ℝ 1 (fun x : Euc 2 => Real.sin (x 0)) := Real.contDiff_sin.comp h0
  have hpi : ContDiff ℝ 1 (fun x : Euc 2 => ![Real.cos (x 0), Real.sin (x 0)]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact hcos
    · exact hsin
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi

noncomputable def gMap : SphereMap 2 1 :=
  ⟨fun x => ⟨HMap x.1, by
      rw [Metric.mem_sphere, dist_zero_right]
      exact norm_mkEuc1_cos_sin (x.1 0)⟩,
    (contDiff_HMap.continuous.comp continuous_subtype_val).subtype_mk fun x => by
      rw [Metric.mem_sphere, dist_zero_right]
      exact norm_mkEuc1_cos_sin (x.1 0)⟩

lemma sphereBound_fConst : SphereBound fConst 0 := by
  refine ⟨le_rfl, fun _ => y0.1, fun _ => rfl, contDiffOn_const, fun x => ?_⟩
  exact ⟨0, hasFDerivWithinAt_const _ _ _, fun v _ => by simp⟩

lemma classStretch_fConst : classStretch fConst = 0 := by
  apply le_antisymm
  · apply csInf_le ⟨0, by rintro L ⟨_, _, hL, _⟩; exact hL⟩
    exact ⟨fConst, ContinuousMap.Homotopic.refl fConst, sphereBound_fConst⟩
  · exact Real.sInf_nonneg (by rintro L ⟨_, _, hL, _⟩; exact hL)

lemma isDiskExtension_gMap : IsDiskExtension gMap HMap :=
  ⟨contDiff_HMap.contDiffOn,
   fun x _ => by rw [Metric.mem_sphere, dist_zero_right]; exact norm_mkEuc1_cos_sin (x 0),
   fun _ => rfl⟩

lemma gMap_p0 : gMap p0 = fConst p0 := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [gMap, fConst, HMap, p0, y0, mkEuc1, mkEuc2]

lemma isMultiple_one :
    letI : Nonempty (Fin 2) := ⟨0⟩
    IsMultiple 1 fConst gMap := by
  refine ⟨p0, gMap_p0, ?_⟩
  intro q _ _ hq
  have hpow : HPow.hPow (α := HomotopyGroup.Pi 2 (Sphere 1) (fConst p0)) ⟦loopOf fConst q p0 hq⟧ 1 =
      (⟦loopOf fConst q p0 hq⟧ : HomotopyGroup.Pi 2 (Sphere 1) (fConst p0)) :=
    @pow_one (HomotopyGroup.Pi 2 (Sphere 1) (fConst p0)) _ ⟦loopOf fConst q p0 hq⟧
  rw [hpow]
  apply Quotient.sound
  let H : ContinuousMap.HomotopyRel (gMap.comp q) (fConst.comp q) (Cube.boundary (Fin 2)) :=
    { toFun := fun p =>
        ⟨mkEuc1 (Real.cos ((1 - (p.1 : ℝ)) * ((q p.2).1 0)))
                (Real.sin ((1 - (p.1 : ℝ)) * ((q p.2).1 0))),
          by rw [Metric.mem_sphere, dist_zero_right]; exact norm_mkEuc1_cos_sin _⟩
      continuous_toFun := by
        have h1 : Continuous (fun p : unitInterval × (Fin 2 → unitInterval) =>
            (1 - (p.1 : ℝ)) * ((q p.2).1 0)) :=
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (((EuclideanSpace.proj (0 : Fin 3)).continuous.comp
              (continuous_subtype_val.comp q.continuous)).comp continuous_snd)
        have hpi : Continuous (fun p : unitInterval × (Fin 2 → unitInterval) =>
            ![Real.cos ((1 - (p.1 : ℝ)) * ((q p.2).1 0)),
              Real.sin ((1 - (p.1 : ℝ)) * ((q p.2).1 0))]) := by
          rw [continuous_pi_iff]
          intro i
          fin_cases i
          · exact Real.continuous_cos.comp h1
          · exact Real.continuous_sin.comp h1
        exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi).subtype_mk _
      map_zero_left := fun x => by
        apply Subtype.ext; ext i; fin_cases i <;> simp [gMap, HMap, mkEuc1]
      map_one_left := fun x => by
        apply Subtype.ext; ext i; fin_cases i <;> simp [fConst, y0, mkEuc1]
      prop' := fun t x hx => by
        apply Subtype.ext; ext i
        have hqx : (q x).1 0 = 0 := by rw [hq x hx]; simp [p0, mkEuc2]
        fin_cases i <;> simp [gMap, HMap, mkEuc1, hqx] }
  have hcast : ∀ (y : Sphere 1) (hy : y = fConst p0) (L : GenLoop (Fin 2) (Sphere 1) y),
      (hy ▸ L : GenLoop (Fin 2) (Sphere 1) (fConst p0)).1 = L.1 := by
    intro y hy L; subst hy; rfl
  exact ⟨(hcast _ gMap_p0 (loopOf gMap q p0 hq)).symm ▸ H⟩

lemma not_diskBound_zero (H : Euc 2 → Euc 1) (hH : IsDiskExtension gMap H) :
    ¬ DiskBound H 0 := by
  intro hbd
  have hdiff : DifferentiableOn ℝ H (disk 2) := hH.1.differentiableOn one_ne_zero
  have hfderiv : ∀ x ∈ disk 2, fderivWithin ℝ H (disk 2) x = 0 := fun x hx =>
    norm_le_zero_iff.mp (hbd x hx)
  have hconst : H p1.1 = H p0.1 :=
    (convex_closedBall (0 : Euc 2) 1).is_const_of_fderivWithin_eq_zero hdiff hfderiv
      (by rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq norm_mkEuc2_e0)
      (by rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq norm_mkEuc2_e2)
  have hg : (gMap p1 : Euc 1) = (gMap p0 : Euc 1) := by
    rw [← hH.2.2 p1, ← hH.2.2 p0, hconst]
  have hsin : Real.sin 1 = Real.sin 0 := by
    have := congrArg (fun v : Euc 1 => v 1) hg
    simpa [gMap, HMap, p1, p0, mkEuc1, mkEuc2] using this
  have hpos : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  rw [Real.sin_zero] at hsin
  linarith

end OMA.P_mo_36108

theorem OMA.solution : type_of% @OMA.S_mo_36108.main := by
  refine ⟨2, 1, 1, by decide, by decide, OMA.P_mo_36108.fConst, OMA.P_mo_36108.gMap,
    ⟨0, OMA.P_mo_36108.sphereBound_fConst⟩, OMA.P_mo_36108.isMultiple_one,
    ⟨OMA.P_mo_36108.HMap, OMA.P_mo_36108.isDiskExtension_gMap⟩, ?_⟩
  intro H hH
  rw [OMA.P_mo_36108.classStretch_fConst, mul_zero]
  exact OMA.P_mo_36108.not_diskBound_zero H hH
