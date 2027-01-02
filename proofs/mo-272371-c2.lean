import OMAStatements.S_mo_272371_c2
open NormedSpace OMA.S_mo_272371_c2
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma radial_linear (f : E → E) :
    DifferentiableAt ℝ (radial f) 0 ↔ ∃ T : E →L[ℝ] E, ∀ x, radial f x = T x := by
  constructor
  · intro h
    refine ⟨fderiv ℝ (radial f) 0, fun x => ?_⟩
    have ray (z : E) : HasDerivAt (fun t : ℝ => t • z) z 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const z
    have hd := h.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (ray x) (by simp)
    have hd' : HasDerivWithinAt (radial f ∘ (fun t : ℝ => t • x)) (radial f x)
        (Set.Ici 0) 0 := by
      apply (ray (radial f x)).hasDerivWithinAt.congr_of_mem _ Set.self_mem_Ici
      intro t ht
      rcases (Set.mem_Ici.mp ht).eq_or_lt with hzero | hpos
      · simp [← hzero, radial]
      · simp [radial, normalize_smul_of_pos hpos, norm_smul, abs_of_pos hpos, smul_smul]
    exact (hd'.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0))
  · rintro ⟨T,h⟩
    rw [show radial f = ⇑T from funext h]
    exact T.differentiableAt

private lemma radial_ext {K : ℝ} {f g : E → E} (h : SphereData K f g) :
    Extension K f g := by
  obtain ⟨hk,hf,hl⟩ := h
  have triangleNorm (a b c : E) : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
    simpa only [dist_eq_norm] using dist_triangle a b c
  have hn (x : E) : ‖radial f x‖ = ‖x‖ := by
    by_cases hx : x = 0
    · simp [hx, radial]
    simp [radial, norm_smul, (hf _ (norm_normalize hx)).1]
  refine ⟨fun x => ⟨hn x, ?_, ?_, ?_⟩, fun x y => ?_, radial_linear f⟩
  · by_cases hx : x = 0
    · simp [hx, radial]
    obtain ⟨h1,h2,_⟩ := hf _ (norm_normalize hx)
    rw [radial, hn, radial, normalize_smul_of_pos (norm_pos_iff.mpr hx),
      normalize_eq_self_of_norm_eq_one h1, h2, norm_smul_normalize]
  · intro hx
    simp [radial, hx, normalize_eq_self_of_norm_eq_one hx]
  · intro hx
    have hnorm : ContDiffAt ℝ ∞ norm x := contDiffAt_norm ℝ hx
    have hdir : ContDiffAt ℝ ∞ NormedSpace.normalize x :=
      (hnorm.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
    exact hnorm.smul ((hf _ (norm_normalize hx)).2.2.comp x hdir)
  · by_cases hx : x = 0
    · rw [hx, show radial f 0 = 0 by simp [radial], zero_sub, norm_neg, hn,
        zero_sub, norm_neg]
      nlinarith [norm_nonneg y]
    by_cases hy : y = 0
    · rw [hy, show radial f 0 = 0 by simp [radial], sub_zero, hn, sub_zero]
      nlinarith [norm_nonneg x]
    have diff (z : E) (hz : ‖z‖ = 1) : ‖‖x‖ • z - ‖y‖ • z‖ ≤ ‖x - y‖ := by
      rw [← sub_smul, norm_smul, hz, mul_one, Real.norm_eq_abs]
      exact abs_norm_sub_norm_le x y
    have hu : ‖x‖ * ‖normalize x - normalize y‖ ≤ 2 * ‖x-y‖ := by
      rw [← Real.norm_of_nonneg (norm_nonneg x), ← norm_smul, smul_sub,
        norm_smul_normalize]
      have h1 := diff _ (norm_normalize hy)
      rw [norm_smul_normalize, norm_sub_rev] at h1
      linarith [triangleNorm x y (‖x‖ • normalize y)]
    have first : ‖‖x‖ • f (normalize x) - ‖x‖ • f (normalize y)‖ ≤ K * (2 * ‖x-y‖) := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (norm_nonneg x)]
      refine (mul_le_mul_of_nonneg_left (hl _ _ (norm_normalize hx) (norm_normalize hy))
        (norm_nonneg x)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hu hk
    unfold radial
    apply (triangleNorm _ (‖x‖ • f (normalize y)) _).trans
    linarith [diff _ (hf _ (norm_normalize hy)).1]

theorem OMA.solution : type_of% @OMA.S_mo_272371_c2.main := by
  intro E _ _ K L f g h h'
  exact ⟨radial_ext h, radial_ext h'⟩
