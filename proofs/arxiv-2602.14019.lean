import OMAStatements.S_arxiv_2602_14019

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_14019.main := by
  intro μ A B C D f hμ0 hμ1 hA hB hC hD hf_cont hf_nn hgron T hT
  have hμp : 0 < μ + 1 / 2 := by linarith
  have hH_nn : 0 ≤ A + C * (1 + T) ^ D := by
    have : 0 ≤ (1 + T) ^ D := Real.rpow_nonneg (by linarith) D
    positivity
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · have h0 := hgron 0 le_rfl
    rw [intervalIntegral.integral_same, mul_zero, add_zero] at h0
    have hexp : 1 ≤ Real.exp (B / (μ + 1 / 2) * (1 + (0 : ℝ)) ^ (μ + 1 / 2)) := by
      rw [Real.one_le_exp_iff]
      have : 0 ≤ (1 + (0 : ℝ)) ^ (μ + 1 / 2) := Real.rpow_nonneg (by norm_num) _
      positivity
    calc f 0 ≤ 1 * (A + C * (1 + 0) ^ D) := by linarith
      _ ≤ Real.exp (B / (μ + 1 / 2) * (1 + 0) ^ (μ + 1 / 2)) * (A + C * (1 + 0) ^ D) :=
          mul_le_mul_of_nonneg_right hexp hH_nn
  set H : ℝ := A + C * (1 + T) ^ D
  let g : ℝ → ℝ := fun s => f s / (1 + s) ^ (1 / 2 - μ)
  have hg_cont : ContinuousOn g (Set.Ici 0) := by
    refine hf_cont.div ?_ ?_
    · refine (continuous_const.add continuous_id).continuousOn.rpow_const fun s hs => Or.inl ?_
      have : (0 : ℝ) ≤ s := hs
      dsimp; linarith
    · intro s hs
      have hs1 : (0 : ℝ) < 1 + s := by have : (0 : ℝ) ≤ s := hs; linarith
      exact ne_of_gt (Real.rpow_pos_of_pos hs1 _)
  have hg_int : ∀ a b, 0 ≤ a → 0 ≤ b → IntervalIntegrable g MeasureTheory.volume a b :=
    fun a b ha hb => by
      refine (hg_cont.mono ?_).intervalIntegrable
      intro s hs
      exact le_trans (le_min ha hb) hs.1
  let I : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, g s
  have hI_cont : ContinuousOn I (Set.Icc 0 T) := by
    have hg_ion : MeasureTheory.IntegrableOn g (Set.uIcc 0 T) MeasureTheory.volume :=
      (hg_cont.mono (by
        intro s hs
        rw [Set.uIcc_of_le (le_of_lt hT_pos)] at hs
        exact hs.1)).integrableOn_compact isCompact_uIcc
    have h := intervalIntegral.continuousOn_primitive_interval hg_ion
    simpa [I, Set.uIcc_of_le (le_of_lt hT_pos)] using h
  have hI_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt I (g t) t := fun t ht => by
    have hcont_at : ContinuousAt g t := hg_cont.continuousAt (Ici_mem_nhds ht.1)
    exact intervalIntegral.integral_hasDerivAt_right
      (hg_int 0 t le_rfl (le_of_lt ht.1))
      ((hg_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht.1)
      hcont_at
  let W : ℝ → ℝ := fun t => B / (μ + 1 / 2) * ((1 + t) ^ (μ + 1 / 2) - 1)
  have hW_deriv : ∀ t, 0 ≤ t → HasDerivAt W (B / (1 + t) ^ (1 / 2 - μ)) t := fun t ht => by
    have ht1 : 0 < 1 + t := by linarith
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => (1 + s) ^ (μ + 1 / 2))
        (1 * (μ + 1 / 2) * (1 + t) ^ (μ + 1 / 2 - 1)) t :=
      h1.rpow_const (Or.inl (ne_of_gt ht1))
    have h3 : HasDerivAt W (B / (μ + 1 / 2) * (1 * (μ + 1 / 2) * (1 + t) ^ (μ + 1 / 2 - 1))) t :=
      (h2.sub_const 1).const_mul (B / (μ + 1 / 2))
    have hsimp : B / (μ + 1 / 2) * (1 * (μ + 1 / 2) * (1 + t) ^ (μ + 1 / 2 - 1)) =
        B / (1 + t) ^ (1 / 2 - μ) := by
      have hpow : (1 + t) ^ (μ + 1 / 2 - 1) = ((1 + t) ^ (1 / 2 - μ))⁻¹ := by
        rw [← Real.rpow_neg (le_of_lt ht1)]
        congr 1; ring
      rw [hpow, one_mul, ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hμp), ← div_eq_mul_inv]
    rwa [hsimp] at h3
  have hW_cont : ContinuousOn W (Set.Icc 0 T) := fun t ht =>
    (hW_deriv t ht.1).continuousAt.continuousWithinAt
  let G : ℝ → ℝ := fun t => Real.exp (-W t) * (H + B * I t)
  have hG_cont : ContinuousOn G (Set.Icc 0 T) :=
    (Real.continuous_exp.comp_continuousOn hW_cont.neg).mul
      (continuousOn_const.add (continuousOn_const.mul hI_cont))
  have hG_hasDeriv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt G (Real.exp (-W t) * (B * g t - B / (1 + t) ^ (1 / 2 - μ) * (H + B * I t))) t := by
    intro t ht
    have hd1 : HasDerivAt (fun s => Real.exp (-W s))
        (Real.exp (-W t) * -(B / (1 + t) ^ (1 / 2 - μ))) t :=
      (hW_deriv t (le_of_lt ht.1)).neg.exp
    have hd2 : HasDerivAt (fun s => H + B * I s) (B * g t) t := by
      simpa using ((hI_deriv t ht).const_mul B).const_add H
    have hprod := hd1.mul hd2
    have hsimp : Real.exp (-W t) * -(B / (1 + t) ^ (1 / 2 - μ)) * (H + B * I t) +
        Real.exp (-W t) * (B * g t) =
        Real.exp (-W t) * (B * g t - B / (1 + t) ^ (1 / 2 - μ) * (H + B * I t)) := by ring
    rwa [hsimp] at hprod
  have hG_anti : AntitoneOn G (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hG_cont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hG_hasDeriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hG_hasDeriv t ht).deriv]
      have ht1 : 0 < 1 + t := by linarith [ht.1]
      have hpow_pos : 0 < (1 + t) ^ (1 / 2 - μ) := Real.rpow_pos_of_pos ht1 _
      have hrpow_le : (1 + t) ^ D ≤ (1 + T) ^ D :=
        Real.rpow_le_rpow (le_of_lt ht1) (by linarith [ht.2]) hD
      have hft_le : f t ≤ H + B * I t := by
        have h1 := hgron t (le_of_lt ht.1)
        have h2 : C * (1 + t) ^ D ≤ C * (1 + T) ^ D := mul_le_mul_of_nonneg_left hrpow_le hC
        dsimp only [H, I, g]
        linarith
      have hfac : B * g t - B / (1 + t) ^ (1 / 2 - μ) * (H + B * I t) =
          B / (1 + t) ^ (1 / 2 - μ) * (f t - (H + B * I t)) := by
        dsimp only [g]; ring
      rw [hfac]
      have h1 : 0 ≤ Real.exp (-W t) := le_of_lt (Real.exp_pos _)
      have h2 : 0 ≤ B / (1 + t) ^ (1 / 2 - μ) := div_nonneg (le_of_lt hB) (le_of_lt hpow_pos)
      exact mul_nonpos_of_nonneg_of_nonpos h1 (mul_nonpos_of_nonneg_of_nonpos h2 (by linarith))
  have hGT_le : G T ≤ G 0 :=
    hG_anti ⟨le_rfl, le_of_lt hT_pos⟩ ⟨le_of_lt hT_pos, le_rfl⟩ (le_of_lt hT_pos)
  have hG0 : G 0 = H := by
    simp [G, W, I]
  rw [hG0] at hGT_le
  have hHI_le : H + B * I T ≤ Real.exp (W T) * H := by
    have hmul := mul_le_mul_of_nonneg_left hGT_le (le_of_lt (Real.exp_pos (W T)))
    dsimp only [G] at hmul
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    exact hmul
  have hWT_le : W T ≤ B / (μ + 1 / 2) * (1 + T) ^ (μ + 1 / 2) := by
    dsimp only [W]
    have : 0 < B / (μ + 1 / 2) := div_pos hB hμp
    nlinarith
  have hgronT : f T ≤ H + B * I T := by
    have h1 := hgron T (le_of_lt hT_pos)
    dsimp only [H, I, g]
    linarith
  calc f T ≤ H + B * I T := hgronT
    _ ≤ Real.exp (W T) * H := hHI_le
    _ ≤ Real.exp (B / (μ + 1 / 2) * (1 + T) ^ (μ + 1 / 2)) * H :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hWT_le) hH_nn
