import OMAStatements.S_mo_122407

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ContDiff Topology

open OMA.S_mo_122407

-- Step 1: 1D C¹ null-set lemma: if volume N = 0 and g : ℝ → ℝ is C¹,
-- then volume {t | g t ∈ N ∧ deriv g t ≠ 0} = 0.
private lemma volume_preimage_and_deriv_ne_zero {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    {N : Set ℝ} (hN : volume N = 0) :
    volume {t : ℝ | g t ∈ N ∧ deriv g t ≠ 0} = 0 := by
  classical
  -- Cover {t | deriv g t ≠ 0} by countably many rational intervals (p, q) on which |deriv g| ≥ 1/(k+1)
  have hcont : Continuous (deriv g) := hg.continuous_deriv le_rfl
  let U : ℚ × ℚ × ℕ → Set ℝ := fun ⟨p, q, k⟩ =>
    if ∀ t ∈ Ioo (p : ℝ) (q : ℝ), (1 : ℝ) / ((k : ℝ) + 1) ≤ |deriv g t| then
      Ioo (p : ℝ) (q : ℝ)
    else ∅
  have hcover : {t : ℝ | g t ∈ N ∧ deriv g t ≠ 0} ⊆ ⋃ idx : ℚ × ℚ × ℕ, U idx ∩ g ⁻¹' N := by
    intro t ⟨htN, hdt⟩
    have hpos : 0 < |deriv g t| := abs_pos.mpr hdt
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
    have hopen : IsOpen {s : ℝ | (1 : ℝ) / ((k : ℝ) + 1) < |deriv g s|} :=
      isOpen_lt continuous_const (continuous_abs.comp hcont)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen t hk
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show t - ε < t by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + ε by linarith)
    refine mem_iUnion.mpr ⟨(p, q, k), ?_, htN⟩
    have hall : ∀ s ∈ Ioo (p : ℝ) (q : ℝ), (1 : ℝ) / ((k : ℝ) + 1) ≤ |deriv g s| := by
      intro s hs
      have hdist : s ∈ Metric.ball t ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hs.1, hs.2]
      exact le_of_lt (hball hdist)
    dsimp only [U]
    rw [if_pos hall]
    exact ⟨hp2, hq1⟩
  refine measure_mono_null hcover (measure_iUnion_null fun ⟨p, q, k⟩ => ?_)
  dsimp only [U]
  split_ifs with hall
  · -- On Ioo p q, |deriv g| ≥ c := 1/(k+1) > 0, so g is c-expanding on Ioo p q
    let c : ℝ := 1 / ((k : ℝ) + 1)
    have hc : 0 < c := by positivity
    have hsign : (∀ t ∈ Ioo (p : ℝ) (q : ℝ), c ≤ deriv g t) ∨
        (∀ t ∈ Ioo (p : ℝ) (q : ℝ), deriv g t ≤ -c) := by
      by_cases hemp : (Ioo (p : ℝ) (q : ℝ)).Nonempty
      · obtain ⟨t₀, ht₀⟩ := hemp
        have hne : ∀ t ∈ Ioo (p : ℝ) (q : ℝ), deriv g t ≠ 0 := fun t ht h0 => by
          have := hall t ht; rw [h0, abs_zero] at this; linarith
        have hconn : IsPreconnected (Ioo (p : ℝ) (q : ℝ)) := isPreconnected_Ioo
        rcases lt_or_gt_of_ne (hne t₀ ht₀) with hlt | hgt
        · right
          intro t ht
          have hlt' : deriv g t < 0 := by
            by_contra hge
            push Not at hge
            have hpos' : 0 < deriv g t := lt_of_le_of_ne hge (hne t ht).symm
            have hmem : (0 : ℝ) ∈ Icc (deriv g t₀) (deriv g t) := ⟨le_of_lt hlt, le_of_lt hpos'⟩
            obtain ⟨s, hs, hs0⟩ := (isPreconnected_Ioo.image (deriv g) hcont.continuousOn).Icc_subset
              (mem_image_of_mem _ ht₀) (mem_image_of_mem _ ht) hmem
            exact hne s hs hs0
          have := hall t ht
          rw [abs_of_neg hlt'] at this
          linarith
        · left
          intro t ht
          have hgt' : 0 < deriv g t := by
            by_contra hle
            push Not at hle
            have hneg' : deriv g t < 0 := lt_of_le_of_ne hle (hne t ht)
            have hmem : (0 : ℝ) ∈ Icc (deriv g t) (deriv g t₀) := ⟨le_of_lt hneg', le_of_lt hgt⟩
            obtain ⟨s, hs, hs0⟩ := (isPreconnected_Ioo.image (deriv g) hcont.continuousOn).Icc_subset
              (mem_image_of_mem _ ht) (mem_image_of_mem _ ht₀) hmem
            exact hne s hs hs0
          have := hall t ht
          rw [abs_of_pos hgt'] at this
          exact this
      · left; intro t ht; exact absurd ⟨t, ht⟩ hemp
    have hexpand : ∀ x ∈ Ioo (p : ℝ) (q : ℝ), ∀ y ∈ Ioo (p : ℝ) (q : ℝ),
        c * dist x y ≤ dist (g x) (g y) := by
      intro x hx y hy
      wlog hxy : x ≤ y generalizing x y
      · rw [dist_comm x y, dist_comm (g x) (g y)]
        exact this y hy x hx (le_of_not_ge hxy)
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · simp
      have hsub : Icc x y ⊆ Ioo (p : ℝ) (q : ℝ) := fun s hs =>
        ⟨lt_of_lt_of_le hx.1 hs.1, lt_of_le_of_lt hs.2 hy.2⟩
      obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope g hlt
        (hg.continuous.continuousOn) (fun s hs => (hg.differentiable one_ne_zero s).differentiableWithinAt)
      have hξ' : ξ ∈ Ioo (p : ℝ) (q : ℝ) := hsub (Ioo_subset_Icc_self hξ)
      have hdist : dist (g x) (g y) = |deriv g ξ| * dist x y := by
        rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (g x) (g y), abs_sub_comm x y]
        have hyx : 0 < y - x := sub_pos.mpr hlt
        rw [abs_of_pos hyx, hmv, abs_div, abs_of_pos hyx, div_mul_cancel₀ _ (ne_of_gt hyx)]
      rw [hdist]
      exact mul_le_mul_of_nonneg_right (hall ξ hξ') dist_nonneg
    -- By outer-measure / Lipschitz inverse, volume (Ioo p q ∩ g⁻¹' N) = 0
    have hinj : InjOn g (Ioo (p : ℝ) (q : ℝ)) := by
      intro x hx y hy hxy
      have h0 := hexpand x hx y hy
      rw [hxy, dist_self] at h0
      have hd0 : dist x y = 0 := le_antisymm (by nlinarith) dist_nonneg
      exact dist_eq_zero.mp hd0
    -- Use Function.invFunOn g (Ioo p q) which is c⁻¹-Lipschitz on g '' (Ioo p q)
    let S := Ioo (p : ℝ) (q : ℝ) ∩ g ⁻¹' N
    have hS_sub : S ⊆ Function.invFunOn g (Ioo (p : ℝ) (q : ℝ)) '' (g '' S) := by
      intro x hx
      refine ⟨g x, mem_image_of_mem g hx, ?_⟩
      exact hinj (Function.invFunOn_mem (⟨x, hx.1, rfl⟩ : g x ∈ g '' Ioo (p : ℝ) (q : ℝ))) hx.1
        (Function.invFunOn_eq (⟨x, hx.1, rfl⟩ : g x ∈ g '' Ioo (p : ℝ) (q : ℝ)))
    let K : ℝ≥0 := ⟨c⁻¹, le_of_lt (inv_pos.mpr hc)⟩
    have hlip : LipschitzOnWith K (Function.invFunOn g (Ioo (p : ℝ) (q : ℝ))) (g '' S) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have hfx : Function.invFunOn g (Ioo (p : ℝ) (q : ℝ)) (g x) = x :=
        hinj (Function.invFunOn_mem ⟨x, hx.1, rfl⟩) hx.1 (Function.invFunOn_eq ⟨x, hx.1, rfl⟩)
      have hfy : Function.invFunOn g (Ioo (p : ℝ) (q : ℝ)) (g y) = y :=
        hinj (Function.invFunOn_mem ⟨y, hy.1, rfl⟩) hy.1 (Function.invFunOn_eq ⟨y, hy.1, rfl⟩)
      rw [hfx, hfy]
      have h1 := hexpand x hx.1 y hy.1
      change dist x y ≤ c⁻¹ * dist (g x) (g y)
      rw [← mul_le_mul_iff_right₀ hc, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc), one_mul]
      exact h1
    have hgS_null : volume (g '' S) = 0 :=
      measure_mono_null (image_subset_iff.mpr fun x hx => hx.2) hN
    have hvol_img : volume (Function.invFunOn g (Ioo (p : ℝ) (q : ℝ)) '' (g '' S)) = 0 := by
      rw [← hausdorffMeasure_real] at hgS_null ⊢
      have hle := hlip.hausdorffMeasure_image_le (d := 1) (by norm_num)
      rw [hgS_null, mul_zero] at hle
      exact le_antisymm hle bot_le
    exact measure_mono_null hS_sub hvol_img
  · simp

-- Step 2: Higher-dimensional C¹ null-set lemma via Fubini
private lemma volume_preimage_and_fderiv_ne_zero {n : ℕ} {u : Point n → ℝ} (hu : ContDiff ℝ 1 u)
    {N : Set ℝ} (hN : volume N = 0) :
    volume {x : Point n | u x ∈ N ∧ fderiv ℝ u x ≠ 0} = 0 := by
  have hsub : {x : Point n | u x ∈ N ∧ fderiv ℝ u x ≠ 0} ⊆
      ⋃ j : Fin n, {x : Point n | u x ∈ N ∧ fderiv ℝ u x (Pi.single j 1) ≠ 0} := by
    intro x ⟨hxN, hfd⟩
    by_contra h
    simp only [mem_iUnion, mem_setOf_eq, not_exists, not_and, not_not] at h
    apply hfd
    ext v
    have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    simp [map_smul, h _ hxN]
  refine measure_mono_null hsub (measure_iUnion_null fun j => ?_)
  -- Split Point n = ℝ × ({i : Fin n // i ≠ j} → ℝ)
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ℝ) (· = j)
  have hmp : MeasurePreserving e1 volume volume := by
    convert volume_preserving_piEquivPiSubtypeProd (fun _ : Fin n => ℝ) (· = j)
    all_goals rfl
  let e2 : ({i : Fin n // i = j} → ℝ) ≃ᵐ ℝ :=
    { toFun := fun f => f ⟨j, rfl⟩
      invFun := fun t i => t
      left_inv := fun f => by ext ⟨i, hi⟩; subst hi; rfl
      right_inv := fun _ => rfl
      measurable_toFun := measurable_pi_apply _
      measurable_invFun := measurable_pi_lambda _ fun _ => measurable_id }
  let e3 : Point n ≃ᵐ ℝ × ({i : Fin n // i ≠ j} → ℝ) :=
    e1.trans (e2.prodCongr (MeasurableEquiv.refl _))
  have he2_mp : MeasurePreserving e2 volume volume := by
    have : e2 = MeasurableEquiv.piUnique (fun _ : {i : Fin n // i = j} => ℝ) := by
      ext f; rfl
    rw [this]
    exact volume_preserving_piUnique _
  have he3_mp : MeasurePreserving e3 volume (volume.prod volume) :=
    (he2_mp.prod (MeasurePreserving.id volume)).comp hmp
  let S : Set (Point n) := {x : Point n | u x ∈ N ∧ fderiv ℝ u x (Pi.single j 1) ≠ 0}
  let N' := toMeasurable volume N
  have hN'_meas : MeasurableSet N' := measurableSet_toMeasurable volume N
  have hN'_null : volume N' = 0 := by rw [measure_toMeasurable]; exact hN
  let S' : Set (Point n) := {x : Point n | u x ∈ N' ∧ fderiv ℝ u x (Pi.single j 1) ≠ 0}
  have hS_sub : S ⊆ S' := fun x ⟨h1, h2⟩ => ⟨subset_toMeasurable volume N h1, h2⟩
  have hS'_meas : MeasurableSet S' := by
    have hm1 : MeasurableSet {x : Point n | u x ∈ N'} := hu.continuous.measurable hN'_meas
    have hm2 : MeasurableSet {x : Point n | fderiv ℝ u x (Pi.single j 1) ≠ 0} := by
      have hc : Continuous (fun x : Point n => fderiv ℝ u x (Pi.single j 1)) :=
        (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
      exact isOpen_ne.preimage hc |>.measurableSet
    exact hm1.inter hm2
  refine measure_mono_null hS_sub ?_
  have hvol : volume S' = (volume.prod volume) (e3 '' S') := by
    rw [← he3_mp.measure_preimage_equiv (e3 '' S'), e3.preimage_image]
  rw [hvol, Measure.prod_apply_symm (e3.measurableSet_image.mpr hS'_meas)]
  refine lintegral_eq_zero_iff (measurable_measure_prodMk_right (e3.measurableSet_image.mpr hS'_meas)) |>.mpr ?_
  filter_upwards with y
  let γ : ℝ → Point n := fun t => e3.symm (t, y)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (Pi.single j 1) t := by
    intro t
    rw [hasDerivAt_pi]
    intro i
    by_cases hi : i = j
    · subst hi
      have : (fun s => γ s i) = id := by
        ext s; simp [γ, e3, e1, e2, MeasurableEquiv.piEquivPiSubtypeProd]; rfl
      rw [this, Pi.single_eq_same]
      exact hasDerivAt_id t
    · have : (fun s => γ s i) = fun _ => y ⟨i, hi⟩ := by
        ext s; simp [γ, e3, e1, e2, MeasurableEquiv.piEquivPiSubtypeProd, hi]; rfl
      rw [this, Pi.single_eq_of_ne hi]
      exact hasDerivAt_const t _
  have hγ_cd : ContDiff ℝ 1 γ := by
    rw [contDiff_pi]
    intro i
    by_cases hi : i = j
    · subst hi
      have : (fun s => γ s i) = id := by
        ext s; simp [γ, e3, e1, e2, MeasurableEquiv.piEquivPiSubtypeProd]; rfl
      rw [this]; exact contDiff_id
    · have : (fun s => γ s i) = fun _ => y ⟨i, hi⟩ := by
        ext s; simp [γ, e3, e1, e2, MeasurableEquiv.piEquivPiSubtypeProd, hi]; rfl
      rw [this]; exact contDiff_const
  have hslice : (Prod.mk · y) ⁻¹' (e3 '' S') = {t : ℝ | (u ∘ γ) t ∈ N' ∧ deriv (u ∘ γ) t ≠ 0} := by
    ext t
    simp only [mem_preimage, mem_image, mem_setOf_eq, Function.comp_apply]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, hxe⟩
      have hx : x = γ t := by
        have := congrArg e3.symm hxe
        simpa [γ] using this
      subst hx
      refine ⟨hx1, ?_⟩
      have hd : HasDerivAt (u ∘ γ) (fderiv ℝ u (γ t) (Pi.single j 1)) t :=
        (hu.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
      rw [hd.deriv]
      exact hx2
    · rintro ⟨ht1, ht2⟩
      refine ⟨γ t, ⟨ht1, ?_⟩, by simp [γ]⟩
      have hd : HasDerivAt (u ∘ γ) (fderiv ℝ u (γ t) (Pi.single j 1)) t :=
        (hu.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
      rw [← hd.deriv]
      exact ht2
  rw [hslice]
  exact volume_preimage_and_deriv_ne_zero (hu.comp hγ_cd) hN'_null

theorem OMA.solution : type_of% @OMA.S_mo_122407.main := by
  intro n k X hX _ u hu
  let J : Point n → ℝ≥0∞ := horizontalJacobian X u
  have hJ_cont : Continuous J := by
    unfold J horizontalJacobian
    have hfd : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
    have hsum : Continuous (fun x : Point n => ∑ i : Fin k, (fderiv ℝ u x (X i x)) ^ 2) := by
      refine continuous_finset_sum _ fun i _ => ?_
      exact (hfd.clm_apply (hX i).continuous).pow 2
    exact ENNReal.continuous_ofReal.comp (Real.continuous_sqrt.comp hsum)
  have hJ_meas : Measurable J := hJ_cont.measurable
  let μ : Measure (Point n) := volume.withDensity J
  -- Decompose Point n into disjoint bounded annuli A m
  let B : ℕ → Set (Point n) := fun m => Metric.closedBall 0 (m : ℝ)
  let A : ℕ → Set (Point n) := fun m =>
    match m with
    | 0 => B 0
    | m + 1 => B (m + 1) \ B m
  have hA_meas : ∀ m, MeasurableSet (A m) := fun m => by
    cases m with
    | zero => exact Metric.isClosed_closedBall.measurableSet
    | succ m => exact Metric.isClosed_closedBall.measurableSet.diff Metric.isClosed_closedBall.measurableSet
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro a b hab
    wlog hlt : a < b generalizing a b
    · exact (this hab.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)).symm
    cases b with
    | zero => omega
    | succ b =>
      change Disjoint (A a) (A (b + 1))
      rw [Set.disjoint_left]
      intro x hxa hxb
      apply hxb.2
      have ha_sub : A a ⊆ B b := by
        have hle : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hlt
        cases a with
        | zero => exact Metric.closedBall_subset_closedBall hle
        | succ a => exact subset_trans diff_subset (Metric.closedBall_subset_closedBall hle)
      exact ha_sub hxa
  have hA_cover : ⋃ m, A m = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨m, hm⟩ := exists_nat_ge (dist x 0)
    have hmem : ∀ k : ℕ, x ∈ B k → ∃ m, x ∈ A m := by
      intro k
      induction k with
      | zero => intro h; exact ⟨0, h⟩
      | succ k ih =>
        intro h
        by_cases hk : x ∈ B k
        · exact ih hk
        · exact ⟨k + 1, h, hk⟩
    exact hmem m (Metric.mem_closedBall.mpr hm)
  -- On each A m, μ_m = μ.restrict (A m) is a finite measure
  let μm : ℕ → Measure (Point n) := fun m => μ.restrict (A m)
  have hμm_fin : ∀ m, IsFiniteMeasure (μm m) := by
    intro m
    constructor
    have hA_sub : A m ⊆ B m := by
      cases m with
      | zero => exact Subset.rfl
      | succ m => exact diff_subset
    have hcomp : IsCompact (B m) := isCompact_closedBall 0 (m : ℝ)
    -- J is continuous on compact B m, hence bounded by some M < ∞
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn
      (Real.continuous_sqrt.comp (continuous_finset_sum _ fun i _ =>
        ((hu.continuous_fderiv one_ne_zero).clm_apply (hX i).continuous).pow 2)).continuousOn
    have hle : μm m univ ≤ ENNReal.ofReal (max C 0) * volume (B m) := by
      change (volume.withDensity J).restrict (A m) univ ≤ _
      rw [Measure.restrict_apply_univ, withDensity_apply _ (hA_meas m)]
      calc ∫⁻ x in A m, J x ∂volume
          ≤ ∫⁻ x in B m, J x ∂volume := lintegral_mono_set hA_sub
        _ ≤ ∫⁻ _ in B m, ENNReal.ofReal (max C 0) ∂volume := by
            refine setLIntegral_mono measurable_const fun x hx => ?_
            apply ENNReal.ofReal_le_ofReal
            have := hC x hx
            dsimp only [Function.comp_apply] at this
            rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)] at this
            exact le_trans this (le_max_left C 0)
        _ = ENNReal.ofReal (max C 0) * volume (B m) := by
            rw [setLIntegral_const]
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hcomp.measure_lt_top)
  -- For each m, νm = (μm m).map (fun x => (u x, x)) is a finite measure with νm.fst ≪ volume
  let φ : Point n → ℝ × Point n := fun x => (u x, x)
  have hφ_meas : Measurable φ := hu.continuous.measurable.prodMk measurable_id
  let νm : ℕ → Measure (ℝ × Point n) := fun m => (μm m).map φ
  have hνm_fin : ∀ m, IsFiniteMeasure (νm m) := fun m =>
    haveI := hμm_fin m
    Measure.isFiniteMeasure_map (μm m) φ
  have hνm_ac : ∀ m, (νm m).fst ≪ volume := by
    intro m
    refine Measure.AbsolutelyContinuous.mk fun N hN_meas hN => ?_
    rw [Measure.fst_apply hN_meas, Measure.map_apply hφ_meas (measurable_fst hN_meas)]
    have hpre : φ ⁻¹' (Prod.fst ⁻¹' N) = u ⁻¹' N := rfl
    rw [hpre]
    have hle : μm m (u ⁻¹' N) ≤ μ (u ⁻¹' N) := Measure.restrict_le_self _
    refine le_antisymm (le_trans hle ?_) bot_le
    change (volume.withDensity J) (u ⁻¹' N) ≤ 0
    rw [withDensity_apply _ (hu.continuous.measurable hN_meas)]
    have hae : ∀ᵐ x ∂(volume.restrict (u ⁻¹' N)), J x = 0 := by
      rw [ae_restrict_iff' (hu.continuous.measurable hN_meas)]
      have hnull := volume_preimage_and_fderiv_ne_zero hu hN
      filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx hxN
      have hfd0 : fderiv ℝ u x = 0 := by
        by_contra hne
        exact hx ⟨hxN, hne⟩
      simp [J, horizontalJacobian, hfd0]
    rw [lintegral_congr_ae hae, lintegral_zero]
  let fm : ℕ → ℝ → ℝ≥0 := fun m t => ((νm m).fst.rnDeriv volume t).toNNReal
  have hfm_meas : ∀ m, Measurable (fm m) := fun m =>
    ((νm m).fst.measurable_rnDeriv volume).ennreal_toNNReal
  have hfm_ae : ∀ m, (fun t => (fm m t : ℝ≥0∞)) =ᵐ[volume] (νm m).fst.rnDeriv volume := by
    intro m
    have := hνm_fin m
    filter_upwards [(νm m).fst.rnDeriv_lt_top volume] with t ht
    exact ENNReal.coe_toNNReal (ne_of_lt ht)
  let σm : ℕ → Kernel ℝ (Point n) := fun m =>
    have := hνm_fin m
    Kernel.withDensity (νm m).condKernel (fun t _ => (fm m t : ℝ≥0∞))
  have hσm_sfin : ∀ m, IsSFiniteKernel (σm m) := fun m => by
    have := hνm_fin m
    exact Kernel.IsSFiniteKernel.withDensity (νm m).condKernel (fun _ _ => ENNReal.coe_ne_top)
  have hσm_comp : ∀ m, Measure.compProd (volume : Measure ℝ) (σm m) = νm m := by
    intro m
    have := hνm_fin m
    have h1 : Measure.compProd (volume : Measure ℝ) (σm m) =
        Measure.compProd (volume.withDensity (fun t => (fm m t : ℝ≥0∞))) (νm m).condKernel := by
      ext s hs
      rw [Measure.compProd_apply hs, Measure.compProd_apply hs]
      rw [lintegral_withDensity_eq_lintegral_mul _ (hfm_meas m).coe_nnreal_ennreal
        (Kernel.measurable_kernel_prodMk_left hs)]
      refine lintegral_congr fun t => ?_
      change (Kernel.withDensity (νm m).condKernel (fun t _ => (fm m t : ℝ≥0∞)) t)
          (Prod.mk t ⁻¹' s) = _
      have hunc : Measurable (Function.uncurry fun t (_ : Point n) => (fm m t : ℝ≥0∞)) :=
        (hfm_meas m).coe_nnreal_ennreal.comp measurable_fst
      rw [Kernel.withDensity_apply' _ hunc t (Prod.mk t ⁻¹' s),
        setLIntegral_const, Pi.mul_apply]
    rw [h1, withDensity_congr_ae (hfm_ae m), Measure.withDensity_rnDeriv_eq _ _ (hνm_ac m),
      Measure.IsCondKernel.disintegrate]
  let σ : Kernel ℝ (Point n) := Kernel.sum σm
  have hσ_sfin : IsSFiniteKernel σ := inferInstance
  have hcomp : Measure.compProd (volume : Measure ℝ) σ = μ.map φ := by
    have hsum_comp : Measure.compProd (volume : Measure ℝ) (Kernel.sum σm) =
        Measure.sum (fun m => Measure.compProd (volume : Measure ℝ) (σm m)) := by
      ext s hs
      rw [Measure.compProd_apply hs, Measure.sum_apply _ hs]
      simp_rw [Measure.compProd_apply hs]
      have hsum_t : ∀ t, (Kernel.sum σm t) (Prod.mk t ⁻¹' s) = ∑' m, (σm m t) (Prod.mk t ⁻¹' s) :=
        fun t => Kernel.sum_apply' σm t (measurable_prodMk_left hs)
      simp_rw [hsum_t]
      exact lintegral_tsum fun m => (Kernel.measurable_kernel_prodMk_left (κ := σm m) hs).aemeasurable
    rw [hsum_comp]
    simp_rw [hσm_comp]
    ext s hs
    rw [Measure.sum_apply _ hs, Measure.map_apply hφ_meas hs]
    simp_rw [νm, Measure.map_apply hφ_meas hs, μm, Measure.restrict_apply (hφ_meas hs)]
    rw [← measure_iUnion (fun a b hab => (hA_disj hab).mono inter_subset_right inter_subset_right)
      (fun m => (hφ_meas hs).inter (hA_meas m))]
    rw [← inter_iUnion, hA_cover, inter_univ]
  refine ⟨σ, hσ_sfin, ?_, ?_, hcomp⟩
  · -- a.e. support on {u x = t ∧ 0 < J x}
    let Bad : Set (ℝ × Point n) := {p | ¬ (u p.2 = p.1 ∧ 0 < J p.2)}
    have hBad_meas : MeasurableSet Bad := by
      have hm1 : MeasurableSet {p : ℝ × Point n | u p.2 = p.1} :=
        isClosed_eq (hu.continuous.comp continuous_snd) continuous_fst |>.measurableSet
      have hm2 : MeasurableSet {p : ℝ × Point n | 0 < J p.2} :=
        isOpen_lt continuous_const (hJ_cont.comp continuous_snd) |>.measurableSet
      exact (hm1.inter hm2).compl
    have hBad_null : (Measure.compProd (volume : Measure ℝ) σ) Bad = 0 := by
      rw [hcomp, Measure.map_apply hφ_meas hBad_meas]
      have hpre : φ ⁻¹' Bad = {x : Point n | J x = 0} := by
        ext x
        simp [Bad, φ, pos_iff_ne_zero]
      rw [hpre]
      change (volume.withDensity J) {x : Point n | J x = 0} = 0
      rw [withDensity_apply _ (isClosed_eq hJ_cont continuous_const).measurableSet]
      have hae : ∀ᵐ x ∂(volume.restrict {x : Point n | J x = 0}), J x = 0 := by
        rw [ae_restrict_iff' (isClosed_eq hJ_cont continuous_const).measurableSet]
        exact Eventually.of_forall fun _ hx => hx
      rw [lintegral_congr_ae hae, lintegral_zero]
    have hae_prod : ∀ᵐ p ∂(Measure.compProd (volume : Measure ℝ) σ), u p.2 = p.1 ∧ 0 < J p.2 := by
      rw [ae_iff]
      exact hBad_null
    exact Measure.ae_ae_of_ae_compProd hae_prod
  · -- Coarea integral identity for every measurable w : Point n → ℝ≥0∞
    intro w hw
    have h1 := congrArg (fun M : Measure (ℝ × Point n) => ∫⁻ p, w p.2 ∂M) hcomp
    rw [Measure.lintegral_compProd (f := fun p : ℝ × Point n => w p.2) (hw.comp measurable_snd)] at h1
    rw [lintegral_map (f := fun p : ℝ × Point n => w p.2) (hw.comp measurable_snd) hφ_meas] at h1
    rw [lintegral_withDensity_eq_lintegral_mul _ hJ_meas hw] at h1
    simpa only [Pi.mul_apply, mul_comm] using h1.symm
