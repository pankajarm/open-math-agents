import OMAStatements.S_mo_420620_c2

/-!
Proof of `OMA.S_mo_420620_c2.main` (1D differentiable Gaussian rigidity and higher-dimensional
non-affine smooth norm-preserving Gaussian diffeomorphisms in every dimension `n ≥ 2`).

Credit: @pankajarm (corrected edition and higher-dimensional counterexample); adapts the 1D
rigidity proof from `proofs/mo-420620.lean` by @Genbox (PR #45643; shorter proof by @artnoage,
PR #72075), using the local interval argument of zhoraster on MathOverflow.
-/

noncomputable section

namespace OMA.Mo420620C2

open Function Set Filter MeasureTheory ProbabilityTheory Topology
open OMA.S_mo_420620_c2

private abbrev gaussian : Measure ℝ := gaussianReal 0 1

private abbrev density : ℝ → ℝ := gaussianPDFReal 0 1

private theorem density_pos (x : ℝ) : 0 < density x :=
  gaussianPDFReal_pos _ _ _ one_ne_zero

private theorem density_continuous : Continuous density := by
  unfold density
  rw [gaussianPDFReal_def]
  fun_prop

private theorem density_le (x : ℝ) : density x ≤ density 0 := by
  unfold density
  rw [gaussianPDFReal_def]
  simp only [sub_zero, NNReal.coe_one, zero_pow (by decide : 2 ≠ 0), neg_zero,
    zero_div, Real.exp_zero, mul_one]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)

private theorem gaussian_real_apply (s : Set ℝ) :
    gaussian.real s = ∫ x in s, density x := by
  rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero s, ENNReal.toReal_ofReal]
  exact integral_nonneg fun x => (density_pos x).le

private theorem integral_const_Icc (a b c : ℝ) (hab : a ≤ b) :
    (∫ _ : ℝ in Icc a b, c) = (b - a) * c := by
  rw [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le hab, smul_eq_mul]

private theorem mass_Icc_ge (a b c : ℝ) (hab : a ≤ b) (hc : ∀ x ∈ Icc a b, c ≤ density x) :
    (b - a) * c ≤ gaussian.real (Icc a b) := by
  rw [← integral_const_Icc a b c hab, gaussian_real_apply]
  refine setIntegral_mono_on ?_ (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc hc
  exact integrableOn_const measure_Icc_lt_top.ne

private theorem mass_Icc_le (a b : ℝ) (hab : a ≤ b) :
    gaussian.real (Icc a b) ≤ (b - a) * density 0 := by
  rw [← integral_const_Icc a b (density 0) hab, gaussian_real_apply]
  refine setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn ?_
    measurableSet_Icc (fun x _ => density_le x)
  exact integrableOn_const measure_Icc_lt_top.ne

private theorem derivative_ne_zero {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hmap : gaussian.map f = gaussian) (x : ℝ) : deriv f x ≠ 0 := by
  intro hz
  let c := density x / 2
  let ε := c / (2 * density 0)
  have hc : 0 < c := by dsimp [c]; linarith [density_pos x]
  have hε : 0 < ε := div_pos hc (mul_pos (by norm_num) (density_pos 0))
  have hscale : (2 * density 0) * ε = c :=
    mul_div_cancel₀ _ (ne_of_gt (mul_pos (by norm_num) (density_pos 0)))
  have hp : c < density x := by dsimp [c]; linarith [density_pos x]
  have hd : ∀ᶠ y in 𝓝 x, c < density y :=
    (isOpen_lt continuous_const density_continuous).mem_nhds hp
  have hder : HasDerivAt f 0 x := hz ▸ (hf x).hasDerivAt
  have hsmall : ∀ᶠ y in 𝓝 x, ‖f y - f x‖ ≤ ε * ‖y - x‖ := by
    have h := hasDerivAt_iff_isLittleO.mp hder
    simpa using h.bound hε
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp (hd.and hsmall)
  let r := δ / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hlt : r < δ := by dsimp [r]; linarith
  have hlocal : ∀ y ∈ Icc (x - r) (x + r),
      c ≤ density y ∧ |f y - f x| ≤ ε * r := by
    intro y hy
    have hy' : |y - x| ≤ r := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    obtain ⟨hl, hs⟩ := hnear (by rw [Real.dist_eq]; exact hy'.trans_lt hlt)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hs
    exact ⟨hl.le, hs.trans (mul_le_mul_of_nonneg_left hy' hε.le)⟩
  have hincl : Icc (x - r) (x + r) ⊆ f ⁻¹' Icc (f x - ε * r) (f x + ε * r) := by
    intro y hy
    have hh := abs_le.mp (hlocal y hy).2
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hmass : gaussian (Icc (x - r) (x + r)) ≤
      gaussian (Icc (f x - ε * r) (f x + ε * r)) := by
    have h := measure_mono (μ := gaussian) hincl
    rwa [← Measure.map_apply hf.continuous.measurable measurableSet_Icc, hmap] at h
  have hmass' := ENNReal.toReal_mono (measure_ne_top gaussian _) hmass
  have hleft := mass_Icc_ge (x - r) (x + r) c (by linarith) (fun y hy => (hlocal y hy).1)
  have hright := mass_Icc_le (f x - ε * r) (f x + ε * r)
    (by linarith [mul_nonneg hε.le hr.le])
  have hcomp : 2 * r * c ≤ 2 * (ε * r) * density 0 := by
    calc 2 * r * c = ((x + r) - (x - r)) * c := by ring
      _ ≤ ((f x + ε * r) - (f x - ε * r)) * density 0 :=
          hleft.trans (hmass'.trans hright)
      _ = 2 * (ε * r) * density 0 := by ring
  have hcancel : 2 * (ε * r) * density 0 = r * c := by
    calc 2 * (ε * r) * density 0 = r * ((2 * density 0) * ε) := by ring
      _ = r * c := by rw [hscale]
  rw [hcancel] at hcomp
  nlinarith [mul_pos hr hc]

private theorem cdf_strict : StrictMono (fun x : ℝ => gaussian (Iic x)) := by
  intro a b hab
  have hpos : 0 < gaussian (Ioc a b) := by
    refine pos_iff_ne_zero.mpr fun h => ?_
    have hvol := (gaussianReal_absolutelyContinuous' 0 one_ne_zero) h
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at hvol
    linarith
  change gaussian (Iic a) < gaussian (Iic b)
  rw [← Iic_union_Ioc_eq_Iic hab.le, measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
  exact ENNReal.lt_add_right (measure_ne_top gaussian _) hpos.ne'

private theorem mono_identity {f : ℝ → ℝ} (hf : Measurable f) (hmono : StrictMono f)
    (hmap : gaussian.map f = gaussian) (x : ℝ) : f x = x := by
  have hp : f ⁻¹' Iic (f x) = Iic x := by
    ext y
    exact hmono.le_iff_le
  apply cdf_strict.injective
  change gaussian (Iic (f x)) = gaussian (Iic x)
  calc gaussian (Iic (f x)) = (gaussian.map f) (Iic (f x)) := by rw [hmap]
    _ = gaussian (Iic x) := by rw [Measure.map_apply hf measurableSet_Iic, hp]

private theorem part1 :
    ∀ f : ℝ → ℝ, Differentiable ℝ f →
      Measure.map f (gaussianReal 0 1) = gaussianReal 0 1 →
      (∀ x : ℝ, f x = x) ∨ (∀ x : ℝ, f x = -x) := by
  intro f hf hmap
  have hn := derivative_ne_zero hf hmap
  have hinj : Injective f := by
    intro a b hab
    rcases lt_trichotomy a b with hlt | heq | hgt
    · obtain ⟨x, _, hx⟩ := exists_deriv_eq_zero hlt hf.continuous.continuousOn hab
      exact (hn x hx).elim
    · exact heq
    · obtain ⟨x, _, hx⟩ := exists_deriv_eq_zero hgt hf.continuous.continuousOn hab.symm
      exact (hn x hx).elim
  rcases hf.continuous.strictMono_of_inj hinj with hmono | hanti
  · exact Or.inl (mono_identity hf.continuous.measurable hmono hmap)
  · let g := fun x => -f x
    have hg : Measurable g := hf.continuous.measurable.neg
    have hgmono : StrictMono g := fun _ _ h => neg_lt_neg (hanti h)
    have hgmap : gaussian.map g = gaussian := by
      change gaussian.map ((fun t : ℝ => -t) ∘ f) = gaussian
      rw [← Measure.map_map measurable_neg hf.continuous.measurable, hmap]
      simpa only [gaussian, neg_zero] using (gaussianReal_map_neg (μ := 0) (v := 1))
    exact Or.inr fun x => neg_eq_iff_eq_neg.mp (mono_identity hg hgmono hgmap x)

private def stdDensityReal (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, gaussianPDFReal 0 1 (x i)

private def stdDensity (n : ℕ) (x : Fin n → ℝ) : ENNReal :=
  ENNReal.ofReal (stdDensityReal n x)

private lemma stdDensityReal_nonneg (n : ℕ) (x : Fin n → ℝ) : 0 ≤ stdDensityReal n x :=
  Finset.prod_nonneg fun i _ => (density_pos (x i)).le

private lemma stdGaussian_eq_withDensity (n : ℕ) :
    stdGaussian n = (volume : Measure (Fin n → ℝ)).withDensity (stdDensity n) := by
  refine Measure.pi_eq (μ := fun _ : Fin n => gaussianReal 0 1) fun s hs => ?_
  have hpi_meas : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hpi_meas]
  let g : Fin n → ℝ → ℝ := fun i => (s i).indicator (gaussianPDFReal 0 1)
  have hg_nonneg : ∀ i t, 0 ≤ g i t := fun i t =>
    Set.indicator_nonneg (fun y _ => (density_pos y).le) t
  have hprod_ind : ∀ x : Fin n → ℝ,
      (Set.univ.pi s).indicator (stdDensityReal n) x = ∏ i : Fin n, g i (x i) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx, stdDensityReal]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [show g i (x i) = (s i).indicator (gaussianPDFReal 0 1) (x i) from rfl,
        Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i₀, hi₀⟩ := hx
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [show g i₀ (x i₀) = (s i₀).indicator (gaussianPDFReal 0 1) (x i₀) from rfl,
        Set.indicator_of_notMem hi₀]
  have hlint : ∫⁻ x in Set.univ.pi s, stdDensity n x ∂volume =
      ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (∏ i : Fin n, g i (x i)) ∂volume := by
    rw [← lintegral_indicator hpi_meas]
    refine lintegral_congr fun x => ?_
    rw [← hprod_ind x]
    by_cases hx : x ∈ Set.univ.pi s
    · simp [stdDensity, hx]
    · simp [hx]
  have hint_i : ∀ i : Fin n, Integrable (g i) volume := fun i =>
    (integrable_gaussianPDFReal 0 1).indicator (hs i)
  have hint_prod : Integrable (fun x : Fin n → ℝ => ∏ i : Fin n, g i (x i)) volume := by
    change Integrable (fun x : Fin n → ℝ => ∏ i : Fin n, g i (x i)) (Measure.pi fun _ : Fin n => volume)
    exact Integrable.fin_nat_prod hint_i
  have hprod_nonneg : ∀ x : Fin n → ℝ, 0 ≤ ∏ i : Fin n, g i (x i) := fun x =>
    Finset.prod_nonneg fun i _ => hg_nonneg i (x i)
  rw [hlint, ← ofReal_integral_eq_lintegral_ofReal hint_prod (Filter.Eventually.of_forall hprod_nonneg),
    integral_fintype_prod_volume_eq_prod g,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hg_nonneg i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show g i = (s i).indicator (gaussianPDFReal 0 1) from rfl,
    integral_indicator (hs i), gaussianReal_apply_eq_integral 0 one_ne_zero (s i)]

private lemma stdDensity_eq_of_sum_sq_eq {n : ℕ} {x y : Fin n → ℝ}
    (h : ∑ i : Fin n, (x i) ^ 2 = ∑ i : Fin n, (y i) ^ 2) :
    stdDensity n x = stdDensity n y := by
  have hreal : stdDensityReal n x = stdDensityReal n y := by
    have hformula : ∀ z : Fin n → ℝ,
        stdDensityReal n z = ((Real.sqrt (2 * Real.pi))⁻¹) ^ n *
          Real.exp (-(∑ i : Fin n, (z i) ^ 2) / 2) := by
      intro z
      dsimp only [stdDensityReal]
      simp_rw [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum]
      congr 2
      rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
    rw [hformula x, hformula y, h]
  simp only [stdDensity, hreal]

private def swirl {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) : Fin n → ℝ :=
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let r : ℝ := (x i0) ^ 2 + (x i1) ^ 2
  fun i =>
    if i = i0 then Real.cos r * x i0 - Real.sin r * x i1
    else if i = i1 then Real.sin r * x i0 + Real.cos r * x i1
    else x i

private def swirlInv {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) : Fin n → ℝ :=
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let r : ℝ := (x i0) ^ 2 + (x i1) ^ 2
  fun i =>
    if i = i0 then Real.cos r * x i0 + Real.sin r * x i1
    else if i = i1 then -Real.sin r * x i0 + Real.cos r * x i1
    else x i

private lemma swirl_r2 {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    (swirl hn x ⟨0, by omega⟩) ^ 2 + (swirl hn x ⟨1, by omega⟩) ^ 2 =
    (x ⟨0, by omega⟩) ^ 2 + (x ⟨1, by omega⟩) ^ 2 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i1 ≠ i0 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  have h0 : swirl hn x i0 =
      Real.cos ((x i0) ^ 2 + (x i1) ^ 2) * x i0 - Real.sin ((x i0) ^ 2 + (x i1) ^ 2) * x i1 := by
    simp [swirl, i0, i1]
  have h1 : swirl hn x i1 =
      Real.sin ((x i0) ^ 2 + (x i1) ^ 2) * x i0 + Real.cos ((x i0) ^ 2 + (x i1) ^ 2) * x i1 := by
    simp [swirl, i0, i1, h01]
  rw [show (⟨0, by omega⟩ : Fin n) = i0 from rfl, show (⟨1, by omega⟩ : Fin n) = i1 from rfl, h0, h1]
  have htrig := Real.cos_sq_add_sin_sq ((x i0) ^ 2 + (x i1) ^ 2)
  nlinarith

private lemma swirlInv_r2 {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    (swirlInv hn x ⟨0, by omega⟩) ^ 2 + (swirlInv hn x ⟨1, by omega⟩) ^ 2 =
    (x ⟨0, by omega⟩) ^ 2 + (x ⟨1, by omega⟩) ^ 2 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i1 ≠ i0 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  have h0 : swirlInv hn x i0 =
      Real.cos ((x i0) ^ 2 + (x i1) ^ 2) * x i0 + Real.sin ((x i0) ^ 2 + (x i1) ^ 2) * x i1 := by
    simp [swirlInv, i0, i1]
  have h1 : swirlInv hn x i1 =
      -Real.sin ((x i0) ^ 2 + (x i1) ^ 2) * x i0 + Real.cos ((x i0) ^ 2 + (x i1) ^ 2) * x i1 := by
    simp [swirlInv, i0, i1, h01]
  rw [show (⟨0, by omega⟩ : Fin n) = i0 from rfl, show (⟨1, by omega⟩ : Fin n) = i1 from rfl, h0, h1]
  have htrig := Real.cos_sq_add_sin_sq ((x i0) ^ 2 + (x i1) ^ 2)
  nlinarith

private lemma swirl_leftInv {n : ℕ} (hn : 2 ≤ n) :
    Function.LeftInverse (swirlInv hn) (swirl hn) := by
  intro x
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i1 ≠ i0 := by
    intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have hr : (swirl hn x i0) ^ 2 + (swirl hn x i1) ^ 2 = (x i0) ^ 2 + (x i1) ^ 2 :=
    swirl_r2 hn x
  have htrig := Real.cos_sq_add_sin_sq ((x i0) ^ 2 + (x i1) ^ 2)
  ext i
  by_cases hi0 : i = i0
  · subst hi0
    have h1 : swirlInv hn (swirl hn x) i0 =
        Real.cos ((x i0) ^ 2 + (x i1) ^ 2) * swirl hn x i0 +
        Real.sin ((x i0) ^ 2 + (x i1) ^ 2) * swirl hn x i1 := by
      dsimp only [swirlInv]; rw [if_pos rfl, hr]
    rw [h1]
    have h0' : swirl hn x i0 =
        Real.cos ((x i0) ^ 2 + (x i1) ^ 2) * x i0 - Real.sin ((x i0) ^ 2 + (x i1) ^ 2) * x i1 := by
      dsimp only [swirl]; rw [if_pos rfl]
    have h1' : swirl hn x i1 =
        Real.sin ((x i0) ^ 2 + (x i1) ^ 2) * x i0 + Real.cos ((x i0) ^ 2 + (x i1) ^ 2) * x i1 := by
      dsimp only [swirl]; rw [if_neg h01, if_pos rfl]
    rw [h0', h1']
    calc Real.cos ((x i0) ^ 2 + (x i1) ^ 2) *
          (Real.cos ((x i0) ^ 2 + (x i1) ^ 2) * x i0 - Real.sin ((x i0) ^ 2 + (x i1) ^ 2) * x i1) +
        Real.sin ((x i0) ^ 2 + (x i1) ^ 2) *
          (Real.sin ((x i0) ^ 2 + (x i1) ^ 2) * x i0 + Real.cos ((x i0) ^ 2 + (x i1) ^ 2) * x i1)
        = (Real.cos ((x i0) ^ 2 + (x i1) ^ 2) ^ 2 + Real.sin ((x i0) ^ 2 + (x i1) ^ 2) ^ 2) * x i0 := by ring
      _ = x i0 := by rw [htrig, one_mul]
  · by_cases hi1 : i = i1
    · subst hi1
      have h1 : swirlInv hn (swirl hn x) i1 =
          -Real.sin ((x i0) ^ 2 + (x i1) ^ 2) * swirl hn x i0 +
          Real.cos ((x i0) ^ 2 + (x i1) ^ 2) * swirl hn x i1 := by
        dsimp only [swirlInv]; rw [if_neg h01, if_pos rfl, hr]
      rw [h1]
      have h0' : swirl hn x i0 =
          Real.cos ((x i0) ^ 2 + (x i1) ^ 2) * x i0 - Real.sin ((x i0) ^ 2 + (x i1) ^ 2) * x i1 := by
        dsimp only [swirl]; rw [if_pos rfl]
      have h1' : swirl hn x i1 =
          Real.sin ((x i0) ^ 2 + (x i1) ^ 2) * x i0 + Real.cos ((x i0) ^ 2 + (x i1) ^ 2) * x i1 := by
        dsimp only [swirl]; rw [if_neg h01, if_pos rfl]
      rw [h0', h1']
      calc -Real.sin ((x i0) ^ 2 + (x i1) ^ 2) *
            (Real.cos ((x i0) ^ 2 + (x i1) ^ 2) * x i0 - Real.sin ((x i0) ^ 2 + (x i1) ^ 2) * x i1) +
          Real.cos ((x i0) ^ 2 + (x i1) ^ 2) *
            (Real.sin ((x i0) ^ 2 + (x i1) ^ 2) * x i0 + Real.cos ((x i0) ^ 2 + (x i1) ^ 2) * x i1)
          = (Real.cos ((x i0) ^ 2 + (x i1) ^ 2) ^ 2 + Real.sin ((x i0) ^ 2 + (x i1) ^ 2) ^ 2) * x i1 := by ring
        _ = x i1 := by rw [htrig, one_mul]
    · dsimp only [swirlInv, swirl]
      rw [if_neg hi0, if_neg hi1, if_neg hi0, if_neg hi1]

private lemma swirl_rightInv {n : ℕ} (hn : 2 ≤ n) :
    Function.RightInverse (swirlInv hn) (swirl hn) := by
  intro x
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i1 ≠ i0 := by
    intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have hr : (swirlInv hn x i0) ^ 2 + (swirlInv hn x i1) ^ 2 = (x i0) ^ 2 + (x i1) ^ 2 :=
    swirlInv_r2 hn x
  have htrig := Real.cos_sq_add_sin_sq ((x i0) ^ 2 + (x i1) ^ 2)
  ext i
  by_cases hi0 : i = i0
  · subst hi0
    have h1 : swirl hn (swirlInv hn x) i0 =
        Real.cos ((x i0) ^ 2 + (x i1) ^ 2) * swirlInv hn x i0 -
        Real.sin ((x i0) ^ 2 + (x i1) ^ 2) * swirlInv hn x i1 := by
      dsimp only [swirl]; rw [if_pos rfl, hr]
    rw [h1]
    have h0' : swirlInv hn x i0 =
        Real.cos ((x i0) ^ 2 + (x i1) ^ 2) * x i0 + Real.sin ((x i0) ^ 2 + (x i1) ^ 2) * x i1 := by
      dsimp only [swirlInv]; rw [if_pos rfl]
    have h1' : swirlInv hn x i1 =
        -Real.sin ((x i0) ^ 2 + (x i1) ^ 2) * x i0 + Real.cos ((x i0) ^ 2 + (x i1) ^ 2) * x i1 := by
      dsimp only [swirlInv]; rw [if_neg h01, if_pos rfl]
    rw [h0', h1']
    calc Real.cos ((x i0) ^ 2 + (x i1) ^ 2) *
          (Real.cos ((x i0) ^ 2 + (x i1) ^ 2) * x i0 + Real.sin ((x i0) ^ 2 + (x i1) ^ 2) * x i1) -
        Real.sin ((x i0) ^ 2 + (x i1) ^ 2) *
          (-Real.sin ((x i0) ^ 2 + (x i1) ^ 2) * x i0 + Real.cos ((x i0) ^ 2 + (x i1) ^ 2) * x i1)
        = (Real.cos ((x i0) ^ 2 + (x i1) ^ 2) ^ 2 + Real.sin ((x i0) ^ 2 + (x i1) ^ 2) ^ 2) * x i0 := by ring
      _ = x i0 := by rw [htrig, one_mul]
  · by_cases hi1 : i = i1
    · subst hi1
      have h1 : swirl hn (swirlInv hn x) i1 =
          Real.sin ((x i0) ^ 2 + (x i1) ^ 2) * swirlInv hn x i0 +
          Real.cos ((x i0) ^ 2 + (x i1) ^ 2) * swirlInv hn x i1 := by
        dsimp only [swirl]; rw [if_neg h01, if_pos rfl, hr]
      rw [h1]
      have h0' : swirlInv hn x i0 =
          Real.cos ((x i0) ^ 2 + (x i1) ^ 2) * x i0 + Real.sin ((x i0) ^ 2 + (x i1) ^ 2) * x i1 := by
        dsimp only [swirlInv]; rw [if_pos rfl]
      have h1' : swirlInv hn x i1 =
          -Real.sin ((x i0) ^ 2 + (x i1) ^ 2) * x i0 + Real.cos ((x i0) ^ 2 + (x i1) ^ 2) * x i1 := by
        dsimp only [swirlInv]; rw [if_neg h01, if_pos rfl]
      rw [h0', h1']
      calc Real.sin ((x i0) ^ 2 + (x i1) ^ 2) *
            (Real.cos ((x i0) ^ 2 + (x i1) ^ 2) * x i0 + Real.sin ((x i0) ^ 2 + (x i1) ^ 2) * x i1) +
          Real.cos ((x i0) ^ 2 + (x i1) ^ 2) *
            (-Real.sin ((x i0) ^ 2 + (x i1) ^ 2) * x i0 + Real.cos ((x i0) ^ 2 + (x i1) ^ 2) * x i1)
          = (Real.cos ((x i0) ^ 2 + (x i1) ^ 2) ^ 2 + Real.sin ((x i0) ^ 2 + (x i1) ^ 2) ^ 2) * x i1 := by ring
        _ = x i1 := by rw [htrig, one_mul]
    · dsimp only [swirl, swirlInv]
      rw [if_neg hi0, if_neg hi1, if_neg hi0, if_neg hi1]

private lemma swirl_sum_sq {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    ∑ i : Fin n, (swirl hn x i) ^ 2 = ∑ i : Fin n, (x i) ^ 2 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let S : Finset (Fin n) := {i0, i1}
  have hsplit : ∀ f : Fin n → ℝ,
      ∑ i : Fin n, f i = f i0 + f i1 + ∑ i ∈ Finset.univ \ S, f i := by
    intro f
    have hdisj : Disjoint S (Finset.univ \ S) := Finset.disjoint_sdiff
    have hunion : S ∪ (Finset.univ \ S) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
    calc ∑ i : Fin n, f i = ∑ i ∈ S ∪ (Finset.univ \ S), f i := by rw [hunion]
      _ = f i0 + f i1 + ∑ i ∈ Finset.univ \ S, f i := by
          rw [Finset.sum_union hdisj, Finset.sum_pair h01]
  rw [hsplit (fun i => (swirl hn x i) ^ 2), hsplit (fun i => (x i) ^ 2), swirl_r2 hn x]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
  have hi0 : i ≠ i0 := fun h => hiS (by simp [S, h])
  have hi1 : i ≠ i1 := fun h => hiS (by simp [S, h])
  simp [swirl, i0, i1, hi0, hi1]

private lemma contDiff_swirl {n : ℕ} (hn : 2 ≤ n) : ContDiff ℝ (⊤ : WithTop ℕ∞) (swirl hn) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hr : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : Fin n → ℝ => (x i0) ^ 2 + (x i1) ^ 2) :=
    ((contDiff_apply ℝ ℝ i0).pow 2).add ((contDiff_apply ℝ ℝ i1).pow 2)
  rw [contDiff_pi]
  intro i
  dsimp only [swirl]
  split_ifs
  · exact (hr.cos.mul (contDiff_apply ℝ ℝ i0)).sub (hr.sin.mul (contDiff_apply ℝ ℝ i1))
  · exact (hr.sin.mul (contDiff_apply ℝ ℝ i0)).add (hr.cos.mul (contDiff_apply ℝ ℝ i1))
  · exact contDiff_apply ℝ ℝ i

private lemma contDiff_swirlInv {n : ℕ} (hn : 2 ≤ n) : ContDiff ℝ (⊤ : WithTop ℕ∞) (swirlInv hn) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hr : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : Fin n → ℝ => (x i0) ^ 2 + (x i1) ^ 2) :=
    ((contDiff_apply ℝ ℝ i0).pow 2).add ((contDiff_apply ℝ ℝ i1).pow 2)
  rw [contDiff_pi]
  intro i
  dsimp only [swirlInv]
  split_ifs
  · exact (hr.cos.mul (contDiff_apply ℝ ℝ i0)).add (hr.sin.mul (contDiff_apply ℝ ℝ i1))
  · exact (hr.sin.neg.mul (contDiff_apply ℝ ℝ i0)).add (hr.cos.mul (contDiff_apply ℝ ℝ i1))
  · exact contDiff_apply ℝ ℝ i

private def swirlDeriv {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let a : ℝ := x i0
  let b : ℝ := x i1
  let r : ℝ := a ^ 2 + b ^ 2
  let c : ℝ := Real.cos r
  let s : ℝ := Real.sin r
  let u0 : ℝ := c * a - s * b
  let v0 : ℝ := s * a + c * b
  let p0 : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i0
  let p1 : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i1
  ContinuousLinearMap.pi fun i =>
    if i = i0 then (c - 2 * a * v0) • p0 + (-s - 2 * b * v0) • p1
    else if i = i1 then (s + 2 * a * u0) • p0 + (c + 2 * b * u0) • p1
    else ContinuousLinearMap.proj i

private lemma hasFDerivAt_swirl {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    HasFDerivAt (swirl hn) (swirlDeriv hn x) x := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let p0 : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i0
  let p1 : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i1
  have hp0 : HasFDerivAt (fun y : Fin n → ℝ => y i0) p0 x := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun y : Fin n → ℝ => y i1) p1 x := p1.hasFDerivAt
  have hr : HasFDerivAt (fun y : Fin n → ℝ => (y i0) ^ 2 + (y i1) ^ 2)
      ((2 * x i0) • p0 + (2 * x i1) • p1) x := by
    have h0 : HasFDerivAt (fun y : Fin n → ℝ => (y i0) ^ 2) ((2 * x i0) • p0) x := by
      have h := hp0.pow 2
      simpa [pow_one, mul_comm] using h
    have h1 : HasFDerivAt (fun y : Fin n → ℝ => (y i1) ^ 2) ((2 * x i1) • p1) x := by
      have h := hp1.pow 2
      simpa [pow_one, mul_comm] using h
    exact h0.add h1
  let r : ℝ := (x i0) ^ 2 + (x i1) ^ 2
  have hcos : HasFDerivAt (fun y : Fin n → ℝ => Real.cos ((y i0) ^ 2 + (y i1) ^ 2))
      ((-Real.sin r) • ((2 * x i0) • p0 + (2 * x i1) • p1)) x := by
    have h := (Real.hasDerivAt_cos ((x i0) ^ 2 + (x i1) ^ 2)).comp_hasFDerivAt x hr
    simpa [r, Function.comp_def] using h
  have hsin : HasFDerivAt (fun y : Fin n → ℝ => Real.sin ((y i0) ^ 2 + (y i1) ^ 2))
      ((Real.cos r) • ((2 * x i0) • p0 + (2 * x i1) • p1)) x := by
    have h := (Real.hasDerivAt_sin ((x i0) ^ 2 + (x i1) ^ 2)).comp_hasFDerivAt x hr
    simpa [r, Function.comp_def] using h
  dsimp only [swirl, swirlDeriv]
  rw [hasFDerivAt_pi]
  intro i
  split_ifs with hi0 hi1
  · have hf : (fun y => swirl hn y i) =
        ((fun y => Real.cos ((y i0) ^ 2 + (y i1) ^ 2)) * (fun y => y i0) -
          (fun y => Real.sin ((y i0) ^ 2 + (y i1) ^ 2)) * (fun y => y i1)) := by
      funext y
      simp only [swirl, hi0, Pi.sub_apply, Pi.mul_apply, if_pos rfl, i0, i1]
    rw [hf]
    convert (hcos.mul hp0).sub (hsin.mul hp1) using 1
    ext h
    simp [p0, p1, r, i0, i1]
    ring
  · have hf : (fun y => swirl hn y i) =
        ((fun y => Real.sin ((y i0) ^ 2 + (y i1) ^ 2)) * (fun y => y i0) +
          (fun y => Real.cos ((y i0) ^ 2 + (y i1) ^ 2)) * (fun y => y i1)) := by
      funext y
      dsimp only [swirl]
      rw [if_neg hi0, if_pos hi1]
      rfl
    rw [hf]
    convert (hsin.mul hp0).add (hcos.mul hp1) using 1
    ext h
    simp [p0, p1, r, i0, i1]
    ring
  · have hf : (fun y => swirl hn y i) = (fun y => y i) := by
      funext y
      simp only [swirl, if_neg hi0, if_neg hi1]
    rw [hf]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt

private lemma det_swirlDeriv {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    (swirlDeriv hn x).det = 1 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have h10 : i1 ≠ i0 := h01.symm
  let a : ℝ := x i0
  let b : ℝ := x i1
  let r : ℝ := a ^ 2 + b ^ 2
  let c : ℝ := Real.cos r
  let s : ℝ := Real.sin r
  let u0 : ℝ := c * a - s * b
  let v0 : ℝ := s * a + c * b
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin n))]
  let M : Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))
      (swirlDeriv hn x).toLinearMap
  have hM : ∀ i j : Fin n, M i j = (swirlDeriv hn x) (Pi.single j 1) i := by
    intro i j
    simp [M]
  have hM00 : M i0 i0 = c - 2 * a * v0 := by
    rw [hM]; simp [swirlDeriv, i0, i1, a, b, r, c, s, v0, h10]
  have hM01 : M i0 i1 = -s - 2 * b * v0 := by
    rw [hM]; simp [swirlDeriv, i0, i1, a, b, r, c, s, v0, h01]
  have hM10 : M i1 i0 = s + 2 * a * u0 := by
    rw [hM]; simp [swirlDeriv, i0, i1, a, b, r, c, s, u0, h10]
  have hM11 : M i1 i1 = c + 2 * b * u0 := by
    rw [hM]; simp [swirlDeriv, i0, i1, a, b, r, c, s, u0, h01, h10]
  have hM_other_col : ∀ (i j : Fin n), j ≠ i0 → j ≠ i1 → M i j = if i = j then 1 else 0 := by
    intro i j hj0 hj1
    rw [hM]
    by_cases hi0 : i = i0
    · subst hi0
      have hij : i0 ≠ j := hj0.symm
      simp [swirlDeriv, i0, i1, hj1, hij]
    · by_cases hi1 : i = i1
      · subst hi1
        have hij : i1 ≠ j := hj1.symm
        simp [swirlDeriv, i0, i1, h10, hj0, hij]
      · simp [swirlDeriv, i0, i1, hi0, hi1, Pi.single_apply]
  change M.det = 1
  rw [Matrix.det_apply]
  let T : Finset (Equiv.Perm (Fin n)) := {1, Equiv.swap i0 i1}
  have hswap_ne : (1 : Equiv.Perm (Fin n)) ≠ Equiv.swap i0 i1 := by
    intro h
    have h1 := congrArg (fun σ : Equiv.Perm (Fin n) => σ i0) h
    simp [Equiv.swap_apply_left] at h1
    exact h01 h1
  have hzero_outside : ∀ σ ∈ Finset.univ, σ ∉ T →
      Equiv.Perm.sign σ • ∏ k : Fin n, M (σ k) k = 0 := by
    intro σ _ hσT
    have hprod0 : ∏ k : Fin n, M (σ k) k = 0 := by
      by_cases hfix : ∀ k : Fin n, k ≠ i0 → k ≠ i1 → σ k = k
      · exfalso
        have h0_mem : σ i0 = i0 ∨ σ i0 = i1 := by
          by_contra hnot
          push Not at hnot
          have h1 := hfix (σ i0) hnot.1 hnot.2
          exact hnot.1 (σ.injective h1)
        have h1_mem : σ i1 = i0 ∨ σ i1 = i1 := by
          by_contra hnot
          push Not at hnot
          have h1 := hfix (σ i1) hnot.1 hnot.2
          exact hnot.2 (σ.injective h1)
        rcases h0_mem with hσ0 | hσ0
        · rcases h1_mem with hσ1 | hσ1
          · exact h01 (σ.injective (hσ0.trans hσ1.symm))
          · apply hσT
            have hσ_eq : σ = 1 := by
              refine Equiv.ext fun k => ?_
              by_cases hk0 : k = i0
              · subst hk0; exact hσ0
              · by_cases hk1 : k = i1
                · subst hk1; exact hσ1
                · exact hfix k hk0 hk1
            simp [T, hσ_eq]
        · rcases h1_mem with hσ1 | hσ1
          · apply hσT
            have hσ_eq : σ = Equiv.swap i0 i1 := by
              refine Equiv.ext fun k => ?_
              by_cases hk0 : k = i0
              · subst hk0; simp [hσ0]
              · by_cases hk1 : k = i1
                · subst hk1; simp [hσ1]
                · rw [hfix k hk0 hk1, Equiv.swap_apply_of_ne_of_ne hk0 hk1]
            simp [T, hσ_eq]
          · exact h10 (σ.injective (hσ1.trans hσ0.symm))
      · push Not at hfix
        obtain ⟨k, hk0, hk1, hσk⟩ := hfix
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        rw [hM_other_col (σ k) k hk0 hk1, if_neg hσk]
    rw [hprod0, smul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ T) hzero_outside, Finset.sum_pair hswap_ne]
  have hprod_id : ∏ k : Fin n, M ((1 : Equiv.Perm (Fin n)) k) k = M i0 i0 * M i1 i1 := by
    let S : Finset (Fin n) := {i0, i1}
    rw [← Finset.prod_subset (Finset.subset_univ S)]
    · rw [Finset.prod_pair h01]
      rfl
    · intro k _ hkS
      have hk0 : k ≠ i0 := fun h => hkS (by simp [S, h])
      have hk1 : k ≠ i1 := fun h => hkS (by simp [S, h])
      change M k k = 1
      rw [hM_other_col k k hk0 hk1, if_pos rfl]
  have hprod_swap : ∏ k : Fin n, M ((Equiv.swap i0 i1) k) k = M i1 i0 * M i0 i1 := by
    let S : Finset (Fin n) := {i0, i1}
    rw [← Finset.prod_subset (Finset.subset_univ S)]
    · rw [Finset.prod_pair h01, Equiv.swap_apply_left, Equiv.swap_apply_right]
    · intro k _ hkS
      have hk0 : k ≠ i0 := fun h => hkS (by simp [S, h])
      have hk1 : k ≠ i1 := fun h => hkS (by simp [S, h])
      rw [Equiv.swap_apply_of_ne_of_ne hk0 hk1, hM_other_col k k hk0 hk1, if_pos rfl]
  rw [Equiv.Perm.sign_one, Equiv.Perm.sign_swap h01, hprod_id, hprod_swap]
  simp only [Units.smul_def, Units.val_one, Units.val_neg, one_zsmul, neg_zsmul]
  rw [hM00, hM01, hM10, hM11]
  have htrig : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq r
  dsimp only [u0, v0]
  calc (c - 2 * a * (s * a + c * b)) * (c + 2 * b * (c * a - s * b)) +
        -((s + 2 * a * (c * a - s * b)) * (-s - 2 * b * (s * a + c * b)))
      = c ^ 2 + s ^ 2 := by ring
    _ = 1 := htrig

private lemma map_swirl_stdGaussian {n : ℕ} (hn : 2 ≤ n) :
    Measure.map (swirl hn) (stdGaussian n) = stdGaussian n := by
  have hmeas : Measurable (swirl hn) := (contDiff_swirl hn).continuous.measurable
  have hinj : Function.Injective (swirl hn) := (swirl_leftInv hn).injective
  have hsurj : Function.Surjective (swirl hn) := (swirl_rightInv hn).surjective
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hmeas hs, stdGaussian_eq_withDensity n,
    withDensity_apply _ (hs.preimage hmeas), withDensity_apply _ hs]
  have himg : swirl hn '' (swirl hn ⁻¹' s) = s := Set.image_preimage_eq s hsurj
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure (Fin n → ℝ)) (hs.preimage hmeas)
    (fun x _ => (hasFDerivAt_swirl hn x).hasFDerivWithinAt)
    (hinj.injOn) (stdDensity n)
  rw [himg] at hcov
  rw [hcov]
  refine setLIntegral_congr_fun (hs.preimage hmeas) fun x _ => ?_
  rw [det_swirlDeriv hn x, abs_one, ENNReal.ofReal_one, one_mul,
    stdDensity_eq_of_sum_sq_eq (swirl_sum_sq hn x)]

private lemma swirl_not_affine {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (b : Fin n → ℝ),
      ∀ x : Fin n → ℝ, swirl hn x = A x + b := by
  rintro ⟨A, b, hAb⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have hzero : swirl hn 0 = 0 := by
    ext i
    dsimp only [swirl]
    split_ifs <;> simp
  have hb : b = 0 := by
    have h0 := hAb 0
    rw [hzero, map_zero, zero_add] at h0
    exact h0.symm
  have hlin : ∀ x : Fin n → ℝ, swirl hn x = A x := fun x => by
    rw [hAb x, hb, add_zero]
  let e0 : Fin n → ℝ := Pi.single i0 (1 : ℝ)
  let x1 : Fin n → ℝ := (Real.sqrt Real.pi) • e0
  let x2 : Fin n → ℝ := (Real.sqrt (2 * Real.pi)) • e0
  have hx1_i0 : x1 i0 = Real.sqrt Real.pi := by simp [x1, e0]
  have hx1_i1 : x1 i1 = 0 := by simp [x1, e0, h01.symm]
  have hx2_i0 : x2 i0 = Real.sqrt (2 * Real.pi) := by simp [x2, e0]
  have hx2_i1 : x2 i1 = 0 := by simp [x2, e0, h01.symm]
  have hr1 : (x1 i0) ^ 2 + (x1 i1) ^ 2 = Real.pi := by
    rw [hx1_i0, hx1_i1, zero_pow (by decide : 2 ≠ 0), add_zero, Real.sq_sqrt Real.pi_pos.le]
  have hr2 : (x2 i0) ^ 2 + (x2 i1) ^ 2 = 2 * Real.pi := by
    rw [hx2_i0, hx2_i1, zero_pow (by decide : 2 ≠ 0), add_zero,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]
  have hsw1 : swirl hn x1 i0 = -Real.sqrt Real.pi := by
    change Real.cos ((x1 i0) ^ 2 + (x1 i1) ^ 2) * x1 i0 -
      Real.sin ((x1 i0) ^ 2 + (x1 i1) ^ 2) * x1 i1 = -Real.sqrt Real.pi
    rw [hr1, hx1_i0, hx1_i1, Real.cos_pi, Real.sin_pi]
    ring
  have hsw2 : swirl hn x2 i0 = Real.sqrt (2 * Real.pi) := by
    change Real.cos ((x2 i0) ^ 2 + (x2 i1) ^ 2) * x2 i0 -
      Real.sin ((x2 i0) ^ 2 + (x2 i1) ^ 2) * x2 i1 = Real.sqrt (2 * Real.pi)
    rw [hr2, hx2_i0, hx2_i1, Real.cos_two_pi, Real.sin_two_pi]
    ring
  have hx2_eq : x2 = (Real.sqrt 2) • x1 := by
    ext i
    simp only [x2, x1, e0, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hsw2_neg : swirl hn x2 i0 = -Real.sqrt (2 * Real.pi) := by
    rw [hlin x2, hx2_eq, map_smul, ← hlin x1, Pi.smul_apply, smul_eq_mul, hsw1]
    rw [mul_neg, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  linarith

private lemma part2 :
    ∀ n : ℕ, 2 ≤ n →
      ∃ f : (Fin n → ℝ) → (Fin n → ℝ),
        ContDiff ℝ (⊤ : WithTop ℕ∞) f ∧
        (∃ g : (Fin n → ℝ) → (Fin n → ℝ),
          ContDiff ℝ (⊤ : WithTop ℕ∞) g ∧
          Function.LeftInverse g f ∧ Function.RightInverse g f) ∧
        f 0 = 0 ∧
        (∀ x : Fin n → ℝ, ∑ i : Fin n, (f x i) ^ 2 = ∑ i : Fin n, (x i) ^ 2) ∧
        Measure.map f (stdGaussian n) = stdGaussian n ∧
        ¬ ∃ (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (b : Fin n → ℝ),
          ∀ x : Fin n → ℝ, f x = A x + b := by
  intro n hn
  refine ⟨swirl hn, contDiff_swirl hn, ⟨swirlInv hn, contDiff_swirlInv hn,
    swirl_leftInv hn, swirl_rightInv hn⟩, ?_, swirl_sum_sq hn,
    map_swirl_stdGaussian hn, swirl_not_affine hn⟩
  ext i
  dsimp only [swirl]
  split_ifs <;> simp

end OMA.Mo420620C2

theorem OMA.solution : type_of% @OMA.S_mo_420620_c2.main :=
  ⟨OMA.Mo420620C2.part1, OMA.Mo420620C2.part2⟩
