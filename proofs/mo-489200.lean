import OMAStatements.S_mo_489200

namespace OMA.Mo489200

open Classical MeasureTheory Polynomial Set

lemma vol_prod_eq : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl

lemma integral_linear_shift (c m a b : ℝ) :
    ∫ x in a..b, (c + m * (x - a)) = c * (b - a) + (m / 2) * (b - a) ^ 2 := by
  have h1 : IntervalIntegrable (fun _ : ℝ => c) volume a b := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun x : ℝ => m * (x - a)) volume a b :=
    (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun x : ℝ => x) volume a b := continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h3 intervalIntegrable_const,
    integral_id, intervalIntegral.integral_const]
  simp only [smul_eq_mul]; ring

lemma integral_affine_sub (c m a b : ℝ) :
    ∫ x in a..b, (c - m * x) = (b - a) * c - m * ((b ^ 2 - a ^ 2) / 2) := by
  have h1 : IntervalIntegrable (fun _ : ℝ => c) volume a b := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun x : ℝ => m * x) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]

/-! ### Section 1: Centered coordinates, reflection matrix, and Fubini slice formula -/

noncomputable def coN (n : ℝ × ℝ) : ℝ :=
  (n.2 ^ 2 - n.1 ^ 2) / (n.1 ^ 2 + n.2 ^ 2)

noncomputable def siN (n : ℝ × ℝ) : ℝ :=
  2 * n.1 * n.2 / (n.1 ^ 2 + n.2 ^ 2)

noncomputable def coT (t : ℝ) : ℝ := (1 - t ^ 2) / (1 + t ^ 2)
noncomputable def siT (t : ℝ) : ℝ := 2 * t / (1 + t ^ 2)

lemma normal_sq_pos {n : ℝ × ℝ} (hn : n ≠ 0) : 0 < n.1 ^ 2 + n.2 ^ 2 := by
  have h1 : 0 ≤ n.1 ^ 2 := sq_nonneg n.1
  have h2 : 0 ≤ n.2 ^ 2 := sq_nonneg n.2
  rcases eq_or_ne n.1 0 with h1z | h1nz
  · have h2nz : n.2 ≠ 0 := by
      intro h2z
      apply hn
      exact Prod.ext h1z h2z
    have : 0 < n.2 ^ 2 := sq_pos_of_ne_zero h2nz
    linarith
  · have : 0 < n.1 ^ 2 := sq_pos_of_ne_zero h1nz
    linarith

lemma coN_sq_add_siN_sq {n : ℝ × ℝ} (hn : n ≠ 0) : coN n ^ 2 + siN n ^ 2 = 1 := by
  have hpos : n.1 ^ 2 + n.2 ^ 2 ≠ 0 := ne_of_gt (normal_sq_pos hn)
  unfold coN siN
  field_simp [hpos]
  ring

lemma coN_scale {n : ℝ × ℝ} (hn : n ≠ 0) {r : ℝ} (hr : r ≠ 0) :
    coN (r * n.1, r * n.2) = coN n := by
  have hpos : n.1 ^ 2 + n.2 ^ 2 ≠ 0 := ne_of_gt (normal_sq_pos hn)
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hpos' : (r * n.1) ^ 2 + (r * n.2) ^ 2 ≠ 0 := by
    have : (r * n.1) ^ 2 + (r * n.2) ^ 2 = r ^ 2 * (n.1 ^ 2 + n.2 ^ 2) := by ring
    rw [this]
    exact mul_ne_zero hr2 hpos
  unfold coN
  field_simp [hpos, hpos']

lemma siN_scale {n : ℝ × ℝ} (hn : n ≠ 0) {r : ℝ} (hr : r ≠ 0) :
    siN (r * n.1, r * n.2) = siN n := by
  have hpos : n.1 ^ 2 + n.2 ^ 2 ≠ 0 := ne_of_gt (normal_sq_pos hn)
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hpos' : (r * n.1) ^ 2 + (r * n.2) ^ 2 ≠ 0 := by
    have : (r * n.1) ^ 2 + (r * n.2) ^ 2 = r ^ 2 * (n.1 ^ 2 + n.2 ^ 2) := by ring
    rw [this]
    exact mul_ne_zero hr2 hpos
  unfold siN
  field_simp [hpos, hpos']

lemma coN_pair_one (t : ℝ) : coN (t, 1) = coT t := by
  unfold coN coT
  have h : t ^ 2 + 1 ^ 2 = 1 + t ^ 2 := by ring
  rw [h]; ring

lemma siN_pair_one (t : ℝ) : siN (t, 1) = siT t := by
  unfold siN siT
  have h : t ^ 2 + 1 ^ 2 = 1 + t ^ 2 := by ring
  rw [h]; ring

lemma coT_sq_add_siT_sq (t : ℝ) : coT t ^ 2 + siT t ^ 2 = 1 := by
  rw [← coN_pair_one, ← siN_pair_one]
  exact coN_sq_add_siN_sq (by intro h; have := congrArg Prod.snd h; norm_num at this)

lemma coN_div_snd {n : ℝ × ℝ} (hn2 : n.2 ≠ 0) : coN n = coT (n.1 / n.2) := by
  have hn : n ≠ 0 := by intro h; exact hn2 (by rw [h]; rfl)
  rw [← coN_pair_one]
  have h1 : (n.1 / n.2, (1 : ℝ)) = (n.2⁻¹ * n.1, n.2⁻¹ * n.2) := by
    ext <;> simp [div_eq_inv_mul, hn2]
  rw [h1]
  exact (coN_scale hn (inv_ne_zero hn2)).symm

lemma siN_div_snd {n : ℝ × ℝ} (hn2 : n.2 ≠ 0) : siN n = siT (n.1 / n.2) := by
  have hn : n ≠ 0 := by intro h; exact hn2 (by rw [h]; rfl)
  rw [← siN_pair_one]
  have h1 : (n.1 / n.2, (1 : ℝ)) = (n.2⁻¹ * n.1, n.2⁻¹ * n.2) := by
    ext <;> simp [div_eq_inv_mul, hn2]
  rw [h1]
  exact (siN_scale hn (inv_ne_zero hn2)).symm

def centeredSet (a b c0 d0 co si : ℝ) : Set (ℝ × ℝ) :=
  {p | -a ≤ p.1 ∧ p.1 ≤ b ∧ -c0 ≤ p.2 ∧ p.2 ≤ d0 ∧
       -a ≤ co * p.1 - si * p.2 ∧ co * p.1 - si * p.2 ≤ b ∧
       -c0 ≤ -si * p.1 - co * p.2 ∧ -si * p.1 - co * p.2 ≤ d0}

lemma measurableSet_centeredSet (a b c0 d0 co si : ℝ) :
    MeasurableSet (centeredSet a b c0 d0 co si) := by
  unfold centeredSet
  have h1 : MeasurableSet {p : ℝ × ℝ | -a ≤ p.1} :=
    measurableSet_le measurable_const measurable_fst
  have h2 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ b} :=
    measurableSet_le measurable_fst measurable_const
  have h3 : MeasurableSet {p : ℝ × ℝ | -c0 ≤ p.2} :=
    measurableSet_le measurable_const measurable_snd
  have h4 : MeasurableSet {p : ℝ × ℝ | p.2 ≤ d0} :=
    measurableSet_le measurable_snd measurable_const
  have hf1 : Measurable (fun p : ℝ × ℝ => co * p.1 - si * p.2) :=
    (measurable_const.mul measurable_fst).sub (measurable_const.mul measurable_snd)
  have hf2 : Measurable (fun p : ℝ × ℝ => -si * p.1 - co * p.2) :=
    (measurable_const.mul measurable_fst).sub (measurable_const.mul measurable_snd)
  have h5 : MeasurableSet {p : ℝ × ℝ | -a ≤ co * p.1 - si * p.2} :=
    measurableSet_le measurable_const hf1
  have h6 : MeasurableSet {p : ℝ × ℝ | co * p.1 - si * p.2 ≤ b} :=
    measurableSet_le hf1 measurable_const
  have h7 : MeasurableSet {p : ℝ × ℝ | -c0 ≤ -si * p.1 - co * p.2} :=
    measurableSet_le measurable_const hf2
  have h8 : MeasurableSet {p : ℝ × ℝ | -si * p.1 - co * p.2 ≤ d0} :=
    measurableSet_le hf2 measurable_const
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter h8))))))

lemma reflected_add_shift (px py : ℚ) {n : ℝ × ℝ} (hn : n ≠ 0) (x y : ℝ) :
    OMA.S_mo_489200.reflected px py n (x + (px : ℝ), y + (py : ℝ)) =
      ((px : ℝ) + (coN n * x - siN n * y), (py : ℝ) + (-siN n * x - coN n * y)) := by
  have hpos : n.1 ^ 2 + n.2 ^ 2 ≠ 0 := ne_of_gt (normal_sq_pos hn)
  unfold OMA.S_mo_489200.reflected coN siN
  ext <;> dsimp only <;> field_simp [hpos] <;> ring

lemma overlap_eq_centered (W H px py : ℚ) {n : ℝ × ℝ} (hn : n ≠ 0) :
    OMA.S_mo_489200.overlap W H px py n =
      (volume (centeredSet (px : ℝ) ((W : ℝ) - (px : ℝ)) (py : ℝ) ((H : ℝ) - (py : ℝ))
        (coN n) (siN n))).toReal / 2 := by
  unfold OMA.S_mo_489200.overlap
  dsimp only
  congr 1
  congr 1
  have htr : volume ((fun p : ℝ × ℝ => p + ((px : ℝ), (py : ℝ))) ⁻¹'
      (OMA.S_mo_489200.sheet W H ∩
        OMA.S_mo_489200.reflected px py n ⁻¹' OMA.S_mo_489200.sheet W H)) =
      volume (OMA.S_mo_489200.sheet W H ∩
        OMA.S_mo_489200.reflected px py n ⁻¹' OMA.S_mo_489200.sheet W H) :=
    measure_preimage_add_right volume ((px : ℝ), (py : ℝ)) _
  rw [← htr]
  congr 1
  ext ⟨x, y⟩
  simp only [Set.mem_preimage, Set.mem_inter_iff, OMA.S_mo_489200.sheet, Set.mem_Icc,
    Prod.le_def, Prod.mk_add_mk, centeredSet, Set.mem_setOf_eq]
  rw [reflected_add_shift px py hn x y]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨⟨h5, h6⟩, ⟨h7, h8⟩⟩⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith,
           by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
           ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

lemma overlap_eq_of_co_si (W H px py : ℚ) {n1 n2 : ℝ × ℝ} (hn1 : n1 ≠ 0) (hn2 : n2 ≠ 0)
    (hco : coN n1 = coN n2) (hsi : siN n1 = siN n2) :
    OMA.S_mo_489200.overlap W H px py n1 = OMA.S_mo_489200.overlap W H px py n2 := by
  rw [overlap_eq_centered W H px py hn1, overlap_eq_centered W H px py hn2, hco, hsi]

lemma overlap_scale (W H px py : ℚ) {n : ℝ × ℝ} (hn : n ≠ 0) {r : ℝ} (hr : r ≠ 0) :
    OMA.S_mo_489200.overlap W H px py (r * n.1, r * n.2) =
      OMA.S_mo_489200.overlap W H px py n := by
  have hn' : (r * n.1, r * n.2) ≠ 0 := by
    intro h
    apply hn
    ext
    · exact (mul_eq_zero.mp (congrArg Prod.fst h)).resolve_left hr
    · exact (mul_eq_zero.mp (congrArg Prod.snd h)).resolve_left hr
  exact overlap_eq_of_co_si W H px py hn' hn (coN_scale hn hr) (siN_scale hn hr)

/-! ### Section 2: 1D Fubini slice formula when `co ≠ 0` and `si ≠ 0` -/

noncomputable def sliceL1 (a b co si y : ℝ) : ℝ :=
  if 0 < co then (si * y - a) / co else (si * y + b) / co

noncomputable def sliceU1 (a b co si y : ℝ) : ℝ :=
  if 0 < co then (si * y + b) / co else (si * y - a) / co

noncomputable def sliceL2 (c0 d0 co si y : ℝ) : ℝ :=
  if 0 < si then (-co * y - d0) / si else (-co * y + c0) / si

noncomputable def sliceU2 (c0 d0 co si y : ℝ) : ℝ :=
  if 0 < si then (-co * y + c0) / si else (-co * y - d0) / si

noncomputable def sliceL (a b c0 d0 co si y : ℝ) : ℝ :=
  max (-a) (max (sliceL1 a b co si y) (sliceL2 c0 d0 co si y))

noncomputable def sliceU (a b c0 d0 co si y : ℝ) : ℝ :=
  min b (min (sliceU1 a b co si y) (sliceU2 c0 d0 co si y))

noncomputable def sliceLen (a b c0 d0 co si y : ℝ) : ℝ :=
  max 0 (sliceU a b c0 d0 co si y - sliceL a b c0 d0 co si y)

lemma mem_centeredSet_iff_slice {a b c0 d0 co si x y : ℝ} (hco : co ≠ 0) (hsi : si ≠ 0) :
    (x, y) ∈ centeredSet a b c0 d0 co si ↔
      y ∈ Set.Icc (-c0) d0 ∧ x ∈ Set.Icc (sliceL a b c0 d0 co si y) (sliceU a b c0 d0 co si y) := by
  simp only [centeredSet, Set.mem_setOf_eq, Set.mem_Icc, sliceL, sliceU, le_min_iff, max_le_iff]
  have h1 : (-a ≤ co * x - si * y ∧ co * x - si * y ≤ b) ↔
      (sliceL1 a b co si y ≤ x ∧ x ≤ sliceU1 a b co si y) := by
    unfold sliceL1 sliceU1
    rcases lt_or_gt_of_ne hco with hneg | hpos
    · have hnot : ¬ (0 < co) := not_lt.mpr (le_of_lt hneg)
      rw [if_neg hnot, if_neg hnot, div_le_iff_of_neg hneg, le_div_iff_of_neg hneg]
      constructor <;> intro ⟨ha, hb⟩ <;> constructor <;> linarith
    · rw [if_pos hpos, if_pos hpos, div_le_iff₀ hpos, le_div_iff₀ hpos]
      constructor <;> intro ⟨ha, hb⟩ <;> constructor <;> linarith
  have h2 : (-c0 ≤ -si * x - co * y ∧ -si * x - co * y ≤ d0) ↔
      (sliceL2 c0 d0 co si y ≤ x ∧ x ≤ sliceU2 c0 d0 co si y) := by
    unfold sliceL2 sliceU2
    rcases lt_or_gt_of_ne hsi with hneg | hpos
    · have hnot : ¬ (0 < si) := not_lt.mpr (le_of_lt hneg)
      rw [if_neg hnot, if_neg hnot, div_le_iff_of_neg hneg, le_div_iff_of_neg hneg]
      constructor <;> intro ⟨ha, hb⟩ <;> constructor <;> linarith
    · rw [if_pos hpos, if_pos hpos, div_le_iff₀ hpos, le_div_iff₀ hpos]
      constructor <;> intro ⟨ha, hb⟩ <;> constructor <;> linarith
  tauto

lemma continuous_sliceLen (a b c0 d0 co si : ℝ) :
    Continuous (sliceLen a b c0 d0 co si) := by
  unfold sliceLen sliceU sliceL sliceL1 sliceU1 sliceL2 sliceU2
  have hc1 : Continuous (fun y : ℝ => (si * y - a) / co) := by fun_prop
  have hc2 : Continuous (fun y : ℝ => (si * y + b) / co) := by fun_prop
  have hc3 : Continuous (fun y : ℝ => (-co * y - d0) / si) := by fun_prop
  have hc4 : Continuous (fun y : ℝ => (-co * y + c0) / si) := by fun_prop
  split_ifs <;> fun_prop

lemma volume_centeredSet_eq_intervalIntegral {a b c0 d0 co si : ℝ}
    (hcd : -c0 ≤ d0) (hco : co ≠ 0) (hsi : si ≠ 0) :
    (volume (centeredSet a b c0 d0 co si)).toReal =
      ∫ y in (-c0)..d0, sliceLen a b c0 d0 co si y := by
  have hmeas : MeasurableSet (centeredSet a b c0 d0 co si) :=
    measurableSet_centeredSet a b c0 d0 co si
  have hvol : volume (centeredSet a b c0 d0 co si) =
      ∫⁻ y in Set.Icc (-c0) d0, ENNReal.ofReal (sliceLen a b c0 d0 co si y) := by
    rw [vol_prod_eq, MeasureTheory.Measure.prod_apply_symm hmeas]
    rw [← MeasureTheory.lintegral_indicator measurableSet_Icc]
    congr 1
    ext y
    by_cases hy : y ∈ Set.Icc (-c0) d0
    · rw [Set.indicator_of_mem hy]
      have hpre : (fun x => (x, y)) ⁻¹' centeredSet a b c0 d0 co si =
          Set.Icc (sliceL a b c0 d0 co si y) (sliceU a b c0 d0 co si y) := by
        ext x
        simp [mem_centeredSet_iff_slice hco hsi, hy]
      rw [hpre, Real.volume_Icc]
      unfold sliceLen
      by_cases hlu : sliceU a b c0 d0 co si y - sliceL a b c0 d0 co si y ≤ 0
      · rw [max_eq_left hlu, ENNReal.ofReal_eq_zero.mpr hlu, ENNReal.ofReal_zero]
      · push_neg at hlu
        rw [max_eq_right (le_of_lt hlu)]
    · rw [Set.indicator_of_notMem hy]
      have hpre : (fun x => (x, y)) ⁻¹' centeredSet a b c0 d0 co si = ∅ := by
        ext x
        simp [mem_centeredSet_iff_slice hco hsi, hy]
      rw [hpre, measure_empty]
  have hcont : Continuous (sliceLen a b c0 d0 co si) := continuous_sliceLen a b c0 d0 co si
  have hint : IntegrableOn (sliceLen a b c0 d0 co si) (Set.Icc (-c0) d0) volume :=
    hcont.continuousOn.integrableOn_Icc
  have hnn : ∀ᵐ y ∂(volume.restrict (Set.Icc (-c0) d0)), 0 ≤ sliceLen a b c0 d0 co si y :=
    Filter.Eventually.of_forall (fun y => le_max_left 0 _)
  rw [hvol, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn]
  have hint_nn : 0 ≤ ∫ y in Set.Icc (-c0) d0, sliceLen a b c0 d0 co si y :=
    MeasureTheory.setIntegral_nonneg measurableSet_Icc (fun y _ => le_max_left 0 _)
  rw [ENNReal.toReal_ofReal hint_nn]
  rw [intervalIntegral.integral_of_le hcd, MeasureTheory.integral_Icc_eq_integral_Ioc]

/-! ### Section 3: Axis-aligned rational cases and subfield degree lemmas -/

lemma rat_algebraic_deg_le_six (q : ℚ) :
    IsAlgebraic ℚ (q : ℝ) ∧ (minpoly ℚ (q : ℝ)).natDegree ≤ 6 := by
  have halg : IsAlgebraic ℚ (q : ℝ) := isAlgebraic_algebraMap q
  refine ⟨halg, ?_⟩
  have hmin : minpoly ℚ (algebraMap ℚ ℝ q) = X - C q := minpoly.eq_X_sub_C ℝ q
  change (minpoly ℚ (algebraMap ℚ ℝ q)).natDegree ≤ 6
  rw [hmin]
  have hdeg : (X - C q : ℚ[X]).natDegree = 1 := Polynomial.natDegree_X_sub_C q
  omega

lemma volume_prod_Icc_rat (x1 x2 y1 y2 : ℚ) :
    (volume (Set.Icc (x1 : ℝ) (x2 : ℝ) ×ˢ Set.Icc (y1 : ℝ) (y2 : ℝ))).toReal / 2 =
      ((max 0 (x2 - x1) * max 0 (y2 - y1) / 2 : ℚ) : ℝ) := by
  rw [vol_prod_eq, MeasureTheory.Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul]
  have hx : (ENNReal.ofReal ((x2 : ℝ) - (x1 : ℝ))).toReal = ((max 0 (x2 - x1) : ℚ) : ℝ) := by
    by_cases h : x2 - x1 ≤ 0
    · rw [ENNReal.ofReal_eq_zero.mpr (by exact_mod_cast h), ENNReal.toReal_zero]
      have : max (0 : ℚ) (x2 - x1) = 0 := max_eq_left h
      rw [this]; norm_num
    · push_neg at h
      have h' : (0 : ℝ) ≤ (x2 : ℝ) - (x1 : ℝ) := by exact_mod_cast le_of_lt h
      rw [ENNReal.toReal_ofReal h']
      have : max (0 : ℚ) (x2 - x1) = x2 - x1 := max_eq_right (le_of_lt h)
      rw [this]; push_cast; rfl
  have hy : (ENNReal.ofReal ((y2 : ℝ) - (y1 : ℝ))).toReal = ((max 0 (y2 - y1) : ℚ) : ℝ) := by
    by_cases h : y2 - y1 ≤ 0
    · rw [ENNReal.ofReal_eq_zero.mpr (by exact_mod_cast h), ENNReal.toReal_zero]
      have : max (0 : ℚ) (y2 - y1) = 0 := max_eq_left h
      rw [this]; norm_num
    · push_neg at h
      have h' : (0 : ℝ) ≤ (y2 : ℝ) - (y1 : ℝ) := by exact_mod_cast le_of_lt h
      rw [ENNReal.toReal_ofReal h']
      have : max (0 : ℚ) (y2 - y1) = y2 - y1 := max_eq_right (le_of_lt h)
      rw [this]; push_cast; rfl
  rw [hx, hy]
  push_cast
  ring

lemma axis_case_rat (W H px py : ℚ) {n : ℝ × ℝ} (hn : n ≠ 0)
    (hdeg : coN n = 0 ∨ siN n = 0) :
    ∃ q : ℚ, OMA.S_mo_489200.overlap W H px py n = (q : ℝ) := by
  rw [overlap_eq_centered W H px py hn]
  set a : ℚ := px
  set b : ℚ := W - px
  set c0 : ℚ := py
  set d0 : ℚ := H - py
  have hab : (W : ℝ) - (px : ℝ) = (b : ℝ) := by simp [b]
  have hcd : (H : ℝ) - (py : ℝ) = (d0 : ℝ) := by simp [d0]
  rw [hab, hcd]
  have hsq : coN n ^ 2 + siN n ^ 2 = 1 := coN_sq_add_siN_sq hn
  rcases hdeg with hco | hsi
  · rw [hco] at hsq
    have hsi1 : siN n = 1 ∨ siN n = -1 := sq_eq_one_iff.mp (by linarith)
    rcases hsi1 with hsi | hsi
    · refine ⟨max 0 (min b c0 - max (-a) (-d0)) * max 0 (min d0 a - max (-c0) (-b)) / 2, ?_⟩
      rw [← volume_prod_Icc_rat]
      congr 3; ext ⟨x, y⟩
      simp only [centeredSet, hco, hsi, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Icc,
        Rat.cast_max, Rat.cast_min, Rat.cast_neg, max_le_iff, le_min_iff]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
        exact ⟨⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩, ⟨⟨h3, by linarith⟩, ⟨h4, by linarith⟩⟩⟩
      · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨⟨h5, h6⟩, ⟨h7, h8⟩⟩⟩
        exact ⟨h1, h3, h5, h7, by linarith, by linarith, by linarith, by linarith⟩
    · refine ⟨max 0 (min b d0 - max (-a) (-c0)) * max 0 (min d0 b - max (-c0) (-a)) / 2, ?_⟩
      rw [← volume_prod_Icc_rat]
      congr 3; ext ⟨x, y⟩
      simp only [centeredSet, hco, hsi, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Icc,
        Rat.cast_max, Rat.cast_min, Rat.cast_neg, max_le_iff, le_min_iff]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
        exact ⟨⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩, ⟨⟨h3, by linarith⟩, ⟨h4, by linarith⟩⟩⟩
      · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨⟨h5, h6⟩, ⟨h7, h8⟩⟩⟩
        exact ⟨h1, h3, h5, h7, by linarith, by linarith, by linarith, by linarith⟩
  · rw [hsi] at hsq
    have hco1 : coN n = 1 ∨ coN n = -1 := sq_eq_one_iff.mp (by linarith)
    rcases hco1 with hco | hco
    · refine ⟨max 0 (b - (-a)) * max 0 (min d0 c0 - max (-c0) (-d0)) / 2, ?_⟩
      rw [← volume_prod_Icc_rat]
      congr 3; ext ⟨x, y⟩
      simp only [centeredSet, hco, hsi, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Icc,
        Rat.cast_max, Rat.cast_min, Rat.cast_neg, max_le_iff, le_min_iff]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
        exact ⟨⟨h1, h2⟩, ⟨⟨h3, by linarith⟩, ⟨h4, by linarith⟩⟩⟩
      · rintro ⟨⟨h1, h2⟩, ⟨⟨h3, h4⟩, ⟨h5, h6⟩⟩⟩
        exact ⟨h1, h2, h3, h5, by linarith, by linarith, by linarith, by linarith⟩
    · refine ⟨max 0 (min b a - max (-a) (-b)) * max 0 (d0 - (-c0)) / 2, ?_⟩
      rw [← volume_prod_Icc_rat]
      congr 3; ext ⟨x, y⟩
      simp only [centeredSet, hco, hsi, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Icc,
        Rat.cast_max, Rat.cast_min, Rat.cast_neg, max_le_iff, le_min_iff]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
        exact ⟨⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩, ⟨h3, h4⟩⟩
      · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨h5, h6⟩⟩
        exact ⟨h1, h3, h5, h6, by linarith, by linarith, by linarith, by linarith⟩

lemma subfield_deg_le {t v : ℝ} {Q : ℚ[X]} {d : ℕ}
    (hQ : Q ≠ 0) (hQt : Polynomial.aeval t Q = 0) (hQdeg : Q.natDegree ≤ d)
    (hv : v ∈ IntermediateField.adjoin ℚ ({t} : Set ℝ)) :
    IsAlgebraic ℚ v ∧ (minpoly ℚ v).natDegree ≤ d := by
  have ht_alg : IsAlgebraic ℚ t := ⟨Q, hQ, hQt⟩
  have ht_int : IsIntegral ℚ t := ht_alg.isIntegral
  have hfin : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({t} : Set ℝ)) :=
    IntermediateField.adjoin.finiteDimensional ht_int
  haveI : Algebra.IsIntegral ℚ (IntermediateField.adjoin ℚ ({t} : Set ℝ)) :=
    Algebra.IsIntegral.of_finite ℚ _
  have hv_int : IsIntegral ℚ v :=
    (Algebra.IsIntegral.isIntegral (R := ℚ) (⟨v, hv⟩ : IntermediateField.adjoin ℚ ({t} : Set ℝ))).map
      (IntermediateField.val _)
  have hv_alg : IsAlgebraic ℚ v := hv_int.isAlgebraic
  refine ⟨hv_alg, ?_⟩
  have hle_sub : IntermediateField.adjoin ℚ ({v} : Set ℝ) ≤
      IntermediateField.adjoin ℚ ({t} : Set ℝ) := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rwa [hx]
  have hle_rank : Module.finrank ℚ (IntermediateField.adjoin ℚ ({v} : Set ℝ)) ≤
      Module.finrank ℚ (IntermediateField.adjoin ℚ ({t} : Set ℝ)) :=
    Submodule.finrank_mono (show (IntermediateField.adjoin ℚ ({v} : Set ℝ)).toSubmodule ≤
      (IntermediateField.adjoin ℚ ({t} : Set ℝ)).toSubmodule from hle_sub)
  rw [IntermediateField.adjoin.finrank hv_int, IntermediateField.adjoin.finrank ht_int] at hle_rank
  have ht_deg : (minpoly ℚ t).natDegree ≤ Q.natDegree :=
    Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ t hQt) hQ
  omega

/-! ### Section 4: Piecewise-affine 1D slope-jump integral identity -/

lemma piecewise_affine_integrable (g : ℝ → ℝ) (z m : ℕ → ℝ) :
    ∀ n : ℕ,
      (∀ k < n, ∀ y ∈ Set.Icc (z k) (z (k + 1)), g y = g (z k) + m k * (y - z k)) →
      (∀ k < n, z k ≤ z (k + 1)) →
      IntervalIntegrable g volume (z 0) (z n) := by
  intro n
  induction n with
  | zero => intro _ _; exact IntervalIntegrable.refl
  | succ k ihk =>
    intro haff hz
    have hk : z k ≤ z (k + 1) := hz k (Nat.lt_succ_self k)
    have hcont : ContinuousOn g (Set.uIcc (z k) (z (k + 1))) := by
      rw [Set.uIcc_of_le hk]
      exact ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn).congr
        (haff k (Nat.lt_succ_self k))
    exact (ihk (fun j hj => haff j (Nat.lt_succ_of_lt hj))
      (fun j hj => hz j (Nat.lt_succ_of_lt hj))).trans hcont.intervalIntegrable

lemma piecewise_affine_eval_and_integral
    (g : ℝ → ℝ) (z : ℕ → ℝ) (m : ℕ → ℝ) (n : ℕ)
    (haff : ∀ k < n, ∀ y ∈ Set.Icc (z k) (z (k + 1)), g y = g (z k) + m k * (y - z k))
    (hz : ∀ k < n, z k ≤ z (k + 1)) :
    (g (z n) = g (z 0) + (if n = 0 then 0 else m 0 * (z n - z 0)) +
      ∑ k ∈ Finset.Ico 1 n, (m k - m (k - 1)) * (z n - z k)) ∧
    (∫ y in z 0..z n, g y =
      g (z 0) * (z n - z 0) + (if n = 0 then 0 else (m 0 / 2) * (z n - z 0) ^ 2) +
      ∑ k ∈ Finset.Ico 1 n, ((m k - m (k - 1)) / 2) * (z n - z k) ^ 2) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have haff' : ∀ k < n, ∀ y ∈ Set.Icc (z k) (z (k + 1)), g y = g (z k) + m k * (y - z k) :=
      fun k hk => haff k (Nat.lt_succ_of_lt hk)
    have hz' : ∀ k < n, z k ≤ z (k + 1) := fun k hk => hz k (Nat.lt_succ_of_lt hk)
    rcases ih haff' hz' with ⟨ih_val, ih_int⟩
    have hzn : z n ≤ z (n + 1) := hz n (Nat.lt_succ_self n)
    have hg_step : ∀ y ∈ Set.Icc (z n) (z (n + 1)), g y = g (z n) + m n * (y - z n) :=
      haff n (Nat.lt_succ_self n)
    have hg_end : g (z (n + 1)) = g (z n) + m n * (z (n + 1) - z n) :=
      hg_step (z (n + 1)) ⟨hzn, le_rfl⟩
    have hint_step : ∫ y in z n..z (n + 1), g y =
        g (z n) * (z (n + 1) - z n) + (m n / 2) * (z (n + 1) - z n) ^ 2 := by
      have heq : Set.EqOn g (fun y => g (z n) + m n * (y - z n)) (Set.uIcc (z n) (z (n + 1))) := by
        intro y hy
        rw [Set.uIcc_of_le hzn] at hy
        exact hg_step y hy
      rw [intervalIntegral.integral_congr heq]
      exact integral_linear_shift (g (z n)) (m n) (z n) (z (n + 1))
    have hint_prev : IntervalIntegrable g volume (z 0) (z n) :=
      piecewise_affine_integrable g z m n haff' hz'
    have hint_cur : IntervalIntegrable g volume (z n) (z (n + 1)) := by
      have hcont : ContinuousOn g (Set.uIcc (z n) (z (n + 1))) := by
        rw [Set.uIcc_of_le hzn]
        exact ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn).congr
          hg_step
      exact hcont.intervalIntegrable
    have hint_split : ∫ y in z 0..z (n + 1), g y =
        (∫ y in z 0..z n, g y) + ∫ y in z n..z (n + 1), g y :=
      (intervalIntegral.integral_add_adjacent_intervals hint_prev hint_cur).symm
    cases n with
    | zero =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Finset.Ico_self, Finset.sum_empty, add_zero] at *
      constructor
      · rw [hg_end]
      · rw [hint_split, intervalIntegral.integral_same, zero_add, hint_step]
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at ih_val ih_int ⊢
      have htele : m (n + 1) = m 0 + ∑ k ∈ Finset.Ico 1 (n + 1), (m k - m (k - 1)) +
          (m (n + 1) - m n) := by
        have hsum : ∑ k ∈ Finset.Ico 1 (n + 1), (m k - m (k - 1)) = m n - m 0 := by
          clear ih_val ih_int hg_step hg_end hint_step hint_split hint_prev hint_cur haff haff' hz hz' hzn ih
          induction n with
          | zero => simp
          | succ k ihk =>
            rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1), ihk]
            simp only [Nat.add_sub_cancel]
            ring
        rw [hsum]; ring
      have hIco : Finset.Ico 1 (n + 1 + 1) = insert (n + 1) (Finset.Ico 1 (n + 1)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem : n + 1 ∉ Finset.Ico 1 (n + 1) := by simp
      constructor
      · rw [hg_end, ih_val, hIco, Finset.sum_insert hnotmem]
        have hm_split : m (n + 1) * (z (n + 1 + 1) - z (n + 1)) =
            m 0 * (z (n + 1 + 1) - z (n + 1)) +
            (∑ k ∈ Finset.Ico 1 (n + 1), (m k - m (k - 1)) * (z (n + 1 + 1) - z (n + 1))) +
            (m (n + 1) - m n) * (z (n + 1 + 1) - z (n + 1)) := by
          conv_lhs => rw [htele]
          rw [add_mul, add_mul, Finset.sum_mul]
        rw [hm_split]
        have hcomb : (∑ k ∈ Finset.Ico 1 (n + 1), (m k - m (k - 1)) * (z (n + 1) - z k)) +
            (∑ k ∈ Finset.Ico 1 (n + 1), (m k - m (k - 1)) * (z (n + 1 + 1) - z (n + 1))) =
            ∑ k ∈ Finset.Ico 1 (n + 1), (m k - m (k - 1)) * (z (n + 1 + 1) - z k) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k _; ring
        simp only [Nat.add_sub_cancel]
        linarith
      · rw [hint_split, ih_int, hint_step, ih_val, hIco, Finset.sum_insert hnotmem]
        have hm_split2 : (m (n + 1) / 2) * (z (n + 1 + 1) - z (n + 1)) ^ 2 =
            (m 0 / 2) * (z (n + 1 + 1) - z (n + 1)) ^ 2 +
            (∑ k ∈ Finset.Ico 1 (n + 1), ((m k - m (k - 1)) / 2) * (z (n + 1 + 1) - z (n + 1)) ^ 2) +
            ((m (n + 1) - m n) / 2) * (z (n + 1 + 1) - z (n + 1)) ^ 2 := by
          conv_lhs => rw [htele]
          rw [add_div, add_div, Finset.sum_div, add_mul, add_mul, Finset.sum_mul]
        rw [hm_split2]
        have hmul_sum : (∑ k ∈ Finset.Ico 1 (n + 1), (m k - m (k - 1)) * (z (n + 1) - z k)) *
            (z (n + 1 + 1) - z (n + 1)) =
            ∑ k ∈ Finset.Ico 1 (n + 1),
              (m k - m (k - 1)) * (z (n + 1) - z k) * (z (n + 1 + 1) - z (n + 1)) := by
          rw [Finset.sum_mul]
        have hcomb2 :
            (∑ k ∈ Finset.Ico 1 (n + 1), ((m k - m (k - 1)) / 2) * (z (n + 1) - z k) ^ 2) +
            (∑ k ∈ Finset.Ico 1 (n + 1), (m k - m (k - 1)) * (z (n + 1) - z k) * (z (n + 1 + 1) - z (n + 1))) +
            (∑ k ∈ Finset.Ico 1 (n + 1), ((m k - m (k - 1)) / 2) * (z (n + 1 + 1) - z (n + 1)) ^ 2) =
            ∑ k ∈ Finset.Ico 1 (n + 1), ((m k - m (k - 1)) / 2) * (z (n + 1 + 1) - z k) ^ 2 := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k _; ring
        simp only [Nat.add_sub_cancel]
        have hlin : (g (z 0) + m 0 * (z (n + 1) - z 0) +
            ∑ k ∈ Finset.Ico 1 (n + 1), (m k - m (k - 1)) * (z (n + 1) - z k)) *
            (z (n + 1 + 1) - z (n + 1)) =
            g (z 0) * (z (n + 1 + 1) - z (n + 1)) +
            m 0 * (z (n + 1) - z 0) * (z (n + 1 + 1) - z (n + 1)) +
            ∑ k ∈ Finset.Ico 1 (n + 1),
              (m k - m (k - 1)) * (z (n + 1) - z k) * (z (n + 1 + 1) - z (n + 1)) := by
          rw [add_mul, add_mul, hmul_sum]
        rw [hlin]
        have hmain : g (z 0) * (z (n + 1) - z 0) + g (z 0) * (z (n + 1 + 1) - z (n + 1)) =
            g (z 0) * (z (n + 1 + 1) - z 0) := by ring
        have hquad : (m 0 / 2) * (z (n + 1) - z 0) ^ 2 +
            m 0 * (z (n + 1) - z 0) * (z (n + 1 + 1) - z (n + 1)) +
            (m 0 / 2) * (z (n + 1 + 1) - z (n + 1)) ^ 2 =
            (m 0 / 2) * (z (n + 1 + 1) - z 0) ^ 2 := by ring
        linarith

/-! ### Section 5: The 6 lines, 14 breakpoints, pairwise distinctness, and Part 1 -/

noncomputable def lineVal (a b c0 d0 t y : ℝ) : Fin 6 → ℝ
  | ⟨0, _⟩ => -a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => (siT t * y - a) / coT t
  | ⟨3, _⟩ => (siT t * y + b) / coT t
  | ⟨4, _⟩ => (-coT t * y - d0) / siT t
  | ⟨5, _⟩ => (-coT t * y + c0) / siT t

noncomputable def lineSlope (t : ℝ) : Fin 6 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => siT t / coT t
  | ⟨3, _⟩ => siT t / coT t
  | ⟨4, _⟩ => -coT t / siT t
  | ⟨5, _⟩ => -coT t / siT t

lemma lineVal_affine (a b c0 d0 t y y0 : ℝ) (i : Fin 6) :
    lineVal a b c0 d0 t y i = lineVal a b c0 d0 t y0 i + lineSlope t i * (y - y0) := by
  fin_cases i <;> simp [lineVal, lineSlope] <;> ring

noncomputable def bpNum (a b c0 d0 : ℚ) : Fin 14 → ℚ[X]
  | ⟨0, _⟩  => C (-c0)
  | ⟨1, _⟩  => C d0
  | ⟨2, _⟩  => C (-a) * (1 - X ^ 2) - C (-a) * (1 + X ^ 2)
  | ⟨3, _⟩  => C (-a) * (1 - X ^ 2) - C b * (1 + X ^ 2)
  | ⟨4, _⟩  => C b * (1 - X ^ 2) - C (-a) * (1 + X ^ 2)
  | ⟨5, _⟩  => C b * (1 - X ^ 2) - C b * (1 + X ^ 2)
  | ⟨6, _⟩  => -(C (-a) * (2 * X) + C d0 * (1 + X ^ 2))
  | ⟨7, _⟩  => -(C (-a) * (2 * X) + C (-c0) * (1 + X ^ 2))
  | ⟨8, _⟩  => -(C b * (2 * X) + C d0 * (1 + X ^ 2))
  | ⟨9, _⟩  => -(C b * (2 * X) + C (-c0) * (1 + X ^ 2))
  | ⟨10, _⟩ => -(C (-a) * (2 * X) + C d0 * (1 - X ^ 2))
  | ⟨11, _⟩ => -(C (-a) * (2 * X) + C (-c0) * (1 - X ^ 2))
  | ⟨12, _⟩ => -(C b * (2 * X) + C d0 * (1 - X ^ 2))
  | ⟨13, _⟩ => -(C b * (2 * X) + C (-c0) * (1 - X ^ 2))

noncomputable def bpDen : Fin 14 → ℚ[X]
  | ⟨0, _⟩  => 1
  | ⟨1, _⟩  => 1
  | ⟨2, _⟩  => 2 * X
  | ⟨3, _⟩  => 2 * X
  | ⟨4, _⟩  => 2 * X
  | ⟨5, _⟩  => 2 * X
  | ⟨6, _⟩  => 1 - X ^ 2
  | ⟨7, _⟩  => 1 - X ^ 2
  | ⟨8, _⟩  => 1 - X ^ 2
  | ⟨9, _⟩  => 1 - X ^ 2
  | ⟨10, _⟩ => 1 + X ^ 2
  | ⟨11, _⟩ => 1 + X ^ 2
  | ⟨12, _⟩ => 1 + X ^ 2
  | ⟨13, _⟩ => 1 + X ^ 2

noncomputable def bpVal (a b c0 d0 : ℚ) (k : Fin 14) (t : ℝ) : ℝ :=
  Polynomial.aeval t (bpNum a b c0 d0 k) / Polynomial.aeval t (bpDen k)

lemma bpDen_ne_zero {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (htm1 : t ≠ -1) (k : Fin 14) :
    Polynomial.aeval t (bpDen k) ≠ 0 := by
  have h1m : 1 - t ^ 2 ≠ 0 := by
    intro h
    have : t ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp this with rfl | rfl <;> contradiction
  have h1p : 1 + t ^ 2 ≠ 0 := by nlinarith
  have h2t : 2 * t ≠ 0 := mul_ne_zero two_ne_zero ht0
  fin_cases k <;> simp only [bpDen, map_one, map_mul, map_sub, map_add, map_pow, map_ofNat,
    Polynomial.aeval_X, ne_eq, one_ne_zero, not_false_eq_true, h1m, h1p, h2t]

lemma bpNum_deg_le_two (a b c0 d0 : ℚ) (k : Fin 14) :
    (bpNum a b c0 d0 k).natDegree ≤ 2 := by
  fin_cases k <;> simp only [bpNum] <;> compute_degree!

lemma bpDen_deg_le_two (k : Fin 14) : (bpDen k).natDegree ≤ 2 := by
  fin_cases k <;> simp only [bpDen] <;> compute_degree!

lemma bpDiff_deg_le_four (a b c0 d0 : ℚ) (i j : Fin 14) :
    (bpNum a b c0 d0 i * bpDen j - bpNum a b c0 d0 j * bpDen i).natDegree ≤ 4 := by
  have h1 : (bpNum a b c0 d0 i * bpDen j).natDegree ≤ 4 :=
    le_trans (Polynomial.natDegree_mul_le) (by
      have := bpNum_deg_le_two a b c0 d0 i
      have := bpDen_deg_le_two j
      omega)
  have h2 : (bpNum a b c0 d0 j * bpDen i).natDegree ≤ 4 :=
    le_trans (Polynomial.natDegree_mul_le) (by
      have := bpNum_deg_le_two a b c0 d0 j
      have := bpDen_deg_le_two i
      omega)
  exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le h1 h2)

lemma poly_ne_zero_of_coeff {P : ℚ[X]} {n : ℕ} (h : P.coeff n ≠ 0) : P ≠ 0 := by
  intro h0
  rw [h0, Polynomial.coeff_zero] at h
  exact h rfl

lemma bp_ne_zero_12 {y0 x0 x1 : ℚ} (hx1 : x1 ≠ 0) :
    C y0 * (2 * X) - (C x0 * (1 - X ^ 2) - C x1 * (1 + X ^ 2)) * 1 ≠ 0 := by
  intro h
  have h1 := congrArg (Polynomial.eval 1) h
  have hm1 := congrArg (Polynomial.eval (-1)) h
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat,
    Polynomial.eval_zero] at h1 hm1
  apply hx1; linarith

lemma bp_ne_zero_13 {y0 x0 y1 : ℚ} (hx0 : x0 ≠ 0) :
    C y0 * (1 - X ^ 2) - (-(C x0 * (2 * X) + C y1 * (1 + X ^ 2))) * 1 ≠ 0 := by
  intro h
  have h1 := congrArg (Polynomial.eval 1) h
  have hm1 := congrArg (Polynomial.eval (-1)) h
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_neg,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat, Polynomial.eval_zero] at h1 hm1
  apply hx0; linarith

lemma bp_ne_zero_14 {y0 x1 y1 : ℚ} (hx1 : x1 ≠ 0) :
    C y0 * (1 + X ^ 2) - (-(C x1 * (2 * X) + C y1 * (1 - X ^ 2))) * 1 ≠ 0 := by
  intro h
  have h1 := congrArg (Polynomial.eval 1) h
  have hm1 := congrArg (Polynomial.eval (-1)) h
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_neg,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat, Polynomial.eval_zero] at h1 hm1
  apply hx1; linarith

lemma bp_ne_zero_22 {x0 x1 x0' x1' : ℚ} (hne : x0 ≠ x0' ∨ x1 ≠ x1') :
    (C x0 * (1 - X ^ 2) - C x1 * (1 + X ^ 2)) * (2 * X) -
    (C x0' * (1 - X ^ 2) - C x1' * (1 + X ^ 2)) * (2 * X) ≠ 0 := by
  intro h
  have h1 := congrArg (Polynomial.eval 1) h
  have h2 := congrArg (Polynomial.eval 2) h
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat,
    Polynomial.eval_zero] at h1 h2
  rcases hne with h0 | h0 <;> apply h0 <;> linarith

lemma bp_ne_zero_23 {x0 x1 x0' y1' : ℚ} (hy1' : y1' ≠ 0) :
    (C x0 * (1 - X ^ 2) - C x1 * (1 + X ^ 2)) * (1 - X ^ 2) -
    (-(C x0' * (2 * X) + C y1' * (1 + X ^ 2))) * (2 * X) ≠ 0 := by
  intro h
  have h1 := congrArg (Polynomial.eval 1) h
  have hm1 := congrArg (Polynomial.eval (-1)) h
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_neg,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat, Polynomial.eval_zero] at h1 hm1
  apply hy1'; linarith

lemma bp_ne_zero_24 {x0 x1 x1' y1' : ℚ} (hy1' : y1' ≠ 0) :
    (C x0 * (1 - X ^ 2) - C x1 * (1 + X ^ 2)) * (1 + X ^ 2) -
    (-(C x1' * (2 * X) + C y1' * (1 - X ^ 2))) * (2 * X) ≠ 0 := by
  intro h
  have h2 := congrArg (Polynomial.eval 2) h
  have hm2 := congrArg (Polynomial.eval (-2)) h
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_neg,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat, Polynomial.eval_zero] at h2 hm2
  apply hy1'; linarith

lemma bp_ne_zero_33 {x0 y1 x0' y1' : ℚ} (hne : x0 ≠ x0' ∨ y1 ≠ y1') :
    (-(C x0 * (2 * X) + C y1 * (1 + X ^ 2))) * (1 - X ^ 2) -
    (-(C x0' * (2 * X) + C y1' * (1 + X ^ 2))) * (1 - X ^ 2) ≠ 0 := by
  intro h
  have h0 := congrArg (Polynomial.eval 0) h
  have h2 := congrArg (Polynomial.eval 2) h
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_neg,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat, Polynomial.eval_zero] at h0 h2
  rcases hne with h' | h' <;> apply h' <;> linarith

lemma bp_ne_zero_34 {x0 y1 x1' y1' : ℚ} (hy1 : y1 ≠ 0) :
    (-(C x0 * (2 * X) + C y1 * (1 + X ^ 2))) * (1 + X ^ 2) -
    (-(C x1' * (2 * X) + C y1' * (1 - X ^ 2))) * (1 - X ^ 2) ≠ 0 := by
  intro h
  have h1 := congrArg (Polynomial.eval 1) h
  have hm1 := congrArg (Polynomial.eval (-1)) h
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_neg,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat, Polynomial.eval_zero] at h1 hm1
  apply hy1; linarith

lemma bp_ne_zero_44 {x1 y1 x1' y1' : ℚ} (hne : x1 ≠ x1' ∨ y1 ≠ y1') :
    (-(C x1 * (2 * X) + C y1 * (1 - X ^ 2))) * (1 + X ^ 2) -
    (-(C x1' * (2 * X) + C y1' * (1 - X ^ 2))) * (1 + X ^ 2) ≠ 0 := by
  intro h
  have h0 := congrArg (Polynomial.eval 0) h
  have h1 := congrArg (Polynomial.eval 1) h
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_neg,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat, Polynomial.eval_zero] at h0 h1
  rcases hne with h' | h' <;> apply h' <;> linarith

inductive BpForm (a b c0 d0 : ℚ) (P Q : ℚ[X]) : Prop
  | t1 (y0 : ℚ) (hy : y0 = -c0 ∨ y0 = d0) (hP : P = C y0) (hQ : Q = 1)
  | t2 (x0 x1 : ℚ) (hx0 : x0 = -a ∨ x0 = b) (hx1 : x1 = -a ∨ x1 = b)
      (hP : P = C x0 * (1 - X ^ 2) - C x1 * (1 + X ^ 2)) (hQ : Q = 2 * X)
  | t3 (x0 y1 : ℚ) (hx0 : x0 = -a ∨ x0 = b) (hy1 : y1 = d0 ∨ y1 = -c0)
      (hP : P = -(C x0 * (2 * X) + C y1 * (1 + X ^ 2))) (hQ : Q = 1 - X ^ 2)
  | t4 (x1 y1 : ℚ) (hx1 : x1 = -a ∨ x1 = b) (hy1 : y1 = d0 ∨ y1 = -c0)
      (hP : P = -(C x1 * (2 * X) + C y1 * (1 - X ^ 2))) (hQ : Q = 1 + X ^ 2)

lemma bp_form (a b c0 d0 : ℚ) (k : Fin 14) :
    BpForm a b c0 d0 (bpNum a b c0 d0 k) (bpDen k) := by
  fin_cases k
  · exact BpForm.t1 (-c0) (Or.inl rfl) rfl rfl
  · exact BpForm.t1 d0 (Or.inr rfl) rfl rfl
  · exact BpForm.t2 (-a) (-a) (Or.inl rfl) (Or.inl rfl) rfl rfl
  · exact BpForm.t2 (-a) b (Or.inl rfl) (Or.inr rfl) rfl rfl
  · exact BpForm.t2 b (-a) (Or.inr rfl) (Or.inl rfl) rfl rfl
  · exact BpForm.t2 b b (Or.inr rfl) (Or.inr rfl) rfl rfl
  · exact BpForm.t3 (-a) d0 (Or.inl rfl) (Or.inl rfl) rfl rfl
  · exact BpForm.t3 (-a) (-c0) (Or.inl rfl) (Or.inr rfl) rfl rfl
  · exact BpForm.t3 b d0 (Or.inr rfl) (Or.inl rfl) rfl rfl
  · exact BpForm.t3 b (-c0) (Or.inr rfl) (Or.inr rfl) rfl rfl
  · exact BpForm.t4 (-a) d0 (Or.inl rfl) (Or.inl rfl) rfl rfl
  · exact BpForm.t4 (-a) (-c0) (Or.inl rfl) (Or.inr rfl) rfl rfl
  · exact BpForm.t4 b d0 (Or.inr rfl) (Or.inl rfl) rfl rfl
  · exact BpForm.t4 b (-c0) (Or.inr rfl) (Or.inr rfl) rfl rfl

lemma bpNum_inj {a b c0 d0 : ℚ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c0) (hd : 0 < d0)
    {i j : Fin 14} (hP : bpNum a b c0 d0 i = bpNum a b c0 d0 j) (hQ : bpDen i = bpDen j) :
    i = j := by
  have he0 := congrArg (Polynomial.eval 0) hP
  have he1 := congrArg (Polynomial.eval 1) hP
  have hm1 := congrArg (Polynomial.eval (-1)) hP
  have hQ0 := congrArg (Polynomial.eval 0) hQ
  have hQ1 := congrArg (Polynomial.eval 1) hQ
  by_contra hij
  -- Group by bpDen first via hQ0, hQ1!
  have hsame : (i.1 < 2 ∧ j.1 < 2) ∨ (2 ≤ i.1 ∧ i.1 < 6 ∧ 2 ≤ j.1 ∧ j.1 < 6) ∨
      (6 ≤ i.1 ∧ i.1 < 10 ∧ 6 ≤ j.1 ∧ j.1 < 10) ∨ (10 ≤ i.1 ∧ 10 ≤ j.1) := by
    have hden_ev : ∀ k : Fin 14,
        (k.1 < 2 ∧ (bpDen k).eval 0 = 1 ∧ (bpDen k).eval 1 = 1) ∨
        (2 ≤ k.1 ∧ k.1 < 6 ∧ (bpDen k).eval 0 = 0 ∧ (bpDen k).eval 1 = 2) ∨
        (6 ≤ k.1 ∧ k.1 < 10 ∧ (bpDen k).eval 0 = 1 ∧ (bpDen k).eval 1 = 0) ∨
        (10 ≤ k.1 ∧ (bpDen k).eval 0 = 1 ∧ (bpDen k).eval 1 = 2) := by
      intro k; fin_cases k <;> simp [bpDen] <;> norm_num
    rcases hden_ev i with ⟨hi, h0i, h1i⟩ | ⟨hi1, hi2, h0i, h1i⟩ | ⟨hi1, hi2, h0i, h1i⟩ | ⟨hi, h0i, h1i⟩ <;>
    rcases hden_ev j with ⟨hj, h0j, h1j⟩ | ⟨hj1, hj2, h0j, h1j⟩ | ⟨hj1, hj2, h0j, h1j⟩ | ⟨hj, h0j, h1j⟩ <;>
      first
      | exact Or.inl ⟨hi, hj⟩
      | exact Or.inr (Or.inl ⟨hi1, hi2, hj1, hj2⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨hi1, hi2, hj1, hj2⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨hi, hj⟩))
      | linarith
  rcases hsame with ⟨hi, hj⟩ | ⟨hi1, hi2, hj1, hj2⟩ | ⟨hi1, hi2, hj1, hj2⟩ | ⟨hi, hj⟩
  · rcases i with ⟨iv, _⟩; rcases j with ⟨jv, _⟩
    interval_cases iv <;> interval_cases jv <;>
      first | exact hij rfl | (simp only [bpNum, Polynomial.eval_C] at he0; linarith)
  · rcases i with ⟨iv, _⟩; rcases j with ⟨jv, _⟩
    interval_cases iv <;> interval_cases jv <;>
      first | exact hij rfl | (simp only [bpNum, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_ofNat] at he0 he1; linarith)
  · rcases i with ⟨iv, _⟩; rcases j with ⟨jv, _⟩
    interval_cases iv <;> interval_cases jv <;>
      first | exact hij rfl | (simp only [bpNum, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_ofNat] at he0 he1 hm1; linarith)
  · rcases i with ⟨iv, _⟩; rcases j with ⟨jv, _⟩
    interval_cases iv <;> interval_cases jv <;>
      first | exact hij rfl | (simp only [bpNum, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_ofNat] at he0 he1 hm1; linarith)

lemma bpDiff_ne_zero {a b c0 d0 : ℚ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c0) (hd : 0 < d0)
    {i j : Fin 14} (hij : i ≠ j) :
    bpNum a b c0 d0 i * bpDen j - bpNum a b c0 d0 j * bpDen i ≠ 0 := by
  have hneg : ∀ {P Q : ℚ[X]}, P - Q ≠ 0 → Q - P ≠ 0 := fun h h0 =>
    h (by rw [← neg_sub, h0, neg_zero])
  have hnz_ab : ∀ x : ℚ, x = -a ∨ x = b → x ≠ 0 := by rintro x (rfl | rfl) <;> linarith
  have hnz_cd : ∀ y : ℚ, y = d0 ∨ y = -c0 → y ≠ 0 := by rintro y (rfl | rfl) <;> linarith
  rcases bp_form a b c0 d0 i with ⟨y0, hy0, hPi, hQi⟩ | ⟨x0, x1, hx0, hx1, hPi, hQi⟩ |
      ⟨x0, y1, hx0, hy1, hPi, hQi⟩ | ⟨x1, y1, hx1, hy1, hPi, hQi⟩ <;>
  rcases bp_form a b c0 d0 j with ⟨y0', hy0', hPj, hQj⟩ | ⟨x0', x1', hx0', hx1', hPj, hQj⟩ |
      ⟨x0', y1', hx0', hy1', hPj, hQj⟩ | ⟨x1', y1', hx1', hy1', hPj, hQj⟩
  · -- (1, 1)
    rw [hPi, hQi, hPj, hQj]
    intro h0
    have he0 := congrArg (Polynomial.eval 0) h0
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one,
      Polynomial.eval_zero, mul_one, sub_eq_zero] at he0
    exact hij (bpNum_inj ha hb hc hd (by rw [hPi, hPj, he0]) (by rw [hQi, hQj]))
  · rw [hPi, hQi, hPj, hQj]; exact bp_ne_zero_12 (hnz_ab _ hx1')
  · rw [hPi, hQi, hPj, hQj]; exact bp_ne_zero_13 (hnz_ab _ hx0')
  · rw [hPi, hQi, hPj, hQj]; exact bp_ne_zero_14 (hnz_ab _ hx1')
  · rw [hPi, hQi, hPj, hQj]; exact hneg (bp_ne_zero_12 (hnz_ab _ hx1))
  · -- (2, 2)
    rw [hPi, hQi, hPj, hQj]
    by_cases hne : x0 ≠ x0' ∨ x1 ≠ x1'
    · exact bp_ne_zero_22 hne
    · push_neg at hne
      exact absurd (bpNum_inj ha hb hc hd (by rw [hPi, hPj, hne.1, hne.2]) (by rw [hQi, hQj])) hij
  · rw [hPi, hQi, hPj, hQj]; exact bp_ne_zero_23 (hnz_cd _ hy1')
  · rw [hPi, hQi, hPj, hQj]; exact bp_ne_zero_24 (hnz_cd _ hy1')
  · rw [hPi, hQi, hPj, hQj]; exact hneg (bp_ne_zero_13 (hnz_ab _ hx0))
  · rw [hPi, hQi, hPj, hQj]; exact hneg (bp_ne_zero_23 (hnz_cd _ hy1))
  · -- (3, 3)
    rw [hPi, hQi, hPj, hQj]
    by_cases hne : x0 ≠ x0' ∨ y1 ≠ y1'
    · exact bp_ne_zero_33 hne
    · push_neg at hne
      exact absurd (bpNum_inj ha hb hc hd (by rw [hPi, hPj, hne.1, hne.2]) (by rw [hQi, hQj])) hij
  · rw [hPi, hQi, hPj, hQj]; exact bp_ne_zero_34 (hnz_cd _ hy1)
  · rw [hPi, hQi, hPj, hQj]; exact hneg (bp_ne_zero_14 (hnz_ab _ hx1))
  · rw [hPi, hQi, hPj, hQj]; exact hneg (bp_ne_zero_24 (hnz_cd _ hy1))
  · rw [hPi, hQi, hPj, hQj]; exact hneg (bp_ne_zero_34 (hnz_cd _ hy1'))
  · -- (4, 4)
    rw [hPi, hQi, hPj, hQj]
    by_cases hne : x1 ≠ x1' ∨ y1 ≠ y1'
    · exact bp_ne_zero_44 hne
    · push_neg at hne
      exact absurd (bpNum_inj ha hb hc hd (by rw [hPi, hPj, hne.1, hne.2]) (by rw [hQi, hQj])) hij

lemma bpVal_eq_iff_diff_zero {a b c0 d0 : ℚ} {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (htm1 : t ≠ -1)
    (i j : Fin 14) :
    bpVal a b c0 d0 i t = bpVal a b c0 d0 j t ↔
      Polynomial.aeval t (bpNum a b c0 d0 i * bpDen j - bpNum a b c0 d0 j * bpDen i) = 0 := by
  unfold bpVal
  have hdi : Polynomial.aeval t (bpDen i) ≠ 0 := bpDen_ne_zero ht0 ht1 htm1 i
  have hdj : Polynomial.aeval t (bpDen j) ≠ 0 := bpDen_ne_zero ht0 ht1 htm1 j
  rw [div_eq_div_iff hdi hdj, map_sub, map_mul, map_mul, sub_eq_zero]

lemma continuousAt_bpVal (a b c0 d0 : ℚ) (k : Fin 14) {t : ℝ}
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) (htm1 : t ≠ -1) :
    ContinuousAt (bpVal a b c0 d0 k) t := by
  unfold bpVal
  exact (Polynomial.continuous_aeval (bpNum a b c0 d0 k)).continuousAt.div
    (Polynomial.continuous_aeval (bpDen k)).continuousAt (bpDen_ne_zero ht0 ht1 htm1 k)

def bpPair : Fin 14 → Fin 6 × Fin 6
  | ⟨0, _⟩  => (0, 0)
  | ⟨1, _⟩  => (0, 0)
  | ⟨2, _⟩  => (0, 2)
  | ⟨3, _⟩  => (0, 3)
  | ⟨4, _⟩  => (1, 2)
  | ⟨5, _⟩  => (1, 3)
  | ⟨6, _⟩  => (0, 4)
  | ⟨7, _⟩  => (0, 5)
  | ⟨8, _⟩  => (1, 4)
  | ⟨9, _⟩  => (1, 5)
  | ⟨10, _⟩ => (2, 4)
  | ⟨11, _⟩ => (2, 5)
  | ⟨12, _⟩ => (3, 4)
  | ⟨13, _⟩ => (3, 5)

lemma lineVal_eq_iff_bpVal {a b c0 d0 : ℚ} {t y : ℝ}
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) (htm1 : t ≠ -1) (k : Fin 14) (hk : 2 ≤ k.1) :
    lineVal a b c0 d0 t y (bpPair k).1 = lineVal a b c0 d0 t y (bpPair k).2 ↔
      y = bpVal a b c0 d0 k t := by
  have h1m : 1 - t ^ 2 ≠ 0 := by
    intro h
    rcases sq_eq_one_iff.mp (show t ^ 2 = 1 by linarith) with rfl | rfl <;> contradiction
  have h1p : 1 + t ^ 2 ≠ 0 := by nlinarith
  have h2t : 2 * t ≠ 0 := mul_ne_zero two_ne_zero ht0
  have hco : coT t ≠ 0 := div_ne_zero h1m h1p
  have hsi : siT t ≠ 0 := div_ne_zero h2t h1p
  fin_cases k
  · simp at hk
  · simp at hk
  all_goals
    simp only [bpPair, lineVal, bpVal, bpNum, bpDen, coT, siT,
      map_sub, map_add, map_mul, map_neg, map_pow, map_one, map_ofNat,
      Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
    constructor <;> intro h
    · field_simp [h1m, h1p, h2t] at h ⊢
      have h1p2 : 0 < 1 + t ^ 2 := by nlinarith
      nlinarith
    · rw [h]; field_simp [h1m, h1p, h2t]; ring

lemma lineVal_eq_exists_bp {a b c0 d0 : ℚ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c0) (hd : 0 < d0)
    {t y : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (htm1 : t ≠ -1)
    {i j : Fin 6} (hij : i ≠ j)
    (heq : lineVal a b c0 d0 t y i = lineVal a b c0 d0 t y j) :
    ∃ k : Fin 14, 2 ≤ k.1 ∧ ((bpPair k = (i, j)) ∨ (bpPair k = (j, i))) ∧
      y = bpVal a b c0 d0 k t := by
  have h1m : 1 - t ^ 2 ≠ 0 := by
    intro h
    rcases sq_eq_one_iff.mp (show t ^ 2 = 1 by linarith) with rfl | rfl <;> contradiction
  have h1p : 1 + t ^ 2 ≠ 0 := by nlinarith
  have h2t : 2 * t ≠ 0 := mul_ne_zero two_ne_zero ht0
  have hco : coT t ≠ 0 := div_ne_zero h1m h1p
  have hsi : siT t ≠ 0 := div_ne_zero h2t h1p
  have har : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hcr : (0 : ℝ) < (c0 : ℝ) := by exact_mod_cast hc
  have hdr : (0 : ℝ) < (d0 : ℝ) := by exact_mod_cast hd
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | (simp only [lineVal] at heq; exfalso;
        first
        | linarith
        | (have h' := (div_eq_div_iff hco hco).mp heq; rcases lt_or_gt_of_ne hco with hc' | hc' <;> nlinarith)
        | (have h' := (div_eq_div_iff hsi hsi).mp heq; rcases lt_or_gt_of_ne hsi with hs' | hs' <;> nlinarith))
    | exact ⟨⟨2, by omega⟩, by decide, Or.inl rfl, (lineVal_eq_iff_bpVal ht0 ht1 htm1 ⟨2, by omega⟩ (by decide)).mp heq⟩
    | exact ⟨⟨2, by omega⟩, by decide, Or.inr rfl, (lineVal_eq_iff_bpVal ht0 ht1 htm1 ⟨2, by omega⟩ (by decide)).mp heq.symm⟩
    | exact ⟨⟨3, by omega⟩, by decide, Or.inl rfl, (lineVal_eq_iff_bpVal ht0 ht1 htm1 ⟨3, by omega⟩ (by decide)).mp heq⟩
    | exact ⟨⟨3, by omega⟩, by decide, Or.inr rfl, (lineVal_eq_iff_bpVal ht0 ht1 htm1 ⟨3, by omega⟩ (by decide)).mp heq.symm⟩
    | exact ⟨⟨4, by omega⟩, by decide, Or.inl rfl, (lineVal_eq_iff_bpVal ht0 ht1 htm1 ⟨4, by omega⟩ (by decide)).mp heq⟩
    | exact ⟨⟨4, by omega⟩, by decide, Or.inr rfl, (lineVal_eq_iff_bpVal ht0 ht1 htm1 ⟨4, by omega⟩ (by decide)).mp heq.symm⟩
    | exact ⟨⟨5, by omega⟩, by decide, Or.inl rfl, (lineVal_eq_iff_bpVal ht0 ht1 htm1 ⟨5, by omega⟩ (by decide)).mp heq⟩
    | exact ⟨⟨5, by omega⟩, by decide, Or.inr rfl, (lineVal_eq_iff_bpVal ht0 ht1 htm1 ⟨5, by omega⟩ (by decide)).mp heq.symm⟩
    | exact ⟨⟨6, by omega⟩, by decide, Or.inl rfl, (lineVal_eq_iff_bpVal ht0 ht1 htm1 ⟨6, by omega⟩ (by decide)).mp heq⟩
    | exact ⟨⟨6, by omega⟩, by decide, Or.inr rfl, (lineVal_eq_iff_bpVal ht0 ht1 htm1 ⟨6, by omega⟩ (by decide)).mp heq.symm⟩
    | exact ⟨⟨7, by omega⟩, by decide, Or.inl rfl, (lineVal_eq_iff_bpVal ht0 ht1 htm1 ⟨7, by omega⟩ (by decide)).mp heq⟩
    | exact ⟨⟨7, by omega⟩, by decide, Or.inr rfl, (lineVal_eq_iff_bpVal ht0 ht1 htm1 ⟨7, by omega⟩ (by decide)).mp heq.symm⟩
    | exact ⟨⟨8, by omega⟩, by decide, Or.inl rfl, (lineVal_eq_iff_bpVal ht0 ht1 htm1 ⟨8, by omega⟩ (by decide)).mp heq⟩
    | exact ⟨⟨8, by omega⟩, by decide, Or.inr rfl, (lineVal_eq_iff_bpVal ht0 ht1 htm1 ⟨8, by omega⟩ (by decide)).mp heq.symm⟩
    | exact ⟨⟨9, by omega⟩, by decide, Or.inl rfl, (lineVal_eq_iff_bpVal ht0 ht1 htm1 ⟨9, by omega⟩ (by decide)).mp heq⟩
    | exact ⟨⟨9, by omega⟩, by decide, Or.inr rfl, (lineVal_eq_iff_bpVal ht0 ht1 htm1 ⟨9, by omega⟩ (by decide)).mp heq.symm⟩
    | exact ⟨⟨10, by omega⟩, by decide, Or.inl rfl, (lineVal_eq_iff_bpVal ht0 ht1 htm1 ⟨10, by omega⟩ (by decide)).mp heq⟩
    | exact ⟨⟨10, by omega⟩, by decide, Or.inr rfl, (lineVal_eq_iff_bpVal ht0 ht1 htm1 ⟨10, by omega⟩ (by decide)).mp heq.symm⟩
    | exact ⟨⟨11, by omega⟩, by decide, Or.inl rfl, (lineVal_eq_iff_bpVal ht0 ht1 htm1 ⟨11, by omega⟩ (by decide)).mp heq⟩
    | exact ⟨⟨11, by omega⟩, by decide, Or.inr rfl, (lineVal_eq_iff_bpVal ht0 ht1 htm1 ⟨11, by omega⟩ (by decide)).mp heq.symm⟩
    | exact ⟨⟨12, by omega⟩, by decide, Or.inl rfl, (lineVal_eq_iff_bpVal ht0 ht1 htm1 ⟨12, by omega⟩ (by decide)).mp heq⟩
    | exact ⟨⟨12, by omega⟩, by decide, Or.inr rfl, (lineVal_eq_iff_bpVal ht0 ht1 htm1 ⟨12, by omega⟩ (by decide)).mp heq.symm⟩
    | exact ⟨⟨13, by omega⟩, by decide, Or.inl rfl, (lineVal_eq_iff_bpVal ht0 ht1 htm1 ⟨13, by omega⟩ (by decide)).mp heq⟩
    | exact ⟨⟨13, by omega⟩, by decide, Or.inr rfl, (lineVal_eq_iff_bpVal ht0 ht1 htm1 ⟨13, by omega⟩ (by decide)).mp heq.symm⟩

/-! Express `sliceL`, `sliceU`, `sliceLen` using `lineVal` -/

lemma sliceL_eq_lineVal (a b c0 d0 t y : ℝ) :
    sliceL a b c0 d0 (coT t) (siT t) y =
      max (lineVal a b c0 d0 t y 0)
        (max (lineVal a b c0 d0 t y (if 0 < coT t then 2 else 3))
             (lineVal a b c0 d0 t y (if 0 < siT t then 4 else 5))) := by
  unfold sliceL sliceL1 sliceL2
  split_ifs <;> rfl

lemma sliceU_eq_lineVal (a b c0 d0 t y : ℝ) :
    sliceU a b c0 d0 (coT t) (siT t) y =
      min (lineVal a b c0 d0 t y 1)
        (min (lineVal a b c0 d0 t y (if 0 < coT t then 3 else 2))
             (lineVal a b c0 d0 t y (if 0 < siT t then 5 else 4))) := by
  unfold sliceU sliceU1 sliceU2
  split_ifs <;> rfl

/-! On any open interval `(y1, y2)` containing no `bpVal k t` (`2 ≤ k`), all 6 lines keep a constant
strict ordering, hence `sliceLen` agrees on `[y1, y2]` with either `0` or `lineVal u - lineVal l`. -/

lemma lineVal_no_crossing_on_Ioo {a b c0 d0 : ℚ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c0) (hd : 0 < d0)
    {t y1 y2 : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (htm1 : t ≠ -1) (hy : y1 < y2)
    (hfree : ∀ k : Fin 14, 2 ≤ k.1 → bpVal a b c0 d0 k t ∉ Set.Ioo y1 y2) :
    ∀ i j : Fin 6,
      (∀ y ∈ Set.Icc y1 y2, lineVal a b c0 d0 t y i ≤ lineVal a b c0 d0 t y j) ∨
      (∀ y ∈ Set.Icc y1 y2, lineVal a b c0 d0 t y j ≤ lineVal a b c0 d0 t y i) := by
  intro i j
  by_cases hij : i = j
  · left; intro y _; rw [hij]
  let ym : ℝ := (y1 + y2) / 2
  have hym : ym ∈ Set.Ioo y1 y2 := ⟨by dsimp [ym]; linarith, by dsimp [ym]; linarith⟩
  have hneq : ∀ y ∈ Set.Ioo y1 y2, lineVal a b c0 d0 t y i ≠ lineVal a b c0 d0 t y j := by
    intro y hyo heq
    rcases lineVal_eq_exists_bp ha hb hc hd ht0 ht1 htm1 hij heq with ⟨k, hk2, _, rfl⟩
    exact hfree k hk2 hyo
  have hcont : Continuous (fun y => lineVal a b c0 d0 t y i - lineVal a b c0 d0 t y j) := by
    have hi : Continuous (fun y => lineVal a b c0 d0 t y i) := by
      fin_cases i <;> simp only [lineVal] <;> fun_prop
    have hj : Continuous (fun y => lineVal a b c0 d0 t y j) := by
      fin_cases j <;> simp only [lineVal] <;> fun_prop
    exact hi.sub hj
  rcases lt_or_gt_of_ne (hneq ym hym) with hlt | hgt
  · left
    have hlt_open : ∀ y ∈ Set.Ioo y1 y2, lineVal a b c0 d0 t y i < lineVal a b c0 d0 t y j := by
      intro y hyo
      by_contra hge
      push_neg at hge
      have hgt' : lineVal a b c0 d0 t y j < lineVal a b c0 d0 t y i :=
        lt_of_le_of_ne hge (Ne.symm (hneq y hyo))
      have hzero : 0 ∈ Set.Icc (lineVal a b c0 d0 t ym i - lineVal a b c0 d0 t ym j)
          (lineVal a b c0 d0 t y i - lineVal a b c0 d0 t y j) := ⟨by linarith, by linarith⟩
      rcases le_total ym y with hmy | hym'
      · rcases intermediate_value_Icc hmy hcont.continuousOn hzero with ⟨z, hz, hzeq⟩
        exact hneq z ⟨lt_of_lt_of_le hym.1 hz.1, lt_of_le_of_lt hz.2 hyo.2⟩ (sub_eq_zero.mp hzeq)
      · have hzero' : 0 ∈ Set.Icc (-(lineVal a b c0 d0 t y i - lineVal a b c0 d0 t y j))
            (-(lineVal a b c0 d0 t ym i - lineVal a b c0 d0 t ym j)) := ⟨by linarith, by linarith⟩
        rcases intermediate_value_Icc hym' hcont.neg.continuousOn hzero' with ⟨z, hz, hzeq⟩
        exact hneq z ⟨lt_of_lt_of_le hyo.1 hz.1, lt_of_le_of_lt hz.2 hym.2⟩
          (sub_eq_zero.mp (neg_eq_zero.mp hzeq))
    intro y hyc
    have hlim : Filter.Tendsto (fun y => lineVal a b c0 d0 t y i - lineVal a b c0 d0 t y j)
        (nhdsWithin y (Set.Ioo y1 y2)) (nhds (lineVal a b c0 d0 t y i - lineVal a b c0 d0 t y j)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hne : (nhdsWithin y (Set.Ioo y1 y2)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (ne_of_lt hy)]
      exact hyc
    have hle0 : lineVal a b c0 d0 t y i - lineVal a b c0 d0 t y j ≤ 0 :=
      le_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin (fun z hz => le_of_lt (sub_neg.mpr (hlt_open z hz))))
    linarith
  · right
    have hgt_open : ∀ y ∈ Set.Ioo y1 y2, lineVal a b c0 d0 t y j < lineVal a b c0 d0 t y i := by
      intro y hyo
      by_contra hge
      push_neg at hge
      have hlt' : lineVal a b c0 d0 t y i < lineVal a b c0 d0 t y j :=
        lt_of_le_of_ne hge (hneq y hyo)
      rcases le_total ym y with hmy | hym'
      · have hzero' : 0 ∈ Set.Icc (-(lineVal a b c0 d0 t ym i - lineVal a b c0 d0 t ym j))
            (-(lineVal a b c0 d0 t y i - lineVal a b c0 d0 t y j)) := ⟨by linarith, by linarith⟩
        rcases intermediate_value_Icc hmy hcont.neg.continuousOn hzero' with ⟨z, hz, hzeq⟩
        exact hneq z ⟨lt_of_lt_of_le hym.1 hz.1, lt_of_le_of_lt hz.2 hyo.2⟩
          (sub_eq_zero.mp (neg_eq_zero.mp hzeq))
      · have hzero : 0 ∈ Set.Icc (lineVal a b c0 d0 t y i - lineVal a b c0 d0 t y j)
            (lineVal a b c0 d0 t ym i - lineVal a b c0 d0 t ym j) := ⟨by linarith, by linarith⟩
        rcases intermediate_value_Icc hym' hcont.continuousOn hzero with ⟨z, hz, hzeq⟩
        exact hneq z ⟨lt_of_lt_of_le hyo.1 hz.1, lt_of_le_of_lt hz.2 hym.2⟩ (sub_eq_zero.mp hzeq)
    intro y hyc
    have hlim : Filter.Tendsto (fun y => lineVal a b c0 d0 t y j - lineVal a b c0 d0 t y i)
        (nhdsWithin y (Set.Ioo y1 y2)) (nhds (lineVal a b c0 d0 t y j - lineVal a b c0 d0 t y i)) := by
      have hcont' : Continuous (fun y => lineVal a b c0 d0 t y j - lineVal a b c0 d0 t y i) := by
        have : (fun y => lineVal a b c0 d0 t y j - lineVal a b c0 d0 t y i) =
            fun y => -(lineVal a b c0 d0 t y i - lineVal a b c0 d0 t y j) := by ext z; ring
        rw [this]; exact hcont.neg
      exact hcont'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hne : (nhdsWithin y (Set.Ioo y1 y2)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (ne_of_lt hy)]
      exact hyc
    have hle0 : lineVal a b c0 d0 t y j - lineVal a b c0 d0 t y i ≤ 0 :=
      le_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin (fun z hz => le_of_lt (sub_neg.mpr (hgt_open z hz))))
    linarith

/-- On a breakpoint-free open interval, `sliceLen` is either `0` or `lineVal u - lineVal l` on `[y1, y2]`. -/
lemma sliceLen_piece_eq {a b c0 d0 : ℚ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c0) (hd : 0 < d0)
    {t y1 y2 : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (htm1 : t ≠ -1) (hy : y1 < y2)
    (hfree : ∀ k : Fin 14, 2 ≤ k.1 → bpVal a b c0 d0 k t ∉ Set.Ioo y1 y2) :
    ∃ l u : Fin 6,
      (∀ y ∈ Set.Icc y1 y2, sliceL a b c0 d0 (coT t) (siT t) y = lineVal a b c0 d0 t y l) ∧
      (∀ y ∈ Set.Icc y1 y2, sliceU a b c0 d0 (coT t) (siT t) y = lineVal a b c0 d0 t y u) ∧
      ((∀ y ∈ Set.Icc y1 y2, sliceLen a b c0 d0 (coT t) (siT t) y = 0) ∨
       (∀ y ∈ Set.Icc y1 y2, sliceLen a b c0 d0 (coT t) (siT t) y =
          lineVal a b c0 d0 t y u - lineVal a b c0 d0 t y l)) := by
  have hord := lineVal_no_crossing_on_Ioo ha hb hc hd ht0 ht1 htm1 hy hfree
  set iL1 : Fin 6 := if 0 < coT t then 2 else 3
  set iL2 : Fin 6 := if 0 < siT t then 4 else 5
  set iU1 : Fin 6 := if 0 < coT t then 3 else 2
  set iU2 : Fin 6 := if 0 < siT t then 5 else 4
  have hL : ∃ l : Fin 6, ∀ y ∈ Set.Icc y1 y2,
      sliceL a b c0 d0 (coT t) (siT t) y = lineVal a b c0 d0 t y l := by
    rcases hord iL1 iL2 with h12 | h21
    · rcases hord 0 iL2 with h02 | h20
      · exact ⟨iL2, fun y hyc => by rw [sliceL_eq_lineVal, max_eq_right (h12 y hyc), max_eq_right (h02 y hyc)]⟩
      · exact ⟨0, fun y hyc => by rw [sliceL_eq_lineVal, max_eq_right (h12 y hyc), max_eq_left (h20 y hyc)]⟩
    · rcases hord 0 iL1 with h01 | h10
      · exact ⟨iL1, fun y hyc => by rw [sliceL_eq_lineVal, max_eq_left (h21 y hyc), max_eq_right (h01 y hyc)]⟩
      · exact ⟨0, fun y hyc => by rw [sliceL_eq_lineVal, max_eq_left (h21 y hyc), max_eq_left (h10 y hyc)]⟩
  have hU : ∃ u : Fin 6, ∀ y ∈ Set.Icc y1 y2,
      sliceU a b c0 d0 (coT t) (siT t) y = lineVal a b c0 d0 t y u := by
    rcases hord iU1 iU2 with h12 | h21
    · rcases hord 1 iU1 with h1u | hu1
      · exact ⟨1, fun y hyc => by rw [sliceU_eq_lineVal, min_eq_left (h12 y hyc), min_eq_left (h1u y hyc)]⟩
      · exact ⟨iU1, fun y hyc => by rw [sliceU_eq_lineVal, min_eq_left (h12 y hyc), min_eq_right (hu1 y hyc)]⟩
    · rcases hord 1 iU2 with h1u | hu1
      · exact ⟨1, fun y hyc => by rw [sliceU_eq_lineVal, min_eq_right (h21 y hyc), min_eq_left (h1u y hyc)]⟩
      · exact ⟨iU2, fun y hyc => by rw [sliceU_eq_lineVal, min_eq_right (h21 y hyc), min_eq_right (hu1 y hyc)]⟩
  rcases hL with ⟨l, hl⟩
  rcases hU with ⟨u, hu⟩
  refine ⟨l, u, hl, hu, ?_⟩
  rcases hord l u with hlu | hul
  · right
    intro y hyc
    unfold sliceLen
    rw [hl y hyc, hu y hyc, max_eq_right (sub_nonneg.mpr (hlu y hyc))]
  · left
    intro y hyc
    unfold sliceLen
    rw [hl y hyc, hu y hyc, max_eq_left (sub_nonpos.mpr (hul y hyc))]

/-! Membership of `overlap (t, 1)` in `ℚ(t)` for EVERY `t ∉ {0, 1, -1}`! -/

lemma aeval_mem_adjoin (t : ℝ) (P : ℚ[X]) :
    Polynomial.aeval t P ∈ IntermediateField.adjoin ℚ ({t} : Set ℝ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    have hc : algebraMap ℚ ℝ c ∈ IntermediateField.adjoin ℚ ({t} : Set ℝ) :=
      IntermediateField.algebraMap_mem _ c
    have ht : t ∈ IntermediateField.adjoin ℚ ({t} : Set ℝ) :=
      IntermediateField.subset_adjoin ℚ ({t} : Set ℝ) (Set.mem_singleton t)
    exact mul_mem hc (pow_mem ht n)

lemma bpVal_mem_adjoin (a b c0 d0 : ℚ) (k : Fin 14) (t : ℝ) :
    bpVal a b c0 d0 k t ∈ IntermediateField.adjoin ℚ ({t} : Set ℝ) :=
  div_mem (aeval_mem_adjoin t _) (aeval_mem_adjoin t _)

lemma coT_mem_adjoin (t : ℝ) : coT t ∈ IntermediateField.adjoin ℚ ({t} : Set ℝ) := by
  have ht : t ∈ IntermediateField.adjoin ℚ ({t} : Set ℝ) :=
    IntermediateField.subset_adjoin ℚ ({t} : Set ℝ) (Set.mem_singleton t)
  exact div_mem (sub_mem (one_mem _) (pow_mem ht 2)) (add_mem (one_mem _) (pow_mem ht 2))

lemma siT_mem_adjoin (t : ℝ) : siT t ∈ IntermediateField.adjoin ℚ ({t} : Set ℝ) := by
  have ht : t ∈ IntermediateField.adjoin ℚ ({t} : Set ℝ) :=
    IntermediateField.subset_adjoin ℚ ({t} : Set ℝ) (Set.mem_singleton t)
  exact div_mem (mul_mem (IntermediateField.algebraMap_mem _ 2) ht)
    (add_mem (one_mem _) (pow_mem ht 2))

lemma lineVal_mem_adjoin (a b c0 d0 : ℚ) {t y : ℝ}
    (hy : y ∈ IntermediateField.adjoin ℚ ({t} : Set ℝ)) (i : Fin 6) :
    lineVal a b c0 d0 t y i ∈ IntermediateField.adjoin ℚ ({t} : Set ℝ) := by
  have ha : (a : ℝ) ∈ IntermediateField.adjoin ℚ ({t} : Set ℝ) :=
    IntermediateField.algebraMap_mem _ a
  have hb : (b : ℝ) ∈ IntermediateField.adjoin ℚ ({t} : Set ℝ) :=
    IntermediateField.algebraMap_mem _ b
  have hc : (c0 : ℝ) ∈ IntermediateField.adjoin ℚ ({t} : Set ℝ) :=
    IntermediateField.algebraMap_mem _ c0
  have hd : (d0 : ℝ) ∈ IntermediateField.adjoin ℚ ({t} : Set ℝ) :=
    IntermediateField.algebraMap_mem _ d0
  have hco := coT_mem_adjoin t
  have hsi := siT_mem_adjoin t
  fin_cases i <;> simp only [lineVal]
  · exact neg_mem ha
  · exact hb
  · exact div_mem (sub_mem (mul_mem hsi hy) ha) hco
  · exact div_mem (add_mem (mul_mem hsi hy) hb) hco
  · exact div_mem (sub_mem (mul_mem (neg_mem hco) hy) hd) hsi
  · exact div_mem (add_mem (mul_mem (neg_mem hco) hy) hc) hsi

lemma lineSlope_mem_adjoin (t : ℝ) (i : Fin 6) :
    lineSlope t i ∈ IntermediateField.adjoin ℚ ({t} : Set ℝ) := by
  have hco := coT_mem_adjoin t
  have hsi := siT_mem_adjoin t
  fin_cases i <;> simp only [lineSlope]
  · exact zero_mem _
  · exact zero_mem _
  · exact div_mem hsi hco
  · exact div_mem hsi hco
  · exact div_mem (neg_mem hco) hsi
  · exact div_mem (neg_mem hco) hsi

lemma list_piece_integral_mem_adjoin {a b c0 d0 : ℚ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c0) (hd : 0 < d0)
    {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (htm1 : t ≠ -1)
    (L : List ℝ) (hL_lt : L.Pairwise (· < ·))
    (hL_mem : ∀ y ∈ L, y ∈ IntermediateField.adjoin ℚ ({t} : Set ℝ))
    (hL_cover : ∀ k : Fin 14, 2 ≤ k.1 →
      ∀ n (hn0 : n < L.length) (hn1 : n + 1 < L.length),
        bpVal a b c0 d0 k t ∉ Set.Ioo (L[n]'hn0) (L[n + 1]'hn1)) :
    ∀ n (hn : n < L.length),
      (∫ y in (L[0]'(Nat.lt_of_le_of_lt (Nat.zero_le n) hn))..(L[n]'hn),
        sliceLen a b c0 d0 (coT t) (siT t) y) ∈ IntermediateField.adjoin ℚ ({t} : Set ℝ) := by
  intro n
  induction n with
  | zero =>
    intro hn
    rw [intervalIntegral.integral_same]
    exact zero_mem _
  | succ n ih =>
    intro hn
    have hn0 : n < L.length := Nat.lt_of_succ_lt hn
    have hlt_step : L[n]'hn0 < L[n + 1]'hn :=
      List.pairwise_iff_getElem.mp hL_lt n (n + 1) hn0 hn (Nat.lt_succ_self n)
    have hfree : ∀ k : Fin 14, 2 ≤ k.1 →
        bpVal a b c0 d0 k t ∉ Set.Ioo (L[n]'hn0) (L[n + 1]'hn) :=
      fun k hk2 => hL_cover k hk2 n hn0 hn
    have hcont := continuous_sliceLen (a : ℝ) (b : ℝ) (c0 : ℝ) (d0 : ℝ) (coT t) (siT t)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    apply add_mem (ih hn0)
    rcases sliceLen_piece_eq ha hb hc hd ht0 ht1 htm1 hlt_step hfree with ⟨l, u, _, _, hzero | hdiff⟩
    · have heq : Set.EqOn (sliceLen a b c0 d0 (coT t) (siT t)) (fun _ => (0 : ℝ))
          (Set.uIcc (L[n]'hn0) (L[n + 1]'hn)) := by
        rw [Set.uIcc_of_le (le_of_lt hlt_step)]
        exact hzero
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
      exact zero_mem _
    · set y0 := L[n]'hn0
      set y1 := L[n + 1]'hn
      have heq : Set.EqOn (sliceLen a b c0 d0 (coT t) (siT t))
          (fun y => (lineVal a b c0 d0 t y0 u - lineVal a b c0 d0 t y0 l) +
            (lineSlope t u - lineSlope t l) * (y - y0))
          (Set.uIcc y0 y1) := by
        intro y hy
        rw [Set.uIcc_of_le (le_of_lt hlt_step)] at hy
        rw [hdiff y hy, lineVal_affine _ _ _ _ t y y0 u, lineVal_affine _ _ _ _ t y y0 l]
        ring
      rw [intervalIntegral.integral_congr heq,
        integral_linear_shift (lineVal a b c0 d0 t y0 u - lineVal a b c0 d0 t y0 l)
          (lineSlope t u - lineSlope t l) y0 y1]
      have hy0_mem : y0 ∈ IntermediateField.adjoin ℚ ({t} : Set ℝ) :=
        hL_mem y0 (List.getElem_mem hn0)
      have hy1_mem : y1 ∈ IntermediateField.adjoin ℚ ({t} : Set ℝ) :=
        hL_mem y1 (List.getElem_mem hn)
      have h2_mem : (2 : ℝ) ∈ IntermediateField.adjoin ℚ ({t} : Set ℝ) :=
        IntermediateField.algebraMap_mem _ 2
      refine add_mem
        (mul_mem (sub_mem (lineVal_mem_adjoin a b c0 d0 hy0_mem u) (lineVal_mem_adjoin a b c0 d0 hy0_mem l))
          (sub_mem hy1_mem hy0_mem))
        (mul_mem (div_mem (sub_mem (lineSlope_mem_adjoin t u) (lineSlope_mem_adjoin t l)) h2_mem)
          (pow_mem (sub_mem hy1_mem hy0_mem) 2))

lemma overlap_mem_adjoin {W H px py : ℚ} (hint : OMA.S_mo_489200.interior W H px py)
    {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (htm1 : t ≠ -1) :
    OMA.S_mo_489200.overlap W H px py (t, 1) ∈ IntermediateField.adjoin ℚ ({t} : Set ℝ) := by
  rcases hint with ⟨hpx0, hpxW, hpy0, hpyH⟩
  set a : ℚ := px
  set b : ℚ := W - px
  set c0 : ℚ := py
  set d0 : ℚ := H - py
  have ha : 0 < a := hpx0
  have hb : 0 < b := sub_pos.mpr hpxW
  have hc : 0 < c0 := hpy0
  have hd : 0 < d0 := sub_pos.mpr hpyH
  have hn : (t, (1 : ℝ)) ≠ 0 := by intro h; have := congrArg Prod.snd h; norm_num at this
  have h1m : 1 - t ^ 2 ≠ 0 := by
    intro h
    rcases sq_eq_one_iff.mp (show t ^ 2 = 1 by linarith) with rfl | rfl <;> contradiction
  have h1p : 1 + t ^ 2 ≠ 0 := by nlinarith
  have h2t : 2 * t ≠ 0 := mul_ne_zero two_ne_zero ht0
  have hco : coT t ≠ 0 := div_ne_zero h1m h1p
  have hsi : siT t ≠ 0 := div_ne_zero h2t h1p
  have hcd : (-(c0 : ℝ)) ≤ (d0 : ℝ) := by
    have : (0 : ℝ) < (c0 : ℝ) := by exact_mod_cast hc
    have : (0 : ℝ) < (d0 : ℝ) := by exact_mod_cast hd
    linarith
  rw [overlap_eq_centered W H px py hn, coN_pair_one, siN_pair_one]
  have hab_r : (W : ℝ) - (px : ℝ) = (b : ℝ) := by simp [b]
  have hcd_r : (H : ℝ) - (py : ℝ) = (d0 : ℝ) := by simp [d0]
  rw [hab_r, hcd_r, volume_centeredSet_eq_intervalIntegral hcd hco hsi]
  apply div_mem _ (IntermediateField.algebraMap_mem _ 2)
  set K : Finset ℝ :=
    (Finset.univ.image (fun k : Fin 14 => bpVal a b c0 d0 k t)).filter
      (fun y => -(c0 : ℝ) ≤ y ∧ y ≤ (d0 : ℝ))
  have hmc0 : -(c0 : ℝ) ∈ K := by
    simp only [K, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨⟨⟨0, by omega⟩, ?_⟩, le_rfl, hcd⟩
    simp [bpVal, bpNum, bpDen]
  have hd0K : (d0 : ℝ) ∈ K := by
    simp only [K, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨⟨⟨1, by omega⟩, ?_⟩, hcd, le_rfl⟩
    simp [bpVal, bpNum, bpDen]
  have hK_mem : ∀ y ∈ K, y ∈ IntermediateField.adjoin ℚ ({t} : Set ℝ) := by
    intro y hy
    simp only [K, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hy
    rcases hy.1 with ⟨k, rfl⟩
    exact bpVal_mem_adjoin a b c0 d0 k t
  have hL_nodup : (K.sort (· ≤ ·)).Nodup := K.sort_nodup (· ≤ ·)
  have hL_sorted : (K.sort (· ≤ ·)).Pairwise (· ≤ ·) := K.pairwise_sort (· ≤ ·)
  have hL_mem : ∀ x, x ∈ K.sort (· ≤ ·) ↔ x ∈ K := fun x => K.mem_sort (· ≤ ·)
  generalize hLdef : K.sort (· ≤ ·) = L at hL_nodup hL_sorted hL_mem
  have hL_lt : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hL_sorted ⊢
    intro i j hi hj hij
    exact lt_of_le_of_ne (hL_sorted i j hi hj hij)
      (fun heq => Nat.ne_of_lt hij (hL_nodup.getElem_inj_iff.mp heq))
  have hL_ne : L ≠ [] := by
    intro hemp
    have : -(c0 : ℝ) ∈ L := (hL_mem _).mpr hmc0
    rw [hemp] at this; exact List.not_mem_nil this
  have hlen : 0 < L.length := List.length_pos_of_ne_nil hL_ne
  have h0_eq : L[0]'hlen = -(c0 : ℝ) := by
    apply le_antisymm
    · rcases List.getElem_of_mem ((hL_mem _).mpr hmc0) with ⟨j, hj, hjeq⟩
      rw [← hjeq]
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · exact le_rfl
      · exact le_of_lt (List.pairwise_iff_getElem.mp hL_lt 0 j hlen hj hjpos)
    · exact (Finset.mem_filter.mp ((hL_mem _).mp (List.getElem_mem hlen))).2.1
  have hlast_eq : L[L.length - 1]'(by omega) = (d0 : ℝ) := by
    apply le_antisymm
    · exact (Finset.mem_filter.mp ((hL_mem _).mp (List.getElem_mem (by omega)))).2.2
    · rcases List.getElem_of_mem ((hL_mem _).mpr hd0K) with ⟨j, hj, hjeq⟩
      rw [← hjeq]
      by_cases hlast : j = L.length - 1
      · subst hlast; exact le_rfl
      · exact le_of_lt (List.pairwise_iff_getElem.mp hL_lt j (L.length - 1) hj (by omega) (by omega))
  have hL_cover : ∀ k : Fin 14, 2 ≤ k.1 →
      ∀ n (hn0 : n < L.length) (hn1 : n + 1 < L.length),
        bpVal a b c0 d0 k t ∉ Set.Ioo (L[n]'hn0) (L[n + 1]'hn1) := by
    intro k _ n hn0 hn1 hyo
    have hlo : -(c0 : ℝ) ≤ bpVal a b c0 d0 k t := by
      have h0 := (Finset.mem_filter.mp ((hL_mem _).mp (List.getElem_mem hn0))).2.1
      linarith [hyo.1]
    have hhi : bpVal a b c0 d0 k t ≤ (d0 : ℝ) := by
      have h1 := (Finset.mem_filter.mp ((hL_mem _).mp (List.getElem_mem hn1))).2.2
      linarith [hyo.2]
    have hmemK : bpVal a b c0 d0 k t ∈ K := by
      simp only [K, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨k, rfl⟩, hlo, hhi⟩
    rcases List.getElem_of_mem ((hL_mem _).mpr hmemK) with ⟨j, hj, hjeq⟩
    rcases lt_trichotomy j n with hjn | rfl | hnj
    · have := List.pairwise_iff_getElem.mp hL_lt j n hj hn0 hjn; linarith [hyo.1]
    · linarith [hyo.1]
    · rcases eq_or_lt_of_le (show n + 1 ≤ j by omega) with rfl | hltj
      · linarith [hyo.2]
      · have := List.pairwise_iff_getElem.mp hL_lt (n + 1) j hn1 hj hltj; linarith [hyo.2]
  have hres := list_piece_integral_mem_adjoin ha hb hc hd ht0 ht1 htm1 L hL_lt
    (fun y hy => hK_mem y ((hL_mem y).mp hy)) hL_cover (L.length - 1) (by omega)
  rwa [h0_eq, hlast_eq] at hres

/-! Key rational-degree-4 clearing identities for the miracle slope-jump formula! -/

lemma clear_lineVal_at_const (a b c0 d0 y0 : ℚ) (i : Fin 6) :
    ∃ P : ℚ[X], P.natDegree ≤ 4 ∧
      ∀ t : ℝ, t ≠ 0 → t ≠ 1 → t ≠ -1 →
        lineVal a b c0 d0 t y0 i * (4 * (t - t ^ 3)) = Polynomial.aeval t P := by
  have hden : ∀ t : ℝ, t ≠ 0 → t ≠ 1 → t ≠ -1 →
      (1 - t ^ 2 ≠ 0) ∧ (1 + t ^ 2 ≠ 0) ∧ (2 * t ≠ 0) := by
    intro t ht0 ht1 htm1
    refine ⟨?_, by nlinarith, mul_ne_zero two_ne_zero ht0⟩
    intro h; rcases sq_eq_one_iff.mp (show t ^ 2 = 1 by linarith) with rfl | rfl <;> contradiction
  fin_cases i
  · refine ⟨C (-a) * (4 * (X - X ^ 3)), by compute_degree!, ?_⟩
    intro t _ _ _
    simp only [lineVal, map_mul, map_sub, map_pow, map_ofNat, Polynomial.aeval_C,
      Polynomial.aeval_X, eq_ratCast, Rat.cast_neg]
  · refine ⟨C b * (4 * (X - X ^ 3)), by compute_degree!, ?_⟩
    intro t _ _ _
    simp only [lineVal, map_mul, map_sub, map_pow, map_ofNat, Polynomial.aeval_C,
      Polynomial.aeval_X, eq_ratCast]
  · refine ⟨(C y0 * (2 * X) - C a * (1 + X ^ 2)) * (4 * X), by compute_degree!, ?_⟩
    intro t ht0 ht1 htm1
    rcases hden t ht0 ht1 htm1 with ⟨h1m, h1p, h2t⟩
    simp only [lineVal, coT, siT, map_mul, map_sub, map_add, map_pow, map_one, map_ofNat,
      Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
    field_simp [h1m, h1p]
  · refine ⟨(C y0 * (2 * X) + C b * (1 + X ^ 2)) * (4 * X), by compute_degree!, ?_⟩
    intro t ht0 ht1 htm1
    rcases hden t ht0 ht1 htm1 with ⟨h1m, h1p, h2t⟩
    simp only [lineVal, coT, siT, map_mul, map_sub, map_add, map_pow, map_one, map_ofNat,
      Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
    field_simp [h1m, h1p]
  · refine ⟨(-(C y0 * (1 - X ^ 2)) - C d0 * (1 + X ^ 2)) * (2 * (1 - X ^ 2)), by compute_degree!, ?_⟩
    intro t ht0 ht1 htm1
    rcases hden t ht0 ht1 htm1 with ⟨h1m, h1p, h2t⟩
    simp only [lineVal, coT, siT, map_mul, map_sub, map_add, map_neg, map_pow, map_one, map_ofNat,
      Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
    field_simp [h1m, h1p, h2t]; ring
  · refine ⟨(-(C y0 * (1 - X ^ 2)) + C c0 * (1 + X ^ 2)) * (2 * (1 - X ^ 2)), by compute_degree!, ?_⟩
    intro t ht0 ht1 htm1
    rcases hden t ht0 ht1 htm1 with ⟨h1m, h1p, h2t⟩
    simp only [lineVal, coT, siT, map_mul, map_sub, map_add, map_neg, map_pow, map_one, map_ofNat,
      Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
    field_simp [h1m, h1p, h2t]; ring

lemma clear_lineSlope (i : Fin 6) :
    ∃ P : ℚ[X], P.natDegree ≤ 4 ∧
      ∀ t : ℝ, t ≠ 0 → t ≠ 1 → t ≠ -1 →
        lineSlope t i * (4 * (t - t ^ 3)) = Polynomial.aeval t P := by
  have hden : ∀ t : ℝ, t ≠ 0 → t ≠ 1 → t ≠ -1 →
      (1 - t ^ 2 ≠ 0) ∧ (1 + t ^ 2 ≠ 0) ∧ (2 * t ≠ 0) := by
    intro t ht0 ht1 htm1
    refine ⟨?_, by nlinarith, mul_ne_zero two_ne_zero ht0⟩
    intro h; rcases sq_eq_one_iff.mp (show t ^ 2 = 1 by linarith) with rfl | rfl <;> contradiction
  fin_cases i
  · refine ⟨0, by simp, fun t _ _ _ => by simp [lineSlope]⟩
  · refine ⟨0, by simp, fun t _ _ _ => by simp [lineSlope]⟩
  · refine ⟨8 * X ^ 2, by compute_degree!, ?_⟩
    intro t ht0 ht1 htm1; rcases hden t ht0 ht1 htm1 with ⟨h1m, h1p, h2t⟩
    simp only [lineSlope, coT, siT, map_mul, map_pow, map_ofNat, Polynomial.aeval_X]
    field_simp [h1m, h1p]; ring
  · refine ⟨8 * X ^ 2, by compute_degree!, ?_⟩
    intro t ht0 ht1 htm1; rcases hden t ht0 ht1 htm1 with ⟨h1m, h1p, h2t⟩
    simp only [lineSlope, coT, siT, map_mul, map_pow, map_ofNat, Polynomial.aeval_X]
    field_simp [h1m, h1p]; ring
  · refine ⟨-(2 * (1 - X ^ 2) ^ 2), by compute_degree!, ?_⟩
    intro t ht0 ht1 htm1; rcases hden t ht0 ht1 htm1 with ⟨h1m, h1p, h2t⟩
    simp only [lineSlope, coT, siT, map_neg, map_mul, map_sub, map_pow, map_one, map_ofNat, Polynomial.aeval_X]
    field_simp [h1m, h1p, h2t]; ring
  · refine ⟨-(2 * (1 - X ^ 2) ^ 2), by compute_degree!, ?_⟩
    intro t ht0 ht1 htm1; rcases hden t ht0 ht1 htm1 with ⟨h1m, h1p, h2t⟩
    simp only [lineSlope, coT, siT, map_neg, map_mul, map_sub, map_pow, map_one, map_ofNat, Polynomial.aeval_X]
    field_simp [h1m, h1p, h2t]; ring

/-- The miracle identity: for EVERY breakpoint `k ∈ {2..13}` with crossing pair `(p, q) = bpPair k`,
    `((lineSlope t p - lineSlope t q) / 2) * (d0 - bpVal k t)^2 * (4 * (t - t^3))`
    is a polynomial in `ℚ[X]` of degree `≤ 4`! -/
lemma clear_bp_jump (a b c0 d0 : ℚ) (k : Fin 14) (hk : 2 ≤ k.1) :
    ∃ P : ℚ[X], P.natDegree ≤ 4 ∧
      ∀ t : ℝ, t ≠ 0 → t ≠ 1 → t ≠ -1 →
        ((lineSlope t (bpPair k).1 - lineSlope t (bpPair k).2) / 2) *
          ((d0 : ℝ) - bpVal a b c0 d0 k t) ^ 2 * (4 * (t - t ^ 3)) =
        Polynomial.aeval t P := by
  have hden : ∀ t : ℝ, t ≠ 0 → t ≠ 1 → t ≠ -1 →
      (1 - t ^ 2 ≠ 0) ∧ (1 + t ^ 2 ≠ 0) ∧ (2 * t ≠ 0) := by
    intro t ht0 ht1 htm1
    refine ⟨?_, by nlinarith, mul_ne_zero two_ne_zero ht0⟩
    intro h; rcases sq_eq_one_iff.mp (show t ^ 2 = 1 by linarith) with rfl | rfl <;> contradiction
  fin_cases k
  · simp at hk
  · simp at hk
  -- Type 2 (k = 2, 3, 4, 5): slope jump = -si/co, d0 - y = (2*d0*t - num) / (2*t)
  --   (-si/(2*co)) * (Q/(2*t))^2 * 4*t*(1-t^2) = -(Q^2)
  · refine ⟨-(C d0 * (2 * X) - bpNum a b c0 d0 ⟨2, by omega⟩) ^ 2, ?_, ?_⟩
    · have h := bpNum_deg_le_two a b c0 d0 ⟨2, by omega⟩
      have h1 : (C d0 * (2 * X) - bpNum a b c0 d0 ⟨2, by omega⟩).natDegree ≤ 2 :=
        le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by compute_degree!) h)
      rw [Polynomial.natDegree_neg]
      exact le_trans Polynomial.natDegree_pow_le (by omega)
    · intro t ht0 ht1 htm1; rcases hden t ht0 ht1 htm1 with ⟨h1m, h1p, h2t⟩
      simp only [bpPair, lineSlope, bpVal, bpNum, bpDen, coT, siT,
        map_neg, map_pow, map_sub, map_add, map_mul, map_one, map_ofNat,
        Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
      field_simp [h1m, h1p, h2t]; ring
  · refine ⟨-(C d0 * (2 * X) - bpNum a b c0 d0 ⟨3, by omega⟩) ^ 2, ?_, ?_⟩
    · have h := bpNum_deg_le_two a b c0 d0 ⟨3, by omega⟩
      have h1 : (C d0 * (2 * X) - bpNum a b c0 d0 ⟨3, by omega⟩).natDegree ≤ 2 :=
        le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by compute_degree!) h)
      rw [Polynomial.natDegree_neg]
      exact le_trans Polynomial.natDegree_pow_le (by omega)
    · intro t ht0 ht1 htm1; rcases hden t ht0 ht1 htm1 with ⟨h1m, h1p, h2t⟩
      simp only [bpPair, lineSlope, bpVal, bpNum, bpDen, coT, siT,
        map_neg, map_pow, map_sub, map_add, map_mul, map_one, map_ofNat,
        Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
      field_simp [h1m, h1p, h2t]; ring
  · refine ⟨-(C d0 * (2 * X) - bpNum a b c0 d0 ⟨4, by omega⟩) ^ 2, ?_, ?_⟩
    · have h := bpNum_deg_le_two a b c0 d0 ⟨4, by omega⟩
      have h1 : (C d0 * (2 * X) - bpNum a b c0 d0 ⟨4, by omega⟩).natDegree ≤ 2 :=
        le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by compute_degree!) h)
      rw [Polynomial.natDegree_neg]
      exact le_trans Polynomial.natDegree_pow_le (by omega)
    · intro t ht0 ht1 htm1; rcases hden t ht0 ht1 htm1 with ⟨h1m, h1p, h2t⟩
      simp only [bpPair, lineSlope, bpVal, bpNum, bpDen, coT, siT,
        map_neg, map_pow, map_sub, map_add, map_mul, map_one, map_ofNat,
        Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
      field_simp [h1m, h1p, h2t]; ring
  · refine ⟨-(C d0 * (2 * X) - bpNum a b c0 d0 ⟨5, by omega⟩) ^ 2, ?_, ?_⟩
    · have h := bpNum_deg_le_two a b c0 d0 ⟨5, by omega⟩
      have h1 : (C d0 * (2 * X) - bpNum a b c0 d0 ⟨5, by omega⟩).natDegree ≤ 2 :=
        le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by compute_degree!) h)
      rw [Polynomial.natDegree_neg]
      exact le_trans Polynomial.natDegree_pow_le (by omega)
    · intro t ht0 ht1 htm1; rcases hden t ht0 ht1 htm1 with ⟨h1m, h1p, h2t⟩
      simp only [bpPair, lineSlope, bpVal, bpNum, bpDen, coT, siT,
        map_neg, map_pow, map_sub, map_add, map_mul, map_one, map_ofNat,
        Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
      field_simp [h1m, h1p, h2t]; ring
  -- Type 3 (k = 6, 7, 8, 9): slope jump = +co/si, d0 - y = (d0*(1-t^2) - num)/(1-t^2)
  --   (co/(2*si)) * (Q/(1-t^2))^2 * 4*t*(1-t^2) = Q^2
  · refine ⟨(C d0 * (1 - X ^ 2) - bpNum a b c0 d0 ⟨6, by omega⟩) ^ 2, ?_, ?_⟩
    · have h := bpNum_deg_le_two a b c0 d0 ⟨6, by omega⟩
      have h1 : (C d0 * (1 - X ^ 2) - bpNum a b c0 d0 ⟨6, by omega⟩).natDegree ≤ 2 :=
        le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by compute_degree!) h)
      exact le_trans Polynomial.natDegree_pow_le (by omega)
    · intro t ht0 ht1 htm1; rcases hden t ht0 ht1 htm1 with ⟨h1m, h1p, h2t⟩
      simp only [bpPair, lineSlope, bpVal, bpNum, bpDen, coT, siT,
        map_neg, map_pow, map_sub, map_add, map_mul, map_one, map_ofNat,
        Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
      field_simp [h1m, h1p, h2t]; ring
  · refine ⟨(C d0 * (1 - X ^ 2) - bpNum a b c0 d0 ⟨7, by omega⟩) ^ 2, ?_, ?_⟩
    · have h := bpNum_deg_le_two a b c0 d0 ⟨7, by omega⟩
      have h1 : (C d0 * (1 - X ^ 2) - bpNum a b c0 d0 ⟨7, by omega⟩).natDegree ≤ 2 :=
        le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by compute_degree!) h)
      exact le_trans Polynomial.natDegree_pow_le (by omega)
    · intro t ht0 ht1 htm1; rcases hden t ht0 ht1 htm1 with ⟨h1m, h1p, h2t⟩
      simp only [bpPair, lineSlope, bpVal, bpNum, bpDen, coT, siT,
        map_neg, map_pow, map_sub, map_add, map_mul, map_one, map_ofNat,
        Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
      field_simp [h1m, h1p, h2t]; ring
  · refine ⟨(C d0 * (1 - X ^ 2) - bpNum a b c0 d0 ⟨8, by omega⟩) ^ 2, ?_, ?_⟩
    · have h := bpNum_deg_le_two a b c0 d0 ⟨8, by omega⟩
      have h1 : (C d0 * (1 - X ^ 2) - bpNum a b c0 d0 ⟨8, by omega⟩).natDegree ≤ 2 :=
        le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by compute_degree!) h)
      exact le_trans Polynomial.natDegree_pow_le (by omega)
    · intro t ht0 ht1 htm1; rcases hden t ht0 ht1 htm1 with ⟨h1m, h1p, h2t⟩
      simp only [bpPair, lineSlope, bpVal, bpNum, bpDen, coT, siT,
        map_neg, map_pow, map_sub, map_add, map_mul, map_one, map_ofNat,
        Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
      field_simp [h1m, h1p, h2t]; ring
  · refine ⟨(C d0 * (1 - X ^ 2) - bpNum a b c0 d0 ⟨9, by omega⟩) ^ 2, ?_, ?_⟩
    · have h := bpNum_deg_le_two a b c0 d0 ⟨9, by omega⟩
      have h1 : (C d0 * (1 - X ^ 2) - bpNum a b c0 d0 ⟨9, by omega⟩).natDegree ≤ 2 :=
        le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by compute_degree!) h)
      exact le_trans Polynomial.natDegree_pow_le (by omega)
    · intro t ht0 ht1 htm1; rcases hden t ht0 ht1 htm1 with ⟨h1m, h1p, h2t⟩
      simp only [bpPair, lineSlope, bpVal, bpNum, bpDen, coT, siT,
        map_neg, map_pow, map_sub, map_add, map_mul, map_one, map_ofNat,
        Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
      field_simp [h1m, h1p, h2t]; ring
  -- Type 4 (k = 10, 11, 12, 13): slope jump = si/co + co/si = 1/(co*si) = (1+t^2)^2/(2*t*(1-t^2))
  --   ((1+t^2)^2 / (4*t*(1-t^2))) * (Q/(1+t^2))^2 * 4*t*(1-t^2) = Q^2!!
  · refine ⟨(C d0 * (1 + X ^ 2) - bpNum a b c0 d0 ⟨10, by omega⟩) ^ 2, ?_, ?_⟩
    · have h := bpNum_deg_le_two a b c0 d0 ⟨10, by omega⟩
      have h1 : (C d0 * (1 + X ^ 2) - bpNum a b c0 d0 ⟨10, by omega⟩).natDegree ≤ 2 :=
        le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by compute_degree!) h)
      exact le_trans Polynomial.natDegree_pow_le (by omega)
    · intro t ht0 ht1 htm1; rcases hden t ht0 ht1 htm1 with ⟨h1m, h1p, h2t⟩
      simp only [bpPair, lineSlope, bpVal, bpNum, bpDen, coT, siT,
        map_neg, map_pow, map_sub, map_add, map_mul, map_one, map_ofNat,
        Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
      field_simp [h1m, h1p, h2t]; ring
  · refine ⟨(C d0 * (1 + X ^ 2) - bpNum a b c0 d0 ⟨11, by omega⟩) ^ 2, ?_, ?_⟩
    · have h := bpNum_deg_le_two a b c0 d0 ⟨11, by omega⟩
      have h1 : (C d0 * (1 + X ^ 2) - bpNum a b c0 d0 ⟨11, by omega⟩).natDegree ≤ 2 :=
        le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by compute_degree!) h)
      exact le_trans Polynomial.natDegree_pow_le (by omega)
    · intro t ht0 ht1 htm1; rcases hden t ht0 ht1 htm1 with ⟨h1m, h1p, h2t⟩
      simp only [bpPair, lineSlope, bpVal, bpNum, bpDen, coT, siT,
        map_neg, map_pow, map_sub, map_add, map_mul, map_one, map_ofNat,
        Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
      field_simp [h1m, h1p, h2t]; ring
  · refine ⟨(C d0 * (1 + X ^ 2) - bpNum a b c0 d0 ⟨12, by omega⟩) ^ 2, ?_, ?_⟩
    · have h := bpNum_deg_le_two a b c0 d0 ⟨12, by omega⟩
      have h1 : (C d0 * (1 + X ^ 2) - bpNum a b c0 d0 ⟨12, by omega⟩).natDegree ≤ 2 :=
        le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by compute_degree!) h)
      exact le_trans Polynomial.natDegree_pow_le (by omega)
    · intro t ht0 ht1 htm1; rcases hden t ht0 ht1 htm1 with ⟨h1m, h1p, h2t⟩
      simp only [bpPair, lineSlope, bpVal, bpNum, bpDen, coT, siT,
        map_neg, map_pow, map_sub, map_add, map_mul, map_one, map_ofNat,
        Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
      field_simp [h1m, h1p, h2t]; ring
  · refine ⟨(C d0 * (1 + X ^ 2) - bpNum a b c0 d0 ⟨13, by omega⟩) ^ 2, ?_, ?_⟩
    · have h := bpNum_deg_le_two a b c0 d0 ⟨13, by omega⟩
      have h1 : (C d0 * (1 + X ^ 2) - bpNum a b c0 d0 ⟨13, by omega⟩).natDegree ≤ 2 :=
        le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by compute_degree!) h)
      exact le_trans Polynomial.natDegree_pow_le (by omega)
    · intro t ht0 ht1 htm1; rcases hden t ht0 ht1 htm1 with ⟨h1m, h1p, h2t⟩
      simp only [bpPair, lineSlope, bpVal, bpNum, bpDen, coT, siT,
        map_neg, map_pow, map_sub, map_add, map_mul, map_one, map_ofNat,
        Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
      field_simp [h1m, h1p, h2t]; ring

/-- If all 14 breakpoints are pairwise distinct at `t0 ∉ {0, 1, -1}`, then on an open neighborhood
    of `t0`, `overlap W H px py (t, 1) = aeval t P / (8 * (t - t^3))` for some `P ∈ ℚ[X]` of degree `≤ 4`. -/
lemma overlap_local_rational {W H px py : ℚ} (hint : OMA.S_mo_489200.interior W H px py)
    {t0 : ℝ} (ht0 : t0 ≠ 0) (ht1 : t0 ≠ 1) (htm1 : t0 ≠ -1)
    (hdist : ∀ i j : Fin 14, i ≠ j →
      bpVal px (W - px) py (H - py) i t0 ≠ bpVal px (W - px) py (H - py) j t0) :
    ∃ (P : ℚ[X]) (δ : ℝ), P.natDegree ≤ 4 ∧ 0 < δ ∧
      ∀ t ∈ Set.Ioo (t0 - δ) (t0 + δ),
        t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 ∧
        OMA.S_mo_489200.overlap W H px py (t, 1) = Polynomial.aeval t P / (8 * (t - t ^ 3)) := by
  rcases hint with ⟨hpx0, hpxW, hpy0, hpyH⟩
  set a : ℚ := px
  set b : ℚ := W - px
  set c0 : ℚ := py
  set d0 : ℚ := H - py
  have ha : 0 < a := hpx0
  have hb : 0 < b := sub_pos.mpr hpxW
  have hc : 0 < c0 := hpy0
  have hd : 0 < d0 := sub_pos.mpr hpyH
  have hcd : (-(c0 : ℝ)) ≤ (d0 : ℝ) := by
    have : (0 : ℝ) < (c0 : ℝ) := by exact_mod_cast hc
    have : (0 : ℝ) < (d0 : ℝ) := by exact_mod_cast hd
    linarith
  -- Collect the Finset of indices k whose bpVal lies in [-c0, d0] at t0
  set active : Finset (Fin 14) :=
    Finset.univ.filter (fun k => -(c0 : ℝ) ≤ bpVal a b c0 d0 k t0 ∧ bpVal a b c0 d0 k t0 ≤ (d0 : ℝ))
  have h0act : (⟨0, by omega⟩ : Fin 14) ∈ active := by
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
    simp [bpVal, bpNum, bpDen, hcd]
  have h1act : (⟨1, by omega⟩ : Fin 14) ∈ active := by
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
    simp [bpVal, bpNum, bpDen, hcd]
  -- Sort `active` by `bpVal ... t0`
  let rBp : Fin 14 → Fin 14 → Prop := fun i j => bpVal a b c0 d0 i t0 ≤ bpVal a b c0 d0 j t0
  haveI : IsTrans (Fin 14) rBp := ⟨fun _ _ _ => le_trans⟩
  haveI : Std.Antisymm rBp := ⟨fun i j h1 h2 => by
    by_contra hne; exact hdist i j hne (le_antisymm h1 h2)⟩
  haveI : Std.Total rBp := ⟨fun i j => le_total _ _⟩
  set idxList : List (Fin 14) := active.sort rBp
  have hidx_nodup : idxList.Nodup := active.sort_nodup rBp
  have hidx_mem : ∀ k, k ∈ idxList ↔ k ∈ active := fun k => active.mem_sort rBp
  have hidx_sorted : idxList.Pairwise rBp := active.pairwise_sort rBp
  have hidx_lt : idxList.Pairwise (fun i j => bpVal a b c0 d0 i t0 < bpVal a b c0 d0 j t0) := by
    rw [List.pairwise_iff_getElem] at hidx_sorted ⊢
    intro i j hi hj hij
    exact lt_of_le_of_ne (hidx_sorted i j hi hj hij)
      (hdist _ _ (fun heq => Nat.ne_of_lt hij (hidx_nodup.getElem_inj_iff.mp heq)))
  have hidx_ne : idxList ≠ [] := by
    intro h; have := (hidx_mem ⟨0, by omega⟩).mpr h0act; rw [h] at this; exact List.not_mem_nil this
  have hidx_len : 2 ≤ idxList.length := by
    have h0m : (⟨0, by omega⟩ : Fin 14) ∈ idxList := (hidx_mem _).mpr h0act
    have h1m : (⟨1, by omega⟩ : Fin 14) ∈ idxList := (hidx_mem _).mpr h1act
    have hne01 : (⟨0, by omega⟩ : Fin 14) ≠ ⟨1, by omega⟩ := by decide
    rcases List.getElem_of_mem h0m with ⟨i0, hi0, h0eq⟩
    rcases List.getElem_of_mem h1m with ⟨i1, hi1, h1eq⟩
    have : i0 ≠ i1 := by intro h; subst h; exact hne01 (h0eq.symm.trans h1eq)
    omega
  have hidx_first : idxList[0]'(by omega) = ⟨0, by omega⟩ := by
    by_contra hne
    have hmem0 : (⟨0, by omega⟩ : Fin 14) ∈ idxList := (hidx_mem _).mpr h0act
    rcases List.getElem_of_mem hmem0 with ⟨j, hj, hjeq⟩
    have hjpos : 0 < j := by
      rcases Nat.eq_zero_or_pos j with rfl | hp
      · exact absurd hjeq hne
      · exact hp
    have hlt := List.pairwise_iff_getElem.mp hidx_lt 0 j (by omega) hj hjpos
    rw [hjeq] at hlt
    have hbp0 : bpVal a b c0 d0 ⟨0, by omega⟩ t0 = -(c0 : ℝ) := by simp [bpVal, bpNum, bpDen]
    have hge : -(c0 : ℝ) ≤ bpVal a b c0 d0 (idxList[0]'(by omega)) t0 :=
      (Finset.mem_filter.mp ((hidx_mem _).mp (List.getElem_mem (by omega)))).2.1
    linarith
  have hidx_last : idxList[idxList.length - 1]'(by omega) = ⟨1, by omega⟩ := by
    by_contra hne
    have hmem1 : (⟨1, by omega⟩ : Fin 14) ∈ idxList := (hidx_mem _).mpr h1act
    rcases List.getElem_of_mem hmem1 with ⟨j, hj, hjeq⟩
    have hjlt : j < idxList.length - 1 := by
      have : j ≠ idxList.length - 1 := by intro h; subst h; exact hne hjeq
      omega
    have hlt := List.pairwise_iff_getElem.mp hidx_lt j (idxList.length - 1) hj (by omega) hjlt
    rw [hjeq] at hlt
    have hbp1 : bpVal a b c0 d0 ⟨1, by omega⟩ t0 = (d0 : ℝ) := by simp [bpVal, bpNum, bpDen]
    have hle : bpVal a b c0 d0 (idxList[idxList.length - 1]'(by omega)) t0 ≤ (d0 : ℝ) :=
      (Finset.mem_filter.mp ((hidx_mem _).mp (List.getElem_mem (by omega)))).2.2
    linarith
  -- Choose neighborhood U of t0 where:
  -- (1) t ∉ {0, 1, -1} and coT t, siT t keep their signs
  -- (2) all pairs of breakpoints keep their strict ordering from t0
  -- (3) on each consecutive subinterval's midpoint, all 6 lines keep their strict ordering from t0
  have hU_avoid : ∀ᶠ t in nhds t0, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 ∧
      (0 < coT t ↔ 0 < coT t0) ∧ (0 < siT t ↔ 0 < siT t0) := by
    have hco0 : coT t0 ≠ 0 := by
      unfold coT
      apply div_ne_zero
      · intro h; rcases sq_eq_one_iff.mp (show t0 ^ 2 = 1 by linarith) with rfl | rfl <;> contradiction
      · nlinarith
    have hsi0 : siT t0 ≠ 0 := by
      unfold siT; exact div_ne_zero (mul_ne_zero two_ne_zero ht0) (by nlinarith)
    have hc_co : ContinuousAt coT t0 := by
      unfold coT; exact (continuous_const.sub (continuous_pow 2)).continuousAt.div
        (continuous_const.add (continuous_pow 2)).continuousAt (by nlinarith)
    have hc_si : ContinuousAt siT t0 := by
      unfold siT; exact (continuous_const.mul continuous_id).continuousAt.div
        (continuous_const.add (continuous_pow 2)).continuousAt (by nlinarith)
    have h1 : ∀ᶠ t in nhds t0, t ≠ 0 := isOpen_ne.mem_nhds ht0
    have h2 : ∀ᶠ t in nhds t0, t ≠ 1 := isOpen_ne.mem_nhds ht1
    have h3 : ∀ᶠ t in nhds t0, t ≠ -1 := isOpen_ne.mem_nhds htm1
    have h4 : ∀ᶠ t in nhds t0, 0 < coT t ↔ 0 < coT t0 := by
      rcases lt_or_gt_of_ne hco0 with hneg | hpos
      · filter_upwards [hc_co.eventually (gt_mem_nhds hneg)] with t ht
        exact ⟨fun h => absurd (lt_trans h ht) (lt_irrefl 0), fun h => absurd (lt_trans h hneg) (lt_irrefl 0)⟩
      · filter_upwards [hc_co.eventually (lt_mem_nhds hpos)] with t ht
        exact ⟨fun _ => hpos, fun _ => ht⟩
    have h5 : ∀ᶠ t in nhds t0, 0 < siT t ↔ 0 < siT t0 := by
      rcases lt_or_gt_of_ne hsi0 with hneg | hpos
      · filter_upwards [hc_si.eventually (gt_mem_nhds hneg)] with t ht
        exact ⟨fun h => absurd (lt_trans h ht) (lt_irrefl 0), fun h => absurd (lt_trans h hneg) (lt_irrefl 0)⟩
      · filter_upwards [hc_si.eventually (lt_mem_nhds hpos)] with t ht
        exact ⟨fun _ => hpos, fun _ => ht⟩
    filter_upwards [h1, h2, h3, h4, h5] with t h1 h2 h3 h4 h5 using ⟨h1, h2, h3, h4, h5⟩
  have hU_bp : ∀ᶠ t in nhds t0, ∀ i j : Fin 14,
      (bpVal a b c0 d0 i t0 < bpVal a b c0 d0 j t0 →
        bpVal a b c0 d0 i t < bpVal a b c0 d0 j t) := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    by_cases hij : bpVal a b c0 d0 i t0 < bpVal a b c0 d0 j t0
    · have hc := (continuousAt_bpVal a b c0 d0 j ht0 ht1 htm1).sub
        (continuousAt_bpVal a b c0 d0 i ht0 ht1 htm1)
      have hpos : 0 < bpVal a b c0 d0 j t0 - bpVal a b c0 d0 i t0 := sub_pos.mpr hij
      filter_upwards [hc.eventually (lt_mem_nhds hpos)] with t ht _
      simp only [Pi.sub_apply] at ht; linarith
    · exact Filter.Eventually.of_forall (fun _ h => absurd h hij)
  -- Midpoint line ordering on each consecutive pair `(idxList[k], idxList[k+1])`
  set M : ℕ := idxList.length - 1
  have hM : 1 ≤ M := by omega
  let midFn : Fin M → ℝ → ℝ := fun k t =>
    (bpVal a b c0 d0 (idxList[k.1]'(by omega)) t +
     bpVal a b c0 d0 (idxList[k.1 + 1]'(by omega)) t) / 2
  have hmid_cont : ∀ k : Fin M, ContinuousAt (midFn k) t0 := by
    intro k
    exact ((continuousAt_bpVal a b c0 d0 _ ht0 ht1 htm1).add
      (continuousAt_bpVal a b c0 d0 _ ht0 ht1 htm1)).div_const 2
  have hline_cont : ∀ (k : Fin M) (i : Fin 6),
      ContinuousAt (fun t => lineVal a b c0 d0 t (midFn k t) i) t0 := by
    intro k i
    have hco0 : coT t0 ≠ 0 := by
      unfold coT; apply div_ne_zero
      · intro h; rcases sq_eq_one_iff.mp (show t0 ^ 2 = 1 by linarith) with rfl | rfl <;> contradiction
      · nlinarith
    have hsi0 : siT t0 ≠ 0 := by
      unfold siT; exact div_ne_zero (mul_ne_zero two_ne_zero ht0) (by nlinarith)
    have hc_co : ContinuousAt coT t0 := by
      unfold coT; exact (continuous_const.sub (continuous_pow 2)).continuousAt.div
        (continuous_const.add (continuous_pow 2)).continuousAt (by nlinarith)
    have hc_si : ContinuousAt siT t0 := by
      unfold siT; exact (continuous_const.mul continuous_id).continuousAt.div
        (continuous_const.add (continuous_pow 2)).continuousAt (by nlinarith)
    have hm := hmid_cont k
    fin_cases i <;> simp only [lineVal]
    · exact continuousAt_const
    · exact continuousAt_const
    · exact ((hc_si.mul hm).sub continuousAt_const).div hc_co hco0
    · exact ((hc_si.mul hm).add continuousAt_const).div hc_co hco0
    · exact ((hc_co.neg.mul hm).sub continuousAt_const).div hc_si hsi0
    · exact ((hc_co.neg.mul hm).add continuousAt_const).div hc_si hsi0
  have hU_mid : ∀ᶠ t in nhds t0, ∀ (k : Fin M) (i j : Fin 6),
      (lineVal a b c0 d0 t0 (midFn k t0) i < lineVal a b c0 d0 t0 (midFn k t0) j →
        lineVal a b c0 d0 t (midFn k t) i < lineVal a b c0 d0 t (midFn k t) j) := by
    rw [Filter.eventually_all]; intro k
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all]; intro j
    by_cases hlt : lineVal a b c0 d0 t0 (midFn k t0) i < lineVal a b c0 d0 t0 (midFn k t0) j
    · have hc := (hline_cont k j).sub (hline_cont k i)
      filter_upwards [hc.eventually (lt_mem_nhds (sub_pos.mpr hlt))] with t ht _
      simp only [Pi.sub_apply] at ht; linarith
    · exact Filter.Eventually.of_forall (fun _ h => absurd h hlt)
  have hU_all : ∀ᶠ t in nhds t0,
      (t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 ∧ (0 < coT t ↔ 0 < coT t0) ∧ (0 < siT t ↔ 0 < siT t0)) ∧
      (∀ i j : Fin 14, bpVal a b c0 d0 i t0 < bpVal a b c0 d0 j t0 →
        bpVal a b c0 d0 i t < bpVal a b c0 d0 j t) ∧
      (∀ (k : Fin M) (i j : Fin 6),
        lineVal a b c0 d0 t0 (midFn k t0) i < lineVal a b c0 d0 t0 (midFn k t0) j →
        lineVal a b c0 d0 t (midFn k t) i < lineVal a b c0 d0 t (midFn k t) j) := by
    filter_upwards [hU_avoid, hU_bp, hU_mid] with t h1 h2 h3 using ⟨h1, h2, h3⟩
  rcases Metric.eventually_nhds_iff.mp hU_all with ⟨δ, hδ_pos, hδ⟩
  -- For each piece k : Fin M, identify the fixed (l_k, u_k, active_k) at t0!
  have hpiece_at_t0 : ∀ k : Fin M,
      ∃ (l u : Fin 6) (act : Bool),
        (∀ t ∈ Set.Ioo (t0 - δ) (t0 + δ), ∀ y ∈ Set.Icc (bpVal a b c0 d0 (idxList[k.1]'(by omega)) t)
            (bpVal a b c0 d0 (idxList[k.1 + 1]'(by omega)) t),
          sliceL a b c0 d0 (coT t) (siT t) y = lineVal a b c0 d0 t y l ∧
          sliceU a b c0 d0 (coT t) (siT t) y = lineVal a b c0 d0 t y u ∧
          sliceLen a b c0 d0 (coT t) (siT t) y =
            if act then lineVal a b c0 d0 t y u - lineVal a b c0 d0 t y l else 0) ∧
        (∀ i : Fin 6, i ≠ l →
          lineVal a b c0 d0 t0 (midFn k t0) i ≠ lineVal a b c0 d0 t0 (midFn k t0) l) ∧
        (∀ i : Fin 6, i ≠ u →
          lineVal a b c0 d0 t0 (midFn k t0) i ≠ lineVal a b c0 d0 t0 (midFn k t0) u) := by
    intro k
    have hlt0 : bpVal a b c0 d0 (idxList[k.1]'(by omega)) t0 <
        bpVal a b c0 d0 (idxList[k.1 + 1]'(by omega)) t0 :=
      List.pairwise_iff_getElem.mp hidx_lt k.1 (k.1 + 1) (by omega) (by omega) (Nat.lt_succ_self _)
    have hfree0 : ∀ r : Fin 14, 2 ≤ r.1 →
        bpVal a b c0 d0 r t0 ∉ Set.Ioo (bpVal a b c0 d0 (idxList[k.1]'(by omega)) t0)
          (bpVal a b c0 d0 (idxList[k.1 + 1]'(by omega)) t0) := by
      intro r _ hyo
      have hlo : -(c0 : ℝ) ≤ bpVal a b c0 d0 r t0 := by
        have h0 := (Finset.mem_filter.mp ((hidx_mem _).mp (List.getElem_mem (show k.1 < idxList.length by omega)))).2.1
        linarith [hyo.1]
      have hhi : bpVal a b c0 d0 r t0 ≤ (d0 : ℝ) := by
        have h1 := (Finset.mem_filter.mp ((hidx_mem _).mp (List.getElem_mem (show k.1 + 1 < idxList.length by omega)))).2.2
        linarith [hyo.2]
      have hmem : r ∈ idxList := (hidx_mem r).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlo, hhi⟩)
      rcases List.getElem_of_mem hmem with ⟨j, hj, hjeq⟩
      rcases lt_trichotomy j k.1 with hjk | rfl | hkj
      · have := List.pairwise_iff_getElem.mp hidx_lt j k.1 hj (by omega) hjk
        rw [hjeq] at this; linarith [hyo.1]
      · rw [hjeq] at hyo; linarith [hyo.1]
      · rcases eq_or_lt_of_le (show k.1 + 1 ≤ j by omega) with rfl | hltj
        · rw [hjeq] at hyo; linarith [hyo.2]
        · have := List.pairwise_iff_getElem.mp hidx_lt (k.1 + 1) j (by omega) hj hltj
          rw [hjeq] at this; linarith [hyo.2]
    have hneq_mid : ∀ i j : Fin 6, i ≠ j →
        lineVal a b c0 d0 t0 (midFn k t0) i ≠ lineVal a b c0 d0 t0 (midFn k t0) j := by
      intro i j hij heq
      rcases lineVal_eq_exists_bp ha hb hc hd ht0 ht1 htm1 hij heq with ⟨r, hr2, _, hreq⟩
      exact hfree0 r hr2 (by rw [← hreq]; dsimp only [midFn]; exact ⟨by linarith, by linarith⟩)
    rcases sliceLen_piece_eq ha hb hc hd ht0 ht1 htm1 hlt0 hfree0 with ⟨l, u, hl0, hu0, hlen0⟩
    -- Determine act : Bool from hlen0
    set act : Bool := decide (lineVal a b c0 d0 t0 (midFn k t0) l < lineVal a b c0 d0 t0 (midFn k t0) u)
    refine ⟨l, u, act, ?_, fun i hi => hneq_mid i l hi, fun i hi => hneq_mid i u hi⟩
    intro t ht
    have hdist_t : dist t t0 < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
    rcases hδ hdist_t with ⟨⟨ht0', ht1', htm1', hcosign, hsisign⟩, hbp_ord, hmid_ord⟩
    have hlt_t : bpVal a b c0 d0 (idxList[k.1]'(by omega)) t <
        bpVal a b c0 d0 (idxList[k.1 + 1]'(by omega)) t := hbp_ord _ _ hlt0
    have hfree_t : ∀ r : Fin 14, 2 ≤ r.1 →
        bpVal a b c0 d0 r t ∉ Set.Ioo (bpVal a b c0 d0 (idxList[k.1]'(by omega)) t)
          (bpVal a b c0 d0 (idxList[k.1 + 1]'(by omega)) t) := by
      intro r hr2 hyo
      rcases lt_or_gt_of_ne (hdist r (idxList[k.1]'(by omega)) (by
        intro h; rw [h] at hyo; linarith [hyo.1])) with h1 | h2
      · have := hbp_ord _ _ h1; linarith [hyo.1]
      · rcases lt_or_gt_of_ne (hdist r (idxList[k.1 + 1]'(by omega)) (by
          intro h; rw [h] at hyo; linarith [hyo.2])) with h3 | h4
        · exact hfree0 r hr2 ⟨h2, h3⟩
        · have := hbp_ord _ _ h4; linarith [hyo.2]
    have hord_t := lineVal_no_crossing_on_Ioo ha hb hc hd ht0' ht1' htm1' hlt_t hfree_t
    have hmid_in : midFn k t ∈ Set.Icc (bpVal a b c0 d0 (idxList[k.1]'(by omega)) t)
        (bpVal a b c0 d0 (idxList[k.1 + 1]'(by omega)) t) := ⟨by dsimp only [midFn]; linarith, by dsimp only [midFn]; linarith⟩
    have hmid_in0 : midFn k t0 ∈ Set.Icc (bpVal a b c0 d0 (idxList[k.1]'(by omega)) t0)
        (bpVal a b c0 d0 (idxList[k.1 + 1]'(by omega)) t0) := ⟨by dsimp only [midFn]; linarith, by dsimp only [midFn]; linarith⟩
    -- Transfer ordering of any pair (i, j) from midFn k t0 to the whole interval at t!
    have htrans : ∀ i j : Fin 6,
        lineVal a b c0 d0 t0 (midFn k t0) i ≤ lineVal a b c0 d0 t0 (midFn k t0) j →
        ∀ y ∈ Set.Icc (bpVal a b c0 d0 (idxList[k.1]'(by omega)) t)
            (bpVal a b c0 d0 (idxList[k.1 + 1]'(by omega)) t),
          lineVal a b c0 d0 t y i ≤ lineVal a b c0 d0 t y j := by
      intro i j hij
      by_cases heq : i = j
      · subst heq; intro y _; exact le_rfl
      · have hlt_ij : lineVal a b c0 d0 t0 (midFn k t0) i < lineVal a b c0 d0 t0 (midFn k t0) j :=
          lt_of_le_of_ne hij (hneq_mid i j heq)
        have hlt_ij_t := hmid_ord k i j hlt_ij
        rcases hord_t i j with hle | hge
        · exact hle
        · exact absurd (hge (midFn k t) hmid_in) (not_le_of_gt hlt_ij_t)
    -- Verify l is the max of {0, iL1, iL2} at t0 and hence at t
    set iL1 : Fin 6 := if 0 < coT t0 then 2 else 3
    set iL2 : Fin 6 := if 0 < siT t0 then 4 else 5
    set iU1 : Fin 6 := if 0 < coT t0 then 3 else 2
    set iU2 : Fin 6 := if 0 < siT t0 then 5 else 4
    have hl_ge : ∀ r ∈ ({0, iL1, iL2} : Finset (Fin 6)),
        lineVal a b c0 d0 t0 (midFn k t0) r ≤ lineVal a b c0 d0 t0 (midFn k t0) l := by
      intro r hr
      rw [← hl0 (midFn k t0) hmid_in0, sliceL_eq_lineVal]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hl_mem : l ∈ ({0, iL1, iL2} : Finset (Fin 6)) := by
      have hm := hl0 (midFn k t0) hmid_in0
      rw [sliceL_eq_lineVal] at hm
      by_contra hnot
      have h1 : lineVal a b c0 d0 t0 (midFn k t0) 0 ≠ lineVal a b c0 d0 t0 (midFn k t0) l :=
        hneq_mid 0 l (fun h => hnot (by simp [h]))
      have h2 : lineVal a b c0 d0 t0 (midFn k t0) iL1 ≠ lineVal a b c0 d0 t0 (midFn k t0) l :=
        hneq_mid iL1 l (fun h => hnot (by simp [h]))
      have h3 : lineVal a b c0 d0 t0 (midFn k t0) iL2 ≠ lineVal a b c0 d0 t0 (midFn k t0) l :=
        hneq_mid iL2 l (fun h => hnot (by simp [h]))
      rcases max_choice (lineVal a b c0 d0 t0 (midFn k t0) 0)
        (max (lineVal a b c0 d0 t0 (midFn k t0) iL1) (lineVal a b c0 d0 t0 (midFn k t0) iL2)) with h | h
      · exact h1 (h.symm.trans hm)
      · rw [h] at hm
        rcases max_choice (lineVal a b c0 d0 t0 (midFn k t0) iL1)
          (lineVal a b c0 d0 t0 (midFn k t0) iL2) with h' | h'
        · exact h2 (h'.symm.trans hm)
        · exact h3 (h'.symm.trans hm)
    have hu_le : ∀ r ∈ ({1, iU1, iU2} : Finset (Fin 6)),
        lineVal a b c0 d0 t0 (midFn k t0) u ≤ lineVal a b c0 d0 t0 (midFn k t0) r := by
      intro r hr
      rw [← hu0 (midFn k t0) hmid_in0, sliceU_eq_lineVal]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (min_le_right _ _)
    have hu_mem : u ∈ ({1, iU1, iU2} : Finset (Fin 6)) := by
      have hm := hu0 (midFn k t0) hmid_in0
      rw [sliceU_eq_lineVal] at hm
      by_contra hnot
      have h1 : lineVal a b c0 d0 t0 (midFn k t0) 1 ≠ lineVal a b c0 d0 t0 (midFn k t0) u :=
        hneq_mid 1 u (fun h => hnot (by simp [h]))
      have h2 : lineVal a b c0 d0 t0 (midFn k t0) iU1 ≠ lineVal a b c0 d0 t0 (midFn k t0) u :=
        hneq_mid iU1 u (fun h => hnot (by simp [h]))
      have h3 : lineVal a b c0 d0 t0 (midFn k t0) iU2 ≠ lineVal a b c0 d0 t0 (midFn k t0) u :=
        hneq_mid iU2 u (fun h => hnot (by simp [h]))
      rcases min_choice (lineVal a b c0 d0 t0 (midFn k t0) 1)
        (min (lineVal a b c0 d0 t0 (midFn k t0) iU1) (lineVal a b c0 d0 t0 (midFn k t0) iU2)) with h | h
      · exact h1 (h.symm.trans hm)
      · rw [h] at hm
        rcases min_choice (lineVal a b c0 d0 t0 (midFn k t0) iU1)
          (lineVal a b c0 d0 t0 (midFn k t0) iU2) with h' | h'
        · exact h2 (h'.symm.trans hm)
        · exact h3 (h'.symm.trans hm)
    intro y hyc
    have hl_t : sliceL a b c0 d0 (coT t) (siT t) y = lineVal a b c0 d0 t y l := by
      rw [sliceL_eq_lineVal]
      have hco_if : (if 0 < coT t then (2 : Fin 6) else 3) = iL1 := by
        simp [iL1, hcosign]
      have hsi_if : (if 0 < siT t then (4 : Fin 6) else 5) = iL2 := by
        simp [iL2, hsisign]
      rw [hco_if, hsi_if]
      apply le_antisymm
      · exact max_le (htrans 0 l (hl_ge 0 (by simp)) y hyc)
          (max_le (htrans iL1 l (hl_ge iL1 (by simp)) y hyc)
            (htrans iL2 l (hl_ge iL2 (by simp)) y hyc))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hl_mem
        rcases hl_mem with rfl | rfl | rfl
        · exact le_max_left _ _
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hu_t : sliceU a b c0 d0 (coT t) (siT t) y = lineVal a b c0 d0 t y u := by
      rw [sliceU_eq_lineVal]
      have hco_if : (if 0 < coT t then (3 : Fin 6) else 2) = iU1 := by
        simp [iU1, hcosign]
      have hsi_if : (if 0 < siT t then (5 : Fin 6) else 4) = iU2 := by
        simp [iU2, hsisign]
      rw [hco_if, hsi_if]
      apply le_antisymm
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
        rcases hu_mem with rfl | rfl | rfl
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (min_le_left _ _)
        · exact le_trans (min_le_right _ _) (min_le_right _ _)
      · exact le_min (htrans u 1 (hu_le 1 (by simp)) y hyc)
          (le_min (htrans u iU1 (hu_le iU1 (by simp)) y hyc)
            (htrans u iU2 (hu_le iU2 (by simp)) y hyc))
    refine ⟨hl_t, hu_t, ?_⟩
    unfold sliceLen
    rw [hl_t, hu_t]
    by_cases hact : lineVal a b c0 d0 t0 (midFn k t0) l < lineVal a b c0 d0 t0 (midFn k t0) u
    · have hact_eq : act = true := decide_eq_true hact
      rw [hact_eq, if_pos rfl]
      exact max_eq_right (sub_nonneg.mpr (htrans l u (le_of_lt hact) y hyc))
    · have hact_eq : act = false := decide_eq_false hact
      rw [hact_eq, if_neg Bool.false_ne_true]
      push_neg at hact
      exact max_eq_left (sub_nonpos.mpr (htrans u l hact y hyc))
  -- Extract the functions lFn, uFn, actFn : Fin M → ...
  choose lFn uFn actFn hpiece_t _ _ using hpiece_at_t0
  -- Define slope on piece k
  let slopeFn : ℕ → ℝ → ℝ := fun k t =>
    if hk : k < M then
      if actFn ⟨k, hk⟩ then lineSlope t (uFn ⟨k, hk⟩) - lineSlope t (lFn ⟨k, hk⟩) else 0
    else 0
  -- KEY LEMMA: at each interior breakpoint k ∈ {1..M-1}, the slope jump is c_k * (slope p - slope q)
  -- where (p, q) = bpPair (idxList[k]) and c_k ∈ {-1, 0, 1}!
  have hjump_coeff : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hkM : k < M) →
      ∃ c : ℤ, ∀ t : ℝ, t ≠ 0 → t ≠ 1 → t ≠ -1 →
        slopeFn k t - slopeFn (k - 1) t =
          (c : ℝ) * (lineSlope t (bpPair (idxList[k]'(by omega))).1 -
                     lineSlope t (bpPair (idxList[k]'(by omega))).2) := by
    intro k hk1 hkM
    set idx := idxList[k]'(by omega)
    have hidx_ge2 : 2 ≤ idx.1 := by
      have hne0 : idx ≠ ⟨0, by omega⟩ := by
        rw [← hidx_first]
        exact fun h => Nat.ne_of_gt hk1 (hidx_nodup.getElem_inj_iff.mp h)
      have hne1 : idx ≠ ⟨1, by omega⟩ := by
        rw [← hidx_last]
        exact fun h => (by omega : k ≠ idxList.length - 1) (hidx_nodup.getElem_inj_iff.mp h)
      have hne0' : idx.1 ≠ 0 := fun h => hne0 (Fin.ext h)
      have hne1' : idx.1 ≠ 1 := fun h => hne1 (Fin.ext h)
      omega
    -- At y* = bpVal idx t0, ONLY the pair bpPair idx of lines are equal!
    set ystar := bpVal a b c0 d0 idx t0
    have huniq_eq : ∀ i j : Fin 6, i ≠ j →
        lineVal a b c0 d0 t0 ystar i = lineVal a b c0 d0 t0 ystar j →
        (i, j) = bpPair idx ∨ (j, i) = bpPair idx := by
      intro i j hij heq
      rcases lineVal_eq_exists_bp ha hb hc hd ht0 ht1 htm1 hij heq with ⟨r, hr2, hrpair, hreq⟩
      have hr_eq : r = idx := by
        by_contra hne
        exact hdist idx r (Ne.symm hne) hreq
      subst hr_eq
      rcases hrpair with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    -- At ystar, both pieces k-1 and k evaluate to sliceL, sliceU, sliceLen at (t0, ystar)!
    have ht0_in : t0 ∈ Set.Ioo (t0 - δ) (t0 + δ) := ⟨by linarith, by linarith⟩
    have hlt_prev : bpVal a b c0 d0 (idxList[k - 1]'(by omega)) t0 < ystar :=
      List.pairwise_iff_getElem.mp hidx_lt (k - 1) k (by omega) (by omega) (by omega)
    have hlt_next : ystar < bpVal a b c0 d0 (idxList[k + 1]'(by omega)) t0 :=
      List.pairwise_iff_getElem.mp hidx_lt k (k + 1) (by omega) (by omega) (by omega)
    have hp_prev := hpiece_t ⟨k - 1, by omega⟩ t0 ht0_in ystar
      (by
        have hkm : k - 1 + 1 = k := Nat.sub_add_cancel hk1
        simp only [hkm]
        exact ⟨le_of_lt hlt_prev, le_rfl⟩)
    have hp_next := hpiece_t ⟨k, hkM⟩ t0 ht0_in ystar ⟨le_rfl, le_of_lt hlt_next⟩
    set l1 := lFn ⟨k - 1, by omega⟩
    set u1 := uFn ⟨k - 1, by omega⟩
    set a1 := actFn ⟨k - 1, by omega⟩
    set l2 := lFn ⟨k, hkM⟩
    set u2 := uFn ⟨k, hkM⟩
    set a2 := actFn ⟨k, hkM⟩
    have hl_eq : lineVal a b c0 d0 t0 ystar l1 = lineVal a b c0 d0 t0 ystar l2 :=
      hp_prev.1.symm.trans hp_next.1
    have hu_eq : lineVal a b c0 d0 t0 ystar u1 = lineVal a b c0 d0 t0 ystar u2 :=
      hp_prev.2.1.symm.trans hp_next.2.1
    have hlen_eq : (if a1 then lineVal a b c0 d0 t0 ystar u1 - lineVal a b c0 d0 t0 ystar l1 else 0) =
        (if a2 then lineVal a b c0 d0 t0 ystar u2 - lineVal a b c0 d0 t0 ystar l2 else 0) :=
      hp_prev.2.2.symm.trans hp_next.2.2
    -- Note that if a1 ≠ a2, then lineVal u1 = lineVal l1 (and lineVal u2 = lineVal l2)!
    -- Helper: if lineVal i = lineVal j at ystar, then slope i - slope j = c * (slope p - slope q)!
    have hpair_slope : ∀ i j : Fin 6,
        lineVal a b c0 d0 t0 ystar i = lineVal a b c0 d0 t0 ystar j →
        ∃ c : ℤ, ∀ t : ℝ, lineSlope t i - lineSlope t j =
          (c : ℝ) * (lineSlope t (bpPair idx).1 - lineSlope t (bpPair idx).2) := by
      intro i j heq
      by_cases hij : i = j
      · exact ⟨0, fun t => by simp [hij]⟩
      · rcases huniq_eq i j hij heq with h | h
        · have h1 : i = (bpPair idx).1 := congrArg Prod.fst h
          have h2 : j = (bpPair idx).2 := congrArg Prod.snd h
          exact ⟨1, fun t => by rw [h1, h2]; ring⟩
        · have h1 : j = (bpPair idx).1 := congrArg Prod.fst h
          have h2 : i = (bpPair idx).2 := congrArg Prod.snd h
          exact ⟨-1, fun t => by rw [h1, h2]; ring⟩
    -- Now case split on a1, a2 : Bool!
    cases ha1 : a1 <;> cases ha2 : a2
    · -- false, false
      refine ⟨0, fun t _ _ _ => ?_⟩
      simp [slopeFn, hkM, show k - 1 < M by omega, l1, u1, a1, l2, u2, a2, ha1, ha2]
    · -- false, true: u2 and l2 are equal at ystar!
      rw [ha1, ha2] at hlen_eq
      simp only [Bool.false_eq_true, ↓reduceIte] at hlen_eq
      have hul : lineVal a b c0 d0 t0 ystar u2 = lineVal a b c0 d0 t0 ystar l2 :=
        sub_eq_zero.mp hlen_eq.symm
      rcases hpair_slope u2 l2 hul with ⟨c, hc⟩
      refine ⟨c, fun t _ _ _ => ?_⟩
      simp only [slopeFn, hkM, show k - 1 < M by omega, ↓reduceDIte]
      change (if a2 then lineSlope t u2 - lineSlope t l2 else 0) -
             (if a1 then lineSlope t u1 - lineSlope t l1 else 0) = _
      rw [ha1, ha2]; simp only [↓reduceIte, Bool.false_eq_true, sub_zero]
      exact hc t
    · -- true, false: u1 and l1 are equal at ystar!
      rw [ha1, ha2] at hlen_eq
      simp only [Bool.false_eq_true, ↓reduceIte] at hlen_eq
      have hul : lineVal a b c0 d0 t0 ystar l1 = lineVal a b c0 d0 t0 ystar u1 :=
        (sub_eq_zero.mp hlen_eq).symm
      rcases hpair_slope l1 u1 hul with ⟨c, hc⟩
      refine ⟨c, fun t _ _ _ => ?_⟩
      simp only [slopeFn, hkM, show k - 1 < M by omega, ↓reduceDIte]
      change (if a2 then lineSlope t u2 - lineSlope t l2 else 0) -
             (if a1 then lineSlope t u1 - lineSlope t l1 else 0) = _
      rw [ha1, ha2]; simp only [↓reduceIte, Bool.false_eq_true, zero_sub]
      have := hc t; linarith
    · -- true, true: (slope u2 - slope l2) - (slope u1 - slope l1) = (slope u2 - slope u1) - (slope l2 - slope l1)
      rcases hpair_slope u2 u1 hu_eq.symm with ⟨cu, hcu⟩
      rcases hpair_slope l2 l1 hl_eq.symm with ⟨cl, hcl⟩
      refine ⟨cu - cl, fun t _ _ _ => ?_⟩
      simp only [slopeFn, hkM, show k - 1 < M by omega, ↓reduceDIte]
      change (if a2 then lineSlope t u2 - lineSlope t l2 else 0) -
             (if a1 then lineSlope t u1 - lineSlope t l1 else 0) = _
      rw [ha1, ha2]; simp only [↓reduceIte, Int.cast_sub]
      have h1 := hcu t
      have h2 := hcl t
      linarith
  choose cJump hcJump using hjump_coeff
  -- Build the polynomial P ∈ ℚ[X] of degree ≤ 4!
  -- Term 0: g(t, -c0) * (d0 + c0) * (4*(t - t^3))
  have hterm0 : ∃ P0 : ℚ[X], P0.natDegree ≤ 4 ∧
      ∀ t ∈ Set.Ioo (t0 - δ) (t0 + δ),
        sliceLen a b c0 d0 (coT t) (siT t) (-(c0 : ℝ)) * ((d0 : ℝ) - (-(c0 : ℝ))) * (4 * (t - t ^ 3)) =
        Polynomial.aeval t P0 := by
    rcases clear_lineVal_at_const a b c0 d0 (-c0) (uFn ⟨0, hM⟩) with ⟨Pu, hPu_deg, hPu⟩
    rcases clear_lineVal_at_const a b c0 d0 (-c0) (lFn ⟨0, hM⟩) with ⟨Pl, hPl_deg, hPl⟩
    by_cases hact0 : actFn ⟨0, hM⟩
    · refine ⟨C (d0 + c0) * (Pu - Pl), ?_, ?_⟩
      · have hsub : (Pu - Pl).natDegree ≤ 4 :=
          le_trans (Polynomial.natDegree_sub_le _ _) (max_le hPu_deg hPl_deg)
        exact le_trans (Polynomial.natDegree_C_mul_le _ _) hsub
      · intro t ht
        have hdist_t : dist t t0 < δ := by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
        rcases hδ hdist_t with ⟨⟨ht0', ht1', htm1', _, _⟩, hbp_ord, _⟩
        have hlt_t : bpVal a b c0 d0 (idxList[0]'(by omega)) t <
            bpVal a b c0 d0 (idxList[1]'(by omega)) t :=
          hbp_ord _ _ (List.pairwise_iff_getElem.mp hidx_lt 0 1 (by omega) (by omega) (by omega))
        have h0val : bpVal a b c0 d0 (idxList[0]'(by omega)) t = -(c0 : ℝ) := by
          rw [hidx_first]; simp [bpVal, bpNum, bpDen]
        have hp0 := (hpiece_t ⟨0, hM⟩ t ht (-(c0 : ℝ)) (by rw [h0val]; exact ⟨le_rfl, le_of_lt (by rwa [← h0val])⟩)).2.2
        rw [hp0, if_pos hact0]
        have hu := hPu t ht0' ht1' htm1'
        have hl := hPl t ht0' ht1' htm1'
        simp only [Rat.cast_neg] at hu hl
        simp only [map_mul, map_sub, Polynomial.aeval_C, eq_ratCast, Rat.cast_add]
        rw [← hu, ← hl]; ring
    · refine ⟨0, by simp, ?_⟩
      intro t ht
      have hdist_t : dist t t0 < δ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
      rcases hδ hdist_t with ⟨_, hbp_ord, _⟩
      have hlt_t : bpVal a b c0 d0 (idxList[0]'(by omega)) t <
          bpVal a b c0 d0 (idxList[1]'(by omega)) t :=
        hbp_ord _ _ (List.pairwise_iff_getElem.mp hidx_lt 0 1 (by omega) (by omega) (by omega))
      have h0val : bpVal a b c0 d0 (idxList[0]'(by omega)) t = -(c0 : ℝ) := by
        rw [hidx_first]; simp [bpVal, bpNum, bpDen]
      have hp0 := (hpiece_t ⟨0, hM⟩ t ht (-(c0 : ℝ)) (by rw [h0val]; exact ⟨le_rfl, le_of_lt (by rwa [← h0val])⟩)).2.2
      rw [hp0, if_neg hact0]; simp
  -- Term 1: (slopeFn 0 t / 2) * (d0 + c0)^2 * (4*(t - t^3))
  have hterm1 : ∃ P1 : ℚ[X], P1.natDegree ≤ 4 ∧
      ∀ t ∈ Set.Ioo (t0 - δ) (t0 + δ),
        (slopeFn 0 t / 2) * ((d0 : ℝ) - (-(c0 : ℝ))) ^ 2 * (4 * (t - t ^ 3)) =
        Polynomial.aeval t P1 := by
    rcases clear_lineSlope (uFn ⟨0, hM⟩) with ⟨Su, hSu_deg, hSu⟩
    rcases clear_lineSlope (lFn ⟨0, hM⟩) with ⟨Sl, hSl_deg, hSl⟩
    by_cases hact0 : actFn ⟨0, hM⟩
    · refine ⟨C ((d0 + c0) ^ 2 / 2) * (Su - Sl), ?_, ?_⟩
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _)
          (le_trans (Polynomial.natDegree_sub_le _ _) (max_le hSu_deg hSl_deg))
      · intro t ht
        have hdist_t : dist t t0 < δ := by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
        rcases hδ hdist_t with ⟨⟨ht0', ht1', htm1', _, _⟩, _, _⟩
        simp only [slopeFn, show 0 < M by omega, ↓reduceDIte, hact0, ↓reduceIte]
        have hu := hSu t ht0' ht1' htm1'
        have hl := hSl t ht0' ht1' htm1'
        simp only [map_mul, map_sub, Polynomial.aeval_C, eq_ratCast]
        rw [← hu, ← hl]; push_cast; ring
    · refine ⟨0, by simp, ?_⟩
      intro t _
      simp [slopeFn, show 0 < M by omega, hact0]
  -- Define total breakpoint sequence zOf t k (avoids dependent proofs inside sums)
  let zOf : ℝ → ℕ → ℝ := fun t k =>
    if hk : k < idxList.length then bpVal a b c0 d0 (idxList[k]'hk) t else (d0 : ℝ)
  -- Term 2: sum over k ∈ Finset.Ico 1 M of ((slopeFn k - slopeFn (k-1)) / 2) * (d0 - zOf t k)^2 * (4*(t - t^3))
  have hterm2 : ∃ P2 : ℚ[X], P2.natDegree ≤ 4 ∧
      ∀ t ∈ Set.Ioo (t0 - δ) (t0 + δ),
        (∑ k ∈ Finset.Ico 1 M,
          ((slopeFn k t - slopeFn (k - 1) t) / 2) * ((d0 : ℝ) - zOf t k) ^ 2) *
          (4 * (t - t ^ 3)) =
        Polynomial.aeval t P2 := by
    have hper_k : ∀ k : Fin M, 1 ≤ k.1 →
        ∃ Pk : ℚ[X], Pk.natDegree ≤ 4 ∧
          ∀ t : ℝ, t ≠ 0 → t ≠ 1 → t ≠ -1 →
            ((slopeFn k.1 t - slopeFn (k.1 - 1) t) / 2) *
              ((d0 : ℝ) - zOf t k.1) ^ 2 * (4 * (t - t ^ 3)) =
            Polynomial.aeval t Pk := by
      intro k hk1
      have hidx_ge2 : 2 ≤ (idxList[k.1]'(by omega)).1 := by
        have hne0 : idxList[k.1]'(by omega) ≠ ⟨0, by omega⟩ := by
          rw [← hidx_first]; exact fun h => Nat.ne_of_gt hk1 (hidx_nodup.getElem_inj_iff.mp h)
        have hne1 : idxList[k.1]'(by omega) ≠ ⟨1, by omega⟩ := by
          rw [← hidx_last]; exact fun h => (by omega : k.1 ≠ idxList.length - 1) (hidx_nodup.getElem_inj_iff.mp h)
        have hne0' : (idxList[k.1]'(by omega)).1 ≠ 0 := fun h => hne0 (Fin.ext h)
        have hne1' : (idxList[k.1]'(by omega)).1 ≠ 1 := fun h => hne1 (Fin.ext h)
        omega
      rcases clear_bp_jump a b c0 d0 (idxList[k.1]'(by omega)) hidx_ge2 with ⟨Qk, hQk_deg, hQk⟩
      refine ⟨C (cJump k.1 hk1 k.2 : ℚ) * Qk, le_trans (Polynomial.natDegree_C_mul_le _ _) hQk_deg, ?_⟩
      intro t ht0' ht1' htm1'
      simp only [zOf, show k.1 < idxList.length by omega, ↓reduceDIte]
      rw [hcJump k.1 hk1 k.2 t ht0' ht1' htm1']
      have hq := hQk t ht0' ht1' htm1'
      simp only [map_mul, Polynomial.aeval_C, eq_ratCast, Rat.cast_intCast]
      rw [← hq]; ring
    let PkFn : ℕ → ℚ[X] := fun k =>
      if h : 1 ≤ k ∧ k < M then (hper_k ⟨k, h.2⟩ h.1).choose else 0
    refine ⟨∑ k ∈ Finset.Ico 1 M, PkFn k, ?_, ?_⟩
    · exact Polynomial.natDegree_sum_le_of_forall_le _ _ (fun k hk => by
        simp only [Finset.mem_Ico] at hk
        simp only [PkFn, hk, and_self, ↓reduceDIte]
        exact (hper_k ⟨k, hk.2⟩ hk.1).choose_spec.1)
    · intro t ht
      have hdist_t : dist t t0 < δ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
      rcases hδ hdist_t with ⟨⟨ht0', ht1', htm1', _, _⟩, _, _⟩
      rw [Finset.sum_mul, map_sum]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.mem_Ico] at hk
      simp only [PkFn, hk, and_self, ↓reduceDIte]
      exact (hper_k ⟨k, hk.2⟩ hk.1).choose_spec.2 t ht0' ht1' htm1'
  rcases hterm0 with ⟨P0, hP0_deg, hP0⟩
  rcases hterm1 with ⟨P1, hP1_deg, hP1⟩
  rcases hterm2 with ⟨P2, hP2_deg, hP2⟩
  refine ⟨P0 + P1 + P2, δ, ?_, hδ_pos, ?_⟩
  · exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (le_trans (Polynomial.natDegree_add_le _ _) (max_le hP0_deg hP1_deg)) hP2_deg)
  · intro t ht
    have hdist_t : dist t t0 < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
    rcases hδ hdist_t with ⟨⟨ht0', ht1', htm1', _, _⟩, hbp_ord, _⟩
    refine ⟨ht0', ht1', htm1', ?_⟩
    have h1m : 1 - t ^ 2 ≠ 0 := by
      intro h; rcases sq_eq_one_iff.mp (show t ^ 2 = 1 by linarith) with rfl | rfl <;> contradiction
    have h1p : 1 + t ^ 2 ≠ 0 := by nlinarith
    have h2t : 2 * t ≠ 0 := mul_ne_zero two_ne_zero ht0'
    have hco : coT t ≠ 0 := div_ne_zero h1m h1p
    have hsi : siT t ≠ 0 := div_ne_zero h2t h1p
    have hn : (t, (1 : ℝ)) ≠ 0 := by intro h; have := congrArg Prod.snd h; norm_num at this
    rw [overlap_eq_centered W H px py hn, coN_pair_one, siN_pair_one]
    have hab_r : (W : ℝ) - (px : ℝ) = (b : ℝ) := by simp [b]
    have hcd_r : (H : ℝ) - (py : ℝ) = (d0 : ℝ) := by simp [d0]
    rw [hab_r, hcd_r, volume_centeredSet_eq_intervalIntegral hcd hco hsi]
    have hz0 : zOf t 0 = -(c0 : ℝ) := by
      simp [zOf, show 0 < idxList.length by omega, hidx_first, bpVal, bpNum, bpDen]
    have hzM : zOf t M = (d0 : ℝ) := by
      have hM_idx : idxList[M]'(by omega) = ⟨1, by omega⟩ := hidx_last
      simp [zOf, show M < idxList.length by omega, hM_idx, bpVal, bpNum, bpDen]
    have hz_le : ∀ k < M, zOf t k ≤ zOf t (k + 1) := by
      intro k hk
      simp only [zOf, show k < idxList.length by omega, show k + 1 < idxList.length by omega, ↓reduceDIte]
      exact le_of_lt (hbp_ord _ _ (List.pairwise_iff_getElem.mp hidx_lt k (k + 1) (by omega) (by omega) (by omega)))
    have haff : ∀ k < M, ∀ y ∈ Set.Icc (zOf t k) (zOf t (k + 1)),
        sliceLen a b c0 d0 (coT t) (siT t) y =
        sliceLen a b c0 d0 (coT t) (siT t) (zOf t k) + slopeFn k t * (y - zOf t k) := by
      intro k hk y hy
      simp only [zOf, show k < idxList.length by omega, show k + 1 < idxList.length by omega, ↓reduceDIte] at hy ⊢
      have hzk_in : bpVal a b c0 d0 (idxList[k]'(by omega)) t ∈
          Set.Icc (bpVal a b c0 d0 (idxList[k]'(by omega)) t)
                  (bpVal a b c0 d0 (idxList[k + 1]'(by omega)) t) :=
        ⟨le_rfl, le_of_lt (hbp_ord _ _ (List.pairwise_iff_getElem.mp hidx_lt k (k + 1) (by omega) (by omega) (by omega)))⟩
      have hp1 := (hpiece_t ⟨k, hk⟩ t ht y hy).2.2
      have hp2 := (hpiece_t ⟨k, hk⟩ t ht _ hzk_in).2.2
      rw [hp1, hp2]
      simp only [slopeFn, hk, ↓reduceDIte]
      by_cases hact : actFn ⟨k, hk⟩
      · rw [if_pos hact, if_pos hact, if_pos hact]
        set yk := bpVal a b c0 d0 (idxList[k]'(by omega)) t
        rw [lineVal_affine _ _ _ _ t y yk (uFn ⟨k, hk⟩), lineVal_affine _ _ _ _ t y yk (lFn ⟨k, hk⟩)]
        ring
      · rw [if_neg hact, if_neg hact, if_neg hact]; ring
    have hint_eq := (piecewise_affine_eval_and_integral
      (sliceLen a b c0 d0 (coT t) (siT t)) (zOf t) (fun k => slopeFn k t) M haff hz_le).2
    rw [hz0, hzM, if_neg (by omega : M ≠ 0)] at hint_eq
    have hden_ne : 4 * (t - t ^ 3) ≠ 0 := by
      have : 4 * (t - t ^ 3) = 4 * t * (1 - t ^ 2) := by ring
      rw [this]
      exact mul_ne_zero (mul_ne_zero (by norm_num) ht0') h1m
    have h8_ne : 8 * (t - t ^ 3) ≠ 0 := by
      have : 8 * (t - t ^ 3) = 2 * (4 * (t - t ^ 3)) := by ring
      rw [this]
      exact mul_ne_zero two_ne_zero hden_ne
    rw [hint_eq, div_eq_div_iff two_ne_zero h8_ne]
    rw [map_add, map_add, ← hP0 t ht, ← hP1 t ht, ← hP2 t ht]
    ring

/-- Part 1 of `OMA.S_mo_489200.main`: every maximizing overlap is algebraic of degree `≤ 6`. -/
lemma part1 (W H px py : ℚ) (normal : ℝ × ℝ)
    (hint : OMA.S_mo_489200.interior W H px py)
    (hmax : OMA.S_mo_489200.maximizes W H px py normal) :
    IsAlgebraic ℚ (OMA.S_mo_489200.overlap W H px py normal) ∧
    (minpoly ℚ (OMA.S_mo_489200.overlap W H px py normal)).natDegree ≤ 6 := by
  rcases hmax with ⟨hn, hmax_le⟩
  by_cases haxis : coN normal = 0 ∨ siN normal = 0
  · rcases axis_case_rat W H px py hn haxis with ⟨q, hq⟩
    rw [hq]
    exact rat_algebraic_deg_le_six q
  · push_neg at haxis
    rcases haxis with ⟨hco_ne, hsi_ne⟩
    have hn2 : normal.2 ≠ 0 := by
      intro h0
      apply hsi_ne
      unfold siN; rw [h0]; simp
    set t0 : ℝ := normal.1 / normal.2
    have hco_eq : coN normal = coT t0 := coN_div_snd hn2
    have hsi_eq : siN normal = siT t0 := siN_div_snd hn2
    have ht0_ne0 : t0 ≠ 0 := by
      intro h0; apply hsi_ne; rw [hsi_eq, h0]; simp [siT]
    have ht0_ne1 : t0 ≠ 1 := by
      intro h1; apply hco_ne; rw [hco_eq, h1]; simp [coT]
    have ht0_nem1 : t0 ≠ -1 := by
      intro hm1; apply hco_ne; rw [hco_eq, hm1]; simp [coT]
    have hoverlap_eq : OMA.S_mo_489200.overlap W H px py normal =
        OMA.S_mo_489200.overlap W H px py (t0, 1) := by
      apply overlap_eq_of_co_si W H px py hn
      · intro h; have := congrArg Prod.snd h; norm_num at this
      · rw [hco_eq, coN_pair_one]
      · rw [hsi_eq, siN_pair_one]
    rw [hoverlap_eq]
    have hmem_t0 : OMA.S_mo_489200.overlap W H px py (t0, 1) ∈
        IntermediateField.adjoin ℚ ({t0} : Set ℝ) :=
      overlap_mem_adjoin hint ht0_ne0 ht0_ne1 ht0_nem1
    -- Split: either two distinct breakpoints coincide at t0 (degree ≤ 4), or all 14 are distinct!
    by_cases hcoinc : ∃ i j : Fin 14, i ≠ j ∧
        bpVal px (W - px) py (H - py) i t0 = bpVal px (W - px) py (H - py) j t0
    · rcases hcoinc with ⟨i, j, hij, heq⟩
      rcases hint with ⟨hpx0, hpxW, hpy0, hpyH⟩
      have hQne := bpDiff_ne_zero hpx0 (sub_pos.mpr hpxW) hpy0 (sub_pos.mpr hpyH) hij
      have hQdeg : (bpNum px (W - px) py (H - py) i * bpDen j -
          bpNum px (W - px) py (H - py) j * bpDen i).natDegree ≤ 6 :=
        le_trans (bpDiff_deg_le_four _ _ _ _ i j) (by omega)
      have hQt0 := (bpVal_eq_iff_diff_zero ht0_ne0 ht0_ne1 ht0_nem1 i j).mp heq
      exact subfield_deg_le hQne hQt0 hQdeg hmem_t0
    · push_neg at hcoinc
      rcases overlap_local_rational hint ht0_ne0 ht0_ne1 ht0_nem1 hcoinc with
        ⟨P, δ, hPdeg, hδ_pos, hloc⟩
      -- Fermat's theorem on `t ↦ aeval t P / (8 * (t - t^3))` at `t0`!
      let F : ℝ → ℝ := fun t => Polynomial.aeval t P / (8 * (t - t ^ 3))
      have hlocmax : IsLocalMax F t0 := by
        rw [IsLocalMax, IsMaxFilter]
        filter_upwards [Ioo_mem_nhds (sub_lt_self t0 hδ_pos) (lt_add_of_pos_right t0 hδ_pos)] with t ht
        have h1 := (hloc t ht).2.2.2
        have h2 := (hloc t0 ⟨sub_lt_self t0 hδ_pos, lt_add_of_pos_right t0 hδ_pos⟩).2.2.2
        change F t ≤ F t0
        dsimp only [F]
        rw [← h1, ← h2, ← hoverlap_eq]
        exact hmax_le (t, 1) (by intro h; have := congrArg Prod.snd h; norm_num at this)
      -- Derivative of F at t0
      set N : ℚ[X] := Polynomial.derivative P * (X - X ^ 3) - P * (1 - 3 * X ^ 2)
      have hden0 : 8 * (t0 - t0 ^ 3) ≠ 0 := by
        have h1m : 1 - t0 ^ 2 ≠ 0 := by
          intro h; rcases sq_eq_one_iff.mp (show t0 ^ 2 = 1 by linarith) with h1 | h1
          · exact ht0_ne1 h1
          · exact ht0_nem1 h1
        have : 8 * (t0 - t0 ^ 3) = 8 * t0 * (1 - t0 ^ 2) := by ring
        rw [this]; exact mul_ne_zero (mul_ne_zero (by norm_num) ht0_ne0) h1m
      have hderiv_P : HasDerivAt (fun t : ℝ => Polynomial.aeval t P)
          (Polynomial.aeval t0 (Polynomial.derivative P)) t0 := by
        have hmap : (fun t : ℝ => Polynomial.aeval t P) =
            fun t : ℝ => (P.map (algebraMap ℚ ℝ)).eval t := by
          ext t; rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        rw [hmap]
        have hd := (P.map (algebraMap ℚ ℝ)).hasDerivAt t0
        rwa [Polynomial.derivative_map, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def] at hd
      have hderiv_den : HasDerivAt (fun t : ℝ => 8 * (t - t ^ 3)) (8 * (1 - 3 * t0 ^ 2)) t0 := by
        have h1 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * t0 ^ 2) t0 := by
          simpa using hasDerivAt_pow 3 t0
        have h2 : HasDerivAt (fun t : ℝ => t - t ^ 3) (1 - 3 * t0 ^ 2) t0 :=
          (hasDerivAt_id t0).sub h1
        simpa using h2.const_mul 8
      have hderiv_F : HasDerivAt F
          ((Polynomial.aeval t0 (Polynomial.derivative P) * (8 * (t0 - t0 ^ 3)) -
            Polynomial.aeval t0 P * (8 * (1 - 3 * t0 ^ 2))) / (8 * (t0 - t0 ^ 3)) ^ 2) t0 :=
        hderiv_P.div hderiv_den hden0
      have hderiv_zero : deriv F t0 = 0 := hlocmax.deriv_eq_zero
      rw [hderiv_F.deriv] at hderiv_zero
      have hnum_zero : Polynomial.aeval t0 N = 0 := by
        have h0 := (div_eq_zero_iff.mp hderiv_zero).resolve_right (pow_ne_zero 2 hden0)
        simp only [N, map_sub, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X]
        linarith
      by_cases hN0 : N = 0
      · -- N = 0 implies P = C (P.coeff 1) * (X - X^3), so overlap = P.coeff 1 / 8 ∈ ℚ!
        have hP_expand : P = C (P.coeff 0) + C (P.coeff 1) * X + C (P.coeff 2) * X ^ 2 +
            C (P.coeff 3) * X ^ 3 + C (P.coeff 4) * X ^ 4 := by
          ext n
          rcases lt_or_ge n 5 with hn | hn
          · interval_cases n <;> simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
            simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
              Polynomial.coeff_C, if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega),
              if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega), if_neg (show n ≠ 4 by omega),
              add_zero]
        set p0 := P.coeff 0; set p1 := P.coeff 1; set p2 := P.coeff 2
        set p3 := P.coeff 3; set p4 := P.coeff 4
        have hN_eq : N = C (-p4) * X ^ 6 + C (3 * p4 + p2) * X ^ 4 +
            C (2 * p3 + 2 * p1) * X ^ 3 + C (p2 + 3 * p0) * X ^ 2 - C p0 := by
          have hP' : Polynomial.derivative P =
              C p1 + C (2 * p2) * X + C (3 * p3) * X ^ 2 + C (4 * p4) * X ^ 3 := by
            conv_lhs => rw [hP_expand]
            simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
              Polynomial.derivative_X, Polynomial.derivative_pow, Nat.cast_ofNat,
              zero_mul, zero_add, mul_one, map_mul, map_ofNat]
            ring
          change Polynomial.derivative P * (X - X ^ 3) - P * (1 - 3 * X ^ 2) = _
          rw [hP']
          conv_lhs => rw [hP_expand]
          simp only [map_add, map_mul, map_neg, map_ofNat]
          ring
        rw [hN_eq] at hN0
        have hc0 : p0 = 0 := by
          have h := congrArg (fun Q : ℚ[X] => Q.coeff 0) hN0
          simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
            Polynomial.coeff_C, Polynomial.coeff_zero,
            show (0 : ℕ) ≠ 6 by decide, show (0 : ℕ) ≠ 4 by decide,
            show (0 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 2 by decide, ↓reduceIte] at h
          linarith
        have hc6 : p4 = 0 := by
          have h := congrArg (fun Q : ℚ[X] => Q.coeff 6) hN0
          simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
            Polynomial.coeff_C, Polynomial.coeff_zero,
            show (6 : ℕ) ≠ 4 by decide, show (6 : ℕ) ≠ 3 by decide,
            show (6 : ℕ) ≠ 2 by decide, show (6 : ℕ) ≠ 0 by decide, ↓reduceIte] at h
          linarith
        have hc2 : p2 = 0 := by
          have h := congrArg (fun Q : ℚ[X] => Q.coeff 2) hN0
          simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
            Polynomial.coeff_C, Polynomial.coeff_zero,
            show (2 : ℕ) ≠ 6 by decide, show (2 : ℕ) ≠ 4 by decide,
            show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte] at h
          linarith
        have hc3 : p3 = -p1 := by
          have h := congrArg (fun Q : ℚ[X] => Q.coeff 3) hN0
          simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
            Polynomial.coeff_C, Polynomial.coeff_zero,
            show (3 : ℕ) ≠ 6 by decide, show (3 : ℕ) ≠ 4 by decide,
            show (3 : ℕ) ≠ 2 by decide, show (3 : ℕ) ≠ 0 by decide, ↓reduceIte] at h
          linarith
        have hP_rat : P = C p1 * (X - X ^ 3) := by
          rw [hP_expand, hc0, hc2, hc3, hc6]
          simp only [map_zero, map_neg, zero_mul, zero_add, add_zero]
          ring
        have hval_rat : OMA.S_mo_489200.overlap W H px py (t0, 1) = ((p1 / 8 : ℚ) : ℝ) := by
          rw [(hloc t0 ⟨sub_lt_self t0 hδ_pos, lt_add_of_pos_right t0 hδ_pos⟩).2.2.2, hP_rat]
          simp only [map_mul, map_sub, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
            eq_ratCast, Rat.cast_div, Rat.cast_ofNat]
          have ht13 : t0 - t0 ^ 3 ≠ 0 := by intro h; apply hden0; rw [h]; ring
          have h1m : 1 - t0 ^ 2 ≠ 0 := by
            intro h; apply ht13; rw [show t0 - t0 ^ 3 = t0 * (1 - t0 ^ 2) by ring, h, mul_zero]
          field_simp [ht0_ne0, h1m]
        rw [hval_rat]
        exact rat_algebraic_deg_le_six (p1 / 8)
      · have hNdeg : N.natDegree ≤ 6 := by
          have hdP : (Polynomial.derivative P).natDegree ≤ 3 := by
            have := Polynomial.natDegree_derivative_le P
            omega
          have h1 : (Polynomial.derivative P * (X - X ^ 3)).natDegree ≤ 6 :=
            le_trans Polynomial.natDegree_mul_le (by
              have : (X - X ^ 3 : ℚ[X]).natDegree ≤ 3 := by compute_degree!
              omega)
          have h2 : (P * (1 - 3 * X ^ 2)).natDegree ≤ 6 :=
            le_trans Polynomial.natDegree_mul_le (by
              have : (1 - 3 * X ^ 2 : ℚ[X]).natDegree ≤ 2 := by compute_degree!
              omega)
          exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le h1 h2)
        exact subfield_deg_le hN0 hnum_zero hNdeg hmem_t0

/-! ### Section 6: Part 2 — Witness `(6, 3, 1, 1)` achieving `natDegree = 6` -/

/-! 6.1 Continuity of `θ ↦ overlap 6 3 1 1 (cos θ, sin θ)` and existence of global maximizer -/

lemma volume_line_eq_zero {A B C : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0) :
    volume {p : ℝ × ℝ | A * p.1 + B * p.2 = C} = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | A * p.1 + B * p.2 = C} :=
    measurableSet_eq_fun ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))
      measurable_const
  rw [vol_prod_eq]
  rcases hAB with hA | hB
  · rw [MeasureTheory.Measure.prod_apply_symm hmeas]
    have hslice : ∀ y : ℝ, volume {a : ℝ | A * a + B * y = C} = 0 := by
      intro y
      have hset : {a : ℝ | A * a + B * y = C} = {(C - B * y) / A} := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
        constructor <;> intro h
        · field_simp [hA]; linarith
        · rw [h]; field_simp [hA]; ring
      rw [hset, Real.volume_singleton]
    simp [hslice]
  · rw [MeasureTheory.Measure.prod_apply hmeas]
    have hslice : ∀ x : ℝ, volume {a : ℝ | A * x + B * a = C} = 0 := by
      intro x
      have hset : {a : ℝ | A * x + B * a = C} = {(C - A * x) / B} := by
        ext y; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
        constructor <;> intro h
        · field_simp [hB]; linarith
        · rw [h]; field_simp [hB]; ring
      rw [hset, Real.volume_singleton]
    simp [hslice]

lemma continuous_overlap_angle (W H px py : ℚ) (hint : OMA.S_mo_489200.interior W H px py) :
    Continuous (fun θ : ℝ => OMA.S_mo_489200.overlap W H px py (Real.cos θ, Real.sin θ)) := by
  set a : ℝ := (px : ℝ)
  set b : ℝ := (W : ℝ) - (px : ℝ)
  set c0 : ℝ := (py : ℝ)
  set d0 : ℝ := (H : ℝ) - (py : ℝ)
  set R : Set (ℝ × ℝ) := Set.Icc (-a) b ×ˢ Set.Icc (-c0) d0
  have hR_meas : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have hR_fin : volume R < ⊤ := by
    rw [vol_prod_eq, MeasureTheory.Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hcs_ne : ∀ θ : ℝ, (Real.cos θ, Real.sin θ) ≠ 0 := by
    intro θ h
    have hc : Real.cos θ = 0 := congrArg Prod.fst h
    have hs : Real.sin θ = 0 := congrArg Prod.snd h
    have := Real.cos_sq_add_sin_sq θ
    rw [hc, hs] at this; norm_num at this
  have hco_trig : ∀ θ : ℝ, coN (Real.cos θ, Real.sin θ) = Real.sin θ ^ 2 - Real.cos θ ^ 2 := by
    intro θ; unfold coN; rw [Real.cos_sq_add_sin_sq θ, div_one]
  have hsi_trig : ∀ θ : ℝ, siN (Real.cos θ, Real.sin θ) = 2 * Real.cos θ * Real.sin θ := by
    intro θ; unfold siN; rw [Real.cos_sq_add_sin_sq θ, div_one]
  -- Rewrite overlap as (∫ p in R, indicator (centeredSet ...) 1 p) / 2
  have hform : ∀ θ : ℝ, OMA.S_mo_489200.overlap W H px py (Real.cos θ, Real.sin θ) =
      (∫ p in R, (centeredSet a b c0 d0 (coN (Real.cos θ, Real.sin θ))
        (siN (Real.cos θ, Real.sin θ))).indicator (fun _ => (1 : ℝ)) p) / 2 := by
    intro θ
    rw [overlap_eq_centered W H px py (hcs_ne θ)]
    congr 1
    set S := centeredSet a b c0 d0 (coN (Real.cos θ, Real.sin θ)) (siN (Real.cos θ, Real.sin θ))
    have hS_meas : MeasurableSet S := measurableSet_centeredSet _ _ _ _ _ _
    have hS_sub : S ⊆ R := by
      intro ⟨x, y⟩ h; exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2.1⟩⟩
    have h1 : (fun p => S.indicator (fun _ => (1 : ℝ)) p) = S.indicator (1 : ℝ × ℝ → ℝ) := rfl
    rw [h1, MeasureTheory.integral_indicator_one hS_meas, MeasureTheory.measureReal_def,
      MeasureTheory.Measure.restrict_apply hS_meas, Set.inter_eq_left.mpr hS_sub]
  rw [continuous_iff_continuousAt]
  intro θ0
  have hfn_eq : (fun θ : ℝ => OMA.S_mo_489200.overlap W H px py (Real.cos θ, Real.sin θ)) =
      fun θ => (∫ p in R, (centeredSet a b c0 d0 (coN (Real.cos θ, Real.sin θ))
        (siN (Real.cos θ, Real.sin θ))).indicator (fun _ => (1 : ℝ)) p) / 2 := funext hform
  rw [hfn_eq]
  apply ContinuousAt.div_const
  change Filter.Tendsto (fun θ : ℝ =>
      ∫ p in R, (centeredSet a b c0 d0 (coN (Real.cos θ, Real.sin θ))
        (siN (Real.cos θ, Real.sin θ))).indicator (fun _ => (1 : ℝ)) p) (nhds θ0)
      (nhds (∫ p in R, (centeredSet a b c0 d0 (coN (Real.cos θ0, Real.sin θ0))
        (siN (Real.cos θ0, Real.sin θ0))).indicator (fun _ => (1 : ℝ)) p))
  -- Dominated convergence on `volume.restrict R` with bound `fun _ => (1 : ℝ)`!
  apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ × ℝ => (1 : ℝ))
  · exact Filter.Eventually.of_forall (fun θ =>
      (aestronglyMeasurable_const.indicator (measurableSet_centeredSet _ _ _ _ _ _)))
  · exact Filter.Eventually.of_forall (fun θ => Filter.Eventually.of_forall (fun p => by
      by_cases hp : p ∈ centeredSet a b c0 d0 (coN (Real.cos θ, Real.sin θ)) (siN (Real.cos θ, Real.sin θ))
      · simp [Set.indicator_of_mem hp]
      · simp [Set.indicator_of_notMem hp]))
  · exact integrableOn_const (ne_of_lt hR_fin)
  · -- Pointwise convergence outside the 4 boundary lines of R'(θ0), which have measure 0!
    set c0v := coN (Real.cos θ0, Real.sin θ0)
    set s0v := siN (Real.cos θ0, Real.sin θ0)
    have hcs_nz : c0v ≠ 0 ∨ -s0v ≠ 0 := by
      by_contra h; push_neg at h
      have hsq0 : c0v ^ 2 + s0v ^ 2 = 1 := coN_sq_add_siN_sq (hcs_ne θ0)
      have hs0 : s0v = 0 := by linarith [h.2]
      rw [h.1, hs0] at hsq0; norm_num at hsq0
    have hcs_nz2 : -s0v ≠ 0 ∨ -c0v ≠ 0 := by
      by_contra h; push_neg at h
      have hsq0 : c0v ^ 2 + s0v ^ 2 = 1 := coN_sq_add_siN_sq (hcs_ne θ0)
      have hc0 : c0v = 0 := by linarith [h.2]
      have hs0 : s0v = 0 := by linarith [h.1]
      rw [hc0, hs0] at hsq0; norm_num at hsq0
    set B1 : Set (ℝ × ℝ) := {p | c0v * p.1 + (-s0v) * p.2 = -a}
    set B2 : Set (ℝ × ℝ) := {p | c0v * p.1 + (-s0v) * p.2 = b}
    set B3 : Set (ℝ × ℝ) := {p | (-s0v) * p.1 + (-c0v) * p.2 = -c0}
    set B4 : Set (ℝ × ℝ) := {p | (-s0v) * p.1 + (-c0v) * p.2 = d0}
    have hnull : volume (B1 ∪ B2 ∪ B3 ∪ B4) = 0 := by
      apply measure_mono_null (Set.Subset.refl _)
      have h1 := volume_line_eq_zero (C := -a) hcs_nz
      have h2 := volume_line_eq_zero (C := b) hcs_nz
      have h3 := volume_line_eq_zero (C := -c0) hcs_nz2
      have h4 := volume_line_eq_zero (C := d0) hcs_nz2
      exact measure_union_null (measure_union_null (measure_union_null h1 h2) h3) h4
    have hae : ∀ᵐ p ∂(volume.restrict R), p ∉ B1 ∪ B2 ∪ B3 ∪ B4 := by
      rw [ae_restrict_iff' hR_meas]
      filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp _
      exact hp
    filter_upwards [hae] with p hp
    have hne1 : c0v * p.1 - s0v * p.2 ≠ -a := by
      intro h; apply hp; left; left; left; simp [B1]; linarith
    have hne2 : c0v * p.1 - s0v * p.2 ≠ b := by
      intro h; apply hp; left; left; right; simp [B2]; linarith
    have hne3 : -s0v * p.1 - c0v * p.2 ≠ -c0 := by
      intro h; apply hp; left; right; simp [B3]; linarith
    have hne4 : -s0v * p.1 - c0v * p.2 ≠ d0 := by
      intro h; apply hp; right; simp [B4]; linarith
    have hc1 : Continuous (fun θ : ℝ => coN (Real.cos θ, Real.sin θ) * p.1 - siN (Real.cos θ, Real.sin θ) * p.2) := by
      have : (fun θ : ℝ => coN (Real.cos θ, Real.sin θ) * p.1 - siN (Real.cos θ, Real.sin θ) * p.2) =
          fun θ => (Real.sin θ ^ 2 - Real.cos θ ^ 2) * p.1 - (2 * Real.cos θ * Real.sin θ) * p.2 := by
        ext θ; rw [hco_trig, hsi_trig]
      rw [this]; fun_prop
    have hc2 : Continuous (fun θ : ℝ => -siN (Real.cos θ, Real.sin θ) * p.1 - coN (Real.cos θ, Real.sin θ) * p.2) := by
      have : (fun θ : ℝ => -siN (Real.cos θ, Real.sin θ) * p.1 - coN (Real.cos θ, Real.sin θ) * p.2) =
          fun θ => -(2 * Real.cos θ * Real.sin θ) * p.1 - (Real.sin θ ^ 2 - Real.cos θ ^ 2) * p.2 := by
        ext θ; rw [hco_trig, hsi_trig]
      rw [this]; fun_prop
    by_cases hmem : p ∈ centeredSet a b c0 d0 c0v s0v
    · have h5 : -a < c0v * p.1 - s0v * p.2 := lt_of_le_of_ne hmem.2.2.2.2.1 (Ne.symm hne1)
      have h6 : c0v * p.1 - s0v * p.2 < b := lt_of_le_of_ne hmem.2.2.2.2.2.1 hne2
      have h7 : -c0 < -s0v * p.1 - c0v * p.2 := lt_of_le_of_ne hmem.2.2.2.2.2.2.1 (Ne.symm hne3)
      have h8 : -s0v * p.1 - c0v * p.2 < d0 := lt_of_le_of_ne hmem.2.2.2.2.2.2.2 hne4
      have hev : ∀ᶠ θ in nhds θ0,
          (centeredSet a b c0 d0 (coN (Real.cos θ, Real.sin θ))
            (siN (Real.cos θ, Real.sin θ))).indicator (fun _ => (1 : ℝ)) p = 1 := by
        filter_upwards [hc1.continuousAt.eventually (lt_mem_nhds h5),
          hc1.continuousAt.eventually (gt_mem_nhds h6),
          hc2.continuousAt.eventually (lt_mem_nhds h7),
          hc2.continuousAt.eventually (gt_mem_nhds h8)] with θ e5 e6 e7 e8
        have hpθ : p ∈ centeredSet a b c0 d0 (coN (Real.cos θ, Real.sin θ)) (siN (Real.cos θ, Real.sin θ)) :=
          ⟨hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1, le_of_lt e5, le_of_lt e6, le_of_lt e7, le_of_lt e8⟩
        rw [Set.indicator_of_mem hpθ]
      rw [Set.indicator_of_mem hmem]
      exact tendsto_const_nhds.congr' (hev.mono (fun _ h => h.symm))
    · have hnot_ev : ∀ᶠ θ in nhds θ0,
          (centeredSet a b c0 d0 (coN (Real.cos θ, Real.sin θ))
            (siN (Real.cos θ, Real.sin θ))).indicator (fun _ => (1 : ℝ)) p = 0 := by
        by_cases hrect : -a ≤ p.1 ∧ p.1 ≤ b ∧ -c0 ≤ p.2 ∧ p.2 ≤ d0
        · have hviol : c0v * p.1 - s0v * p.2 < -a ∨ b < c0v * p.1 - s0v * p.2 ∨
              -s0v * p.1 - c0v * p.2 < -c0 ∨ d0 < -s0v * p.1 - c0v * p.2 := by
            by_contra hall; push_neg at hall
            exact hmem ⟨hrect.1, hrect.2.1, hrect.2.2.1, hrect.2.2.2,
              hall.1, hall.2.1, hall.2.2.1, hall.2.2.2⟩
          rcases hviol with hv | hv | hv | hv
          · filter_upwards [hc1.continuousAt.eventually (gt_mem_nhds hv)] with θ e
            rw [Set.indicator_of_notMem]; intro h; linarith [h.2.2.2.2.1]
          · filter_upwards [hc1.continuousAt.eventually (lt_mem_nhds hv)] with θ e
            rw [Set.indicator_of_notMem]; intro h; linarith [h.2.2.2.2.2.1]
          · filter_upwards [hc2.continuousAt.eventually (gt_mem_nhds hv)] with θ e
            rw [Set.indicator_of_notMem]; intro h; linarith [h.2.2.2.2.2.2.1]
          · filter_upwards [hc2.continuousAt.eventually (lt_mem_nhds hv)] with θ e
            rw [Set.indicator_of_notMem]; intro h; linarith [h.2.2.2.2.2.2.2]
        · exact Filter.Eventually.of_forall (fun θ => by
            rw [Set.indicator_of_notMem]; intro h
            exact hrect ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
      rw [Set.indicator_of_notMem hmem]
      exact tendsto_const_nhds.congr' (hnot_ev.mono (fun _ h => h.symm))

lemma exists_maximizer (W H px py : ℚ) (hint : OMA.S_mo_489200.interior W H px py) :
    ∃ normal : ℝ × ℝ, OMA.S_mo_489200.maximizes W H px py normal := by
  have hcont := continuous_overlap_angle W H px py hint
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
    ⟨0, le_rfl, by positivity⟩
  rcases isCompact_Icc.exists_isMaxOn hne hcont.continuousOn with ⟨θ0, hθ0, hmax⟩
  refine ⟨(Real.cos θ0, Real.sin θ0), ?_, ?_⟩
  · intro h
    have hc : Real.cos θ0 = 0 := congrArg Prod.fst h
    have hs : Real.sin θ0 = 0 := congrArg Prod.snd h
    have := Real.cos_sq_add_sin_sq θ0
    rw [hc, hs] at this; norm_num at this
  · intro other hother
    set r : ℝ := Real.sqrt (other.1 ^ 2 + other.2 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (normal_sq_pos hother)
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hunit : (other.1 / r) ^ 2 + (other.2 / r) ^ 2 = 1 := by
      have hr2 : r ^ 2 = other.1 ^ 2 + other.2 ^ 2 :=
        Real.sq_sqrt (le_of_lt (normal_sq_pos hother))
      field_simp [hr_ne]; linarith
    -- Express (other.1 / r, other.2 / r) as (cos θ, sin θ) with θ ∈ [0, 2π]
    set z : ℂ := ⟨other.1 / r, other.2 / r⟩
    have hz_norm : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      change Real.sqrt ((other.1 / r) * (other.1 / r) + (other.2 / r) * (other.2 / r)) = 1
      have : (other.1 / r) * (other.1 / r) + (other.2 / r) * (other.2 / r) = 1 := by
        linarith [sq (other.1 / r), sq (other.2 / r)]
      rw [this, Real.sqrt_one]
    have harg_cos : Real.cos z.arg = other.1 / r := by
      have := Complex.cos_arg (show z ≠ 0 by intro h; rw [h, norm_zero] at hz_norm; norm_num at hz_norm)
      simpa [hz_norm, z] using this
    have harg_sin : Real.sin z.arg = other.2 / r := by
      have := Complex.sin_arg z
      simpa [hz_norm, z] using this
    set θ : ℝ := if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi
    have hθ_mem : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have h1 := Complex.neg_pi_lt_arg z
      have h2 := Complex.arg_le_pi z
      unfold θ
      split_ifs with h
      · exact ⟨h, by linarith [Real.pi_pos]⟩
      · push_neg at h; exact ⟨by linarith, by linarith⟩
    have hθ_cos : Real.cos θ = other.1 / r := by
      unfold θ; split_ifs
      · exact harg_cos
      · rw [Real.cos_add_two_pi]; exact harg_cos
    have hθ_sin : Real.sin θ = other.2 / r := by
      unfold θ; split_ifs
      · exact harg_sin
      · rw [Real.sin_add_two_pi]; exact harg_sin
    have heq : OMA.S_mo_489200.overlap W H px py other =
        OMA.S_mo_489200.overlap W H px py (Real.cos θ, Real.sin θ) := by
      have hsc : (Real.cos θ, Real.sin θ) = (r⁻¹ * other.1, r⁻¹ * other.2) := by
        ext
        · rw [hθ_cos, div_eq_inv_mul]
        · rw [hθ_sin, div_eq_inv_mul]
      rw [hsc, overlap_scale W H px py hother (inv_ne_zero hr_ne)]
    rw [heq]
    exact hmax hθ_mem

/-! 6.2 Trapezoid exclusion helpers for witness `(6, 3, 1, 1)` -/

lemma volume_trapezoid_above (x1 x2 y1 y2 m b : ℝ) (hx : x1 ≤ x2)
    (hlo : ∀ x ∈ Set.Icc x1 x2, y1 ≤ m * x + b)
    (hhi : ∀ x ∈ Set.Icc x1 x2, m * x + b ≤ y2) :
    (volume {p : ℝ × ℝ | p.1 ∈ Set.Icc x1 x2 ∧ p.2 ∈ Set.Icc y1 y2 ∧ m * p.1 + b < p.2}).toReal =
      (x2 - x1) * (y2 - m * ((x1 + x2) / 2) - b) := by
  set S : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Icc x1 x2 ∧ p.2 ∈ Set.Icc y1 y2 ∧ m * p.1 + b < p.2}
  have hmeas : MeasurableSet S := by
    have h1 : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Set.Icc x1 x2} :=
      measurableSet_Icc.preimage measurable_fst
    have h2 : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Icc y1 y2} :=
      measurableSet_Icc.preimage measurable_snd
    have h3 : MeasurableSet {p : ℝ × ℝ | m * p.1 + b < p.2} :=
      measurableSet_lt ((measurable_const.mul measurable_fst).add measurable_const) measurable_snd
    exact h1.inter (h2.inter h3)
  have hvol : volume S = ∫⁻ x in Set.Icc x1 x2, ENNReal.ofReal (y2 - (m * x + b)) := by
    rw [vol_prod_eq, MeasureTheory.Measure.prod_apply hmeas,
      ← MeasureTheory.lintegral_indicator measurableSet_Icc]
    congr 1; ext x
    by_cases hxm : x ∈ Set.Icc x1 x2
    · rw [Set.indicator_of_mem hxm]
      have hpre : Prod.mk x ⁻¹' S = Set.Ioc (m * x + b) y2 := by
        ext y; simp only [Set.mem_preimage, S, Set.mem_setOf_eq, Set.mem_Icc, Set.mem_Ioc,
          hxm.1, hxm.2, true_and]
        constructor
        · rintro ⟨⟨_, hy2⟩, hlt⟩; exact ⟨hlt, hy2⟩
        · rintro ⟨hlt, hy2⟩; exact ⟨⟨le_trans (hlo x hxm) (le_of_lt hlt), hy2⟩, hlt⟩
      rw [hpre, Real.volume_Ioc]
    · rw [Set.indicator_of_notMem hxm]
      have hpre : Prod.mk x ⁻¹' S = ∅ := by
        ext y; simp only [Set.mem_preimage, S, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hx', _⟩; exact hxm hx'
      rw [hpre, measure_empty]
  have hint : IntegrableOn (fun x => y2 - (m * x + b)) (Set.Icc x1 x2) volume :=
    (continuous_const.sub ((continuous_const.mul continuous_id).add continuous_const)).continuousOn.integrableOn_Icc
  have hnn : ∀ᵐ x ∂(volume.restrict (Set.Icc x1 x2)), 0 ≤ y2 - (m * x + b) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall (fun x hxm => sub_nonneg.mpr (hhi x hxm))
  rw [hvol, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn]
  have hint_nn : 0 ≤ ∫ x in Set.Icc x1 x2, (y2 - (m * x + b)) :=
    MeasureTheory.setIntegral_nonneg measurableSet_Icc (fun x hxm => sub_nonneg.mpr (hhi x hxm))
  rw [ENNReal.toReal_ofReal hint_nn, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hx]
  have hlin : (fun x : ℝ => y2 - (m * x + b)) = fun x => (y2 - b) - m * x := by ext x; ring
  rw [hlin, integral_affine_sub]; ring

lemma volume_trapezoid_right (x1 x2 y1 y2 m b : ℝ) (hy : y1 ≤ y2)
    (hlo : ∀ y ∈ Set.Icc y1 y2, x1 ≤ m * y + b)
    (hhi : ∀ y ∈ Set.Icc y1 y2, m * y + b ≤ x2) :
    (volume {p : ℝ × ℝ | p.1 ∈ Set.Icc x1 x2 ∧ p.2 ∈ Set.Icc y1 y2 ∧ m * p.2 + b < p.1}).toReal =
      (y2 - y1) * (x2 - m * ((y1 + y2) / 2) - b) := by
  set S : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Icc x1 x2 ∧ p.2 ∈ Set.Icc y1 y2 ∧ m * p.2 + b < p.1}
  have hmeas : MeasurableSet S := by
    have h1 : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Set.Icc x1 x2} :=
      measurableSet_Icc.preimage measurable_fst
    have h2 : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Icc y1 y2} :=
      measurableSet_Icc.preimage measurable_snd
    have h3 : MeasurableSet {p : ℝ × ℝ | m * p.2 + b < p.1} :=
      measurableSet_lt ((measurable_const.mul measurable_snd).add measurable_const) measurable_fst
    exact h1.inter (h2.inter h3)
  have hvol : volume S = ∫⁻ y in Set.Icc y1 y2, ENNReal.ofReal (x2 - (m * y + b)) := by
    rw [vol_prod_eq, MeasureTheory.Measure.prod_apply_symm hmeas,
      ← MeasureTheory.lintegral_indicator measurableSet_Icc]
    congr 1; ext y
    by_cases hym : y ∈ Set.Icc y1 y2
    · rw [Set.indicator_of_mem hym]
      have hpre : (fun x => (x, y)) ⁻¹' S = Set.Ioc (m * y + b) x2 := by
        ext x; simp only [Set.mem_preimage, S, Set.mem_setOf_eq, Set.mem_Icc, Set.mem_Ioc,
          hym.1, hym.2, true_and]
        constructor
        · rintro ⟨⟨_, hx2⟩, hlt⟩; exact ⟨hlt, hx2⟩
        · rintro ⟨hlt, hx2⟩; exact ⟨⟨le_trans (hlo y hym) (le_of_lt hlt), hx2⟩, hlt⟩
      rw [hpre, Real.volume_Ioc]
    · rw [Set.indicator_of_notMem hym]
      have hpre : (fun x => (x, y)) ⁻¹' S = ∅ := by
        ext x; simp only [Set.mem_preimage, S, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, hy', _⟩; exact hym hy'
      rw [hpre, measure_empty]
  have hint : IntegrableOn (fun y => x2 - (m * y + b)) (Set.Icc y1 y2) volume :=
    (continuous_const.sub ((continuous_const.mul continuous_id).add continuous_const)).continuousOn.integrableOn_Icc
  have hnn : ∀ᵐ y ∂(volume.restrict (Set.Icc y1 y2)), 0 ≤ x2 - (m * y + b) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall (fun y hym => sub_nonneg.mpr (hhi y hym))
  rw [hvol, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn]
  have hint_nn : 0 ≤ ∫ y in Set.Icc y1 y2, (x2 - (m * y + b)) :=
    MeasureTheory.setIntegral_nonneg measurableSet_Icc (fun y hym => sub_nonneg.mpr (hhi y hym))
  rw [ENNReal.toReal_ofReal hint_nn, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hy]
  have hlin : (fun y : ℝ => x2 - (m * y + b)) = fun y => (x2 - b) - m * y := by ext y; ring
  rw [hlin, integral_affine_sub]; ring

lemma overlap_le_of_excluded_sub {n : ℝ × ℝ} (hn : n ≠ 0) {S : Set (ℝ × ℝ)}
    (hS_meas : MeasurableSet S)
    (hS_rect : S ⊆ Set.Icc (-1 : ℝ) 5 ×ˢ Set.Icc (-1 : ℝ) 2)
    (hS_disj : Disjoint S (centeredSet 1 5 1 2 (coN n) (siN n)))
    (hS_area : 326 / 100 ≤ (volume S).toReal) :
    OMA.S_mo_489200.overlap 6 3 1 1 n ≤ 737 / 100 := by
  rw [overlap_eq_centered 6 3 1 1 hn]
  have hnorm : ((6 : ℚ) : ℝ) - ((1 : ℚ) : ℝ) = 5 := by norm_num
  have hnorm2 : ((3 : ℚ) : ℝ) - ((1 : ℚ) : ℝ) = 2 := by norm_num
  simp only [Rat.cast_one, hnorm, hnorm2]
  set C := centeredSet 1 5 1 2 (coN n) (siN n)
  set R : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 5 ×ˢ Set.Icc (-1 : ℝ) 2
  have hC_meas : MeasurableSet C := measurableSet_centeredSet 1 5 1 2 _ _
  have hC_sub : C ⊆ R := fun ⟨x, y⟩ h => ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2.1⟩⟩
  have hR_vol : volume R = ENNReal.ofReal 18 := by
    rw [vol_prod_eq, MeasureTheory.Measure.prod_prod,
      Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hR_fin : volume R ≠ ⊤ := by rw [hR_vol]; exact ENNReal.ofReal_ne_top
  have hle : volume S + volume C ≤ volume R := by
    rw [← measure_union hS_disj hC_meas]
    exact measure_mono (Set.union_subset hS_rect hC_sub)
  have hS_fin : volume S ≠ ⊤ := ne_top_of_le_ne_top hR_fin (measure_mono hS_rect)
  have hC_fin : volume C ≠ ⊤ := ne_top_of_le_ne_top hR_fin (measure_mono hC_sub)
  have hsum_real : (volume S).toReal + (volume C).toReal ≤ (volume R).toReal := by
    rw [← ENNReal.toReal_add hS_fin hC_fin]
    exact ENNReal.toReal_mono hR_fin hle
  rw [hR_vol, ENNReal.toReal_ofReal (by norm_num)] at hsum_real
  linarith

lemma witness_case_B {n : ℝ × ℝ} (hn : n ≠ 0) (hB : 1 / 2 ≤ siN n ∧ -1 / 2 ≤ coN n) :
    OMA.S_mo_489200.overlap 6 3 1 1 n ≤ 737 / 100 := by
  set c := coN n; set s := siN n
  have hsq : c ^ 2 + s ^ 2 = 1 := coN_sq_add_siN_sq hn
  have hc1 : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hs_pos : 0 < s := by linarith [hB.1]
  set S : Set (ℝ × ℝ) :=
    {p | p.1 ∈ Set.Icc (-1 : ℝ) 5 ∧ p.2 ∈ Set.Icc (-1 : ℝ) (3 / 2) ∧ (-c / s) * p.2 + (1 / s) < p.1}
  have hS_meas : MeasurableSet S :=
    (measurableSet_Icc.preimage measurable_fst).inter
      ((measurableSet_Icc.preimage measurable_snd).inter
        (measurableSet_lt ((measurable_const.mul measurable_snd).add measurable_const) measurable_fst))
  have hS_rect : S ⊆ Set.Icc (-1 : ℝ) 5 ×ˢ Set.Icc (-1 : ℝ) 2 := by
    intro ⟨x, y⟩ ⟨hx, hy, _⟩; exact ⟨hx, ⟨hy.1, by linarith [hy.2]⟩⟩
  have hS_disj : Disjoint S (centeredSet 1 5 1 2 c s) := by
    rw [Set.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    simp only [centeredSet, Set.mem_setOf_eq] at h2
    have hlt : (1 - c * y) / s < x := by linarith [h1.2.2, show (-c / s) * y + 1 / s = (1 - c * y) / s by ring]
    have hmul : 1 - c * y < x * s := (div_lt_iff₀ hs_pos).mp hlt
    linarith [h2.2.2.2.2.2.1]
  have hvol := volume_trapezoid_right (-1) 5 (-1) (3 / 2) (-c / s) (1 / s) (by norm_num)
    (fun y hy => by
      rw [show (-c / s) * y + 1 / s = (1 - c * y) / s by ring, le_div_iff₀ hs_pos]
      have hcy : c * y ≤ 3 / 2 := by
        rcases le_total 0 c with hc0 | hc0 <;> nlinarith [hy.1, hy.2, hc1, hB.2]
      nlinarith [hB.1])
    (fun y hy => by
      rw [show (-c / s) * y + 1 / s = (1 - c * y) / s by ring, div_le_iff₀ hs_pos]
      have hcy : -1 ≤ c * y := by
        rcases le_total 0 c with hc0 | hc0 <;> nlinarith [hy.1, hy.2, hc1, hB.2]
      nlinarith [hB.1])
  have harea : 326 / 100 ≤ (volume S).toReal := by
    rw [hvol]
    have h1 : ((3 : ℝ) / 2 - -1) * (5 - -c / s * ((-1 + 3 / 2) / 2) - 1 / s) =
        (25 * s + (5 / 4) * c - 5) / (2 * s) := by field_simp [ne_of_gt hs_pos]; ring
    rw [h1, le_div_iff₀ (by linarith)]
    nlinarith [hB.1, hB.2]
  exact overlap_le_of_excluded_sub hn hS_meas hS_rect hS_disj harea

lemma witness_case_C {n : ℝ × ℝ} (hn : n ≠ 0) (hC : coN n ≤ -1 / 2) :
    OMA.S_mo_489200.overlap 6 3 1 1 n ≤ 737 / 100 := by
  set c := coN n; set s := siN n
  have hsq : c ^ 2 + s ^ 2 = 1 := coN_sq_add_siN_sq hn
  have hmc_pos : 0 < -c := by linarith
  have hc_ne : c ≠ 0 := by linarith
  set S : Set (ℝ × ℝ) :=
    {p | p.1 ∈ Set.Icc (-1 : ℝ) 5 ∧ p.2 ∈ Set.Icc (-1 : ℝ) (3 / 2) ∧ (-s / (-c)) * p.2 + (1 / (-c)) < p.1}
  have hS_meas : MeasurableSet S :=
    (measurableSet_Icc.preimage measurable_fst).inter
      ((measurableSet_Icc.preimage measurable_snd).inter
        (measurableSet_lt ((measurable_const.mul measurable_snd).add measurable_const) measurable_fst))
  have hS_rect : S ⊆ Set.Icc (-1 : ℝ) 5 ×ˢ Set.Icc (-1 : ℝ) 2 := by
    intro ⟨x, y⟩ ⟨hx, hy, _⟩; exact ⟨hx, ⟨hy.1, by linarith [hy.2]⟩⟩
  have hS_disj : Disjoint S (centeredSet 1 5 1 2 c s) := by
    rw [Set.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    simp only [centeredSet, Set.mem_setOf_eq] at h2
    have hlt : (1 - s * y) / (-c) < x := by linarith [h1.2.2, show (-s / (-c)) * y + 1 / (-c) = (1 - s * y) / (-c) by ring]
    have hmul : 1 - s * y < x * (-c) := (div_lt_iff₀ hmc_pos).mp hlt
    linarith [h2.2.2.2.1]
  have hs_sq : s ^ 2 ≤ 3 / 4 := by nlinarith
  have hs_bnd : -9 / 10 ≤ s ∧ s ≤ 9 / 10 := by constructor <;> nlinarith
  have hvol := volume_trapezoid_right (-1) 5 (-1) (3 / 2) (-s / (-c)) (1 / (-c)) (by norm_num)
    (fun y hy => by
      rw [show (-s / (-c)) * y + 1 / (-c) = (1 - s * y) / (-c) by ring, le_div_iff₀ hmc_pos]
      have hsy : s * y ≤ 27 / 20 := by
        rcases le_total 0 s with hs0 | hs0 <;> nlinarith [hy.1, hy.2, hs_bnd.1, hs_bnd.2]
      nlinarith)
    (fun y hy => by
      rw [show (-s / (-c)) * y + 1 / (-c) = (1 - s * y) / (-c) by ring, div_le_iff₀ hmc_pos]
      have hsy : -27 / 20 ≤ s * y := by
        rcases le_total 0 s with hs0 | hs0 <;> nlinarith [hy.1, hy.2, hs_bnd.1, hs_bnd.2]
      nlinarith)
  have harea : 326 / 100 ≤ (volume S).toReal := by
    rw [hvol]
    have h1 : ((3 : ℝ) / 2 - -1) * (5 - -s / (-c) * ((-1 + 3 / 2) / 2) - 1 / (-c)) =
        (25 * (-c) + (5 / 4) * s - 5) / (2 * (-c)) := by field_simp [hc_ne, ne_of_gt hmc_pos]; ring
    rw [h1, le_div_iff₀ (by linarith)]
    nlinarith [hs_bnd.1]
  exact overlap_le_of_excluded_sub hn hS_meas hS_rect hS_disj harea

lemma witness_case_D {n : ℝ × ℝ} (hn : n ≠ 0)
    (hC : -1 / 2 < coN n) (hc_le78 : coN n ≤ 78 / 100) (hD : siN n ≤ -1 / 2) :
    OMA.S_mo_489200.overlap 6 3 1 1 n ≤ 737 / 100 := by
  set c := coN n; set s := siN n
  have hsq : c ^ 2 + s ^ 2 = 1 := coN_sq_add_siN_sq hn
  have hms_pos : 0 < -s := by linarith
  have hs_ne : s ≠ 0 := by linarith
  have hms_ge62 : 62 / 100 ≤ -s := by nlinarith
  set S : Set (ℝ × ℝ) :=
    {p | p.1 ∈ Set.Icc (-1 : ℝ) 5 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1 ∧ (c / (-s)) * p.2 + (2 / (-s)) < p.1}
  have hS_meas : MeasurableSet S :=
    (measurableSet_Icc.preimage measurable_fst).inter
      ((measurableSet_Icc.preimage measurable_snd).inter
        (measurableSet_lt ((measurable_const.mul measurable_snd).add measurable_const) measurable_fst))
  have hS_rect : S ⊆ Set.Icc (-1 : ℝ) 5 ×ˢ Set.Icc (-1 : ℝ) 2 := by
    intro ⟨x, y⟩ ⟨hx, hy, _⟩; exact ⟨hx, ⟨hy.1, by linarith [hy.2]⟩⟩
  have hS_disj : Disjoint S (centeredSet 1 5 1 2 c s) := by
    rw [Set.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    simp only [centeredSet, Set.mem_setOf_eq] at h2
    have hlt : (2 + c * y) / (-s) < x := by linarith [h1.2.2, show (c / (-s)) * y + 2 / (-s) = (2 + c * y) / (-s) by ring]
    have hmul : 2 + c * y < x * (-s) := (div_lt_iff₀ hms_pos).mp hlt
    linarith [h2.2.2.2.2.2.2]
  have hvol := volume_trapezoid_right (-1) 5 (-1) 1 (c / (-s)) (2 / (-s)) (by norm_num)
    (fun y hy => by
      rw [show (c / (-s)) * y + 2 / (-s) = (2 + c * y) / (-s) by ring, le_div_iff₀ hms_pos]
      have hcy : -1 ≤ c * y := by
        rcases le_total 0 c with hc0 | hc0 <;> nlinarith [hy.1, hy.2, hc_le78, hC]
      nlinarith)
    (fun y hy => by
      rw [show (c / (-s)) * y + 2 / (-s) = (2 + c * y) / (-s) by ring, div_le_iff₀ hms_pos]
      have hcy : c * y ≤ 78 / 100 := by
        rcases le_total 0 c with hc0 | hc0 <;> nlinarith [hy.1, hy.2, hc_le78, hC]
      nlinarith [hms_ge62])
  have harea : 326 / 100 ≤ (volume S).toReal := by
    rw [hvol]
    have h1 : (1 - (-1 : ℝ)) * (5 - c / (-s) * ((-1 + 1) / 2) - 2 / (-s)) =
        (10 * (-s) - 4) / (-s) := by field_simp [hs_ne, ne_of_gt hms_pos]; ring
    rw [h1, le_div_iff₀ hms_pos]
    nlinarith [hms_ge62]
  exact overlap_le_of_excluded_sub hn hS_meas hS_rect hS_disj harea

lemma witness_case_A1 {n : ℝ × ℝ} (hn : n ≠ 0)
    (hc_ge86 : 86 / 100 ≤ coN n) (hs_ge : -21 / 100 ≤ siN n) (hA1 : siN n ≤ 1 / 4) :
    OMA.S_mo_489200.overlap 6 3 1 1 n ≤ 737 / 100 := by
  set c := coN n; set s := siN n
  have hsq : c ^ 2 + s ^ 2 = 1 := coN_sq_add_siN_sq hn
  have hc_pos : 0 < c := by linarith
  have hc_ge96 : 968 / 1000 ≤ c := by nlinarith
  set S : Set (ℝ × ℝ) :=
    {p | p.1 ∈ Set.Icc (-1 : ℝ) (22 / 5) ∧ p.2 ∈ Set.Icc (-1 : ℝ) 2 ∧ (-s / c) * p.1 + (1 / c) < p.2}
  have hS_meas : MeasurableSet S :=
    (measurableSet_Icc.preimage measurable_fst).inter
      ((measurableSet_Icc.preimage measurable_snd).inter
        (measurableSet_lt ((measurable_const.mul measurable_fst).add measurable_const) measurable_snd))
  have hS_rect : S ⊆ Set.Icc (-1 : ℝ) 5 ×ˢ Set.Icc (-1 : ℝ) 2 := by
    intro ⟨x, y⟩ ⟨hx, hy, _⟩; exact ⟨⟨hx.1, by linarith [hx.2]⟩, hy⟩
  have hS_disj : Disjoint S (centeredSet 1 5 1 2 c s) := by
    rw [Set.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    simp only [centeredSet, Set.mem_setOf_eq] at h2
    have hlt : (1 - s * x) / c < y := by linarith [h1.2.2, show (-s / c) * x + 1 / c = (1 - s * x) / c by ring]
    have hmul : 1 - s * x < y * c := (div_lt_iff₀ hc_pos).mp hlt
    linarith [h2.2.2.2.2.2.1]
  have hvol := volume_trapezoid_above (-1) (22 / 5) (-1) 2 (-s / c) (1 / c) (by norm_num)
    (fun x hx => by
      rw [show (-s / c) * x + 1 / c = (1 - s * x) / c by ring, le_div_iff₀ hc_pos]
      have hsx : s * x ≤ 11 / 10 := by
        rcases le_total 0 s with hs0 | hs0 <;> nlinarith [hx.1, hx.2, hs_ge, hA1]
      nlinarith [hc_ge96])
    (fun x hx => by
      rw [show (-s / c) * x + 1 / c = (1 - s * x) / c by ring, div_le_iff₀ hc_pos]
      have hsx : -924 / 1000 ≤ s * x := by
        rcases le_total 0 s with hs0 | hs0 <;> nlinarith [hx.1, hx.2, hs_ge, hA1]
      nlinarith [hc_ge96])
  have harea : 326 / 100 ≤ (volume S).toReal := by
    rw [hvol]
    have h1 : ((22 : ℝ) / 5 - -1) * (2 - -s / c * ((-1 + 22 / 5) / 2) - 1 / c) =
        (27 * (2 * c + (17 / 10) * s - 1)) / (5 * c) := by field_simp [ne_of_gt hc_pos]; ring
    rw [h1, le_div_iff₀ (by linarith)]
    have hquad2 : (270 - 459 * s) ^ 2 ≤ 377 ^ 2 * c ^ 2 := by
      have hsub : c ^ 2 = 1 - s ^ 2 := by linarith
      rw [hsub]
      have hend : 0 ≤ (s + 21 / 100) * (1 / 4 - s) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    nlinarith
  exact overlap_le_of_excluded_sub hn hS_meas hS_rect hS_disj harea

lemma witness_case_A2 {n : ℝ × ℝ} (hn : n ≠ 0)
    (hc_ge86 : 86 / 100 ≤ coN n) (hA1 : 1 / 4 < siN n) (hs_lt : siN n < 1 / 2) :
    OMA.S_mo_489200.overlap 6 3 1 1 n ≤ 737 / 100 := by
  set c := coN n; set s := siN n
  have hc_pos : 0 < c := by linarith
  set S : Set (ℝ × ℝ) :=
    {p | p.1 ∈ Set.Icc (-1 : ℝ) (7 / 2) ∧ p.2 ∈ Set.Icc (-1 : ℝ) 2 ∧ (-s / c) * p.1 + (1 / c) < p.2}
  have hS_meas : MeasurableSet S :=
    (measurableSet_Icc.preimage measurable_fst).inter
      ((measurableSet_Icc.preimage measurable_snd).inter
        (measurableSet_lt ((measurable_const.mul measurable_fst).add measurable_const) measurable_snd))
  have hS_rect : S ⊆ Set.Icc (-1 : ℝ) 5 ×ˢ Set.Icc (-1 : ℝ) 2 := by
    intro ⟨x, y⟩ ⟨hx, hy, _⟩; exact ⟨⟨hx.1, by linarith [hx.2]⟩, hy⟩
  have hS_disj : Disjoint S (centeredSet 1 5 1 2 c s) := by
    rw [Set.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    simp only [centeredSet, Set.mem_setOf_eq] at h2
    have hlt : (1 - s * x) / c < y := by linarith [h1.2.2, show (-s / c) * x + 1 / c = (1 - s * x) / c by ring]
    have hmul : 1 - s * x < y * c := (div_lt_iff₀ hc_pos).mp hlt
    linarith [h2.2.2.2.2.2.1]
  have hvol := volume_trapezoid_above (-1) (7 / 2) (-1) 2 (-s / c) (1 / c) (by norm_num)
    (fun x hx => by
      rw [show (-s / c) * x + 1 / c = (1 - s * x) / c by ring, le_div_iff₀ hc_pos]
      nlinarith [hx.2, hs_lt, hc_ge86])
    (fun x hx => by
      rw [show (-s / c) * x + 1 / c = (1 - s * x) / c by ring, div_le_iff₀ hc_pos]
      nlinarith [hx.1, hA1, hs_lt, hc_ge86])
  have harea : 326 / 100 ≤ (volume S).toReal := by
    rw [hvol]
    have h1 : ((7 : ℝ) / 2 - -1) * (2 - -s / c * ((-1 + 7 / 2) / 2) - 1 / c) =
        (9 * (2 * c + (5 / 4) * s - 1)) / (2 * c) := by field_simp [ne_of_gt hc_pos]; ring
    rw [h1, le_div_iff₀ (by linarith)]
    nlinarith [hc_ge86, hA1]
  exact overlap_le_of_excluded_sub hn hS_meas hS_rect hS_disj harea

lemma witness_outside_bound {n : ℝ × ℝ} (hn : n ≠ 0)
    (hout : ¬ (78 / 100 < coN n ∧ siN n < -21 / 100)) :
    OMA.S_mo_489200.overlap 6 3 1 1 n ≤ 737 / 100 := by
  have hsq : coN n ^ 2 + siN n ^ 2 = 1 := coN_sq_add_siN_sq hn
  by_cases hB : 1 / 2 ≤ siN n ∧ -1 / 2 ≤ coN n
  · exact witness_case_B hn hB
  by_cases hC : coN n ≤ -1 / 2
  · exact witness_case_C hn hC
  push_neg at hC
  by_cases hD : siN n ≤ -1 / 2
  · have hc_le78 : coN n ≤ 78 / 100 := by
      by_contra h; push_neg at h; exact hout ⟨h, by linarith⟩
    exact witness_case_D hn hC hc_le78 hD
  push_neg at hD
  have hs_lt : siN n < 1 / 2 := by
    by_contra h; push_neg at h; exact hB ⟨h, le_of_lt hC⟩
  have hc_ge86 : 86 / 100 ≤ coN n := by nlinarith
  have hs_ge : -21 / 100 ≤ siN n := by
    by_contra h; push_neg at h; exact hout ⟨by linarith, h⟩
  by_cases hA1 : siN n ≤ 1 / 4
  · exact witness_case_A1 hn hc_ge86 hs_ge hA1
  · push_neg at hA1; exact witness_case_A2 hn hc_ge86 hA1 hs_lt

/-! 6.3 Exact 8-gon evaluation on `78/100 < coT t ∧ siT t < -21/100` -/

noncomputable def A8 (t : ℝ) : ℝ :=
  -(t ^ 2 + 1) * (61 * t ^ 2 + 44 * t + 1) / (4 * t * (t ^ 2 - 1))

lemma volume_right_triangle_below (x0 y0 dx dy : ℝ) (hdx : 0 < dx) (hdy : 0 < dy) :
    (volume {p : ℝ × ℝ | x0 ≤ p.1 ∧ p.1 ≤ x0 + dx ∧ y0 ≤ p.2 ∧
      (p.1 - x0) / dx + (p.2 - y0) / dy < 1}).toReal = dx * dy / 2 := by
  set S : Set (ℝ × ℝ) := {p | x0 ≤ p.1 ∧ p.1 ≤ x0 + dx ∧ y0 ≤ p.2 ∧ (p.1 - x0) / dx + (p.2 - y0) / dy < 1}
  have hmeas : MeasurableSet S := by
    have h1 : MeasurableSet {p : ℝ × ℝ | x0 ≤ p.1} := measurableSet_le measurable_const measurable_fst
    have h2 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ x0 + dx} := measurableSet_le measurable_fst measurable_const
    have h3 : MeasurableSet {p : ℝ × ℝ | y0 ≤ p.2} := measurableSet_le measurable_const measurable_snd
    have h4 : MeasurableSet {p : ℝ × ℝ | (p.1 - x0) / dx + (p.2 - y0) / dy < 1} :=
      measurableSet_lt (((measurable_fst.sub measurable_const).div_const dx).add
        ((measurable_snd.sub measurable_const).div_const dy)) (measurable_const : Measurable (fun _ : ℝ × ℝ => (1 : ℝ)))
    exact h1.inter (h2.inter (h3.inter h4))
  have hvol : volume S = ∫⁻ x in Set.Icc x0 (x0 + dx), ENNReal.ofReal (dy * (1 - (x - x0) / dx)) := by
    rw [vol_prod_eq, MeasureTheory.Measure.prod_apply hmeas,
      ← MeasureTheory.lintegral_indicator measurableSet_Icc]
    congr 1; ext x
    by_cases hxm : x ∈ Set.Icc x0 (x0 + dx)
    · rw [Set.indicator_of_mem hxm]
      have hpre : Prod.mk x ⁻¹' S = Set.Ico y0 (y0 + dy * (1 - (x - x0) / dx)) := by
        ext y; simp only [Set.mem_preimage, S, Set.mem_setOf_eq, Set.mem_Ico, hxm.1, hxm.2, true_and]
        constructor <;> rintro ⟨hy0, hlt⟩ <;> refine ⟨hy0, ?_⟩
        · have : (y - y0) / dy < 1 - (x - x0) / dx := by linarith
          have := (div_lt_iff₀ hdy).mp this; linarith
        · have : (y - y0) / dy < 1 - (x - x0) / dx := (div_lt_iff₀ hdy).mpr (by linarith)
          linarith
      rw [hpre, Real.volume_Ico]
      congr 1; ring
    · rw [Set.indicator_of_notMem hxm]
      have hpre : Prod.mk x ⁻¹' S = ∅ := by
        ext y; simp only [Set.mem_preimage, S, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, _⟩; exact hxm ⟨h1, h2⟩
      rw [hpre, measure_empty]
  have hint : IntegrableOn (fun x => dy * (1 - (x - x0) / dx)) (Set.Icc x0 (x0 + dx)) volume :=
    (continuous_const.mul (continuous_const.sub ((continuous_id.sub continuous_const).div_const dx))).continuousOn.integrableOn_Icc
  have hnn : ∀ᵐ x ∂(volume.restrict (Set.Icc x0 (x0 + dx))), 0 ≤ dy * (1 - (x - x0) / dx) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall (fun x hxm => mul_nonneg (le_of_lt hdy) (by
      have : (x - x0) / dx ≤ 1 := (div_le_one hdx).mpr (by linarith [hxm.2])
      linarith))
  rw [hvol, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn]
  have hint_nn : 0 ≤ ∫ x in Set.Icc x0 (x0 + dx), dy * (1 - (x - x0) / dx) :=
    MeasureTheory.setIntegral_nonneg measurableSet_Icc (fun x hxm => mul_nonneg (le_of_lt hdy) (by
      have : (x - x0) / dx ≤ 1 := (div_le_one hdx).mpr (by linarith [hxm.2])
      linarith))
  rw [ENNReal.toReal_ofReal hint_nn, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hlin : (fun x => dy * (1 - (x - x0) / dx)) = fun x => (dy + dy * x0 / dx) - (dy / dx) * x := by
    ext x; field_simp [ne_of_gt hdx]; ring
  rw [hlin, integral_affine_sub]
  field_simp [ne_of_gt hdx]; ring

lemma volume_corner_triangle_flip (a b c d : ℝ) (S : Set (ℝ × ℝ)) (x0 y0 dx dy : ℝ)
    (sx sy : ℝ) (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1)
    (hdx : 0 < dx) (hdy : 0 < dy)
    (hS : S = {p : ℝ × ℝ | x0 ≤ sx * p.1 ∧ sx * p.1 ≤ x0 + dx ∧ y0 ≤ sy * p.2 ∧
      (sx * p.1 - x0) / dx + (sy * p.2 - y0) / dy < 1}) :
    (volume S).toReal = dx * dy / 2 := by
  set T : Set (ℝ × ℝ) := {p | x0 ≤ p.1 ∧ p.1 ≤ x0 + dx ∧ y0 ≤ p.2 ∧
    (p.1 - x0) / dx + (p.2 - y0) / dy < 1}
  have hpre : S = (fun p : ℝ × ℝ => (sx * p.1, sy * p.2)) ⁻¹' T := by
    rw [hS]; ext ⟨x, y⟩; rfl
  have hvol_eq : volume S = volume T := by
    rw [hpre]
    have h1 : (fun p : ℝ × ℝ => (sx * p.1, sy * p.2)) =
        Prod.map (fun x : ℝ => sx * x) (fun y : ℝ => sy * y) := rfl
    rw [h1, vol_prod_eq]
    have hx_mp : MeasurePreserving (fun x : ℝ => sx * x) volume volume := by
      rcases hsx with rfl | rfl
      · have : (fun x : ℝ => (1 : ℝ) * x) = id := by ext x; simp
        rw [this]; exact MeasurePreserving.id volume
      · have : (fun x : ℝ => (-1 : ℝ) * x) = Neg.neg := by ext x; simp
        rw [this]; exact Measure.measurePreserving_neg volume
    have hy_mp : MeasurePreserving (fun y : ℝ => sy * y) volume volume := by
      rcases hsy with rfl | rfl
      · have : (fun y : ℝ => (1 : ℝ) * y) = id := by ext y; simp
        rw [this]; exact MeasurePreserving.id volume
      · have : (fun y : ℝ => (-1 : ℝ) * y) = Neg.neg := by ext y; simp
        rw [this]; exact Measure.measurePreserving_neg volume
    exact (hx_mp.prod hy_mp).measure_preimage (by
      have h1 : MeasurableSet {p : ℝ × ℝ | x0 ≤ p.1} := measurableSet_le measurable_const measurable_fst
      have h2 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ x0 + dx} := measurableSet_le measurable_fst measurable_const
      have h3 : MeasurableSet {p : ℝ × ℝ | y0 ≤ p.2} := measurableSet_le measurable_const measurable_snd
      have h4 : MeasurableSet {p : ℝ × ℝ | (p.1 - x0) / dx + (p.2 - y0) / dy < 1} :=
        measurableSet_lt (((measurable_fst.sub measurable_const).div_const dx).add
          ((measurable_snd.sub measurable_const).div_const dy)) (measurable_const : Measurable (fun _ : ℝ × ℝ => (1 : ℝ)))
      exact (h1.inter (h2.inter (h3.inter h4))).nullMeasurableSet)
  rw [hvol_eq]
  exact volume_right_triangle_below x0 y0 dx dy hdx hdy

lemma A8_algebra_identity {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ^ 2 - 1 ≠ 0) :
    let c := coT t
    let s := siT t
    let v1 := c - s - 1
    let v2 := -5 * s + c - 2
    let v3 := 5 * c - 2 * s - 5
    let v4 := -s + 2 * c - 1
    (18 - ((v1 / c) * (v1 / -s) / 2 + (v2 / -s) * (v2 / c) / 2 +
      (v3 / c) * (v3 / -s) / 2 + (v4 / -s) * (v4 / c) / 2)) / 2 = A8 t := by
  intro c s v1 v2 v3 v4
  have h1p : 1 + t ^ 2 ≠ 0 := by nlinarith
  have h1m' : 1 - t ^ 2 ≠ 0 := by intro h; apply ht1; linarith
  have hc_ne : c ≠ 0 := div_ne_zero h1m' h1p
  have hs_ne : -s ≠ 0 := neg_ne_zero.mpr (div_ne_zero (mul_ne_zero two_ne_zero ht0) h1p)
  have hvsum : (v1 / c) * (v1 / -s) / 2 + (v2 / -s) * (v2 / c) / 2 +
      (v3 / c) * (v3 / -s) / 2 + (v4 / -s) * (v4 / c) / 2 =
      (v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2) / (2 * c * (-s)) := by
    field_simp [hc_ne, hs_ne]; ring
  have hv1_t : v1 = (-2 * t ^ 2 - 2 * t) / (1 + t ^ 2) := by
    dsimp only [v1, c, s, coT, siT]; field_simp [h1p]; ring
  have hv2_t : v2 = (-3 * t ^ 2 - 10 * t - 1) / (1 + t ^ 2) := by
    dsimp only [v2, c, s, coT, siT]; field_simp [h1p]; ring
  have hv3_t : v3 = (-10 * t ^ 2 - 4 * t) / (1 + t ^ 2) := by
    dsimp only [v3, c, s, coT, siT]; field_simp [h1p]; ring
  have hv4_t : v4 = (-3 * t ^ 2 - 2 * t + 1) / (1 + t ^ 2) := by
    dsimp only [v4, c, s, coT, siT]; field_simp [h1p]; ring
  have hcs_t : 2 * c * (-s) = (-4 * t * (1 - t ^ 2)) / (1 + t ^ 2) ^ 2 := by
    dsimp only [c, s, coT, siT]; field_simp [h1p]; ring
  rw [hvsum, hv1_t, hv2_t, hv3_t, hv4_t, hcs_t]
  unfold A8
  have hden1 : -4 * t * (1 - t ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) ht0) h1m'
  have hden2 : 4 * t * (t ^ 2 - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) ht0) ht1
  have hnum_cancel :
      (((-2 * t ^ 2 - 2 * t) / (1 + t ^ 2)) ^ 2 + ((-3 * t ^ 2 - 10 * t - 1) / (1 + t ^ 2)) ^ 2 +
        ((-10 * t ^ 2 - 4 * t) / (1 + t ^ 2)) ^ 2 + ((-3 * t ^ 2 - 2 * t + 1) / (1 + t ^ 2)) ^ 2) /
      ((-4 * t * (1 - t ^ 2)) / (1 + t ^ 2) ^ 2) =
      (122 * t ^ 4 + 160 * t ^ 3 + 124 * t ^ 2 + 16 * t + 2) / (-4 * t * (1 - t ^ 2)) := by
    field_simp [h1p, hden1]; ring
  rw [hnum_cancel]
  field_simp [hden1, hden2]; ring

set_option maxHeartbeats 800000 in
lemma overlap_eq_A8_on_window {t : ℝ} (hco : 78 / 100 < coT t) (hsi : siT t < -21 / 100) :
    OMA.S_mo_489200.overlap 6 3 1 1 (t, 1) = A8 t := by
  have hn : (t, (1 : ℝ)) ≠ 0 := by intro h; have := congrArg Prod.snd h; norm_num at this
  set c := coT t
  set s := siT t
  have hsq : c ^ 2 + s ^ 2 = 1 := coT_sq_add_siT_sq t
  have hc_pos : 0 < c := by linarith
  have hms_pos : 0 < -s := by linarith
  have hc_le1 : c ≤ 1 := by nlinarith
  have hms_lt63 : -s < 63 / 100 := by nlinarith
  have hms_gt21 : 21 / 100 < -s := by linarith
  -- Violations v1, v2, v3, v4 at the 4 corners (-1,-1), (5,-1), (5,2), (-1,2)
  set v1 : ℝ := c - s - 1
  set v2 : ℝ := -5 * s + c - 2
  set v3 : ℝ := 5 * c - 2 * s - 5
  set v4 : ℝ := -s + 2 * c - 1
  have hv1 : 0 < v1 := by
    -- c + (-s) > 1 since c > 0.78 and -s > 0.21 and c^2 + s^2 = 1 => (c + (-s))^2 = 1 + 2*c*(-s) > 1
    have : 1 < (c - s) ^ 2 := by nlinarith
    nlinarith
  have hv2 : 0 < v2 := by
    -- -5*s + c > 2: since -s > 0.21 => 5*(-s) > 1.05; if c >= 0.96 then 1.05 + 0.96 = 2.01 > 2!
    -- If c < 0.96 then s^2 = 1 - c^2 > 1 - 0.9216 = 0.0784 = 0.28^2 => -s > 0.28 => 5*(-s) > 1.4, + 0.78 = 2.18 > 2!
    by_cases hc96 : 96 / 100 ≤ c
    · linarith
    · have : 28 / 100 < -s := by nlinarith
      linarith
  have hv3 : 0 < v3 := by
    -- 5*c + 2*(-s) > 5: (5*c + 2*(-s))^2? Actually 5*c + 2*(-s) - 5 > 0 iff 2*(-s) > 5*(1 - c)
    -- Multiply by (1+c): 2*(-s)*(1+c) vs 5*(1-c^2) = 5*s^2 <=> 2*(1+c) > 5*(-s)!
    -- Here 2*(1+c) > 2*1.78 = 3.56, and 5*(-s) < 5*0.63 = 3.15!!
    have hmul : 5 * (1 - c) < 2 * (-s) := by
      have h1 : 5 * s ^ 2 < 2 * (-s) * (1 + c) := by nlinarith
      have h2 : 1 - c ^ 2 = s ^ 2 := by linarith
      nlinarith
    linarith
  have hv4 : 0 < v4 := by linarith
  -- Legs of the 4 corner triangles
  set dx1 := v1 / c; set dy1 := v1 / (-s)
  set dx2 := v2 / (-s); set dy2 := v2 / c
  set dx3 := v3 / c; set dy3 := v3 / (-s)
  set dx4 := v4 / (-s); set dy4 := v4 / c
  have hdx1 : 0 < dx1 := div_pos hv1 hc_pos
  have hdy1 : 0 < dy1 := div_pos hv1 hms_pos
  have hdx2 : 0 < dx2 := div_pos hv2 hms_pos
  have hdy2 : 0 < dy2 := div_pos hv2 hc_pos
  have hdx3 : 0 < dx3 := div_pos hv3 hc_pos
  have hdy3 : 0 < dy3 := div_pos hv3 hms_pos
  have hdx4 : 0 < dx4 := div_pos hv4 hms_pos
  have hdy4 : 0 < dy4 := div_pos hv4 hc_pos
  -- Check the 4 edge gaps are strictly positive (so the 4 triangles are inside R and pairwise disjoint)!
  have hgap_bot : dx1 + dx2 < 6 := by
    unfold dx1 dx2 v1 v2
    rw [div_add_div _ _ (ne_of_gt hc_pos) (ne_of_gt hms_pos), div_lt_iff₀ (mul_pos hc_pos hms_pos)]
    -- (c - s - 1)*(-s) + (-5*s + c - 2)*c < 6*c*(-s)
    -- <=> -c*s + s^2 + s - 5*c*s + c^2 - 2*c < -6*c*s
    -- <=> (c^2 + s^2) + s - 2*c < 0 <=> 1 + s - 2*c < 0!!
    nlinarith
  have hgap_right : dy2 + dy3 < 3 := by
    unfold dy2 dy3 v2 v3
    rw [div_add_div _ _ (ne_of_gt hc_pos) (ne_of_gt hms_pos), div_lt_iff₀ (mul_pos hc_pos hms_pos)]
    -- (-5*s + c - 2)*(-s) + (5*c - 2*s - 5)*c < 3*c*(-s)
    -- <=> 5*s^2 - c*s + 2*s + 5*c^2 - 2*c*s - 5*c < -3*c*s
    -- <=> 5*(c^2 + s^2) + 2*s - 5*c < 0 <=> 5 + 2*s - 5*c < 0
    -- Wait: 5*(1 - c) < 2*(-s), which is EXACTLY hv3!!
    nlinarith
  have hgap_top : dx3 + dx4 < 6 := by
    unfold dx3 dx4 v3 v4
    rw [div_add_div _ _ (ne_of_gt hc_pos) (ne_of_gt hms_pos), div_lt_iff₀ (mul_pos hc_pos hms_pos)]
    -- (5*c - 2*s - 5)*(-s) + (-s + 2*c - 1)*c < 6*c*(-s)
    -- <=> -5*c*s + 2*s^2 + 5*s - c*s + 2*c^2 - c < -6*c*s
    -- <=> 2*(c^2 + s^2) + 5*s - c < 0 <=> 2 + 5*s - c < 0, which is EXACTLY hv2!!
    nlinarith
  have hgap_left : dy4 + dy1 < 3 := by
    unfold dy4 dy1 v4 v1
    rw [div_add_div _ _ (ne_of_gt hc_pos) (ne_of_gt hms_pos), div_lt_iff₀ (mul_pos hc_pos hms_pos)]
    -- (-s + 2*c - 1)*(-s) + (c - s - 1)*c < 3*c*(-s)
    -- <=> s^2 - 2*c*s + s + c^2 - c*s - c < -3*c*s
    -- <=> (c^2 + s^2) + s - c < 0 <=> 1 + s - c < 0, wait c - s > 1, NO 1 + s - c < 0 <=> c + (-s) > 1!!
    -- YES! 1 - c - (-s) < 0 <=> 1 < c + (-s), which is EXACTLY hv1!!
    nlinarith
  -- Define the 4 violation subsets T1, T2, T3, T4 of R = [-1, 5] × [-1, 2]!
  set R : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 5 ×ˢ Set.Icc (-1 : ℝ) 2
  set T1 : Set (ℝ × ℝ) := {p | p ∈ R ∧ c * p.1 - s * p.2 < -1}
  set T2 : Set (ℝ × ℝ) := {p | p ∈ R ∧ 2 < -s * p.1 - c * p.2}
  set T3 : Set (ℝ × ℝ) := {p | p ∈ R ∧ 5 < c * p.1 - s * p.2}
  set T4 : Set (ℝ × ℝ) := {p | p ∈ R ∧ -s * p.1 - c * p.2 < -1}
  have hR_meas : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have hT1_meas : MeasurableSet T1 := hR_meas.inter
    (measurableSet_lt ((measurable_const.mul measurable_fst).sub (measurable_const.mul measurable_snd)) measurable_const)
  have hT2_meas : MeasurableSet T2 := hR_meas.inter
    (measurableSet_lt measurable_const ((measurable_const.mul measurable_fst).sub (measurable_const.mul measurable_snd)))
  have hT3_meas : MeasurableSet T3 := hR_meas.inter
    (measurableSet_lt measurable_const ((measurable_const.mul measurable_fst).sub (measurable_const.mul measurable_snd)))
  have hT4_meas : MeasurableSet T4 := hR_meas.inter
    (measurableSet_lt ((measurable_const.mul measurable_fst).sub (measurable_const.mul measurable_snd)) measurable_const)
  -- Express each T_i as a flipped right triangle!
  have hT1_eq : T1 = {p : ℝ × ℝ | (-1 : ℝ) ≤ 1 * p.1 ∧ 1 * p.1 ≤ -1 + dx1 ∧ (-1 : ℝ) ≤ 1 * p.2 ∧
      (1 * p.1 - (-1)) / dx1 + (1 * p.2 - (-1)) / dy1 < 1} := by
    ext ⟨x, y⟩; simp only [T1, R, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Icc, one_mul]
    have hlin : (x - -1) / dx1 + (y - -1) / dy1 < 1 ↔ c * x - s * y < -1 := by
      unfold dx1 dy1
      rw [div_div_eq_mul_div, div_div_eq_mul_div, ← add_div, div_lt_one hv1]
      unfold v1; constructor <;> intro h <;> linarith
    constructor
    · rintro ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hlt⟩
      have hlin' := hlin.mpr hlt
      refine ⟨hx1, ?_, hy1, hlin'⟩
      have : (x - -1) / dx1 < 1 := by
        have : 0 ≤ (y - -1) / dy1 := div_nonneg (by linarith) (le_of_lt hdy1)
        linarith
      have := (div_lt_one hdx1).mp this; linarith
    · rintro ⟨hx1, hx2, hy1, hlt⟩
      have hlt' := hlin.mp hlt
      have hy_lt : (y - -1) / dy1 < 1 := by
        have : 0 ≤ (x - -1) / dx1 := div_nonneg (by linarith) (le_of_lt hdx1)
        linarith
      have hy2' : y < -1 + dy1 := by have := (div_lt_one hdy1).mp hy_lt; linarith
      exact ⟨⟨⟨hx1, by linarith⟩, ⟨hy1, by linarith⟩⟩, hlt'⟩
  have hT2_eq : T2 = {p : ℝ × ℝ | (-5 : ℝ) ≤ (-1) * p.1 ∧ (-1) * p.1 ≤ -5 + dx2 ∧ (-1 : ℝ) ≤ 1 * p.2 ∧
      ((-1) * p.1 - (-5)) / dx2 + (1 * p.2 - (-1)) / dy2 < 1} := by
    ext ⟨x, y⟩; simp only [T2, R, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Icc, one_mul]
    have hlin : ((-1) * x - -5) / dx2 + (y - -1) / dy2 < 1 ↔ 2 < -s * x - c * y := by
      unfold dx2 dy2
      rw [div_div_eq_mul_div, div_div_eq_mul_div, ← add_div, div_lt_one hv2]
      unfold v2; constructor <;> intro h <;> linarith
    constructor
    · rintro ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hlt⟩
      have hlin' := hlin.mpr hlt
      refine ⟨by linarith, ?_, hy1, hlin'⟩
      have : ((-1) * x - -5) / dx2 < 1 := by
        have : 0 ≤ (y - -1) / dy2 := div_nonneg (by linarith) (le_of_lt hdy2)
        linarith
      have := (div_lt_one hdx2).mp this; linarith
    · rintro ⟨hx1, hx2, hy1, hlt⟩
      have hlt' := hlin.mp hlt
      have hy_lt : (y - -1) / dy2 < 1 := by
        have : 0 ≤ ((-1) * x - -5) / dx2 := div_nonneg (by linarith) (le_of_lt hdx2)
        linarith
      have hy2' : y < -1 + dy2 := by have := (div_lt_one hdy2).mp hy_lt; linarith
      exact ⟨⟨⟨by linarith, by linarith⟩, ⟨hy1, by linarith⟩⟩, hlt'⟩
  have hT3_eq : T3 = {p : ℝ × ℝ | (-5 : ℝ) ≤ (-1) * p.1 ∧ (-1) * p.1 ≤ -5 + dx3 ∧ (-2 : ℝ) ≤ (-1) * p.2 ∧
      ((-1) * p.1 - (-5)) / dx3 + ((-1) * p.2 - (-2)) / dy3 < 1} := by
    ext ⟨x, y⟩; simp only [T3, R, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Icc]
    have hlin : ((-1) * x - -5) / dx3 + ((-1) * y - -2) / dy3 < 1 ↔ 5 < c * x - s * y := by
      unfold dx3 dy3
      rw [div_div_eq_mul_div, div_div_eq_mul_div, ← add_div, div_lt_one hv3]
      unfold v3; constructor <;> intro h <;> linarith
    constructor
    · rintro ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hlt⟩
      have hlin' := hlin.mpr hlt
      refine ⟨by linarith, ?_, by linarith, hlin'⟩
      have : ((-1) * x - -5) / dx3 < 1 := by
        have : 0 ≤ ((-1) * y - -2) / dy3 := div_nonneg (by linarith) (le_of_lt hdy3)
        linarith
      have := (div_lt_one hdx3).mp this; linarith
    · rintro ⟨hx1, hx2, hy1, hlt⟩
      have hlt' := hlin.mp hlt
      have hy_lt : ((-1) * y - -2) / dy3 < 1 := by
        have : 0 ≤ ((-1) * x - -5) / dx3 := div_nonneg (by linarith) (le_of_lt hdx3)
        linarith
      have hy2' : -y < -2 + dy3 := by have := (div_lt_one hdy3).mp hy_lt; linarith
      exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, hlt'⟩
  have hT4_eq : T4 = {p : ℝ × ℝ | (-1 : ℝ) ≤ 1 * p.1 ∧ 1 * p.1 ≤ -1 + dx4 ∧ (-2 : ℝ) ≤ (-1) * p.2 ∧
      (1 * p.1 - (-1)) / dx4 + ((-1) * p.2 - (-2)) / dy4 < 1} := by
    ext ⟨x, y⟩; simp only [T4, R, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Icc, one_mul]
    have hlin : (x - -1) / dx4 + ((-1) * y - -2) / dy4 < 1 ↔ -s * x - c * y < -1 := by
      unfold dx4 dy4
      rw [div_div_eq_mul_div, div_div_eq_mul_div, ← add_div, div_lt_one hv4]
      unfold v4; constructor <;> intro h <;> linarith
    constructor
    · rintro ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hlt⟩
      have hlin' := hlin.mpr hlt
      refine ⟨hx1, ?_, by linarith, hlin'⟩
      have : (x - -1) / dx4 < 1 := by
        have : 0 ≤ ((-1) * y - -2) / dy4 := div_nonneg (by linarith) (le_of_lt hdy4)
        linarith
      have := (div_lt_one hdx4).mp this; linarith
    · rintro ⟨hx1, hx2, hy1, hlt⟩
      have hlt' := hlin.mp hlt
      have hy_lt : ((-1) * y - -2) / dy4 < 1 := by
        have : 0 ≤ (x - -1) / dx4 := div_nonneg (by linarith) (le_of_lt hdx4)
        linarith
      have hy2' : -y < -2 + dy4 := by have := (div_lt_one hdy4).mp hy_lt; linarith
      exact ⟨⟨⟨hx1, by linarith⟩, ⟨by linarith, by linarith⟩⟩, hlt'⟩
  -- Volumes of T1, T2, T3, T4
  have hV1 : (volume T1).toReal = dx1 * dy1 / 2 :=
    volume_corner_triangle_flip 1 5 1 2 T1 (-1) (-1) dx1 dy1 1 1 (Or.inl rfl) (Or.inl rfl) hdx1 hdy1 hT1_eq
  have hV2 : (volume T2).toReal = dx2 * dy2 / 2 :=
    volume_corner_triangle_flip 1 5 1 2 T2 (-5) (-1) dx2 dy2 (-1) 1 (Or.inr rfl) (Or.inl rfl) hdx2 hdy2 hT2_eq
  have hV3 : (volume T3).toReal = dx3 * dy3 / 2 :=
    volume_corner_triangle_flip 1 5 1 2 T3 (-5) (-2) dx3 dy3 (-1) (-1) (Or.inr rfl) (Or.inr rfl) hdx3 hdy3 hT3_eq
  have hV4 : (volume T4).toReal = dx4 * dy4 / 2 :=
    volume_corner_triangle_flip 1 5 1 2 T4 (-1) (-2) dx4 dy4 1 (-1) (Or.inl rfl) (Or.inr rfl) hdx4 hdy4 hT4_eq
  -- Pairwise disjointness of T1, T2, T3, T4 and C := centeredSet 1 5 1 2 c s!
  set C := centeredSet 1 5 1 2 c s
  have hC_meas : MeasurableSet C := measurableSet_centeredSet 1 5 1 2 c s
  have hT1_bnd : ∀ p ∈ T1, p.1 ≤ -1 + dx1 ∧ p.2 < -1 + dy1 := by
    intro ⟨x, y⟩ hp; rw [hT1_eq] at hp
    simp only [Set.mem_setOf_eq, one_mul] at hp
    have hy : (y - -1) / dy1 < 1 := by
      have : 0 ≤ (x - -1) / dx1 := div_nonneg (by linarith [hp.1]) (le_of_lt hdx1)
      linarith [hp.2.2.2]
    exact ⟨by linarith [hp.2.1], by have := (div_lt_one hdy1).mp hy; linarith⟩
  have hT2_bnd : ∀ p ∈ T2, 5 - dx2 ≤ p.1 ∧ p.2 < -1 + dy2 := by
    intro ⟨x, y⟩ hp; rw [hT2_eq] at hp
    simp only [Set.mem_setOf_eq, one_mul] at hp
    have hy : (y - -1) / dy2 < 1 := by
      have : 0 ≤ ((-1) * x - -5) / dx2 := div_nonneg (by linarith [hp.1]) (le_of_lt hdx2)
      linarith [hp.2.2.2]
    exact ⟨by linarith [hp.2.1], by have := (div_lt_one hdy2).mp hy; linarith⟩
  have hT3_bnd : ∀ p ∈ T3, 5 - dx3 ≤ p.1 ∧ 2 - dy3 < p.2 := by
    intro ⟨x, y⟩ hp; rw [hT3_eq] at hp
    have hy : ((-1) * y - -2) / dy3 < 1 := by
      have : 0 ≤ ((-1) * x - -5) / dx3 := div_nonneg (by linarith [hp.1]) (le_of_lt hdx3)
      linarith [hp.2.2.2]
    exact ⟨by linarith [hp.2.1], by have := (div_lt_one hdy3).mp hy; linarith⟩
  have hT4_bnd : ∀ p ∈ T4, p.1 ≤ -1 + dx4 ∧ 2 - dy4 < p.2 := by
    intro ⟨x, y⟩ hp; rw [hT4_eq] at hp
    have hy : ((-1) * y - -2) / dy4 < 1 := by
      have : 0 ≤ (1 * x - -1) / dx4 := div_nonneg (by linarith [hp.1]) (le_of_lt hdx4)
      linarith [hp.2.2.2]
    exact ⟨by linarith [hp.2.1], by have := (div_lt_one hdy4).mp hy; linarith⟩
  have hd12 : Disjoint T1 T2 := Set.disjoint_left.mpr fun p h1 h2 => by linarith [(hT1_bnd p h1).1, (hT2_bnd p h2).1]
  have hd13 : Disjoint T1 T3 := Set.disjoint_left.mpr fun p h1 h3 => by linarith [h1.2, h3.2]
  have hd14 : Disjoint T1 T4 := Set.disjoint_left.mpr fun p h1 h4 => by linarith [(hT1_bnd p h1).2, (hT4_bnd p h4).2]
  have hd23 : Disjoint T2 T3 := Set.disjoint_left.mpr fun p h2 h3 => by linarith [(hT2_bnd p h2).2, (hT3_bnd p h3).2]
  have hd24 : Disjoint T2 T4 := Set.disjoint_left.mpr fun p h2 h4 => by linarith [h2.2, h4.2]
  have hd34 : Disjoint T3 T4 := Set.disjoint_left.mpr fun p h3 h4 => by linarith [(hT3_bnd p h3).1, (hT4_bnd p h4).1]
  have hdC : Disjoint (T1 ∪ T2 ∪ T3 ∪ T4) C := by
    rw [Set.disjoint_left]
    rintro p (((h1 | h2) | h3) | h4) hC
    · linarith [h1.2, hC.2.2.2.2.1]
    · linarith [h2.2, hC.2.2.2.2.2.2.2]
    · linarith [h3.2, hC.2.2.2.2.2.1]
    · linarith [h4.2, hC.2.2.2.2.2.2.1]
  have hpart : (T1 ∪ T2 ∪ T3 ∪ T4) ∪ C = R := by
    ext ⟨x, y⟩; constructor
    · rintro ((((h1 | h2) | h3) | h4) | hC)
      · exact h1.1
      · exact h2.1
      · exact h3.1
      · exact h4.1
      · exact ⟨⟨hC.1, hC.2.1⟩, ⟨hC.2.2.1, hC.2.2.2.1⟩⟩
    · intro hR
      by_cases h1 : c * x - s * y < -1
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hR, h1⟩)))
      · by_cases h2 : 2 < -s * x - c * y
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hR, h2⟩)))
        · by_cases h3 : 5 < c * x - s * y
          · exact Or.inl (Or.inl (Or.inr ⟨hR, h3⟩))
          · by_cases h4 : -s * x - c * y < -1
            · exact Or.inl (Or.inr ⟨hR, h4⟩)
            · push_neg at h1 h2 h3 h4
              exact Or.inr ⟨hR.1.1, hR.1.2, hR.2.1, hR.2.2, h1, h3, h4, h2⟩
  have hR_vol : volume R = ENNReal.ofReal 18 := by
    rw [vol_prod_eq, MeasureTheory.Measure.prod_prod,
      Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hR_fin : volume R ≠ ⊤ := by rw [hR_vol]; exact ENNReal.ofReal_ne_top
  have hvol_sum : volume T1 + volume T2 + volume T3 + volume T4 + volume C = volume R := by
    rw [← hpart, measure_union hdC hC_meas,
      measure_union (Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨hd14, hd24⟩, hd34⟩) hT4_meas,
      measure_union (Set.disjoint_union_left.mpr ⟨hd13, hd23⟩) hT3_meas,
      measure_union hd12 hT2_meas]
  have hfin1 : volume T1 ≠ ⊤ := ne_top_of_le_ne_top hR_fin (measure_mono (fun _ h => h.1))
  have hfin2 : volume T2 ≠ ⊤ := ne_top_of_le_ne_top hR_fin (measure_mono (fun _ h => h.1))
  have hfin3 : volume T3 ≠ ⊤ := ne_top_of_le_ne_top hR_fin (measure_mono (fun _ h => h.1))
  have hfin4 : volume T4 ≠ ⊤ := ne_top_of_le_ne_top hR_fin (measure_mono (fun _ h => h.1))
  have hfinC : volume C ≠ ⊤ := ne_top_of_le_ne_top hR_fin
    (measure_mono (fun ⟨x, y⟩ h => ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2.1⟩⟩))
  have hsum_real : (volume T1).toReal + (volume T2).toReal + (volume T3).toReal +
      (volume T4).toReal + (volume C).toReal = 18 := by
    have h1 := congrArg ENNReal.toReal hvol_sum
    rw [hR_vol, ENNReal.toReal_ofReal (by norm_num)] at h1
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩, hfin3⟩, hfin4⟩) hfinC,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩, hfin3⟩) hfin4,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hfin3,
      ENNReal.toReal_add hfin1 hfin2] at h1
    exact h1
  rw [overlap_eq_centered 6 3 1 1 hn, coN_pair_one, siN_pair_one]
  have hnorm1 : ((6 : ℚ) : ℝ) - ((1 : ℚ) : ℝ) = 5 := by norm_num
  have hnorm2 : ((3 : ℚ) : ℝ) - ((1 : ℚ) : ℝ) = 2 := by norm_num
  rw [hnorm1, hnorm2, Rat.cast_one]
  change (volume C).toReal / 2 = A8 t
  have hC_real : (volume C).toReal = 18 - (dx1 * dy1 / 2 + dx2 * dy2 / 2 + dx3 * dy3 / 2 + dx4 * dy4 / 2) := by
    linarith [hV1, hV2, hV3, hV4, hsum_real]
  rw [hC_real]
  have ht0 : t ≠ 0 := by
    intro h
    have hs0 : s = 0 := by dsimp only [s, siT]; rw [h]; simp
    linarith
  have h1m : t ^ 2 - 1 ≠ 0 := by
    intro h
    have hc0 : c = 0 := by dsimp only [c, coT]; rw [show 1 - t ^ 2 = -(t ^ 2 - 1) by ring, h]; simp
    linarith
  exact A8_algebra_identity ht0 h1m

/-! 6.4 Monic degree-6 minimal polynomial `M_q` and mod-5 irreducibility -/

noncomputable def M_int : ℤ[X] :=
  X ^ 6 - C 2960 * X ^ 4 + C 92070 * X ^ 3 - C 1114936 * X ^ 2 + C 6097080 * X - C 12659967

noncomputable def M_q : ℚ[X] := M_int.map (Int.castRingHom ℚ)
noncomputable def M_5 : (ZMod 5)[X] := M_int.map (Int.castRingHom (ZMod 5))

lemma M_int_monic : M_int.Monic := by
  unfold M_int
  have h1 : (C (2960 : ℤ) * X ^ 4).natDegree < 6 := by compute_degree!
  have h2 : (C (92070 : ℤ) * X ^ 3).natDegree < 6 := by compute_degree!
  have h3 : (C (1114936 : ℤ) * X ^ 2).natDegree < 6 := by compute_degree!
  have h4 : (C (6097080 : ℤ) * X).natDegree < 6 := by compute_degree!
  have h5 : (C (12659967 : ℤ)).natDegree < 6 := by compute_degree!
  have hlow : (-C (2960 : ℤ) * X ^ 4 + C 92070 * X ^ 3 - C 1114936 * X ^ 2 + C 6097080 * X - C 12659967).degree <
      (X ^ 6 : ℤ[X]).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_le_natDegree) ?_
    have : (-C (2960 : ℤ) * X ^ 4 + C 92070 * X ^ 3 - C 1114936 * X ^ 2 + C 6097080 * X - C 12659967).natDegree ≤ 4 := by
      compute_degree!
    exact_mod_cast (by omega : _ < 6)
  have heq : X ^ 6 - C (2960 : ℤ) * X ^ 4 + C 92070 * X ^ 3 - C 1114936 * X ^ 2 + C 6097080 * X - C 12659967 =
      X ^ 6 + (-C 2960 * X ^ 4 + C 92070 * X ^ 3 - C 1114936 * X ^ 2 + C 6097080 * X - C 12659967) := by ring
  rw [heq]
  exact (Polynomial.monic_X_pow 6).add_of_left hlow

lemma M_5_eq : M_5 = X ^ 6 + C (4 : ZMod 5) * X ^ 2 + C (3 : ZMod 5) := by
  ext n
  simp only [M_5, M_int, Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_add,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_X_pow,
    Polynomial.coeff_C, map_sub, map_add, map_mul, map_one, map_zero]
  rcases lt_or_ge n 7 with hn | hn
  · interval_cases n <;> decide
  · simp [show n ≠ 6 by omega, show n ≠ 4 by omega, show n ≠ 3 by omega,
      show n ≠ 2 by omega, show n ≠ 1 by omega, show n ≠ 0 by omega]

lemma M_5_natDegree : M_5.natDegree = 6 := by
  rw [M_5_eq]; compute_degree!

lemma zmod5_no_deg1 : ∀ a : ZMod 5, a ^ 6 + 4 * a ^ 2 + 3 ≠ 0 := by decide

lemma zmod5_no_deg2 : ∀ a b : ZMod 5,
    (-a ^ 5 + 4 * a ^ 3 * b - 3 * a * b ^ 2 - 4 * a ≠ 0) ∨
    (-a ^ 4 * b + 3 * a ^ 2 * b ^ 2 - b ^ 3 - 4 * b + 3 ≠ 0) := by decide

lemma zmod5_no_deg3 : ∀ a b c : ZMod 5,
    (a ^ 4 - 3 * a ^ 2 * b + 2 * a * c + b ^ 2 + 4 ≠ 0) ∨
    (a ^ 3 * b - a ^ 2 * c - 2 * a * b ^ 2 + 2 * b * c ≠ 0) ∨
    (a ^ 3 * c - 2 * a * b * c + c ^ 2 + 3 ≠ 0) := by decide

lemma M_5_irreducible : Irreducible M_5 := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hM5_monic : M_5.Monic := M_int_monic.map _
  have hM5_ne : M_5 ≠ 0 := hM5_monic.ne_zero
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [M_5_natDegree] at hdeg; omega
  · intro p q hpq
    by_contra hnot
    push_neg at hnot
    rcases hnot with ⟨hpu, hqu⟩
    have hp0 : p ≠ 0 := fun h => hM5_ne (by rw [hpq, h, zero_mul])
    have hq0 : q ≠ 0 := fun h => hM5_ne (by rw [hpq, h, mul_zero])
    have hp_pos : 1 ≤ p.natDegree := by
      by_contra h; push_neg at h
      have h0 : p.natDegree = 0 := by omega
      exact hpu (Polynomial.isUnit_iff_degree_eq_zero.mpr (by
        rw [Polynomial.degree_eq_natDegree hp0, h0]; rfl))
    have hq_pos : 1 ≤ q.natDegree := by
      by_contra h; push_neg at h
      have h0 : q.natDegree = 0 := by omega
      exact hqu (Polynomial.isUnit_iff_degree_eq_zero.mpr (by
        rw [Polynomial.degree_eq_natDegree hq0, h0]; rfl))
    have hsum : p.natDegree + q.natDegree = 6 := by
      rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, M_5_natDegree]
    -- Extract a monic divisor `g` of `M_5` with `1 ≤ g.natDegree ≤ 3`!
    have hex_monic : ∃ g : (ZMod 5)[X], g.Monic ∧ 1 ≤ g.natDegree ∧ g.natDegree ≤ 3 ∧ g ∣ M_5 := by
      rcases le_total p.natDegree q.natDegree with hle | hle
      · refine ⟨C (p.leadingCoeff⁻¹) * p, ?_, ?_, ?_, ?_⟩
        · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
            inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp0)]
        · rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0))]; omega
        · rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0))]; omega
        · refine ⟨C p.leadingCoeff * q, ?_⟩
          rw [hpq]; ring_nf
          rw [mul_assoc (p * q), ← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp0), map_one, mul_one]
      · refine ⟨C (q.leadingCoeff⁻¹) * q, ?_, ?_, ?_, ?_⟩
        · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
            inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq0)]
        · rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq0))]; omega
        · rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq0))]; omega
        · refine ⟨C q.leadingCoeff * p, ?_⟩
          rw [hpq]; ring_nf
          rw [mul_assoc (p * q), ← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq0), map_one, mul_one]
    rcases hex_monic with ⟨g, hg_monic, hg1, hg3, hg_dvd⟩
    have hd : g.natDegree = 1 ∨ g.natDegree = 2 ∨ g.natDegree = 3 := by omega
    rcases hd with hd1 | hd2 | hd3
    · -- g = X + C a
      set a := g.coeff 0
      have hg_eq : g = X + C a := by
        ext n
        rcases lt_or_ge n 2 with hn | hn
        · interval_cases n
          · simp [a]
          · simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C,
              show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, add_zero]
            rw [← hd1]; exact hg_monic.coeff_natDegree
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C,
            if_neg (show n ≠ 0 by omega), if_neg (show (1 : ℕ) ≠ n by omega), add_zero]
      rcases hg_dvd with ⟨r, hr⟩
      have heval := congrArg (Polynomial.eval (-a)) hr
      rw [hg_eq, M_5_eq] at heval
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_X, neg_add_cancel, zero_mul] at heval
      exact zmod5_no_deg1 (-a) heval
    · -- g = X^2 + C a * X + C b
      set a := g.coeff 1; set b := g.coeff 0
      have hg_eq : g = X ^ 2 + C a * X + C b := by
        ext n
        rcases lt_or_ge n 3 with hn | hn
        · interval_cases n
          · simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X,
              Polynomial.coeff_C, show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte,
              zero_add]; rfl
          · simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X,
              Polynomial.coeff_C, show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
              zero_add, add_zero]; rfl
          · simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X,
              Polynomial.coeff_C, show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte,
              add_zero]
            rw [← hd2]; exact hg_monic.coeff_natDegree
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X,
            Polynomial.coeff_C, if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 1 by omega),
            if_neg (show n ≠ 0 by omega), add_zero]
      set q2 : (ZMod 5)[X] := X ^ 4 - C a * X ^ 3 + C (a ^ 2 - b) * X ^ 2 +
        C (-a ^ 3 + 2 * a * b) * X + C (a ^ 4 - 3 * a ^ 2 * b + b ^ 2 + 4)
      set r2 : (ZMod 5)[X] := C (-a ^ 5 + 4 * a ^ 3 * b - 3 * a * b ^ 2 - 4 * a) * X +
        C (-a ^ 4 * b + 3 * a ^ 2 * b ^ 2 - b ^ 3 - 4 * b + 3)
      have hdiv_id : M_5 = g * q2 + r2 := by
        rw [M_5_eq, hg_eq]
        simp only [q2, r2, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
        ring
      have hr2_dvd : g ∣ r2 := by
        have : r2 = M_5 - g * q2 := by rw [hdiv_id]; ring
        rw [this]
        exact dvd_sub hg_dvd (dvd_mul_right g q2)
      have hr2_zero : r2 = 0 := by
        by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd hr2_dvd hne
        have hr2_deg : r2.natDegree ≤ 1 := by unfold r2; compute_degree!
        omega
      have hc1 : -a ^ 5 + 4 * a ^ 3 * b - 3 * a * b ^ 2 - 4 * a = 0 := by
        have h := congrArg (fun P : (ZMod 5)[X] => P.coeff 1) hr2_zero
        simp only [r2, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
          Polynomial.coeff_zero, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, add_zero] at h
        exact h
      have hc0 : -a ^ 4 * b + 3 * a ^ 2 * b ^ 2 - b ^ 3 - 4 * b + 3 = 0 := by
        have h := congrArg (fun P : (ZMod 5)[X] => P.coeff 0) hr2_zero
        simp only [r2, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
          Polynomial.coeff_zero, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, zero_add] at h
        exact h
      rcases zmod5_no_deg2 a b with h | h <;> contradiction
    · -- g = X^3 + C a * X^2 + C b * X + C c
      set a := g.coeff 2; set b := g.coeff 1; set c := g.coeff 0
      have hg_eq : g = X ^ 3 + C a * X ^ 2 + C b * X + C c := by
        ext n
        rcases lt_or_ge n 4 with hn | hn
        · interval_cases n
          · simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
              Polynomial.coeff_C_mul_X, Polynomial.coeff_C, show (0 : ℕ) ≠ 3 by decide,
              show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, zero_add]; rfl
          · simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
              Polynomial.coeff_C_mul_X, Polynomial.coeff_C, show (1 : ℕ) ≠ 3 by decide,
              show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, zero_add, add_zero]; rfl
          · simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
              Polynomial.coeff_C_mul_X, Polynomial.coeff_C, show (2 : ℕ) ≠ 3 by decide,
              show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, zero_add, add_zero]; rfl
          · simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
              Polynomial.coeff_C_mul_X, Polynomial.coeff_C, show (3 : ℕ) ≠ 2 by decide,
              show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide, ↓reduceIte, add_zero]
            rw [← hd3]; exact hg_monic.coeff_natDegree
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
            Polynomial.coeff_C_mul_X, Polynomial.coeff_C, if_neg (show n ≠ 3 by omega),
            if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 1 by omega), if_neg (show n ≠ 0 by omega),
            add_zero]
      set q3 : (ZMod 5)[X] := X ^ 3 - C a * X ^ 2 + C (a ^ 2 - b) * X + C (-a ^ 3 + 2 * a * b - c)
      set r3 : (ZMod 5)[X] := C (a ^ 4 - 3 * a ^ 2 * b + 2 * a * c + b ^ 2 + 4) * X ^ 2 +
        C (a ^ 3 * b - a ^ 2 * c - 2 * a * b ^ 2 + 2 * b * c) * X +
        C (a ^ 3 * c - 2 * a * b * c + c ^ 2 + 3)
      have hdiv_id : M_5 = g * q3 + r3 := by
        rw [M_5_eq, hg_eq]
        simp only [q3, r3, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
        ring
      have hr3_dvd : g ∣ r3 := by
        have : r3 = M_5 - g * q3 := by rw [hdiv_id]; ring
        rw [this]
        exact dvd_sub hg_dvd (dvd_mul_right g q3)
      have hr3_zero : r3 = 0 := by
        by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd hr3_dvd hne
        have hr3_deg : r3.natDegree ≤ 2 := by unfold r3; compute_degree!
        omega
      have hc2 : a ^ 4 - 3 * a ^ 2 * b + 2 * a * c + b ^ 2 + 4 = 0 := by
        have h := congrArg (fun P : (ZMod 5)[X] => P.coeff 2) hr3_zero
        simp only [r3, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C, Polynomial.coeff_zero, show (2 : ℕ) ≠ 1 by decide,
          show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, add_zero] at h
        exact h
      have hc1 : a ^ 3 * b - a ^ 2 * c - 2 * a * b ^ 2 + 2 * b * c = 0 := by
        have h := congrArg (fun P : (ZMod 5)[X] => P.coeff 1) hr3_zero
        simp only [r3, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C, Polynomial.coeff_zero, show (1 : ℕ) ≠ 2 by decide,
          show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, zero_add, add_zero] at h
        exact h
      have hc0 : a ^ 3 * c - 2 * a * b * c + c ^ 2 + 3 = 0 := by
        have h := congrArg (fun P : (ZMod 5)[X] => P.coeff 0) hr3_zero
        simp only [r3, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C, Polynomial.coeff_zero, show (0 : ℕ) ≠ 2 by decide,
          show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, zero_add] at h
        exact h
      rcases zmod5_no_deg3 a b c with h | h | h <;> contradiction

lemma M_q_irreducible : Irreducible M_q := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h_int : Irreducible M_int :=
    Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 5)) M_int M_int_monic M_5_irreducible
  exact (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map M_int_monic.isPrimitive).mp h_int

lemma M_q_monic : M_q.Monic := M_int_monic.map _

lemma M_q_natDegree : M_q.natDegree = 6 := by
  unfold M_q M_int
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, eq_intCast]
  compute_degree!

lemma M_q_eq :
    M_q = X ^ 6 - C 2960 * X ^ 4 + C 92070 * X ^ 3 - C 1114936 * X ^ 2 + C 6097080 * X - C 12659967 := by
  ext n
  simp only [M_q, M_int, Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_add,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_X_pow,
    Polynomial.coeff_C, map_sub, map_add, map_mul, map_one, map_zero]
  rcases lt_or_ge n 7 with hn | hn
  · interval_cases n <;> norm_num
  · simp [show n ≠ 6 by omega, show n ≠ 4 by omega, show n ≠ 3 by omega,
      show n ≠ 2 by omega, show n ≠ 1 by omega, show n ≠ 0 by omega]

lemma M_q_eval_eq (x : ℝ) :
    Polynomial.aeval x M_q =
      x ^ 6 - 2960 * x ^ 4 + 92070 * x ^ 3 - 1114936 * x ^ 2 + 6097080 * x - 12659967 := by
  rw [M_q_eq]
  simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    eq_ratCast, Rat.cast_ofNat]

lemma M_q_aeval_A8_eq_zero {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ^ 2 - 1 ≠ 0)
    (hf : 61 * t ^ 6 - 245 * t ^ 4 - 176 * t ^ 3 - 65 * t ^ 2 + 1 = 0) :
    Polynomial.aeval (A8 t) M_q = 0 := by
  rw [M_q_eval_eq]
  set N : ℝ := -(t ^ 2 + 1) * (61 * t ^ 2 + 44 * t + 1)
  set D : ℝ := 4 * t * (t ^ 2 - 1)
  have hden : D ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ht0) ht1
  have hA8 : A8 t = N / D := rfl
  rw [hA8]
  have hclear : (N / D) ^ 6 - 2960 * (N / D) ^ 4 + 92070 * (N / D) ^ 3 -
      1114936 * (N / D) ^ 2 + 6097080 * (N / D) - 12659967 =
      (N ^ 6 - 2960 * N ^ 4 * D ^ 2 + 92070 * N ^ 3 * D ^ 3 -
        1114936 * N ^ 2 * D ^ 4 + 6097080 * N * D ^ 5 - 12659967 * D ^ 6) / D ^ 6 := by
    field_simp [hden]
  have hid : N ^ 6 - 2960 * N ^ 4 * D ^ 2 + 92070 * N ^ 3 * D ^ 3 -
      1114936 * N ^ 2 * D ^ 4 + 6097080 * N * D ^ 5 - 12659967 * D ^ 6 =
      (844596301 * t ^ 18 + 3655302024 * t ^ 17 + 4384591977 * t ^ 16 - 7252973200 * t ^ 15 -
        34981415996 * t ^ 14 - 62967412992 * t ^ 13 - 68073056428 * t ^ 12 - 45746981104 * t ^ 11 -
        15536525450 * t ^ 10 + 2467675760 * t ^ 9 + 5662742110 * t ^ 8 + 2776282256 * t ^ 7 +
        632899412 * t ^ 6 + 25817088 * t ^ 5 - 6976796 * t ^ 4 - 639760 * t ^ 3 -
        17883 * t ^ 2 + 264 * t + 1) *
       (61 * t ^ 6 - 245 * t ^ 4 - 176 * t ^ 3 - 65 * t ^ 2 + 1) := by
    dsimp only [N, D]
    ring
  rw [hclear, hid, hf, mul_zero, zero_div]

/-- Part 2 of `OMA.S_mo_489200.main`: witness `(6, 3, 1, 1)` attains `natDegree = 6`. -/
lemma part2 :
    ∃ (width height px py : ℚ) (normal : ℝ × ℝ),
      OMA.S_mo_489200.interior width height px py ∧
      OMA.S_mo_489200.maximizes width height px py normal ∧
      (minpoly ℚ (OMA.S_mo_489200.overlap width height px py normal)).natDegree = 6 := by
  have hint : OMA.S_mo_489200.interior 6 3 1 1 := by
    unfold OMA.S_mo_489200.interior; norm_num
  rcases exists_maximizer 6 3 1 1 hint with ⟨normal, hmax⟩
  refine ⟨6, 3, 1, 1, normal, hint, hmax, ?_⟩
  -- Evaluate at test point (-3/20, 1): inside the 8-gon window and gives > 737/100!
  have htest_co : 78 / 100 < coT (-3 / 20 : ℝ) := by unfold coT; norm_num
  have htest_si : siT (-3 / 20 : ℝ) < -21 / 100 := by unfold siT; norm_num
  have htest_val : OMA.S_mo_489200.overlap 6 3 1 1 (-3 / 20, 1) = A8 (-3 / 20) :=
    overlap_eq_A8_on_window htest_co htest_si
  have htest_gt : (737 / 100 : ℝ) < OMA.S_mo_489200.overlap 6 3 1 1 (-3 / 20, 1) := by
    rw [htest_val]; unfold A8; norm_num
  have hmax_gt : (737 / 100 : ℝ) < OMA.S_mo_489200.overlap 6 3 1 1 normal :=
    lt_of_lt_of_le htest_gt (hmax.2 (-3 / 20, 1) (by intro h; have := congrArg Prod.snd h; norm_num at this))
  have hwin : 78 / 100 < coN normal ∧ siN normal < -21 / 100 := by
    by_contra hout
    have hle := witness_outside_bound hmax.1 hout
    linarith
  have hn2 : normal.2 ≠ 0 := by
    intro h0
    have : siN normal = 0 := by unfold siN; rw [h0]; simp
    linarith [hwin.2]
  set t0 : ℝ := normal.1 / normal.2
  have hco0 : 78 / 100 < coT t0 := by rw [← coN_div_snd hn2]; exact hwin.1
  have hsi0 : siT t0 < -21 / 100 := by rw [← siN_div_snd hn2]; exact hwin.2
  have hover_eq : OMA.S_mo_489200.overlap 6 3 1 1 normal = A8 t0 := by
    have h1 : OMA.S_mo_489200.overlap 6 3 1 1 normal = OMA.S_mo_489200.overlap 6 3 1 1 (t0, 1) := by
      apply overlap_eq_of_co_si 6 3 1 1 hmax.1 (by intro h; have := congrArg Prod.snd h; norm_num at this)
      · rw [coN_pair_one, coN_div_snd hn2]
      · rw [siN_pair_one, siN_div_snd hn2]
    rw [h1, overlap_eq_A8_on_window hco0 hsi0]
  -- `t0` is an interior local maximizer of `A8`!
  have hlocmax : IsLocalMax A8 t0 := by
    have hc_co : ContinuousAt coT t0 := by
      unfold coT; exact (continuous_const.sub (continuous_pow 2)).continuousAt.div
        (continuous_const.add (continuous_pow 2)).continuousAt (by nlinarith)
    have hc_si : ContinuousAt siT t0 := by
      unfold siT; exact (continuous_const.mul continuous_id).continuousAt.div
        (continuous_const.add (continuous_pow 2)).continuousAt (by nlinarith)
    rw [IsLocalMax, IsMaxFilter]
    filter_upwards [hc_co.eventually (lt_mem_nhds hco0), hc_si.eventually (gt_mem_nhds hsi0)] with t htco htsi
    rw [← overlap_eq_A8_on_window htco htsi, ← hover_eq]
    exact hmax.2 (t, 1) (by intro h; have := congrArg Prod.snd h; norm_num at this)
  -- Differentiate A8 at t0!
  have ht0_ne : t0 ≠ 0 := by intro h; rw [h] at hsi0; simp [siT] at hsi0; linarith
  have ht0_sq : t0 ^ 2 - 1 ≠ 0 := by
    intro h; have : coT t0 = 0 := by unfold coT; rw [show 1 - t0 ^ 2 = -(t0 ^ 2 - 1) by ring, h]; simp
    linarith
  have hden0 : 4 * t0 * (t0 ^ 2 - 1) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ht0_ne) ht0_sq
  have hderiv_A8 : HasDerivAt A8
      (-(61 * t0 ^ 6 - 245 * t0 ^ 4 - 176 * t0 ^ 3 - 65 * t0 ^ 2 + 1) /
        (4 * t0 ^ 2 * (t0 ^ 2 - 1) ^ 2)) t0 := by
    have hA8_eq : A8 = fun t => (-(t ^ 2 + 1) * (61 * t ^ 2 + 44 * t + 1)) / (4 * t * (t ^ 2 - 1)) := rfl
    rw [hA8_eq]
    have hnum_d : HasDerivAt (fun t : ℝ => -(t ^ 2 + 1) * (61 * t ^ 2 + 44 * t + 1))
        (-(2 * t0) * (61 * t0 ^ 2 + 44 * t0 + 1) + -(t0 ^ 2 + 1) * (122 * t0 + 44)) t0 := by
      have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2 + 1)) (-(2 * t0)) t0 := by
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t0) t0 := by
          simpa using hasDerivAt_pow 2 t0
        have h1a : HasDerivAt (fun t : ℝ => t ^ 2 + 1) (2 * t0 + 0) t0 :=
          hsq.add (hasDerivAt_const t0 (1 : ℝ))
        have h1b : HasDerivAt (fun t : ℝ => -(t ^ 2 + 1)) (-(2 * t0 + 0)) t0 := h1a.neg
        simpa only [add_zero] using h1b
      have h2 : HasDerivAt (fun t : ℝ => 61 * t ^ 2 + 44 * t + 1) (122 * t0 + 44) t0 := by
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t0) t0 := by
          simpa using hasDerivAt_pow 2 t0
        have ha : HasDerivAt (fun t : ℝ => 61 * t ^ 2) (61 * (2 * t0)) t0 := hsq.const_mul 61
        have hb : HasDerivAt (fun t : ℝ => 44 * t) (44 * 1) t0 := (hasDerivAt_id t0).const_mul 44
        have hab := (ha.add hb).add (hasDerivAt_const t0 (1 : ℝ))
        have hval : 61 * (2 * t0) + 44 * 1 + 0 = 122 * t0 + 44 := by ring
        rw [hval] at hab
        exact hab
      exact h1.mul h2
    have hden_d : HasDerivAt (fun t : ℝ => 4 * t * (t ^ 2 - 1)) (12 * t0 ^ 2 - 4) t0 := by
      have h1 : HasDerivAt (fun t : ℝ => 4 * t) (4 * 1) t0 := (hasDerivAt_id t0).const_mul 4
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t0) t0 := by
        simpa using hasDerivAt_pow 2 t0
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 - 1) (2 * t0 - 0) t0 :=
        hsq.sub (hasDerivAt_const t0 (1 : ℝ))
      have hm := h1.mul h2
      have hval : 4 * 1 * (t0 ^ 2 - 1) + 4 * t0 * (2 * t0 - 0) = 12 * t0 ^ 2 - 4 := by ring
      rw [hval] at hm
      exact hm
    have hdiv := hnum_d.div hden_d hden0
    have hval : ((-(2 * t0) * (61 * t0 ^ 2 + 44 * t0 + 1) + -(t0 ^ 2 + 1) * (122 * t0 + 44)) *
          (4 * t0 * (t0 ^ 2 - 1)) -
        -(t0 ^ 2 + 1) * (61 * t0 ^ 2 + 44 * t0 + 1) * (12 * t0 ^ 2 - 4)) /
        (4 * t0 * (t0 ^ 2 - 1)) ^ 2 =
        -(61 * t0 ^ 6 - 245 * t0 ^ 4 - 176 * t0 ^ 3 - 65 * t0 ^ 2 + 1) /
        (4 * t0 ^ 2 * (t0 ^ 2 - 1) ^ 2) := by
      have hden2 : 4 * t0 ^ 2 * (t0 ^ 2 - 1) ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht0_ne)) (pow_ne_zero 2 ht0_sq)
      rw [div_eq_div_iff (pow_ne_zero 2 hden0) hden2]
      ring
    rw [hval] at hdiv
    exact hdiv
  have hdz : deriv A8 t0 = 0 := hlocmax.deriv_eq_zero
  rw [hderiv_A8.deriv] at hdz
  have hft0 : 61 * t0 ^ 6 - 245 * t0 ^ 4 - 176 * t0 ^ 3 - 65 * t0 ^ 2 + 1 = 0 := by
    have hden2 : 4 * t0 ^ 2 * (t0 ^ 2 - 1) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht0_ne)) (pow_ne_zero 2 ht0_sq)
    have hneg := (div_eq_zero_iff.mp hdz).resolve_right hden2
    linarith
  have hroot : Polynomial.aeval (A8 t0) M_q = 0 := M_q_aeval_A8_eq_zero ht0_ne ht0_sq hft0
  have hmin : minpoly ℚ (A8 t0) = M_q :=
    (minpoly.eq_of_irreducible_of_monic M_q_irreducible hroot M_q_monic).symm
  rw [hover_eq, hmin, M_q_natDegree]

end OMA.Mo489200

theorem OMA.solution : type_of% @OMA.S_mo_489200.main :=
  ⟨OMA.Mo489200.part1, OMA.Mo489200.part2⟩

