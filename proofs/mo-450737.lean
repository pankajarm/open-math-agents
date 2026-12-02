import OMAStatements.S_mo_450737
import Mathlib

open scoped BigOperators ContDiff Classical
open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace

noncomputable def OMA.Nk450 (𝕜 : Type*) [RCLike 𝕜] (n k : ℕ) (y : Fin (n + 1) → 𝕜) : ℝ :=
  (∑ i, (‖y i‖ ^ 2) ^ (k + 1)) ^ (((2 * (k + 1) : ℕ) : ℝ)⁻¹)

theorem OMA.Nk450_sum_eq (𝕜 : Type*) [RCLike 𝕜] (n k : ℕ) (y : Fin (n + 1) → 𝕜) :
    ∑ i, (‖y i‖ ^ 2) ^ (k + 1) = ∑ i, ‖y i‖ ^ (2 * (k + 1)) := by
  simp [pow_mul]

theorem OMA.Nk450_lower (𝕜 : Type*) [RCLike 𝕜] (n k : ℕ) (y : Fin (n + 1) → 𝕜) :
    ‖y‖ ≤ OMA.Nk450 𝕜 n k y := by
  have hS : 0 ≤ ∑ i, ‖y i‖ ^ (2 * (k + 1)) := by positivity
  rw [pi_norm_le_iff_of_nonneg (by unfold OMA.Nk450; positivity)]
  intro i
  unfold OMA.Nk450
  rw [OMA.Nk450_sum_eq]
  calc ‖y i‖ = (‖y i‖ ^ (2 * (k + 1))) ^ (((2 * (k + 1) : ℕ) : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (norm_nonneg _) (by omega)).symm
    _ ≤ _ := by
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        exact Finset.single_le_sum (f := fun j => ‖y j‖ ^ (2 * (k + 1)))
          (fun j _ => by positivity) (Finset.mem_univ i)

theorem OMA.Nk450_upper (𝕜 : Type*) [RCLike 𝕜] (n k : ℕ) (y : Fin (n + 1) → 𝕜) :
    OMA.Nk450 𝕜 n k y ≤ ((n + 1 : ℕ) : ℝ) ^ (((2 * (k + 1) : ℕ) : ℝ)⁻¹) * ‖y‖ := by
  unfold OMA.Nk450
  rw [OMA.Nk450_sum_eq]
  have h1 : ∑ i, ‖y i‖ ^ (2 * (k + 1)) ≤ ((n + 1 : ℕ) : ℝ) * ‖y‖ ^ (2 * (k + 1)) := by
    calc ∑ i, ‖y i‖ ^ (2 * (k + 1)) ≤ ∑ _i : Fin (n + 1), ‖y‖ ^ (2 * (k + 1)) :=
          Finset.sum_le_sum fun i _ =>
            pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm y i) _
      _ = _ := by simp
  calc _ ≤ (((n + 1 : ℕ) : ℝ) * ‖y‖ ^ (2 * (k + 1))) ^ (((2 * (k + 1) : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.pow_rpow_inv_natCast (norm_nonneg _) (by omega)]

theorem OMA.Nk450_smooth (𝕜 : Type*) [RCLike 𝕜] (n k : ℕ) :
    OMA.S_mo_450737.IsSmoothMetric 𝕜 n (OMA.Nk450 𝕜 n k) := by
  have hSd : ContDiff ℝ ∞ (fun y : Fin (n + 1) → 𝕜 => ∑ i, (‖y i‖ ^ 2) ^ (k + 1)) := by
    apply ContDiff.sum
    intro i _
    exact (((contDiff_norm_sq 𝕜).comp (contDiff_apply ℝ 𝕜 i))).pow _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hSd.continuous.rpow_const fun _ => Or.inr (by positivity)
  · intro c y
    unfold OMA.Nk450
    simp only [Pi.smul_apply, norm_smul, mul_pow]
    rw [← Finset.mul_sum, Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← pow_mul]
    exact Real.pow_rpow_inv_natCast (norm_nonneg _) (by omega)
  · intro y hy
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    unfold OMA.Nk450
    apply Real.rpow_pos_of_pos
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun j => (‖y j‖ ^ 2) ^ (k + 1))
      (fun j _ => by positivity) (Finset.mem_univ i))
    have : 0 < ‖y i‖ := norm_pos_iff.2 hi
    positivity
  · intro y hy
    apply ContDiffAt.contDiffWithinAt
    apply ContDiffAt.rpow_const_of_ne hSd.contDiffAt
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (show y ≠ 0 from hy)
    apply ne_of_gt
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun j => (‖y j‖ ^ 2) ^ (k + 1))
      (fun j _ => by positivity) (Finset.mem_univ i))
    have : 0 < ‖y i‖ := norm_pos_iff.2 hi
    positivity

theorem OMA.pinorm450 {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (y : Fin (n + 1) → 𝕜) :
    ‖y‖ = ⨆ i, ‖y i‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg (y 0))
      (le_ciSup (f := fun i => ‖y i‖) (Set.finite_range _).bddAbove 0))]
    intro i
    exact le_ciSup (f := fun i => ‖y i‖) (Set.finite_range _).bddAbove i
  · exact ciSup_le fun i => norm_le_pi_norm y i

theorem OMA.std450 {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (P : Projectivization K (Fin (n + 1) → K)) :
    Projectivization.mulHeight P =
      OMA.S_mo_450737.metricHeight (fun _ y => ‖y‖) (fun _ z => ‖z‖) P.rep := by
  rw [← Projectivization.mk_rep P, Projectivization.mulHeight_mk P.rep_nonzero,
    NumberField.mulHeight_eq P.rep_nonzero, Projectivization.mk_rep P]
  unfold OMA.S_mo_450737.metricHeight
  rw [InfinitePlace.prod_eq_prod_mul_prod]
  congr 2
  · refine Finset.prod_congr rfl fun w _ => ?_
    dsimp only
    rw [InfinitePlace.mult_isReal, pow_one, OMA.pinorm450]
    simp only [InfinitePlace.norm_embedding_of_isReal]
  · refine Finset.prod_congr rfl fun w _ => ?_
    dsimp only
    rw [InfinitePlace.mult_isComplex, OMA.pinorm450]
    simp only [InfinitePlace.norm_embedding_eq]

theorem OMA.mono450 {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (NR NR' : {w : InfinitePlace K // w.IsReal} → (Fin (n + 1) → ℝ) → ℝ)
    (NC NC' : {w : InfinitePlace K // w.IsComplex} → (Fin (n + 1) → ℂ) → ℝ)
    (h0R : ∀ w y, 0 ≤ NR w y) (hR : ∀ w y, NR w y ≤ NR' w y)
    (h0C : ∀ w y, 0 ≤ NC w y) (hC : ∀ w y, NC w y ≤ NC' w y) (x : Fin (n + 1) → K) :
    OMA.S_mo_450737.metricHeight NR NC x ≤ OMA.S_mo_450737.metricHeight NR' NC' x := by
  unfold OMA.S_mo_450737.metricHeight
  have hF : 0 ≤ ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) :=
    finprod_nonneg fun v => Real.iSup_nonneg fun i => by positivity
  apply mul_le_mul_of_nonneg_right _ hF
  apply mul_le_mul
  · exact Finset.prod_le_prod (fun w _ => h0R _ _) (fun w _ => hR _ _)
  · exact Finset.prod_le_prod (fun w _ => by positivity)
      (fun w _ => pow_le_pow_left₀ (h0C _ _) (hC _ _) 2)
  · exact Finset.prod_nonneg fun w _ => by positivity
  · exact Finset.prod_nonneg fun w _ => le_trans (h0R _ _) (hR _ _)

theorem OMA.scale450 {K : Type*} [Field K] [NumberField K] {n : ℕ} (a : ℝ)
    (x : Fin (n + 1) → K) :
    OMA.S_mo_450737.metricHeight (fun _ y => a * ‖y‖) (fun _ z => a * ‖z‖) x =
      (a ^ nrRealPlaces K * (a ^ 2) ^ nrComplexPlaces K) *
        OMA.S_mo_450737.metricHeight (fun _ y => ‖y‖) (fun _ z => ‖z‖) x := by
  unfold OMA.S_mo_450737.metricHeight
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [show Fintype.card {w : InfinitePlace K // w.IsReal} = nrRealPlaces K from rfl,
    show Fintype.card {w : InfinitePlace K // w.IsComplex} = nrComplexPlaces K from rfl]
  ring

theorem OMA.vol450R (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (volume {y : Fin (n + 1) → ℝ | ‖y‖ ≤ r}).toReal = (2 * r) ^ (n + 1) := by
  have : {y : Fin (n + 1) → ℝ | ‖y‖ ≤ r} = Metric.closedBall 0 r := by
    ext y; simp
  rw [this, Real.volume_pi_closedBall _ hr, ENNReal.toReal_ofReal (by positivity)]
  simp

theorem OMA.vol450C (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (volume {y : Fin (n + 1) → ℂ | ‖y‖ ≤ r}).toReal = (r ^ 2 * Real.pi) ^ (n + 1) := by
  have : {y : Fin (n + 1) → ℂ | ‖y‖ ≤ r} = Metric.closedBall 0 r := by
    ext y; simp
  rw [this, volume_pi_closedBall _ hr]
  simp [hr]

theorem OMA.volb450 (𝕜 : Type*) [RCLike 𝕜] (n k : ℕ) (μ : Measure (Fin (n + 1) → 𝕜))
    [IsFiniteMeasureOnCompacts μ] :
    (μ {y | ‖y‖ ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ (((2 * (k + 1) : ℕ) : ℝ)⁻¹)}).toReal ≤
      (μ {y | OMA.Nk450 𝕜 n k y ≤ 1}).toReal ∧
    (μ {y | OMA.Nk450 𝕜 n k y ≤ 1}).toReal ≤ (μ {y | ‖y‖ ≤ 1}).toReal := by
  have hfin : μ {y : Fin (n + 1) → 𝕜 | ‖y‖ ≤ 1} ≠ ⊤ := by
    have : {y : Fin (n + 1) → 𝕜 | ‖y‖ ≤ 1} = Metric.closedBall 0 1 := by ext y; simp
    rw [this]; exact measure_closedBall_lt_top.ne
  have hsub : {y | OMA.Nk450 𝕜 n k y ≤ 1} ⊆ {y : Fin (n + 1) → 𝕜 | ‖y‖ ≤ 1} :=
    fun y hy => le_trans (OMA.Nk450_lower 𝕜 n k y) hy
  have hfin2 : μ {y | OMA.Nk450 𝕜 n k y ≤ 1} ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono hsub)
  have ha : 0 < ((n + 1 : ℕ) : ℝ) ^ (((2 * (k + 1) : ℕ) : ℝ)⁻¹) := by positivity
  refine ⟨ENNReal.toReal_mono hfin2 (measure_mono fun y hy => ?_),
    ENNReal.toReal_mono hfin (measure_mono hsub)⟩
  simp only [Set.mem_ofPred_eq] at hy ⊢
  calc OMA.Nk450 𝕜 n k y ≤ _ := OMA.Nk450_upper 𝕜 n k y
    _ ≤ ((n + 1 : ℕ) : ℝ) ^ (((2 * (k + 1) : ℕ) : ℝ)⁻¹) *
        (1 / ((n + 1 : ℕ) : ℝ) ^ (((2 * (k + 1) : ℕ) : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_left hy ha.le
    _ = 1 := by field_simp

open OMA.S_mo_450737 in
theorem OMA.solution : type_of% @OMA.S_mo_450737.main := by
  intro K _ _ n C hC hyp
  let a : ℕ → ℝ := fun k => ((n + 1 : ℕ) : ℝ) ^ (((2 * (k + 1) : ℕ) : ℝ)⁻¹)
  have ha1 : ∀ k, 1 ≤ a k := fun k =>
    Real.one_le_rpow (by norm_cast; omega) (by positivity)
  let T : ℕ → ℝ := fun k => a k ^ nrRealPlaces K * (a k ^ 2) ^ nrComplexPlaces K
  have hT1 : ∀ k, 1 ≤ T k := fun k =>
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (ha1 k)) (one_le_pow₀ (one_le_pow₀ (ha1 k)))
  have hT0 : ∀ k, 0 < T k := fun k => lt_of_lt_of_le one_pos (hT1 k)
  set L := C * 2 ^ ((n + 1) * nrRealPlaces K) * Real.pi ^ ((n + 1) * nrComplexPlaces K) with hLdef
  have hL : 0 < L := by positivity
  let NR : ℕ → {w : InfinitePlace K // w.IsReal} → (Fin (n + 1) → ℝ) → ℝ :=
    fun k _ => OMA.Nk450 ℝ n k
  let NC : ℕ → {w : InfinitePlace K // w.IsComplex} → (Fin (n + 1) → ℂ) → ℝ :=
    fun k _ => OMA.Nk450 ℂ n k
  -- volume bounds
  have hLk : ∀ k, L / T k ^ (n + 1) ≤ C * metricVolume (NR k) (NC k) ∧
      C * metricVolume (NR k) (NC k) ≤ L := by
    intro k
    have hR := OMA.volb450 ℝ n k volume
    have hC' := OMA.volb450 ℂ n k volume
    have hak : 0 < a k := lt_of_lt_of_le one_pos (ha1 k)
    rw [OMA.vol450R n (by positivity), OMA.vol450R n zero_le_one] at hR
    rw [OMA.vol450C n (by positivity), OMA.vol450C n zero_le_one] at hC'
    unfold metricVolume
    simp only [NR, NC, Finset.prod_const, Finset.card_univ]
    rw [show Fintype.card {w : InfinitePlace K // w.IsReal} = nrRealPlaces K from rfl,
      show Fintype.card {w : InfinitePlace K // w.IsComplex} = nrComplexPlaces K from rfl]
    set VR := (volume {y : Fin (n + 1) → ℝ | OMA.Nk450 ℝ n k y ≤ 1}).toReal
    set VC := (volume {y : Fin (n + 1) → ℂ | OMA.Nk450 ℂ n k y ≤ 1}).toReal
    have hVR0 : 0 ≤ (2 * (1 / a k)) ^ (n + 1) := by positivity
    have hVC0 : 0 ≤ ((1 / a k) ^ 2 * Real.pi) ^ (n + 1) := by positivity
    constructor
    · have e : L / T k ^ (n + 1) = C * (((2 * (1 / a k)) ^ (n + 1)) ^ nrRealPlaces K *
          (((1 / a k) ^ 2 * Real.pi) ^ (n + 1)) ^ nrComplexPlaces K) := by
        have hak' : a k ≠ 0 := hak.ne'
        have p1 : ((2 * (1 / a k)) ^ (n + 1)) ^ nrRealPlaces K * (a k ^ nrRealPlaces K) ^ (n + 1)
            = 2 ^ ((n + 1) * nrRealPlaces K) := by
          rw [← pow_mul, ← pow_mul, mul_comm (nrRealPlaces K) (n + 1), ← mul_pow]
          congr 1; field_simp
        have p2 : (((1 / a k) ^ 2 * Real.pi) ^ (n + 1)) ^ nrComplexPlaces K *
            ((a k ^ 2) ^ nrComplexPlaces K) ^ (n + 1) = Real.pi ^ ((n + 1) * nrComplexPlaces K) := by
          rw [← pow_mul, ← pow_mul, mul_comm (nrComplexPlaces K) (n + 1), ← mul_pow]
          congr 1; field_simp
        rw [eq_comm, eq_div_iff (pow_pos (hT0 k) _).ne']
        simp only [hLdef, T]
        rw [mul_pow, ← p1, ← p2]
        ring
      rw [e]
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact mul_le_mul (pow_le_pow_left₀ hVR0 hR.1 _) (pow_le_pow_left₀ hVC0 hC'.1 _)
        (by positivity) (pow_nonneg (le_trans hVR0 hR.1) _)
    · have e : L = C * (((2 * 1) ^ (n + 1)) ^ nrRealPlaces K *
          ((1 ^ 2 * Real.pi) ^ (n + 1)) ^ nrComplexPlaces K) := by
        simp only [hLdef]; ring
      rw [e]
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact mul_le_mul (pow_le_pow_left₀ ENNReal.toReal_nonneg hR.2 _)
        (pow_le_pow_left₀ ENNReal.toReal_nonneg hC'.2 _)
        (pow_nonneg ENNReal.toReal_nonneg _) (by positivity)
  -- comparison of counts
  have hcount : ∀ k (B : ℝ), 0 < B →
      {P : Projectivization K (Fin (n + 1) → K) |
        metricHeight (NR k) (NC k) P.rep ≤ T k * B}.Finite →
      (metricCount K n (NR k) (NC k) B : ℝ) ≤ standardCount K n B ∧
      (standardCount K n B : ℝ) ≤ metricCount K n (NR k) (NC k) (T k * B) := by
    intro k B hB hfin
    have hlow : ∀ x : Fin (n + 1) → K, metricHeight (fun _ y => ‖y‖) (fun _ z => ‖z‖) x ≤
        metricHeight (NR k) (NC k) x := fun x =>
      OMA.mono450 _ _ _ _ (fun _ _ => norm_nonneg _) (fun _ y => OMA.Nk450_lower ℝ n k y)
        (fun _ _ => norm_nonneg _) (fun _ y => OMA.Nk450_lower ℂ n k y) x
    have hup : ∀ x : Fin (n + 1) → K, metricHeight (NR k) (NC k) x ≤
        T k * metricHeight (fun _ y => ‖y‖) (fun _ z => ‖z‖) x := by
      intro x
      rw [← OMA.scale450]
      exact OMA.mono450 _ _ _ _
        (fun _ y => le_trans (norm_nonneg _) (OMA.Nk450_lower ℝ n k y))
        (fun _ y => OMA.Nk450_upper ℝ n k y)
        (fun _ y => le_trans (norm_nonneg _) (OMA.Nk450_lower ℂ n k y))
        (fun _ y => OMA.Nk450_upper ℂ n k y) x
    have s1 : {P : Projectivization K (Fin (n + 1) → K) | metricHeight (NR k) (NC k) P.rep ≤ B}
        ⊆ {P | Projectivization.mulHeight P ≤ B} := by
      intro P hP
      simp only [Set.mem_ofPred_eq] at hP ⊢
      rw [OMA.std450]
      exact le_trans (hlow _) hP
    have s2 : {P : Projectivization K (Fin (n + 1) → K) | Projectivization.mulHeight P ≤ B}
        ⊆ {P | metricHeight (NR k) (NC k) P.rep ≤ T k * B} := by
      intro P hP
      simp only [Set.mem_ofPred_eq] at hP ⊢
      rw [OMA.std450] at hP
      exact le_trans (hup _) (mul_le_mul_of_nonneg_left hP (hT0 k).le)
    have hfin2 := hfin.subset s2
    constructor
    · exact_mod_cast Set.ncard_le_ncard s1 hfin2
    · exact_mod_cast Set.ncard_le_ncard s2 hfin
  -- T k ^ (n+1) tends to 1
  have hTlim : Tendsto (fun k => T k ^ (n + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ => (((2 * (k + 1) : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) := by
      apply tendsto_inv_atTop_zero.comp
      apply tendsto_natCast_atTop_atTop.comp
      apply tendsto_atTop_mono (fun k => (by omega : k ≤ 2 * (k + 1)))
      exact tendsto_id
    have h2 : Tendsto a atTop (𝓝 1) := by
      have := ((Real.continuousAt_const_rpow (a := ((n + 1 : ℕ) : ℝ))
        (by positivity)).tendsto).comp h1
      rw [Real.rpow_zero] at this
      exact this
    have h3 := ((h2.pow (nrRealPlaces K)).mul ((h2.pow 2).pow (nrComplexPlaces K))).pow (n + 1)
    simpa using h3
  have hyp' : ∀ k, Tendsto (fun B : ℝ => (metricCount K n (NR k) (NC k) B : ℝ) / B ^ (n + 1))
      atTop (𝓝 (C * metricVolume (NR k) (NC k))) := fun k =>
    hyp (NR k) (NC k) (fun _ => OMA.Nk450_smooth ℝ n k) (fun _ => OMA.Nk450_smooth ℂ n k)
  have hyp'' : ∀ k, Tendsto (fun B : ℝ => (metricCount K n (NR k) (NC k) (T k * B) : ℝ) /
      (T k * B) ^ (n + 1)) atTop (𝓝 (C * metricVolume (NR k) (NC k))) := fun k =>
    (hyp' k).comp (tendsto_id.const_mul_atTop (hT0 k))
  have hLkpos : ∀ k, 0 < C * metricVolume (NR k) (NC k) := fun k =>
    lt_of_lt_of_le (div_pos hL (pow_pos (hT0 k) _)) (hLk k).1
  have hfinev : ∀ k, ∀ᶠ B : ℝ in atTop, {P : Projectivization K (Fin (n + 1) → K) |
      metricHeight (NR k) (NC k) P.rep ≤ T k * B}.Finite := by
    intro k
    filter_upwards [(hyp'' k).eventually_const_lt (hLkpos k)] with B hB
    apply Set.finite_of_ncard_ne_zero
    intro h0
    have : (metricCount K n (NR k) (NC k) (T k * B) : ℝ) = 0 := by
      simp only [metricCount]; exact_mod_cast h0
    rw [this, zero_div] at hB
    exact lt_irrefl _ hB
  rw [tendsto_order]
  constructor
  · intro l hl
    have hlim : Tendsto (fun k => L / T k ^ (n + 1)) atTop (𝓝 L) := by
      have := (tendsto_const_nhds (x := L)).div hTlim one_ne_zero
      rw [div_one] at this
      exact this
    obtain ⟨k, hk⟩ := (hlim.eventually_const_lt hl).exists
    have hlk : l < C * metricVolume (NR k) (NC k) := lt_of_lt_of_le hk (hLk k).1
    filter_upwards [(hyp' k).eventually_const_lt hlk, hfinev k, eventually_gt_atTop 0]
      with B h1 h2 h3
    refine lt_of_lt_of_le h1 ?_
    exact div_le_div_of_nonneg_right (hcount k B h3 h2).1 (by positivity)
  · intro u hu
    have hlim : Tendsto (fun k => T k ^ (n + 1) * L) atTop (𝓝 L) := by
      simpa using hTlim.mul_const L
    obtain ⟨k, hk⟩ := (hlim.eventually_lt_const hu).exists
    have hlim2 : Tendsto (fun B : ℝ => T k ^ (n + 1) *
        ((metricCount K n (NR k) (NC k) (T k * B) : ℝ) / (T k * B) ^ (n + 1))) atTop
        (𝓝 (T k ^ (n + 1) * (C * metricVolume (NR k) (NC k)))) :=
      (hyp'' k).const_mul _
    have hlt : T k ^ (n + 1) * (C * metricVolume (NR k) (NC k)) < u :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hLk k).2 (by positivity)) hk
    filter_upwards [hlim2.eventually_lt_const hlt, hfinev k, eventually_gt_atTop 0]
      with B h1 h2 h3
    refine lt_of_le_of_lt ?_ h1
    have hTk := hT0 k
    calc (standardCount K n B : ℝ) / B ^ (n + 1)
        ≤ (metricCount K n (NR k) (NC k) (T k * B) : ℝ) / B ^ (n + 1) :=
          div_le_div_of_nonneg_right (hcount k B h3 h2).2 (by positivity)
      _ = _ := by
          rw [mul_pow]
          field_simp
          simp only [T]
          ring
