import OMAStatements.S_mo_322437

open OMA.S_mo_322437 Filter Topology

namespace OMA.P_mo_322437

/-! ### Part 1 & Part 3: `d1ChartMap` is a `D^1` non-`C^1` homeomorphism -/

private lemma hasDerivAt_d1ChartMap_zero : HasDerivAt d1ChartMap 1 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h1 : Tendsto (fun t : ℝ => (1 / 10 : ℝ) * |t|) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => (1 / 10 : ℝ) * |t|) (𝓝 0) (𝓝 ((1 / 10 : ℝ) * |0|)) :=
      (continuous_const.mul continuous_abs).continuousAt.tendsto
    simpa using this.mono_left nhdsWithin_le_nhds
  have h0 : Tendsto (fun t : ℝ => (t⁻¹ • (d1ChartMap (0 + t) - d1ChartMap 0)) - 1) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    have hval : t⁻¹ • (d1ChartMap (0 + t) - d1ChartMap 0) - 1 =
        (1 / 10 : ℝ) * (t / (1 + t ^ 2)) * Real.sin (1 / t) := by
      simp only [d1ChartMap, zero_add, smul_eq_mul]
      field_simp [ht']
      ring
    rw [hval, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10),
        abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + t ^ 2)]
    have hsin : |Real.sin (1 / t)| ≤ 1 := Real.abs_sin_le_one _
    have hden : |t| / (1 + t ^ 2) ≤ |t| := div_le_self (abs_nonneg t) (by nlinarith [sq_nonneg t])
    calc (1 / 10 : ℝ) * (|t| / (1 + t ^ 2)) * |Real.sin (1 / t)|
        ≤ (1 / 10 : ℝ) * |t| * 1 := by gcongr
      _ = (1 / 10 : ℝ) * |t| := mul_one _
  simpa using h0.add_const (1 : ℝ)

private lemma hasDerivAt_d1ChartMap_ne {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt d1ChartMap
      (1 + (1 / 10 : ℝ) * ((2 * x / (1 + x ^ 2) ^ 2) * Real.sin (1 / x) -
        (1 / (1 + x ^ 2)) * Real.cos (1 / x))) x := by
  have hden : 1 + x ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / (1 + t ^ 2)) (2 * x / (1 + x ^ 2) ^ 2) x := by
    have hd1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hd2 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x := by
      exact ((hasDerivAt_const x (1 : ℝ)).add hd1).congr_deriv (by ring)
    exact (hd1.div hd2 hden).congr_deriv (by field_simp [hden]; ring)
  have h2 : HasDerivAt (fun t : ℝ => Real.sin (1 / t)) (-(Real.cos (1 / x) / x ^ 2)) x := by
    have hinv : HasDerivAt (fun t : ℝ => 1 / t) (-(1 / x ^ 2)) x := by
      simpa [one_div] using hasDerivAt_inv hx
    have hcomp := (Real.hasDerivAt_sin (1 / x)).comp x hinv
    exact hcomp.congr_deriv (by ring)
  have h3 := ((hasDerivAt_const x (1 / 10 : ℝ)).mul h1).mul h2
  have h4 := (hasDerivAt_id x).add h3
  exact h4.congr_deriv (by dsimp only [Pi.mul_apply]; field_simp [hx, hden]; ring)

private lemma differentiable_d1ChartMap : Differentiable ℝ d1ChartMap := by
  intro x
  by_cases hx : x = 0
  · subst hx; exact hasDerivAt_d1ChartMap_zero.differentiableAt
  · exact (hasDerivAt_d1ChartMap_ne hx).differentiableAt

private lemma deriv_d1ChartMap_ge (x : ℝ) : (4 / 5 : ℝ) ≤ deriv d1ChartMap x := by
  by_cases hx : x = 0
  · subst hx
    rw [hasDerivAt_d1ChartMap_zero.deriv]
    norm_num
  · rw [(hasDerivAt_d1ChartMap_ne hx).deriv]
    have h1 : |2 * x / (1 + x ^ 2) ^ 2| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 + x ^ 2) ^ 2)]
      rw [div_le_one (by positivity)]
      have hsq : 0 ≤ (|x| - 1) ^ 2 := sq_nonneg _
      have h2x : |2 * x| = 2 * |x| := by rw [abs_mul, abs_of_pos (by norm_num)]
      rw [h2x]
      nlinarith [sq_abs x, sq_nonneg x]
    have h2 : |1 / (1 + x ^ 2)| ≤ 1 := by
      rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (1 + x ^ 2))]
      exact div_le_one_of_le₀ (by nlinarith [sq_nonneg x]) (by positivity)
    have hs : |(2 * x / (1 + x ^ 2) ^ 2) * Real.sin (1 / x)| ≤ 1 := by
      rw [abs_mul]
      calc |2 * x / (1 + x ^ 2) ^ 2| * |Real.sin (1 / x)| ≤ 1 * 1 := by gcongr; exact Real.abs_sin_le_one _
        _ = 1 := one_mul 1
    have hc : |(1 / (1 + x ^ 2)) * Real.cos (1 / x)| ≤ 1 := by
      rw [abs_mul]
      calc |1 / (1 + x ^ 2)| * |Real.cos (1 / x)| ≤ 1 * 1 := by gcongr; exact Real.abs_cos_le_one _
        _ = 1 := one_mul 1
    have hdiff : -2 ≤ (2 * x / (1 + x ^ 2) ^ 2) * Real.sin (1 / x) - (1 / (1 + x ^ 2)) * Real.cos (1 / x) := by
      linarith [neg_abs_le ((2 * x / (1 + x ^ 2) ^ 2) * Real.sin (1 / x)),
                le_abs_self ((1 / (1 + x ^ 2)) * Real.cos (1 / x))]
    linarith

private lemma lt_of_forall_hasDerivAt_pos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Set.Icc a b, 0 < f' x) : f a < f b := by
  by_contra hle
  push Not at hle
  have hcont : ContinuousOn f (Set.Icc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  obtain ⟨c0, hc0_mem, hc0_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨a, Set.left_mem_Icc.mpr (le_of_lt hab)⟩ hcont
  have hex : ∃ c ∈ Set.Icc a b, a < c ∧ IsMinOn f (Set.Icc a b) c := by
    rcases eq_or_lt_of_le hc0_mem.1 with rfl | hgt
    · refine ⟨b, Set.right_mem_Icc.mpr (le_of_lt hab), hab, fun x hx => le_trans hle (hc0_min hx)⟩
    · exact ⟨c0, hc0_mem, hgt, hc0_min⟩
  rcases hex with ⟨c, hc_mem, hac, hc_min⟩
  have htend := (hasDerivAt_iff_tendsto_slope_zero.mp (hf c hc_mem)).eventually (Ioi_mem_nhds (hpos c hc_mem))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at htend
  rcases htend with ⟨δ, hδ_pos, hδ⟩
  let t : ℝ := -min (δ / 2) ((c - a) / 2)
  have ht_neg : t < 0 := by dsimp [t]; linarith [lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hac))]
  have ht_dist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_neg ht_neg]
    dsimp [t]; linarith [min_le_left (δ / 2) ((c - a) / 2)]
  have hslope_pos : 0 < t⁻¹ • (f (c + t) - f c) := hδ ht_dist (ne_of_lt ht_neg)
  rw [smul_eq_mul] at hslope_pos
  have hsub_neg : f (c + t) - f c < 0 := by
    have hinv_neg : t⁻¹ < 0 := inv_lt_zero.mpr ht_neg
    nlinarith
  have hct_mem : c + t ∈ Set.Icc a b := by
    constructor
    · dsimp [t]; linarith [min_le_right (δ / 2) ((c - a) / 2)]
    · linarith [hc_mem.2]
  have hmin : f c ≤ f (c + t) := hc_min hct_mem
  linarith

private lemma exists_period_sin_cos : ∃ τ : ℝ, 0 < τ ∧ Real.sin τ = 0 ∧ Real.cos τ = 1 := by
  have hex_neg : ∃ b : ℝ, 0 < b ∧ Real.cos b ≤ 0 := by
    by_contra hall
    push Not at hall
    have hcos_pos : ∀ x : ℝ, 0 ≤ x → 0 < Real.cos x := fun x hx => by
      rcases eq_or_lt_of_le hx with rfl | hpos
      · simp
      · exact hall x hpos
    have hsin1_pos : 0 < Real.sin 1 := by
      have := lt_of_forall_hasDerivAt_pos (f := Real.sin) (f' := Real.cos) (by norm_num : (0 : ℝ) < 1)
        (fun x _ => Real.hasDerivAt_sin x) (fun x hx => hcos_pos x hx.1)
      simpa using this
    let b : ℝ := 1 + 4 / Real.sin 1
    have hb_gt : 1 < b := by dsimp [b]; linarith [div_pos (by norm_num : (0 : ℝ) < 4) hsin1_pos]
    have hsin_ge : ∀ x ∈ Set.Icc 1 b, Real.sin 1 ≤ Real.sin x := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hgt
      · exact le_rfl
      · exact le_of_lt (lt_of_forall_hasDerivAt_pos (f := Real.sin) (f' := Real.cos) hgt
          (fun y _ => Real.hasDerivAt_sin y) (fun y hy => hcos_pos y (by linarith [hy.1])))
    have hg : (-Real.cos 1 - (Real.sin 1 / 2) * 1) < (-Real.cos b - (Real.sin 1 / 2) * b) := by
      refine lt_of_forall_hasDerivAt_pos (f := fun x => -Real.cos x - (Real.sin 1 / 2) * x)
        (f' := fun x => Real.sin x - Real.sin 1 / 2) hb_gt ?_ ?_
      · intro x _
        have h1 : HasDerivAt (fun t => -Real.cos t) (Real.sin x) x :=
          (Real.hasDerivAt_cos x).neg.congr_deriv (by ring)
        have h2 : HasDerivAt (fun t => (Real.sin 1 / 2) * t) (Real.sin 1 / 2) x := by
          simpa using (hasDerivAt_id x).const_mul (Real.sin 1 / 2)
        exact h1.sub h2
      · intro x hx
        linarith [hsin_ge x hx]
    have hb1 : (Real.sin 1 / 2) * (b - 1) = 2 := by
      dsimp [b]; field_simp [ne_of_gt hsin1_pos]; ring
    have hcos_b : Real.cos b < Real.cos 1 - 2 := by linarith
    have hcos1_le : Real.cos 1 ≤ 1 := Real.cos_le_one 1
    have hpos_b := hall b (by linarith)
    linarith
  rcases hex_neg with ⟨b, hb_pos, hcos_b⟩
  have hivt := intermediate_value_Icc' (le_of_lt hb_pos) Real.differentiable_cos.continuous.continuousOn
  rcases hivt ⟨hcos_b, by simp⟩ with ⟨p, hp, hcos_p⟩
  have hp_pos : 0 < p := lt_of_le_of_ne hp.1 fun h => by rw [← h, Real.cos_zero] at hcos_p; norm_num at hcos_p
  refine ⟨4 * p, by linarith, ?_, ?_⟩
  · have h2p : Real.sin (2 * p) = 0 := by rw [two_mul, Real.sin_add, hcos_p]; ring
    have h4p : 4 * p = 2 * p + 2 * p := by ring
    rw [h4p, Real.sin_add, h2p]; ring
  · have h2p_c : Real.cos (2 * p) = -1 := by
      rw [two_mul, Real.cos_add, hcos_p]
      have hsq := Real.sin_sq_add_cos_sq p
      rw [hcos_p] at hsq; nlinarith
    have h2p_s : Real.sin (2 * p) = 0 := by rw [two_mul, Real.sin_add, hcos_p]; ring
    have h4p : 4 * p = 2 * p + 2 * p := by ring
    rw [h4p, Real.cos_add, h2p_c, h2p_s]; ring

private lemma sin_cos_nat_mul_period {τ : ℝ} (hs : Real.sin τ = 0) (hc : Real.cos τ = 1) :
    ∀ n : ℕ, Real.sin ((n : ℝ) * τ) = 0 ∧ Real.cos ((n : ℝ) * τ) = 1
  | 0 => by simp
  | n + 1 => by
    have ⟨ihs, ihc⟩ := sin_cos_nat_mul_period hs hc n
    rw [Nat.cast_succ, add_mul, one_mul]
    exact ⟨by rw [Real.sin_add, ihs, ihc, hs, hc]; ring,
           by rw [Real.cos_add, ihs, ihc, hs, hc]; ring⟩

private lemma not_continuous_deriv_d1ChartMap : ¬ Continuous (deriv d1ChartMap) := by
  intro hcont
  rcases exists_period_sin_cos with ⟨τ, hτ_pos, hτ_sin, hτ_cos⟩
  let u : ℕ → ℝ := fun n => 1 / (((n + 1 : ℕ) : ℝ) * τ)
  have hu_tendsto : Tendsto u atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => τ * ((n : ℝ) + 1)) atTop atTop :=
      Tendsto.const_mul_atTop hτ_pos (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : u = fun n : ℕ => (τ * ((n : ℝ) + 1))⁻¹ := by
      ext n; dsimp [u]; rw [one_div]; congr 1; push_cast; ring
    rw [h2]
    exact tendsto_inv_atTop_zero.comp h1
  have hcomp : Tendsto (fun n => deriv d1ChartMap (u n)) atTop (𝓝 (deriv d1ChartMap 0)) :=
    (hcont.continuousAt (x := 0)).tendsto.comp hu_tendsto
  have hval : ∀ n : ℕ, deriv d1ChartMap (u n) = 1 - (1 / 10 : ℝ) * (1 / (1 + (u n) ^ 2)) := by
    intro n
    have hun : u n ≠ 0 := by dsimp [u]; positivity
    rw [(hasDerivAt_d1ChartMap_ne hun).deriv]
    have hinv : 1 / u n = ((n + 1 : ℕ) : ℝ) * τ := by dsimp [u]; rw [one_div_one_div]
    rw [hinv, (sin_cos_nat_mul_period hτ_sin hτ_cos (n + 1)).1,
        (sin_cos_nat_mul_period hτ_sin hτ_cos (n + 1)).2]
    ring
  have hlim2 : Tendsto (fun n => deriv d1ChartMap (u n)) atTop (𝓝 (9 / 10 : ℝ)) := by
    simp_rw [hval]
    have hsq : Tendsto (fun n => 1 - (1 / 10 : ℝ) * (1 / (1 + (u n) ^ 2))) atTop
        (𝓝 (1 - (1 / 10 : ℝ) * (1 / (1 + (0 : ℝ) ^ 2)))) := by
      refine tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_const_nhds.div ?_ (by norm_num)))
      exact tendsto_const_nhds.add (hu_tendsto.pow 2)
    have h910 : (1 : ℝ) - (1 / 10 : ℝ) * (1 / (1 + (0 : ℝ) ^ 2)) = 9 / 10 := by norm_num
    rwa [h910] at hsq
  have heq : deriv d1ChartMap 0 = 9 / 10 := tendsto_nhds_unique hcomp hlim2
  rw [hasDerivAt_d1ChartMap_zero.deriv] at heq
  norm_num at heq

private lemma part1 :
    ∃ φ : ℝ ≃ₜ ℝ,
      (∀ x : ℝ, φ x = d1ChartMap x) ∧
      Differentiable ℝ φ ∧
      Differentiable ℝ φ.symm ∧
      ¬ ContDiff ℝ 1 φ ∧
      ¬ ContDiff ℝ 1 φ.symm := by
  have hstrict : StrictMono d1ChartMap := by
    intro a b hab
    exact lt_of_forall_hasDerivAt_pos hab
      (fun x _ => (differentiable_d1ChartMap x).hasDerivAt)
      (fun x _ => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4 / 5) (deriv_d1ChartMap_ge x))
  have hcont : Continuous d1ChartMap := differentiable_d1ChartMap.continuous
  have hsurj : Function.Surjective d1ChartMap := by
    intro y
    have hbound : ∀ x : ℝ, |d1ChartMap x - x| ≤ 1 / 10 := by
      intro x
      have h1 : d1ChartMap x - x = (1 / 10 : ℝ) * (x ^ 2 / (1 + x ^ 2)) * Real.sin (1 / x) := by
        simp [d1ChartMap]
      rw [h1, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 2 / (1 + x ^ 2))]
      have hq : x ^ 2 / (1 + x ^ 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      calc (1 / 10 : ℝ) * (x ^ 2 / (1 + x ^ 2)) * |Real.sin (1 / x)|
          ≤ (1 / 10 : ℝ) * 1 * 1 := by gcongr; exact Real.abs_sin_le_one _
        _ = 1 / 10 := by ring
    have hle : d1ChartMap (y - 1) ≤ y := by
      have := (abs_le.mp (hbound (y - 1))).2; linarith
    have hge : y ≤ d1ChartMap (y + 1) := by
      have := (abs_le.mp (hbound (y + 1))).1; linarith
    have hivt := intermediate_value_Icc (by linarith : y - 1 ≤ y + 1) hcont.continuousOn
    rcases hivt ⟨hle, hge⟩ with ⟨x, _, hx⟩
    exact ⟨x, hx⟩
  let φ : ℝ ≃ₜ ℝ := (hstrict.orderIsoOfSurjective d1ChartMap hsurj).toHomeomorph
  have hφ_eq : ∀ x, φ x = d1ChartMap x := fun _ => rfl
  have hφ_diff : Differentiable ℝ φ := differentiable_d1ChartMap
  have hφ_symm_diff : Differentiable ℝ φ.symm := by
    intro y
    let x := φ.symm y
    have hxy : φ x = y := φ.apply_symm_apply y
    have hderiv_x : HasDerivAt φ (deriv d1ChartMap x) x := (hφ_diff x).hasDerivAt
    have hne : deriv d1ChartMap x ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (deriv_d1ChartMap_ge x))
    have hinv : HasDerivAt φ.symm (deriv d1ChartMap x)⁻¹ y :=
      HasDerivAt.of_local_left_inverse φ.symm.continuous.continuousAt hderiv_x hne
        (Eventually.of_forall fun z => φ.apply_symm_apply z)
    exact hinv.differentiableAt
  have hnot_c1 : ¬ ContDiff ℝ 1 φ := by
    intro hc1
    exact not_continuous_deriv_d1ChartMap (hc1.continuous_deriv le_rfl)
  have hnot_c1_symm : ¬ ContDiff ℝ 1 φ.symm := by
    intro hc1
    have hcont_inv : Continuous (deriv φ.symm) := hc1.continuous_deriv le_rfl
    have hderiv_eq : ∀ x : ℝ, deriv d1ChartMap x = (deriv φ.symm (φ x))⁻¹ := by
      intro x
      have h1 : HasDerivAt (φ.symm ∘ φ) (deriv φ.symm (φ x) * deriv d1ChartMap x) x :=
        (hφ_symm_diff (φ x)).hasDerivAt.comp x (hφ_diff x).hasDerivAt
      have h2 : (φ.symm ∘ φ) = id := funext fun z => φ.symm_apply_apply z
      rw [h2] at h1
      have hmul : deriv φ.symm (φ x) * deriv d1ChartMap x = 1 :=
        h1.unique (hasDerivAt_id x)
      have hne : deriv φ.symm (φ x) ≠ 0 := left_ne_zero_of_mul_eq_one hmul
      exact eq_inv_of_mul_eq_one_right hmul
    have hcont_d : Continuous (deriv d1ChartMap) := by
      have : deriv d1ChartMap = fun x => (deriv φ.symm (φ x))⁻¹ := funext hderiv_eq
      rw [this]
      refine (hcont_inv.comp φ.continuous).inv₀ fun x => ?_
      have h1 : HasDerivAt (φ.symm ∘ φ) (deriv φ.symm (φ x) * deriv d1ChartMap x) x :=
        (hφ_symm_diff (φ x)).hasDerivAt.comp x (hφ_diff x).hasDerivAt
      have h2 : (φ.symm ∘ φ) = id := funext fun z => φ.symm_apply_apply z
      rw [h2] at h1
      exact left_ne_zero_of_mul_eq_one (h1.unique (hasDerivAt_id x))
    exact not_continuous_deriv_d1ChartMap hcont_d
  exact ⟨φ, hφ_eq, hφ_diff, hφ_symm_diff, hnot_c1, hnot_c1_symm⟩

private lemma part3 :
    ¬ Continuous (fun p : ℝ × ℝ => (d1ChartMap p.1, deriv d1ChartMap p.1 * p.2)) := by
  intro hcont
  have h1 : Continuous (fun x : ℝ => (d1ChartMap x, deriv d1ChartMap x * 1)) :=
    hcont.comp (continuous_id.prodMk continuous_const)
  have h2 : Continuous (deriv d1ChartMap) := by
    convert continuous_snd.comp h1 using 1
    ext x; simp
  exact not_continuous_deriv_d1ChartMap h2

/-! ### Part 2: Failure of the Inverse Function Theorem in `D^1` -/

private lemma hasDerivAt_d1NonInjMap_zero : HasDerivAt d1NonInjMap 1 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h1 : Tendsto (fun t : ℝ => 2 * |t|) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => 2 * |t|) (𝓝 0) (𝓝 (2 * |0|)) :=
      (continuous_const.mul continuous_abs).continuousAt.tendsto
    simpa using this.mono_left nhdsWithin_le_nhds
  have h0 : Tendsto (fun t : ℝ => (t⁻¹ • (d1NonInjMap (0 + t) - d1NonInjMap 0)) - 1) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    have hval : t⁻¹ • (d1NonInjMap (0 + t) - d1NonInjMap 0) - 1 = 2 * t * Real.sin (1 / t) := by
      simp only [d1NonInjMap, zero_add, smul_eq_mul]
      field_simp [ht']
      ring
    rw [hval, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |t| * |Real.sin (1 / t)| ≤ 2 * |t| * 1 := by gcongr; exact Real.abs_sin_le_one _
      _ = 2 * |t| := mul_one _
  simpa using h0.add_const (1 : ℝ)

private lemma hasDerivAt_d1NonInjMap_ne {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt d1NonInjMap (1 + 4 * x * Real.sin (1 / x) - 2 * Real.cos (1 / x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (4 * x) x :=
    ((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_pow 2 x)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => Real.sin (1 / t)) (-(Real.cos (1 / x) / x ^ 2)) x := by
    have hinv : HasDerivAt (fun t : ℝ => 1 / t) (-(1 / x ^ 2)) x := by
      simpa [one_div] using hasDerivAt_inv hx
    exact ((Real.hasDerivAt_sin (1 / x)).comp x hinv).congr_deriv (by ring)
  exact ((hasDerivAt_id x).add (h1.mul h2)).congr_deriv (by field_simp [hx]; ring)

private lemma part2 :
    Differentiable ℝ d1NonInjMap ∧
    HasDerivAt d1NonInjMap 1 0 ∧
    ∀ ε : ℝ, 0 < ε → ¬ Set.InjOn d1NonInjMap (Set.Ioo (-ε) ε) := by
  have hdiff : Differentiable ℝ d1NonInjMap := fun x =>
    if hx : x = 0 then hx ▸ hasDerivAt_d1NonInjMap_zero.differentiableAt
    else (hasDerivAt_d1NonInjMap_ne hx).differentiableAt
  refine ⟨hdiff, hasDerivAt_d1NonInjMap_zero, ?_⟩
  intro ε hε hinj
  rcases exists_period_sin_cos with ⟨τ, hτ_pos, hτ_sin, hτ_cos⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (τ * ε))
  let x₀ : ℝ := 1 / (((n + 1 : ℕ) : ℝ) * τ)
  have hx₀_pos : 0 < x₀ := by dsimp [x₀]; positivity
  have hx₀_lt : x₀ < ε := by
    dsimp [x₀]
    have h1 : 1 / (τ * ε) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h2 : 1 < ((n + 1 : ℕ) : ℝ) * (τ * ε) := (div_lt_iff₀ (by positivity)).mp h1
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hfx₀ : d1NonInjMap x₀ = x₀ := by
    simp only [d1NonInjMap]
    have hinv : 1 / x₀ = ((n + 1 : ℕ) : ℝ) * τ := by dsimp [x₀]; rw [one_div_one_div]
    rw [hinv, (sin_cos_nat_mul_period hτ_sin hτ_cos (n + 1)).1]; ring
  have hderiv : HasDerivAt d1NonInjMap (-1) x₀ := by
    have h := hasDerivAt_d1NonInjMap_ne (ne_of_gt hx₀_pos)
    have hinv : 1 / x₀ = ((n + 1 : ℕ) : ℝ) * τ := by dsimp [x₀]; rw [one_div_one_div]
    rw [hinv, (sin_cos_nat_mul_period hτ_sin hτ_cos (n + 1)).1,
        (sin_cos_nat_mul_period hτ_sin hτ_cos (n + 1)).2] at h
    convert h using 1; ring
  -- Since deriv at x₀ is -1 < 0 and d1NonInjMap x₀ = x₀ > 0, for t > x₀ sufficiently close to x₀,
  -- 0 < d1NonInjMap t < d1NonInjMap x₀ and t < ε.
  have hslope : Tendsto (fun t => (t - x₀)⁻¹ * (d1NonInjMap t - d1NonInjMap x₀)) (𝓝[>] x₀) (𝓝 (-1)) :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left (nhdsWithin_mono _ fun _ h => ne_of_gt h)
  have hev1 : ∀ᶠ t in 𝓝[>] x₀, (t - x₀)⁻¹ * (d1NonInjMap t - d1NonInjMap x₀) < 0 :=
    hslope.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < 0))
  have hev2 : ∀ᶠ t in 𝓝[>] x₀, t < ε :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hx₀_lt)
  have hev3 : ∀ᶠ t in 𝓝[>] x₀, 0 < d1NonInjMap t := by
    have hcont_at : ContinuousAt d1NonInjMap x₀ := hdiff.continuous.continuousAt
    exact eventually_nhdsWithin_of_eventually_nhds (hcont_at.eventually (lt_mem_nhds (by rw [hfx₀]; exact hx₀_pos)))
  have hev4 : ∀ᶠ t in 𝓝[>] x₀, x₀ < t := self_mem_nhdsWithin
  rcases (hev1.and (hev2.and (hev3.and hev4))).exists with ⟨t, hlt0, htε, hft_pos, hx₀t⟩
  have hft_lt : d1NonInjMap t < d1NonInjMap x₀ := by
    have hpos : 0 < (t - x₀)⁻¹ := inv_pos.mpr (sub_pos.mpr hx₀t)
    have hmul := mul_neg_iff.mp hlt0
    rcases hmul with ⟨_, h⟩ | ⟨h, _⟩
    · linarith
    · linarith
  -- By IVT on [0, x₀], d1NonInjMap 0 = 0 < d1NonInjMap t < d1NonInjMap x₀, so ∃ s ∈ [0, x₀], d1NonInjMap s = d1NonInjMap t.
  have hf0 : d1NonInjMap 0 = 0 := by simp [d1NonInjMap]
  have hivt := intermediate_value_Icc (le_of_lt hx₀_pos) hdiff.continuous.continuousOn
  rcases hivt ⟨by rw [hf0]; exact le_of_lt hft_pos, le_of_lt hft_lt⟩ with ⟨s, hs, hfs⟩
  have hs_mem : s ∈ Set.Ioo (-ε) ε := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have ht_mem : t ∈ Set.Ioo (-ε) ε := ⟨by linarith, htε⟩
  have hst : s = t := hinj hs_mem ht_mem hfs
  linarith [hs.2]

/-! ### Part 4: Automatic `C^{k-1}` regularity for `D^k` maps (`k ≥ 1`) -/

private lemma part4 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (hk : 1 ≤ k) (f : E → F)
    (hdiff : ∀ m : ℕ, m < k → Differentiable ℝ (iteratedFDeriv ℝ m f)) :
    ContDiff ℝ ((k - 1 : ℕ) : ℕ∞) f := by
  rw [contDiff_iff_continuous_differentiable]
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · have hlt : m < k := by
      have : m ≤ k - 1 := by exact_mod_cast hm
      omega
    exact (hdiff m hlt).continuous
  · have hlt : m < k := by
      have : m < k - 1 := by exact_mod_cast hm
      omega
    exact hdiff m hlt

end OMA.P_mo_322437

theorem OMA.solution : type_of% @OMA.S_mo_322437.main :=
  ⟨OMA.P_mo_322437.part1,
   OMA.P_mo_322437.part2,
   OMA.P_mo_322437.part3,
   OMA.P_mo_322437.part4⟩
