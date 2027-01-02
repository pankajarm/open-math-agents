import OMAStatements.S_mo_476803_c2

namespace OMA.S_mo_476803_c2.Proof

open MeasureTheory Filter

/-! ### Shared volume and covering lemmas -/

private lemma coversWith_norm_lower {n : ℕ} (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = n) {k : ℕ} (hk : CoversWith E k) :
    2 ^ n ≤ k := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  obtain ⟨S, hS, hsub⟩ := hk 0 1 one_pos
  have hm : ∀ x : E, μ (Metric.closedBall x 1) = μ (Metric.closedBall 0 1) := by
    intro x
    rw [Measure.addHaar_closedBall μ x zero_le_one, Measure.addHaar_closedBall μ 0 zero_le_one]
  have h2 : μ (Metric.closedBall 0 (2 * 1)) =
      ENNReal.ofReal (2 ^ n) * μ (Metric.closedBall 0 1) := by
    rw [Measure.addHaar_closedBall μ 0 (by norm_num), hE]
    norm_num
    rw [Measure.addHaar_closedBall μ (0 : E) zero_le_one]
    simp
  have hpos : 0 < μ (Metric.closedBall (0 : E) 1) := Metric.measure_closedBall_pos μ 0 one_pos
  have hfin : μ (Metric.closedBall (0 : E) 1) ≠ ⊤ := (measure_closedBall_lt_top).ne
  have h3 : μ (Metric.closedBall 0 (2 * 1)) ≤ S.card * μ (Metric.closedBall (0 : E) 1) := by
    calc μ (Metric.closedBall 0 (2 * 1))
        ≤ μ (⋃ s ∈ S, Metric.closedBall s 1) := measure_mono hsub
      _ ≤ ∑ s ∈ S, μ (Metric.closedBall s 1) := measure_biUnion_finset_le _ _
      _ = S.card * μ (Metric.closedBall (0 : E) 1) := by simp [hm]
  rw [h2] at h3
  have h4 := (ENNReal.mul_le_mul_iff_left hpos.ne' hfin).1 (by simpa [mul_comm] using h3)
  have h5 : ((2 ^ n : ℕ) : ENNReal) ≤ (S.card : ENNReal) := by
    convert h4 using 1
    rw [← ENNReal.ofReal_natCast]
    simp
  have h6 : 2 ^ n ≤ S.card := by exact_mod_cast h5
  omega

private lemma coversWith_linfty (n : ℕ) {k : ℕ} (hk : 2 ^ n ≤ k) :
    CoversWith (Fin n → ℝ) k := by
  intro x r hr
  classical
  refine ⟨Finset.univ.image (fun b : Fin n → Bool => fun i => if b i then x i + r else x i - r),
    ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    simpa using hk
  · intro y hy
    simp only [Set.mem_iUnion, Metric.mem_closedBall, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨_, ⟨fun i => decide (x i ≤ y i), rfl⟩, ?_⟩
    rw [dist_pi_le_iff hr.le]
    intro i
    have hd : dist y x ≤ 2 * r := by simpa using hy
    have hi := (dist_pi_le_iff (by positivity : (0 : ℝ) ≤ 2 * r)).1 hd i
    rw [Real.dist_eq] at hi ⊢
    rw [abs_le] at hi ⊢
    by_cases h : x i ≤ y i
    · simp only [h, decide_true, ↓reduceIte]
      constructor <;> linarith [hi.1, hi.2]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      constructor <;> linarith [hi.1, hi.2]

private lemma coversWith_iter {X : Type} [PseudoMetricSpace X] {k : ℕ}
    (hk : CoversWith X k) (N : ℕ) :
    ∀ (x : X) (r : ℝ), 0 < r → ∃ S : Finset X, S.card ≤ k ^ N ∧
      Metric.closedBall x ((2 : ℝ) ^ N * r) ⊆ ⋃ s ∈ S, Metric.closedBall s r := by
  classical
  induction N with
  | zero =>
    intro x r _
    refine ⟨{x}, by simp, ?_⟩
    simp
  | succ N ih =>
    intro x r hr
    have hrN : 0 < (2 : ℝ) ^ N * r := by positivity
    obtain ⟨S, hS, hsubS⟩ := hk x ((2 : ℝ) ^ N * r) hrN
    choose T hTcard hTsub using fun s : X => ih s r hr
    refine ⟨S.biUnion T, ?_, ?_⟩
    · calc (S.biUnion T).card
          ≤ ∑ s ∈ S, (T s).card := Finset.card_biUnion_le
        _ ≤ ∑ _s ∈ S, k ^ N := Finset.sum_le_sum fun s _ => hTcard s
        _ = S.card * k ^ N := by simp
        _ ≤ k * k ^ N := Nat.mul_le_mul_right _ hS
        _ = k ^ (N + 1) := by rw [pow_succ']
    · intro y hy
      have hy' : y ∈ Metric.closedBall x (2 * ((2 : ℝ) ^ N * r)) := by
        simpa [pow_succ', mul_assoc] using hy
      have hyS := hsubS hy'
      simp only [Set.mem_iUnion] at hyS ⊢
      obtain ⟨s, hs, hys⟩ := hyS
      have hyT := hTsub s hys
      simp only [Set.mem_iUnion] at hyT
      obtain ⟨t, ht, hyt⟩ := hyT
      exact ⟨t, Finset.mem_biUnion.mpr ⟨s, hs, ht⟩, hyt⟩

/-! ### Part (i): Parent statement -/

private theorem part1_parent :
    ∀ (n : ℕ), 0 < n → ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E], Module.finrank ℝ E = n → ∀ (C : ℝ), 0 < C →
      CoversWith E ⌈C⌉₊ → CoversWith (Fin n → ℝ) ⌈C⌉₊ := by
  intro n _ E _ _ _ hE C _ hk
  exact coversWith_linfty n (coversWith_norm_lower E hE hk)

/-! ### Part (ii): Exact doubling constant for `ℓ^∞` and `n ≤ 2` characterization for `ℓ^1` -/

private lemma norm_withLp1_eq_sum {n : ℕ} (x : WithLp 1 (Fin n → ℝ)) :
    ‖x‖ = ∑ i : Fin n, |x.ofLp i| := by
  rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
  simp [Real.norm_eq_abs]

private lemma coversWith_l1_one : CoversWith (WithLp 1 (Fin 1 → ℝ)) (2 ^ 1) := by
  intro x r hr
  obtain ⟨S, hS, hsub⟩ := coversWith_linfty 1 (le_refl (2 ^ 1)) x.ofLp r hr
  classical
  refine ⟨S.image (WithLp.toLp 1), Finset.card_image_le.trans hS, ?_⟩
  intro y hy
  have hy' : y.ofLp ∈ Metric.closedBall x.ofLp (2 * r) := by
    rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
    intro i
    have h1 : ‖y - x‖ ≤ 2 * r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    rw [norm_withLp1_eq_sum, Fin.sum_univ_one] at h1
    fin_cases i
    simpa [Real.dist_eq] using h1
  have hmem := hsub hy'
  simp only [Set.mem_iUnion, Metric.mem_closedBall] at hmem ⊢
  obtain ⟨s, hs, hys⟩ := hmem
  refine ⟨WithLp.toLp 1 s, Finset.mem_image_of_mem _ hs, ?_⟩
  rw [dist_eq_norm, norm_withLp1_eq_sum, Fin.sum_univ_one]
  have h0 := (dist_pi_le_iff hr.le).1 hys 0
  simpa [Real.dist_eq] using h0

private lemma coversWith_l1_two : CoversWith (WithLp 1 (Fin 2 → ℝ)) (2 ^ 2) := by
  -- Isometry `(x, y) ↦ (x + y, x - y)` between `(ℝ^2, ℓ^1)` and `(ℝ^2, ℓ^∞)`.
  let φ : WithLp 1 (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun u => ![u.ofLp 0 + u.ofLp 1, u.ofLp 0 - u.ofLp 1]
  let ψ : (Fin 2 → ℝ) → WithLp 1 (Fin 2 → ℝ) :=
    fun v => WithLp.toLp 1 ![(v 0 + v 1) / 2, (v 0 - v 1) / 2]
  have hdist : ∀ u v : WithLp 1 (Fin 2 → ℝ), dist (φ u) (φ v) = dist u v := by
    intro u v
    rw [dist_eq_norm u v, norm_withLp1_eq_sum, Fin.sum_univ_two]
    simp only [WithLp.ofLp_sub, Pi.sub_apply]
    have hφ : dist (φ u) (φ v) = max |(u.ofLp 0 - v.ofLp 0) + (u.ofLp 1 - v.ofLp 1)|
        |(u.ofLp 0 - v.ofLp 0) - (u.ofLp 1 - v.ofLp 1)| := by
      apply le_antisymm
      · rw [dist_pi_le_iff (le_max_of_le_left (abs_nonneg _))]
        intro i
        fin_cases i
        · change |(u.ofLp 0 + u.ofLp 1) - (v.ofLp 0 + v.ofLp 1)| ≤ _
          have h0 : u.ofLp 0 + u.ofLp 1 - (v.ofLp 0 + v.ofLp 1) =
              (u.ofLp 0 - v.ofLp 0) + (u.ofLp 1 - v.ofLp 1) := by ring
          rw [h0]
          exact le_max_left _ _
        · change |(u.ofLp 0 - u.ofLp 1) - (v.ofLp 0 - v.ofLp 1)| ≤ _
          have h1 : u.ofLp 0 - u.ofLp 1 - (v.ofLp 0 - v.ofLp 1) =
              (u.ofLp 0 - v.ofLp 0) - (u.ofLp 1 - v.ofLp 1) := by ring
          rw [h1]
          exact le_max_right _ _
      · refine max_le ?_ ?_
        · have h0 := dist_le_pi_dist (φ u) (φ v) 0
          simp only [φ, Real.dist_eq, Matrix.cons_val_zero] at h0
          have heq : (u.ofLp 0 - v.ofLp 0) + (u.ofLp 1 - v.ofLp 1) =
              u.ofLp 0 + u.ofLp 1 - (v.ofLp 0 + v.ofLp 1) := by ring
          rw [heq]
          exact h0
        · have h1 := dist_le_pi_dist (φ u) (φ v) 1
          simp only [φ, Real.dist_eq, Matrix.cons_val_one] at h1
          have heq : (u.ofLp 0 - v.ofLp 0) - (u.ofLp 1 - v.ofLp 1) =
              u.ofLp 0 - u.ofLp 1 - (v.ofLp 0 - v.ofLp 1) := by ring
          rw [heq]
          exact h1
    rw [hφ]
    set a := u.ofLp 0 - v.ofLp 0
    set b := u.ofLp 1 - v.ofLp 1
    change max |a + b| |a - b| = |a| + |b|
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (by linarith)]
      rw [max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]
    · rw [abs_of_nonneg ha, abs_of_nonpos hb, abs_of_nonneg (by linarith : 0 ≤ a - b)]
      rw [max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]
      ring
    · rw [abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonpos (by linarith : a - b ≤ 0)]
      rw [max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]
      ring
    · rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonpos (by linarith : a + b ≤ 0)]
      rw [max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]
      ring
  have hφψ : ∀ v : Fin 2 → ℝ, φ (ψ v) = v := by
    intro v
    ext i
    fin_cases i <;> simp [φ, ψ] <;> ring
  intro x r hr
  obtain ⟨S, hS, hsub⟩ := coversWith_linfty 2 (le_refl (2 ^ 2)) (φ x) r hr
  classical
  refine ⟨S.image ψ, Finset.card_image_le.trans hS, ?_⟩
  intro y hy
  have hy' : φ y ∈ Metric.closedBall (φ x) (2 * r) := by
    rw [Metric.mem_closedBall, hdist y x]
    exact hy
  have hmem := hsub hy'
  simp only [Set.mem_iUnion, Metric.mem_closedBall] at hmem ⊢
  obtain ⟨s, hs, hys⟩ := hmem
  refine ⟨ψ s, Finset.mem_image_of_mem _ hs, ?_⟩
  rw [← hdist y (ψ s), hφψ s]
  exact hys

private lemma two_mul_lt_two_pow {n : ℕ} (hn : 3 ≤ n) : 2 * n < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 2 ≤ 2 * k := by omega
    calc 2 * (k + 1) = 2 * k + 2 := by ring
      _ < 2 ^ k + 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by ring

private lemma not_coversWith_l1_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ¬ CoversWith (WithLp 1 (Fin n → ℝ)) (2 ^ n) := by
  intro hk
  let E := WithLp 1 (Fin n → ℝ)
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  have hE : Module.finrank ℝ E = n := by
    rw [(WithLp.linearEquiv 1 ℝ (Fin n → ℝ)).finrank_eq, Module.finrank_fin_fun]
  obtain ⟨S, hScard_le, hsub⟩ := hk 0 1 one_pos
  have hm : ∀ x : E, μ (Metric.closedBall x 1) = μ (Metric.closedBall 0 1) := by
    intro x
    rw [Measure.addHaar_closedBall μ x zero_le_one, Measure.addHaar_closedBall μ 0 zero_le_one]
  have h2 : μ (Metric.closedBall (0 : E) (2 * 1)) =
      ENNReal.ofReal (2 ^ n) * μ (Metric.closedBall (0 : E) 1) := by
    rw [Measure.addHaar_closedBall μ (0 : E) (by norm_num), hE]
    norm_num
    rw [Measure.addHaar_closedBall μ (0 : E) zero_le_one]
    simp
  have hpos : 0 < μ (Metric.closedBall (0 : E) 1) := Metric.measure_closedBall_pos μ 0 one_pos
  have hfin : μ (Metric.closedBall (0 : E) 1) ≠ ⊤ := (measure_closedBall_lt_top).ne
  -- Step 1: `S.card = 2 ^ n`.
  have hScard_ge : 2 ^ n ≤ S.card := by
    have h3 : μ (Metric.closedBall (0 : E) (2 * 1)) ≤ S.card * μ (Metric.closedBall (0 : E) 1) := by
      calc μ (Metric.closedBall (0 : E) (2 * 1))
          ≤ μ (⋃ s ∈ S, Metric.closedBall s 1) := measure_mono hsub
        _ ≤ ∑ s ∈ S, μ (Metric.closedBall s 1) := measure_biUnion_finset_le _ _
        _ = S.card * μ (Metric.closedBall (0 : E) 1) := by simp [hm]
    rw [h2] at h3
    have h4 := (ENNReal.mul_le_mul_iff_left hpos.ne' hfin).1 (by simpa [mul_comm] using h3)
    have h5 : ((2 ^ n : ℕ) : ENNReal) ≤ (S.card : ENNReal) := by
      convert h4 using 1
      rw [← ENNReal.ofReal_natCast]
      simp
    exact_mod_cast h5
  have hScard : S.card = 2 ^ n := le_antisymm hScard_le hScard_ge
  -- Step 2: Every `s ∈ S` has `‖s‖ ≤ 1` (otherwise `B(s, 1) \ B(0, 2)` has positive measure).
  have hnorm_le : ∀ s ∈ S, ‖s‖ ≤ 1 := by
    intro s hs
    by_contra hgt
    push Not at hgt
    have hs_pos : 0 < ‖s‖ := by linarith
    let δ : ℝ := min ((‖s‖ - 1) / 2) (1 / 4)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_le1 : δ ≤ (‖s‖ - 1) / 2 := min_le_left _ _
    have hδ_le2 : δ ≤ 1 / 4 := min_le_right _ _
    let y : E := ((‖s‖ + 1 - δ) / ‖s‖) • s
    have hy_in : y ∈ Metric.ball s 1 := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hy_sub : y - s = ((1 - δ) / ‖s‖) • s := by
        rw [show y = ((‖s‖ + 1 - δ) / ‖s‖) • s from rfl]
        have hscalar : (‖s‖ + 1 - δ) / ‖s‖ - 1 = (1 - δ) / ‖s‖ := by
          field_simp [hs_pos.ne']
          ring
        calc ((‖s‖ + 1 - δ) / ‖s‖) • s - s
            = ((‖s‖ + 1 - δ) / ‖s‖) • s - (1 : ℝ) • s := by rw [one_smul]
          _ = ((‖s‖ + 1 - δ) / ‖s‖ - 1) • s := (sub_smul _ _ _).symm
          _ = ((1 - δ) / ‖s‖) • s := by rw [hscalar]
      rw [hy_sub, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (by linarith : (0 : ℝ) ≤ 1 - δ) hs_pos.le)]
      have hmul : (1 - δ) / ‖s‖ * ‖s‖ = 1 - δ := div_mul_cancel₀ _ hs_pos.ne'
      linarith
    have hy_out : y ∉ Metric.closedBall (0 : E) (2 * 1) := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
      have hnonneg : 0 ≤ (‖s‖ + 1 - δ) / ‖s‖ :=
        div_nonneg (by linarith) hs_pos.le
      rw [abs_of_nonneg hnonneg, div_mul_cancel₀ _ hs_pos.ne']
      linarith
    let U : Set E := Metric.ball s 1 ∩ (Metric.closedBall (0 : E) (2 * 1))ᶜ
    have hU_open : IsOpen U := Metric.isOpen_ball.inter Metric.isClosed_closedBall.isOpen_compl
    have hU_pos : 0 < μ U := hU_open.measure_pos μ ⟨y, hy_in, hy_out⟩
    have hU_sub : U ⊆ Metric.closedBall s 1 := fun z hz => Metric.ball_subset_closedBall hz.1
    have hdisj_U : Disjoint (Metric.closedBall s 1 ∩ Metric.closedBall (0 : E) (2 * 1)) U := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      exact hz2.2 hz1.2
    have hstrict : μ (Metric.closedBall s 1 ∩ Metric.closedBall (0 : E) (2 * 1)) <
        μ (Metric.closedBall s 1) := by
      have hle : μ (Metric.closedBall s 1 ∩ Metric.closedBall (0 : E) (2 * 1)) + μ U ≤
          μ (Metric.closedBall s 1) := by
        rw [← measure_union hdisj_U hU_open.measurableSet]
        exact measure_mono (Set.union_subset Set.inter_subset_left hU_sub)
      have hlt : μ (Metric.closedBall s 1 ∩ Metric.closedBall (0 : E) (2 * 1)) <
          μ (Metric.closedBall s 1 ∩ Metric.closedBall (0 : E) (2 * 1)) + μ U := by
        have hfin_int : μ (Metric.closedBall s 1 ∩ Metric.closedBall (0 : E) (2 * 1)) ≠ ⊤ :=
          ne_top_of_le_ne_top (by rw [hm s]; exact hfin) (measure_mono Set.inter_subset_left)
        exact ENNReal.lt_add_right hfin_int hU_pos.ne'
      exact lt_of_lt_of_le hlt hle
    have hcov_inter : Metric.closedBall (0 : E) (2 * 1) ⊆
        ⋃ t ∈ S, (Metric.closedBall t 1 ∩ Metric.closedBall (0 : E) (2 * 1)) := by
      intro z hz
      have hzS := hsub hz
      simp only [Set.mem_iUnion] at hzS ⊢
      obtain ⟨t, ht, hzt⟩ := hzS
      exact ⟨t, ht, hzt, hz⟩
    have hsum_lt : ∑ t ∈ S, μ (Metric.closedBall t 1 ∩ Metric.closedBall (0 : E) (2 * 1)) <
        ∑ t ∈ S, μ (Metric.closedBall t 1) := by
      classical
      rw [← Finset.add_sum_erase _ _ hs, ← Finset.add_sum_erase _ _ hs]
      have hrest : ∑ t ∈ S.erase s, μ (Metric.closedBall t 1 ∩ Metric.closedBall (0 : E) (2 * 1)) ≤
          ∑ t ∈ S.erase s, μ (Metric.closedBall t 1) :=
        Finset.sum_le_sum fun t _ => measure_mono Set.inter_subset_left
      have hrest_fin : ∑ t ∈ S.erase s, μ (Metric.closedBall t 1) ≠ ⊤ := by
        simp only [hm, Finset.sum_const, nsmul_eq_mul]
        exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin
      exact ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top hrest_fin hrest) hstrict hrest
    have hlt_total : μ (Metric.closedBall (0 : E) (2 * 1)) <
        μ (Metric.closedBall (0 : E) (2 * 1)) := by
      calc μ (Metric.closedBall (0 : E) (2 * 1))
          ≤ μ (⋃ t ∈ S, (Metric.closedBall t 1 ∩ Metric.closedBall (0 : E) (2 * 1))) :=
            measure_mono hcov_inter
        _ ≤ ∑ t ∈ S, μ (Metric.closedBall t 1 ∩ Metric.closedBall (0 : E) (2 * 1)) :=
            measure_biUnion_finset_le _ _
        _ < ∑ t ∈ S, μ (Metric.closedBall t 1) := hsum_lt
        _ = (S.card : ENNReal) * μ (Metric.closedBall (0 : E) 1) := by simp [hm]
        _ = μ (Metric.closedBall (0 : E) (2 * 1)) := by
            rw [h2, hScard, ← ENNReal.ofReal_natCast]
            simp
    exact lt_irrefl _ hlt_total
  -- Step 3: Distinct `s₁, s₂ ∈ S` satisfy `2 ≤ ‖s₁ - s₂‖` (otherwise overlap has positive measure).
  have hdist_ge : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → 2 ≤ ‖s₁ - s₂‖ := by
    intro s₁ hs₁ s₂ hs₂ hne
    by_contra hlt
    push Not at hlt
    let m : E := (1 / 2 : ℝ) • (s₁ + s₂)
    have hm1 : m ∈ Metric.ball s₁ 1 := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsubm : m - s₁ = (1 / 2 : ℝ) • (s₂ - s₁) := by
        simp only [m, smul_add, smul_sub]
        module
      rw [hsubm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        norm_sub_rev]
      linarith
    have hm2 : m ∈ Metric.ball s₂ 1 := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsubm : m - s₂ = (1 / 2 : ℝ) • (s₁ - s₂) := by
        simp only [m, smul_add, smul_sub]
        module
      rw [hsubm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith
    let V : Set E := Metric.ball s₁ 1 ∩ Metric.ball s₂ 1
    have hV_open : IsOpen V := Metric.isOpen_ball.inter Metric.isOpen_ball
    have hV_pos : 0 < μ V := hV_open.measure_pos μ ⟨m, hm1, hm2⟩
    have hV_sub : V ⊆ Metric.closedBall s₁ 1 ∩ Metric.closedBall s₂ 1 :=
      fun z hz => ⟨Metric.ball_subset_closedBall hz.1, Metric.ball_subset_closedBall hz.2⟩
    have hinter_pos : 0 < μ (Metric.closedBall s₁ 1 ∩ Metric.closedBall s₂ 1) :=
      lt_of_lt_of_le hV_pos (measure_mono hV_sub)
    have hunion_lt : μ (Metric.closedBall s₁ 1 ∪ Metric.closedBall s₂ 1) <
        μ (Metric.closedBall s₁ 1) + μ (Metric.closedBall s₂ 1) := by
      have heq := measure_union_add_inter (μ := μ) (Metric.closedBall s₁ 1)
        (Metric.isClosed_closedBall.measurableSet : MeasurableSet (Metric.closedBall s₂ 1))
      have hfin_u : μ (Metric.closedBall s₁ 1 ∪ Metric.closedBall s₂ 1) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨by rw [hm s₁]; exact hfin, by rw [hm s₂]; exact hfin⟩)
          (measure_union_le _ _)
      rw [← heq]
      exact ENNReal.lt_add_right hfin_u hinter_pos.ne'
    classical
    let S' : Finset E := (S.erase s₁).erase s₂
    have hs₂_mem : s₂ ∈ S.erase s₁ := Finset.mem_erase.mpr ⟨hne.symm, hs₂⟩
    have hcov_split : ⋃ t ∈ S, Metric.closedBall t 1 =
        (Metric.closedBall s₁ 1 ∪ Metric.closedBall s₂ 1) ∪ ⋃ t ∈ S', Metric.closedBall t 1 := by
      ext z
      simp only [Set.mem_union, Set.mem_iUnion, S', Finset.mem_erase]
      constructor
      · rintro ⟨t, ht, hzt⟩
        by_cases h1 : t = s₁
        · exact Or.inl (Or.inl (h1 ▸ hzt))
        · by_cases h2 : t = s₂
          · exact Or.inl (Or.inr (h2 ▸ hzt))
          · exact Or.inr ⟨t, ⟨h2, h1, ht⟩, hzt⟩
      · rintro ((hz1 | hz2) | ⟨t, ⟨_, _, ht⟩, hzt⟩)
        · exact ⟨s₁, hs₁, hz1⟩
        · exact ⟨s₂, hs₂, hz2⟩
        · exact ⟨t, ht, hzt⟩
    have hsum_eq : (μ (Metric.closedBall s₁ 1) + μ (Metric.closedBall s₂ 1)) +
        ∑ t ∈ S', μ (Metric.closedBall t 1) = ∑ t ∈ S, μ (Metric.closedBall t 1) := by
      rw [← Finset.add_sum_erase _ _ hs₁, ← Finset.add_sum_erase _ _ hs₂_mem, add_assoc]
    have hrest_fin : ∑ t ∈ S', μ (Metric.closedBall t 1) ≠ ⊤ := by
      simp only [hm, Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin
    have hlt_total : μ (Metric.closedBall (0 : E) (2 * 1)) <
        μ (Metric.closedBall (0 : E) (2 * 1)) := by
      calc μ (Metric.closedBall (0 : E) (2 * 1))
          ≤ μ (⋃ t ∈ S, Metric.closedBall t 1) := measure_mono hsub
        _ = μ ((Metric.closedBall s₁ 1 ∪ Metric.closedBall s₂ 1) ∪
              ⋃ t ∈ S', Metric.closedBall t 1) := by rw [hcov_split]
        _ ≤ μ (Metric.closedBall s₁ 1 ∪ Metric.closedBall s₂ 1) +
              μ (⋃ t ∈ S', Metric.closedBall t 1) := measure_union_le _ _
        _ ≤ μ (Metric.closedBall s₁ 1 ∪ Metric.closedBall s₂ 1) +
              ∑ t ∈ S', μ (Metric.closedBall t 1) := by
            gcongr
            exact measure_biUnion_finset_le _ _
        _ < (μ (Metric.closedBall s₁ 1) + μ (Metric.closedBall s₂ 1)) +
              ∑ t ∈ S', μ (Metric.closedBall t 1) :=
            ENNReal.add_lt_add_of_lt_of_le hrest_fin hunion_lt le_rfl
        _ = ∑ t ∈ S, μ (Metric.closedBall t 1) := hsum_eq
        _ = (S.card : ENNReal) * μ (Metric.closedBall (0 : E) 1) := by simp [hm]
        _ = μ (Metric.closedBall (0 : E) (2 * 1)) := by
            rw [h2, hScard, ← ENNReal.ofReal_natCast]
            simp
    exact lt_irrefl _ hlt_total
  -- Step 4: Every `s ∈ S` has `‖s‖ = 1` and distinct `s₁, s₂ ∈ S` satisfy `s₁ i * s₂ i ≤ 0`.
  have hcard_ge2 : 2 ≤ S.card := by
    rw [hScard]
    have := two_mul_lt_two_pow hn
    omega
  have hnorm_eq : ∀ s ∈ S, ‖s‖ = 1 := by
    intro s hs
    have hother : ∃ s' ∈ S, s' ≠ s := by
      have hpos_erase : 0 < (S.erase s).card := by
        rw [Finset.card_erase_of_mem hs]
        omega
      obtain ⟨s', hs'⟩ := Finset.card_pos.mp hpos_erase
      exact ⟨s', Finset.mem_of_mem_erase hs', (Finset.mem_erase.mp hs').1⟩
    obtain ⟨s', hs', hne⟩ := hother
    have h2le : 2 ≤ ‖s - s'‖ := hdist_ge s hs s' hs' hne.symm
    have htri : ‖s - s'‖ ≤ ‖s‖ + ‖s'‖ := norm_sub_le s s'
    linarith [hnorm_le s hs, hnorm_le s' hs']
  have hmul_nonpos : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → ∀ i : Fin n, s₁.ofLp i * s₂.ofLp i ≤ 0 := by
    intro s₁ hs₁ s₂ hs₂ hne i
    have h2le : 2 ≤ ‖s₁ - s₂‖ := hdist_ge s₁ hs₁ s₂ hs₂ hne
    have htri : ‖s₁ - s₂‖ ≤ ‖s₁‖ + ‖s₂‖ := norm_sub_le s₁ s₂
    have heq_norm : ‖s₁ - s₂‖ = ‖s₁‖ + ‖s₂‖ := by
      linarith [hnorm_eq s₁ hs₁, hnorm_eq s₂ hs₂]
    rw [norm_withLp1_eq_sum, norm_withLp1_eq_sum, norm_withLp1_eq_sum, ← Finset.sum_add_distrib]
      at heq_norm
    simp only [WithLp.ofLp_sub, Pi.sub_apply] at heq_norm
    have hsum_zero : ∑ j : Fin n, ((|s₁.ofLp j| + |s₂.ofLp j|) - |s₁.ofLp j - s₂.ofLp j|) = 0 := by
      rw [Finset.sum_sub_distrib, ← heq_norm, sub_self]
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ (|s₁.ofLp j| + |s₂.ofLp j|) - |s₁.ofLp j - s₂.ofLp j| := by
      intro j _
      have := abs_sub (s₁.ofLp j) (s₂.ofLp j)
      linarith
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero i (Finset.mem_univ i)
    have habs_eq : |s₁.ofLp i - s₂.ofLp i| = |s₁.ofLp i| + |s₂.ofLp i| := by linarith
    by_contra hpos_prod
    push Not at hpos_prod
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hpos_prod.ne') with h1neg | h1pos
    · have h2neg : s₂.ofLp i < 0 := by nlinarith
      rw [abs_of_neg h1neg, abs_of_neg h2neg] at habs_eq
      rcases le_total (s₁.ofLp i) (s₂.ofLp i) with hle | hle
      · rw [abs_of_nonpos (by linarith)] at habs_eq; linarith
      · rw [abs_of_nonneg (by linarith)] at habs_eq; linarith
    · have h2pos : 0 < s₂.ofLp i := by nlinarith
      rw [abs_of_pos h1pos, abs_of_pos h2pos] at habs_eq
      rcases le_total (s₁.ofLp i) (s₂.ofLp i) with hle | hle
      · rw [abs_of_nonpos (by linarith)] at habs_eq; linarith
      · rw [abs_of_nonneg (by linarith)] at habs_eq; linarith
  -- Step 5: Pigeonhole `S ↪ Fin n × Bool` gives `2 ^ n = S.card ≤ 2 * n`, contradicting `3 ≤ n`.
  have hex_nz : ∀ s : ↥S, ∃ i : Fin n, s.1.ofLp i ≠ 0 := by
    intro s
    by_contra hall
    push Not at hall
    have h0 : ‖s.1‖ = 0 := by
      rw [norm_withLp1_eq_sum]
      exact Finset.sum_eq_zero fun i _ => by simp [hall i]
    linarith [hnorm_eq s.1 s.2]
  classical
  let f : ↥S → Fin n × Bool := fun s =>
    let i := Classical.choose (hex_nz s)
    (i, decide (0 < s.1.ofLp i))
  have hf_inj : Function.Injective f := by
    intro s₁ s₂ hfeq
    by_contra hne
    have hne' : s₁.1 ≠ s₂.1 := fun h => hne (Subtype.ext h)
    have hi_eq : Classical.choose (hex_nz s₁) = Classical.choose (hex_nz s₂) :=
      congrArg Prod.fst hfeq
    have hb_eq : decide (0 < s₁.1.ofLp (Classical.choose (hex_nz s₁))) =
        decide (0 < s₂.1.ofLp (Classical.choose (hex_nz s₂))) :=
      congrArg Prod.snd hfeq
    set i := Classical.choose (hex_nz s₁)
    have hnz1 : s₁.1.ofLp i ≠ 0 := Classical.choose_spec (hex_nz s₁)
    have hnz2 : s₂.1.ofLp i ≠ 0 := hi_eq ▸ Classical.choose_spec (hex_nz s₂)
    rw [← hi_eq] at hb_eq
    have hprod := hmul_nonpos s₁.1 s₁.2 s₂.1 s₂.2 hne' i
    by_cases hpos1 : 0 < s₁.1.ofLp i
    · have hpos2 : 0 < s₂.1.ofLp i := by
        have : decide (0 < s₂.1.ofLp i) = true := by rw [← hb_eq, decide_eq_true hpos1]
        exact of_decide_eq_true this
      nlinarith
    · have hneg1 : s₁.1.ofLp i < 0 := lt_of_le_of_ne (not_lt.mp hpos1) hnz1
      have hnotpos2 : ¬ 0 < s₂.1.ofLp i := by
        have : decide (0 < s₂.1.ofLp i) = false := by rw [← hb_eq, decide_eq_false hpos1]
        exact of_decide_eq_false this
      have hneg2 : s₂.1.ofLp i < 0 := lt_of_le_of_ne (not_lt.mp hnotpos2) hnz2
      nlinarith
  have hcard_le : Fintype.card ↥S ≤ Fintype.card (Fin n × Bool) :=
    Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hScard]
    at hcard_le
  have hlt := two_mul_lt_two_pow hn
  omega

private theorem part2_linfty_and_l1 :
    ∀ (n : ℕ), 0 < n →
      (∀ k : ℕ, CoversWith (Fin n → ℝ) k ↔ 2 ^ n ≤ k) ∧
      (CoversWith (WithLp 1 (Fin n → ℝ)) (2 ^ n) ↔ n ≤ 2) := by
  intro n hn
  refine ⟨fun k => ⟨fun hk => coversWith_norm_lower (Fin n → ℝ) (Module.finrank_fin_fun ℝ) hk,
      coversWith_linfty n⟩, ?_⟩
  constructor
  · intro hk
    by_contra hgt
    push Not at hgt
    exact not_coversWith_l1_of_three_le hgt hk
  · intro hle
    have hcases : n = 1 ∨ n = 2 := by omega
    rcases hcases with rfl | rfl
    · exact coversWith_l1_one
    · exact coversWith_l1_two

/-! ### Part (iii): Bi-Lipschitz equivalent metrics on `ℝ^n` cannot beat `2^n` -/

private theorem part3_bilipschitz :
    ∀ (n : ℕ), 0 < n →
      ∀ (m : MetricSpace (Fin n → ℝ)),
        (∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          ∀ x y : Fin n → ℝ,
            c * dist x y ≤ @dist _ m.toDist x y ∧
            @dist _ m.toDist x y ≤ C * dist x y) →
        ∀ k : ℕ, @CoversWith (Fin n → ℝ) m.toPseudoMetricSpace k → 2 ^ n ≤ k := by
  intro n _ m ⟨c, C, hc, hC, hlip⟩ k hk
  let μ : Measure (Fin n → ℝ) := Measure.addHaar
  have hpos : 0 < μ (Metric.ball (0 : Fin n → ℝ) 1) :=
    Metric.measure_ball_pos μ 0 one_pos
  have hfin : μ (Metric.ball (0 : Fin n → ℝ) 1) ≠ ⊤ := (measure_ball_lt_top).ne
  have hbound : ∀ N : ℕ, ((2 ^ n : ℝ)) ^ N ≤ (k : ℝ) ^ N * (C / c) ^ n := by
    intro N
    obtain ⟨S, hS, hsub⟩ :=
      @coversWith_iter (Fin n → ℝ) m.toPseudoMetricSpace k hk N 0 1 one_pos
    have hleft : Metric.closedBall (0 : Fin n → ℝ) ((2 : ℝ) ^ N / C) ⊆
        @Metric.closedBall _ m.toPseudoMetricSpace 0 ((2 : ℝ) ^ N * 1) := by
      intro y hy
      rw [Metric.mem_closedBall] at hy
      show @dist _ m.toDist y 0 ≤ (2 : ℝ) ^ N * 1
      have hle := (hlip y 0).2
      have hmul : C * dist y 0 ≤ (2 : ℝ) ^ N := by
        have := mul_le_mul_of_nonneg_left hy hC.le
        rwa [mul_div_cancel₀ _ hC.ne'] at this
      linarith
    have hright : ∀ s : Fin n → ℝ,
        @Metric.closedBall _ m.toPseudoMetricSpace s 1 ⊆ Metric.closedBall s (1 / c) := by
      intro s y hy
      rw [Metric.mem_closedBall]
      have hy' : @dist _ m.toDist y s ≤ 1 := hy
      have hle := (hlip y s).1
      have : c * dist y s ≤ 1 := le_trans hle hy'
      exact (le_div_iff₀' hc).mpr this
    have hcov_inf : Metric.closedBall (0 : Fin n → ℝ) ((2 : ℝ) ^ N / C) ⊆
        ⋃ s ∈ S, Metric.closedBall s (1 / c) := by
      intro y hy
      have hym := hsub (hleft hy)
      simp only [Set.mem_iUnion] at hym ⊢
      obtain ⟨s, hs, hys⟩ := hym
      exact ⟨s, hs, hright s hys⟩
    have hμ_left : μ (Metric.closedBall (0 : Fin n → ℝ) ((2 : ℝ) ^ N / C)) =
        ENNReal.ofReal (((2 : ℝ) ^ N / C) ^ n) * μ (Metric.ball (0 : Fin n → ℝ) 1) := by
      rw [Measure.addHaar_closedBall μ 0 (by positivity), Module.finrank_fin_fun]
    have hμ_right : ∀ s : Fin n → ℝ, μ (Metric.closedBall s (1 / c)) =
        ENNReal.ofReal ((1 / c) ^ n) * μ (Metric.ball (0 : Fin n → ℝ) 1) := by
      intro s
      rw [Measure.addHaar_closedBall μ s (by positivity), Module.finrank_fin_fun]
    have hmeas : ENNReal.ofReal (((2 : ℝ) ^ N / C) ^ n) * μ (Metric.ball (0 : Fin n → ℝ) 1) ≤
        ((k ^ N : ℕ) : ENNReal) * ENNReal.ofReal ((1 / c) ^ n) *
          μ (Metric.ball (0 : Fin n → ℝ) 1) := by
      calc ENNReal.ofReal (((2 : ℝ) ^ N / C) ^ n) * μ (Metric.ball (0 : Fin n → ℝ) 1)
          = μ (Metric.closedBall (0 : Fin n → ℝ) ((2 : ℝ) ^ N / C)) := hμ_left.symm
        _ ≤ μ (⋃ s ∈ S, Metric.closedBall s (1 / c)) := measure_mono hcov_inf
        _ ≤ ∑ s ∈ S, μ (Metric.closedBall s (1 / c)) := measure_biUnion_finset_le _ _
        _ = (S.card : ENNReal) * (ENNReal.ofReal ((1 / c) ^ n) *
              μ (Metric.ball (0 : Fin n → ℝ) 1)) := by
            simp_rw [hμ_right]
            simp
        _ = (S.card : ENNReal) * ENNReal.ofReal ((1 / c) ^ n) *
              μ (Metric.ball (0 : Fin n → ℝ) 1) := by rw [mul_assoc]
        _ ≤ ((k ^ N : ℕ) : ENNReal) * ENNReal.ofReal ((1 / c) ^ n) *
              μ (Metric.ball (0 : Fin n → ℝ) 1) := by
            gcongr
    have hcancel : ENNReal.ofReal (((2 : ℝ) ^ N / C) ^ n) ≤
        ((k ^ N : ℕ) : ENNReal) * ENNReal.ofReal ((1 / c) ^ n) :=
      (ENNReal.mul_le_mul_iff_left hpos.ne' hfin).mp
        (by rw [mul_comm, mul_comm (μ _)]; exact hmeas)
    have hreal : ((2 : ℝ) ^ N / C) ^ n ≤ (k : ℝ) ^ N * (1 / c) ^ n := by
      have hcast : ((k ^ N : ℕ) : ENNReal) * ENNReal.ofReal ((1 / c) ^ n) =
          ENNReal.ofReal ((k : ℝ) ^ N * (1 / c) ^ n) := by
        rw [← ENNReal.ofReal_natCast, Nat.cast_pow, ← ENNReal.ofReal_mul (by positivity)]
      rw [hcast] at hcancel
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcancel
    have hCpos : 0 < C ^ n := by positivity
    have hmul := mul_le_mul_of_nonneg_right hreal hCpos.le
    have hlhs : ((2 : ℝ) ^ N / C) ^ n * C ^ n = ((2 ^ n : ℝ)) ^ N := by
      rw [div_pow, div_mul_cancel₀ _ hCpos.ne', ← pow_mul, mul_comm N n, pow_mul]
    have hrhs : (k : ℝ) ^ N * (1 / c) ^ n * C ^ n = (k : ℝ) ^ N * (C / c) ^ n := by
      rw [mul_assoc, ← mul_pow, one_div_mul_eq_div]
    rw [hlhs, hrhs] at hmul
    exact hmul
  by_contra hlt
  push Not at hlt
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have h1 := hbound 1
    simp only [Nat.cast_zero, pow_one, zero_mul] at h1
    have h2 : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    linarith
  · have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hratio : (1 : ℝ) < (2 ^ n : ℝ) / (k : ℝ) := by
      rw [one_lt_div hk_real]
      exact_mod_cast hlt
    have htend : Tendsto (fun N : ℕ => ((2 ^ n : ℝ) / (k : ℝ)) ^ N) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hratio
    obtain ⟨N, hN⟩ := (tendsto_atTop.mp htend ((C / c) ^ n + 1)).exists
    have hle : ((2 ^ n : ℝ) / (k : ℝ)) ^ N ≤ (C / c) ^ n := by
      rw [div_pow, div_le_iff₀ (by positivity), mul_comm]
      exact hbound N
    linarith

/-! ### Part (iv): Unconditional `2 ≤ k` and Hausdorff dimension bound for any metric on `ℝ^n` -/

private theorem general_metric_dimH {X : Type} [MetricSpace X] [Nontrivial X] {k : ℕ}
    (hk : CoversWith X k) :
    2 ≤ k ∧ dimH (Set.univ : Set X) ≤ ENNReal.ofReal (Real.logb 2 k) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hk2 : 2 ≤ k := by
    let d : ℝ := dist x y
    have hd : 0 < d := dist_pos.mpr hxy
    obtain ⟨S, hS, hsub⟩ := coversWith_iter hk 2 x (d / 3) (by positivity)
    by_contra hlt
    push Not at hlt
    have hScard : S.card ≤ 1 := by
      have : k ^ 2 ≤ 1 := by
        interval_cases k <;> norm_num
      omega
    have hx_mem : x ∈ Metric.closedBall x ((2 : ℝ) ^ 2 * (d / 3)) := by
      rw [Metric.mem_closedBall, dist_self]
      positivity
    have hy_mem : y ∈ Metric.closedBall x ((2 : ℝ) ^ 2 * (d / 3)) := by
      rw [Metric.mem_closedBall, dist_comm]
      change d ≤ (2 : ℝ) ^ 2 * (d / 3)
      linarith
    have hxS := hsub hx_mem
    have hyS := hsub hy_mem
    simp only [Set.mem_iUnion, Metric.mem_closedBall] at hxS hyS
    obtain ⟨s₁, hs₁, hxs₁⟩ := hxS
    obtain ⟨s₂, hs₂, hys₂⟩ := hyS
    have hs_eq : s₁ = s₂ := Finset.card_le_one.mp hScard s₁ hs₁ s₂ hs₂
    subst hs_eq
    have htri : d ≤ dist x s₁ + dist s₁ y := dist_triangle x s₁ y
    rw [dist_comm s₁ y] at htri
    linarith
  refine ⟨hk2, ?_⟩
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  have huniv : (Set.univ : Set X) =
      ⋃ M : ℕ, Metric.closedBall x ((M : ℝ) + 1) := by
    ext z
    simp only [Set.mem_univ, Set.mem_iUnion, Metric.mem_closedBall, true_iff]
    refine ⟨⌈dist z x⌉₊, ?_⟩
    linarith [Nat.le_ceil (dist z x)]
  rw [huniv, dimH_iUnion]
  refine iSup_le fun M => ?_
  let R : ℝ := (M : ℝ) + 1
  have hR : 0 < R := by positivity
  refine dimH_le fun d' hd' => ?_
  by_contra hlt
  push Not at hlt
  have hlog_nonneg : 0 ≤ Real.logb 2 (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    exact Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hk1
  have hd'_gt : Real.logb 2 (k : ℝ) < (d' : ℝ) := by
    by_contra hle
    push Not at hle
    have hle' : (d' : ENNReal) ≤ ENNReal.ofReal (Real.logb 2 (k : ℝ)) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hle
    exact not_lt_of_ge hle' hlt
  have hd'_pos : 0 < (d' : ℝ) := lt_of_le_of_lt hlog_nonneg hd'_gt
  have hk_lt_pow : (k : ℝ) < (2 : ℝ) ^ (d' : ℝ) := by
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hlog_eq : (2 : ℝ) ^ Real.logb 2 (k : ℝ) = (k : ℝ) :=
      Real.rpow_logb h2pos (by norm_num) hk_pos
    rw [← hlog_eq]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hd'_gt
  have hcov : ∀ N : ℕ, ∃ S : Finset X, S.card ≤ k ^ N ∧
      Metric.closedBall x R ⊆
        ⋃ s ∈ S, Metric.closedBall s (R / (2 : ℝ) ^ N) := by
    intro N
    obtain ⟨S, hS, hsub⟩ := coversWith_iter hk N x (R / (2 : ℝ) ^ N) (by positivity)
    refine ⟨S, hS, ?_⟩
    simpa [mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ N ≠ 0)] using hsub
  choose S hScard hSsub using hcov
  let rseq : ℕ → ENNReal := fun N => ENNReal.ofReal (2 * (R / (2 : ℝ) ^ N))
  have hr_tend : Tendsto rseq atTop (nhds 0) := by
    have h0 : Tendsto (fun N : ℕ => 2 * (R / (2 : ℝ) ^ N)) atTop (nhds 0) := by
      have hpow : Tendsto (fun N : ℕ => ((1 / 2 : ℝ) ^ N)) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hmul : Tendsto (fun N : ℕ => (2 * R) * (1 / 2 : ℝ) ^ N) atTop (nhds ((2 * R) * 0)) :=
        hpow.const_mul (2 * R)
      rw [mul_zero] at hmul
      refine hmul.congr fun N => ?_
      rw [one_div_pow]
      ring
    have hcomp : Tendsto rseq atTop (nhds (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).comp h0
    rwa [ENNReal.ofReal_zero] at hcomp
  have hediam_le : ∀ (s : X) (N : ℕ),
      Metric.ediam (Metric.closedBall s (R / (2 : ℝ) ^ N)) ≤ rseq N := by
    intro s N
    refine Metric.ediam_le_of_forall_dist_le fun a ha b hb => ?_
    have ha' : dist a s ≤ R / (2 : ℝ) ^ N := ha
    have hb' : dist b s ≤ R / (2 : ℝ) ^ N := hb
    have htri : dist a b ≤ dist a s + dist s b := dist_triangle a s b
    rw [dist_comm s b] at htri
    linarith
  have hμ_le : Measure.hausdorffMeasure (d' : ℝ) (Metric.closedBall x R) ≤
      liminf (fun N : ℕ => ∑ i : ↥(S N),
        (Metric.ediam (Metric.closedBall i.1 (R / (2 : ℝ) ^ N))) ^ (d' : ℝ)) atTop := by
    refine Measure.hausdorffMeasure_le_liminf_sum (d' : ℝ) (Metric.closedBall x R)
      rseq hr_tend (fun N (i : ↥(S N)) => Metric.closedBall i.1 (R / (2 : ℝ) ^ N)) ?_ ?_
    · exact Eventually.of_forall fun N i => hediam_le i.1 N
    · refine Eventually.of_forall fun N => ?_
      intro z hz
      have hzS := hSsub N hz
      simp only [Set.mem_iUnion] at hzS ⊢
      obtain ⟨s, hs, hzs⟩ := hzS
      exact ⟨⟨s, hs⟩, hzs⟩
  have hsum_le : ∀ N : ℕ,
      (∑ i : ↥(S N), (Metric.ediam (Metric.closedBall i.1 (R / (2 : ℝ) ^ N))) ^ (d' : ℝ)) ≤
        ENNReal.ofReal ((2 * R) ^ (d' : ℝ) * ((k : ℝ) / (2 : ℝ) ^ (d' : ℝ)) ^ N) := by
    intro N
    have hterm : ∀ i : ↥(S N),
        (Metric.ediam (Metric.closedBall i.1 (R / (2 : ℝ) ^ N))) ^ (d' : ℝ) ≤
          (rseq N) ^ (d' : ℝ) := fun i =>
      ENNReal.rpow_le_rpow (hediam_le i.1 N) hd'_pos.le
    calc ∑ i : ↥(S N), (Metric.ediam (Metric.closedBall i.1 (R / (2 : ℝ) ^ N))) ^ (d' : ℝ)
        ≤ ∑ _i : ↥(S N), (rseq N) ^ (d' : ℝ) := Finset.sum_le_sum fun i _ => hterm i
      _ = ((S N).card : ENNReal) * (rseq N) ^ (d' : ℝ) := by simp
      _ ≤ ((k ^ N : ℕ) : ENNReal) * (rseq N) ^ (d' : ℝ) := by
          gcongr
          exact hScard N
      _ = ENNReal.ofReal ((2 * R) ^ (d' : ℝ) * ((k : ℝ) / (2 : ℝ) ^ (d' : ℝ)) ^ N) := by
          have h2Npos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
          have hr_rpow : (rseq N) ^ (d' : ℝ) =
              ENNReal.ofReal ((2 * R) ^ (d' : ℝ) / ((2 : ℝ) ^ (d' : ℝ)) ^ N) := by
            simp only [rseq]
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hd'_pos.le]
            congr 1
            rw [show 2 * (R / (2 : ℝ) ^ N) = (2 * R) / (2 : ℝ) ^ N by ring]
            rw [Real.div_rpow (by positivity) h2Npos.le, ← Real.rpow_natCast (2 : ℝ) N,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (N : ℝ) (d' : ℝ),
              Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
          rw [hr_rpow, Nat.cast_pow, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [div_pow]
          ring
  have hgeom_tend : Tendsto
      (fun N : ℕ => ENNReal.ofReal ((2 * R) ^ (d' : ℝ) * ((k : ℝ) / (2 : ℝ) ^ (d' : ℝ)) ^ N))
      atTop (nhds 0) := by
    have hq_nonneg : 0 ≤ (k : ℝ) / (2 : ℝ) ^ (d' : ℝ) := by positivity
    have hq_lt1 : (k : ℝ) / (2 : ℝ) ^ (d' : ℝ) < 1 :=
      (div_lt_one (by positivity)).mpr hk_lt_pow
    have h0 : Tendsto (fun N : ℕ => (2 * R) ^ (d' : ℝ) * ((k : ℝ) / (2 : ℝ) ^ (d' : ℝ)) ^ N)
        atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt1).const_mul
        ((2 * R) ^ (d' : ℝ))
    have hcomp : Tendsto
        (fun N : ℕ => ENNReal.ofReal ((2 * R) ^ (d' : ℝ) * ((k : ℝ) / (2 : ℝ) ^ (d' : ℝ)) ^ N))
        atTop (nhds (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).comp h0
    rwa [ENNReal.ofReal_zero] at hcomp
  have hlim_zero : liminf (fun N : ℕ => ∑ i : ↥(S N),
      (Metric.ediam (Metric.closedBall i.1 (R / (2 : ℝ) ^ N))) ^ (d' : ℝ)) atTop ≤ 0 := by
    calc liminf (fun N : ℕ => ∑ i : ↥(S N),
            (Metric.ediam (Metric.closedBall i.1 (R / (2 : ℝ) ^ N))) ^ (d' : ℝ)) atTop
        ≤ liminf (fun N : ℕ =>
            ENNReal.ofReal ((2 * R) ^ (d' : ℝ) * ((k : ℝ) / (2 : ℝ) ^ (d' : ℝ)) ^ N)) atTop :=
          liminf_le_liminf (Eventually.of_forall hsum_le)
      _ = 0 := hgeom_tend.liminf_eq
  have hzero : Measure.hausdorffMeasure (d' : ℝ) (Metric.closedBall x R) = 0 :=
    le_antisymm (hμ_le.trans hlim_zero) (bot_le)
  rw [hd'] at hzero
  exact ENNReal.top_ne_zero hzero

private theorem part4_general_metric :
    ∀ (n : ℕ), 0 < n →
      ∀ (m : MetricSpace (Fin n → ℝ)) (k : ℕ),
        @CoversWith (Fin n → ℝ) m.toPseudoMetricSpace k →
        2 ≤ k ∧ @dimH (Fin n → ℝ) m.toEMetricSpace Set.univ ≤ ENNReal.ofReal (Real.logb 2 k) := by
  intro n hn m k hk
  have hnt : Nontrivial (Fin n → ℝ) := ⟨⟨0, fun _ => 1, fun h => by
    have h0 := congrFun h ⟨0, hn⟩
    simp at h0⟩⟩
  exact @general_metric_dimH (Fin n → ℝ) m hnt k hk

end OMA.S_mo_476803_c2.Proof

theorem OMA.solution : type_of% @OMA.S_mo_476803_c2.main :=
  ⟨OMA.S_mo_476803_c2.Proof.part1_parent,
   OMA.S_mo_476803_c2.Proof.part2_linfty_and_l1,
   OMA.S_mo_476803_c2.Proof.part3_bilipschitz,
   OMA.S_mo_476803_c2.Proof.part4_general_metric⟩
