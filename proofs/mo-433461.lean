import OMAStatements.S_mo_433461

open OMA.S_mo_433461 MeasureTheory ProbabilityTheory Set
open scoped NNReal

local instance : MeasurableSpace Path := borel Path
local instance : BorelSpace Path := ⟨rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_433461.main := by
  intro μ hprob _ T hT hall
  have hf_memLp : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    haveI : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := by
      constructor
      simp [Real.volume_Ioo]
    exact memLp_const (1 : ℝ)
  obtain ⟨g, _, hcancel⟩ := hall (fun _ => 1) hf_memLp
  have hg_zero : ∀ u : ℝ, u ∈ Ioo (0 : ℝ) (T : ℝ) → g u = 0 := by
    intro u hu
    let t : ℝ≥0 := ⟨(T : ℝ) - u, by linarith [hu.2]⟩
    have ht_lt : t < T := by
      change (T : ℝ) - u < (T : ℝ)
      linarith [hu.1]
    have ht_pos : (0 : ℝ≥0) < t := by
      change (0 : ℝ) < (T : ℝ) - u
      linarith [hu.2]
    have hd : (T - t : ℝ≥0) = ⟨u, hu.1.le⟩ := by
      ext
      rw [NNReal.coe_sub ht_lt.le]
      change (T : ℝ) - ((T : ℝ) - u) = u
      ring
    have hpay : ∀ ω : Path, payoff t T 1 (fun _ => 1) g ω = g u := by
      intro ω
      have hexit : exitBy t T 1 ω = 0 := by
        unfold exitBy
        refine le_antisymm ?_ bot_le
        refine hittingBtwn_le_of_mem le_rfl bot_le ?_
        refine ⟨by simpa using ht_pos, ?_⟩
        simp [trajectory]
      unfold payoff
      simp only [hexit]
      have hnotle : ¬ (T - t ≤ 0) := not_le.mpr (tsub_pos_of_lt ht_lt)
      simp only [hnotle, ↓reduceIte, zero_add]
      have htr : trajectory 1 ω 0 = 1 := by simp [trajectory]
      simp only [htr, ↓reduceIte, NNReal.coe_zero, sub_zero]
      have hdu : ((T - t : ℝ≥0) : ℝ) = u := by rw [hd]; rfl
      rw [hdu, Set.indicator_of_mem hu]
    have hint := (hcancel t ht_lt 1).2
    simp_rw [hpay] at hint
    rw [integral_const, probReal_univ, one_smul] at hint
    exact hint
  let A : ℕ → Set Path := fun n =>
    {ω : Path | ∀ s : ℝ≥0, s ≤ T / (n + 2) → trajectory (1 / 2) ω s ∈ Icc (1 / 4 : ℝ) (3 / 4)}
  have hunion : (⋃ n : ℕ, A n) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hcont : Continuous (trajectory (1 / 2) ω) := (trajectory (1 / 2) ω).continuous
    have h0 : trajectory (1 / 2) ω 0 ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
      simp [trajectory]
      norm_num
    have hnhds : trajectory (1 / 2) ω ⁻¹' Ioo (1 / 4 : ℝ) (3 / 4) ∈ nhds (0 : ℝ≥0) :=
      hcont.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds h0)
    rw [Metric.mem_nhds_iff] at hnhds
    obtain ⟨ε, hε, hball⟩ := hnhds
    obtain ⟨n, hn⟩ := exists_nat_gt ((T : ℝ) / ε)
    refine ⟨n, fun s hs => Ioo_subset_Icc_self ?_⟩
    apply hball
    rw [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
      abs_of_nonneg (NNReal.coe_nonneg s)]
    have hs' : (s : ℝ) ≤ (T : ℝ) / ((n : ℝ) + 2) := by exact_mod_cast hs
    have hlt : (T : ℝ) / ((n : ℝ) + 2) < ε := by
      have hn1 : (T : ℝ) / ε < (n : ℝ) + 2 := by linarith
      rw [div_lt_iff₀ hε] at hn1
      rw [div_lt_iff₀ (by positivity)]
      linarith
    exact lt_of_le_of_lt hs' hlt
  have hex_pos : ∃ n : ℕ, 0 < μ (A n) := by
    by_contra hall0
    push_neg at hall0
    have h0 : μ (⋃ n : ℕ, A n) = 0 :=
      measure_iUnion_null fun n => le_antisymm (hall0 n) bot_le
    rw [hunion, measure_univ] at h0
    exact one_ne_zero h0
  obtain ⟨n, hn_pos⟩ := hex_pos
  let d : ℝ≥0 := T / (n + 2)
  have hd_pos : 0 < d := div_pos hT (by positivity)
  have hd_lt : d < T := by
    change (T : ℝ) / ((n : ℝ) + 2) < (T : ℝ)
    have hT' : (0 : ℝ) < (T : ℝ) := hT
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  let t : ℝ≥0 := T - d
  have ht_lt : t < T := tsub_lt_self hT hd_pos
  have hTd : T - t = d := tsub_tsub_cancel_of_le hd_lt.le
  have hpay_nonneg : ∀ ω : Path, 0 ≤ payoff t T (1 / 2) (fun _ => 1) g ω := by
    intro ω
    unfold payoff
    dsimp only
    have h2 : (if trajectory (1 / 2) ω (exitBy t T (1 / 2) ω) = 1 then
        (Ioo (0 : ℝ) (T : ℝ)).indicator g (((T - t : ℝ≥0) : ℝ) - ((exitBy t T (1 / 2) ω : ℝ≥0) : ℝ))
        else 0) = 0 := by
      split_ifs with h1
      · by_cases hmem : ((T - t : ℝ≥0) : ℝ) - ((exitBy t T (1 / 2) ω : ℝ≥0) : ℝ) ∈ Ioo (0 : ℝ) (T : ℝ)
        · rw [Set.indicator_of_mem hmem, hg_zero _ hmem]
        · rw [Set.indicator_of_notMem hmem]
      · rfl
    rw [h2, add_zero]
    split_ifs
    · by_cases hmem : trajectory (1 / 2) ω (T - t) ∈ Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem hmem]; norm_num
      · rw [Set.indicator_of_notMem hmem]
    · rfl
  have hpay_one : ∀ ω ∈ A n, payoff t T (1 / 2) (fun _ => 1) g ω = 1 := by
    intro ω hω
    unfold payoff
    dsimp only
    have h2 : (if trajectory (1 / 2) ω (exitBy t T (1 / 2) ω) = 1 then
        (Ioo (0 : ℝ) (T : ℝ)).indicator g (((T - t : ℝ≥0) : ℝ) - ((exitBy t T (1 / 2) ω : ℝ≥0) : ℝ))
        else 0) = 0 := by
      split_ifs with h1
      · by_cases hmem : ((T - t : ℝ≥0) : ℝ) - ((exitBy t T (1 / 2) ω : ℝ≥0) : ℝ) ∈ Ioo (0 : ℝ) (T : ℝ)
        · rw [Set.indicator_of_mem hmem, hg_zero _ hmem]
        · rw [Set.indicator_of_notMem hmem]
      · rfl
    rw [h2, add_zero, hTd]
    have hsub : ∀ s : ℝ≥0, s ≤ d → trajectory (1 / 2) ω s ∈ Ioo (0 : ℝ) 1 := by
      intro s hs
      have hmem := hω s hs
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hexit : exitBy t T (1 / 2) ω = d := by
      unfold exitBy
      rw [hTd]
      refine hittingBtwn_eq_end_iff.mpr fun ⟨s, hs, _, hnot⟩ =>
        False.elim (hnot (hsub s hs.2))
    rw [hexit, if_pos le_rfl, Set.indicator_of_mem (hsub d le_rfl)]
  have hA_meas : MeasurableSet (A n) := by
    have hclosed : IsClosed (A n) := by
      have heq : A n = ⋂ (s : ℝ≥0) (_ : s ≤ d),
          {ω : Path | trajectory (1 / 2) ω s ∈ Icc (1 / 4 : ℝ) (3 / 4)} := by
        ext ω
        simp [A, d]
      rw [heq]
      refine isClosed_iInter fun s => isClosed_iInter fun _ => ?_
      have hcont : Continuous (fun ω : Path => trajectory (1 / 2) ω s) := by
        have heval : (fun ω : Path => trajectory (1 / 2) ω s) =
            fun ω => (1 / 2 : ℝ) - ω 0 + ω s := by
          ext ω; simp [trajectory]
        rw [heval]
        exact (continuous_const.sub (continuous_eval_const 0)).add
          (continuous_eval_const s)
      exact isClosed_Icc.preimage hcont
    exact hclosed.measurableSet
  have hint := hcancel t ht_lt (1 / 2)
  have hpos : 0 < ∫ ω, payoff t T (1 / 2) (fun _ => 1) g ω ∂μ := by
    calc
      0 < (μ (A n)).toReal := ENNReal.toReal_pos hn_pos.ne' (measure_ne_top μ _)
      _ = ∫ _ in A n, (1 : ℝ) ∂μ := by simp [Measure.real]
      _ = ∫ ω in A n, payoff t T (1 / 2) (fun _ => 1) g ω ∂μ :=
            setIntegral_congr_fun hA_meas fun ω hω => (hpay_one ω hω).symm
      _ ≤ ∫ ω, payoff t T (1 / 2) (fun _ => 1) g ω ∂μ :=
            setIntegral_le_integral hint.1 (Filter.Eventually.of_forall hpay_nonneg)
  linarith [hint.2]
