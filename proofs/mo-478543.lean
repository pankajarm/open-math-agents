import OMAStatements.S_mo_478543

open OMA.S_mo_478543 MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478543.main) := by
  intro hmain
  have hdirac_supp : ∀ a : ℝ, (Measure.dirac a).support = {a} := by
    intro a
    ext x
    simp only [Measure.mem_support_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_contra hne
      apply hx
      rw [Filter.eventually_smallSets]
      refine ⟨{a}ᶜ, isOpen_compl_singleton.mem_nhds hne, fun s hs => ?_⟩
      have h0 : Measure.dirac a s ≤ Measure.dirac a ({a}ᶜ) := measure_mono hs
      rw [Measure.dirac_apply' _ (measurableSet_singleton a).compl] at h0
      simp at h0
      simp [h0]
    · rintro rfl h
      rw [Filter.eventually_smallSets] at h
      obtain ⟨t, ht, hst⟩ := h
      have h1 := hst t Subset.rfl
      have hpos : 0 < Measure.dirac x t := by
        rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds ht)]
        norm_num
      exact h1 hpos
  have hred_supp : (Measure.dirac (0 : ℝ)).support = Icc 0 0 := by
    rw [Icc_self]; exact hdirac_supp 0
  have hblue_supp : (Measure.dirac (1 : ℝ)).support = Icc 1 1 := by
    rw [Icc_self]; exact hdirac_supp 1
  have hdisj : Disjoint (Icc (0 : ℝ) 0) (Icc 1 1) := by
    rw [Icc_self, Icc_self]
    simp
  let matching : ∀ n, Sample n → Equiv.Perm (Fin (n + 1)) := fun _ _ => 1
  have hmeas : ∀ n i, Measurable fun s => matching n s i := fun _ _ => measurable_const
  have hlaw : ∀ n, sampleLaw n (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) =
      Measure.dirac (fun _ : Fin (n + 1) => ((0 : ℝ), (1 : ℝ))) := by
    intro n
    unfold sampleLaw
    rw [Measure.dirac_prod_dirac]
    apply Measure.pi_eq
    intro s hs
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
    by_cases h : ∀ i : Fin (n + 1), ((0 : ℝ), (1 : ℝ)) ∈ s i
    · have hmem : (fun _ : Fin (n + 1) => ((0 : ℝ), (1 : ℝ))) ∈ Set.univ.pi s := fun i _ => h i
      simp [Set.indicator_of_mem hmem, Measure.dirac_apply' _ (hs _), h]
    · push Not at h
      obtain ⟨i0, hi0⟩ := h
      have hnotmem : (fun _ : Fin (n + 1) => ((0 : ℝ), (1 : ℝ))) ∉ Set.univ.pi s :=
        fun hm => hi0 (hm i0 trivial)
      rw [Set.indicator_of_notMem hnotmem]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i0)
      rw [Measure.dirac_apply' _ (hs i0), Set.indicator_of_notMem hi0]
  have hgreedy : ∀ n, ∀ᵐ s ∂sampleLaw n (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)),
      IsGreedy 2 s (matching n s) := by
    intro n
    rw [hlaw n]
    have hae : ∀ᵐ s ∂Measure.dirac (fun _ : Fin (n + 1) => ((0 : ℝ), (1 : ℝ))),
        s = fun _ : Fin (n + 1) => ((0 : ℝ), (1 : ℝ)) := by
      rw [ae_iff]
      have hne : {s : Sample n | ¬ s = fun _ => ((0 : ℝ), (1 : ℝ))} =
          ({fun _ : Fin (n + 1) => ((0 : ℝ), (1 : ℝ))} : Set (Sample n))ᶜ := rfl
      rw [hne, Measure.dirac_apply' _ (measurableSet_singleton _).compl]
      simp
    filter_upwards [hae] with s hs
    subst hs
    intro i j _
    exact le_rfl
  obtain ⟨L, hL0, hlim⟩ := hmain 2 (by norm_num) 0 0 1 1
    (Measure.dirac 0) (Measure.dirac 1) hred_supp hblue_supp hdisj matching hmeas hgreedy
  -- Compute optimalCost 2 (dirac 0) (dirac 1) = 1
  have hopt : optimalCost 2 (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) = 1 := by
    have hset : {v | ∃ π : Measure (ℝ × ℝ),
        IsCoupling (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) π ∧
        v = ∫ p, cost 2 p.1 p.2 ∂π} = {1} := by
      ext v
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨π, ⟨h1, h2⟩, rfl⟩
        have hπ_prob : IsProbabilityMeasure π := by
          constructor
          have h := congrArg (fun m : Measure ℝ => m Set.univ) h1
          simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using h
        have hfst0 : ∀ᵐ p ∂π, p.1 = 0 := by
          have h : π (Prod.fst ⁻¹' {(0 : ℝ)}ᶜ) = 0 := by
            rw [← Measure.map_apply measurable_fst (measurableSet_singleton 0).compl, h1]
            simp
          exact ae_iff.mpr (by simpa [Set.preimage] using h)
        have hsnd1 : ∀ᵐ p ∂π, p.2 = 1 := by
          have h : π (Prod.snd ⁻¹' {(1 : ℝ)}ᶜ) = 0 := by
            rw [← Measure.map_apply measurable_snd (measurableSet_singleton 1).compl, h2]
            simp
          exact ae_iff.mpr (by simpa [Set.preimage] using h)
        have hae : ∀ᵐ p ∂π, cost 2 p.1 p.2 = 1 := by
          filter_upwards [hfst0, hsnd1] with p hp1 hp2
          rw [hp1, hp2]
          unfold cost
          norm_num
        rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
      · rintro rfl
        refine ⟨Measure.dirac ((0 : ℝ), (1 : ℝ)), ⟨?_, ?_⟩, ?_⟩
        · exact Measure.map_dirac' measurable_fst _
        · exact Measure.map_dirac' measurable_snd _
        · rw [integral_dirac]
          unfold cost
          norm_num
    unfold optimalCost
    rw [hset, csInf_singleton]
  -- Evaluate the limit at ε = |L| / 2 > 0
  have hε : 0 < |L| / 2 := by positivity
  have htend := hlim (|L| / 2) hε
  have hconst : ∀ n, sampleLaw n (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ))
      {s | |L| / 2 < |(|meanCost 2 s (matching n s) - optimalCost 2 (Measure.dirac 0) (Measure.dirac 1)|) - L|} = 1 := by
    intro n
    rw [hlaw n, Measure.dirac_apply' _ (by
      have hmc : ∀ s : Sample n, meanCost 2 s (matching n s) =
          (∑ i : Fin (n + 1), |(s i).1 - (s i).2| ^ 2) / (n + 1 : ℝ) := by
        intro s
        unfold meanCost cost
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact Real.rpow_two _
      have hmeas_mc : Measurable (fun s : Sample n => meanCost 2 s (matching n s)) := by
        simp_rw [hmc]
        fun_prop
      exact measurableSet_lt measurable_const ((hmeas_mc.sub measurable_const).abs.sub measurable_const).abs)]
    have hmean : meanCost 2 (fun _ : Fin (n + 1) => ((0 : ℝ), (1 : ℝ))) (matching n (fun _ => (0, 1))) = 1 := by
      unfold meanCost cost
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
      positivity
    have hmem : (fun _ : Fin (n + 1) => ((0 : ℝ), (1 : ℝ))) ∈
        {s | |L| / 2 < |(|meanCost 2 s (matching n s) - optimalCost 2 (Measure.dirac 0) (Measure.dirac 1)|) - L|} := by
      simp only [Set.mem_setOf_eq, hmean, hopt, sub_self, abs_zero, zero_sub, abs_neg]
      linarith [abs_pos.mpr hL0]
    simp [Set.indicator_of_mem hmem]
  simp_rw [hconst] at htend
  have h10 : (1 : ℝ≥0∞) = 0 := tendsto_nhds_unique tendsto_const_nhds htend
  exact one_ne_zero h10
