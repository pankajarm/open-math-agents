import OMAStatements.S_mo_300231

open OMA.S_mo_300231 MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_300231.main := by
  classical
  haveI : IsProbabilityMeasure P := by unfold P; infer_instance
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨LinearIsometryEquiv.refl ℝ H⟩⟩
  · infer_instance
  · constructor
    intro s _
    exact MeasurableSet.of_discrete
  · constructor
    intro t
    exact le_top
  · let e₀ : H := lp.single 2 (0 : ℕ) (1 : ℝ)
    refine ⟨1, one_pos, fun _ _ => 0,
      fun t _ => t • e₀,
      fun _ x _ => if x = 0 then 0 else 1,
      fun _ _ => e₀,
      fun _ _ _ => 0, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun _ => rfl, fun _ _ => measurable_const, fun _ => continuousOn_const, ?_⟩
      intro s _ t _ _
      refine ⟨?_, ?_⟩
      · simp [P, gaussianReal_zero_var]
      · rw [show MeasurableSpace.comap (fun _ : PUnit => (0 : ℝ) - 0) inferInstance = ⊥ from
          MeasurableSpace.comap_const _]
        unfold P
        exact indep_bot_left (F s)
    · intro t _ _
      refine ⟨intervalIntegrable_const, ?_⟩
      dsimp only
      rw [zero_smul, zero_add, intervalIntegral.integral_const, sub_zero]
    · intro t _ x _
      refine ⟨intervalIntegrable_const, ?_⟩
      simp
    · rintro ⟨Z, hmod, hcont⟩
      have hZ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          Z t PUnit.unit = if t • e₀ = 0 then (0 : ℝ) else 1 := by
        intro t ht
        have h := hmod t ht
        unfold P at h
        rw [Filter.EventuallyEq, ae_dirac_iff] at h
        · exact h.symm
        · exact MeasurableSet.of_discrete
      have hZcont : ContinuousOn (fun t => Z t PUnit.unit) (Set.Icc 0 1) := by
        unfold P at hcont
        rw [ae_dirac_iff] at hcont
        · exact hcont
        · exact MeasurableSet.of_discrete
      have he0 : e₀ ≠ 0 := by
        intro h0
        have := congr_arg (fun v : H => v 0) h0
        simp [e₀, lp.single_apply] at this
      have hZval : ∀ t ∈ Set.Icc (0 : ℝ) 1, Z t PUnit.unit = if t = 0 then 0 else 1 := by
        intro t ht
        rw [hZ t ht]
        by_cases ht0 : t = 0
        · simp [ht0]
        · have hne : t • e₀ ≠ 0 := smul_ne_zero ht0 he0
          simp [ht0, hne]
      have hlim : Filter.Tendsto (fun n : ℕ => Z (1 / ((n : ℝ) + 1)) PUnit.unit)
          Filter.atTop (nhds (Z 0 PUnit.unit)) := by
        have hseq : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop
            (nhdsWithin 0 (Set.Icc 0 1)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Filter.Eventually.of_forall fun n => ?_⟩
          refine ⟨by positivity, ?_⟩
          rw [div_le_one (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        exact (hZcont 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp hseq
      have hlim1 : Filter.Tendsto (fun n : ℕ => Z (1 / ((n : ℝ) + 1)) PUnit.unit)
          Filter.atTop (nhds 1) := by
        have hconst : (fun n : ℕ => Z (1 / ((n : ℝ) + 1)) PUnit.unit) = fun _ => 1 := by
          ext n
          have hmem : (1 : ℝ) / ((n : ℝ) + 1) ∈ Set.Icc 0 1 := by
            refine ⟨by positivity, ?_⟩
            rw [div_le_one (by positivity)]
            linarith [Nat.cast_nonneg (α := ℝ) n]
          have hne : (1 : ℝ) / ((n : ℝ) + 1) ≠ 0 := by positivity
          rw [hZval _ hmem, if_neg hne]
        rw [hconst]
        exact tendsto_const_nhds
      have h01 : Z 0 PUnit.unit = 1 := tendsto_nhds_unique hlim hlim1
      rw [hZval 0 ⟨le_rfl, zero_le_one⟩, if_pos rfl] at h01
      exact zero_ne_one h01
