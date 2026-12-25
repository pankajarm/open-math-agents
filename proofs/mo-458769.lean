import OMAStatements.S_mo_458769

open MeasureTheory ProbabilityTheory Filter Topology

namespace OMA.S_mo_458769.Sol7

lemma p_lt (M : ℝ) : gaussianReal 0 1 {y : ℝ | |y| ≤ M} < 1 := by
  have hpos : gaussianReal 0 1 (Set.Ioi M) ≠ 0 := by
    intro h
    have := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero h
    simp at this
  have hsub : {y : ℝ | |y| ≤ M} ⊆ (Set.Ioi M)ᶜ := by
    intro y hy
    simp only [Set.mem_setOf_eq] at hy
    simp only [Set.mem_compl_iff, Set.mem_Ioi, not_lt]
    exact (le_abs_self y).trans hy
  calc gaussianReal 0 1 {y : ℝ | |y| ≤ M} ≤ gaussianReal 0 1 (Set.Ioi M)ᶜ := measure_mono hsub
    _ = 1 - gaussianReal 0 1 (Set.Ioi M) := prob_compl_eq_one_sub measurableSet_Ioi
    _ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos

lemma key (M : ℝ) (N : ℕ) : γ {x | ∀ n, N ≤ n → |x n| ≤ M} = 0 := by
  set p := gaussianReal 0 1 {y : ℝ | |y| ≤ M}
  have hle : ∀ L : ℕ, γ {x | ∀ n, N ≤ n → |x n| ≤ M} ≤ p ^ L := by
    intro L
    have hsub : {x : ℕ → ℝ | ∀ n, N ≤ n → |x n| ≤ M} ⊆
        Set.pi (↑(Finset.Ico N (N + L))) (fun _ => {y : ℝ | |y| ≤ M}) := by
      intro x hx n hn
      simp only [Finset.coe_Ico, Set.mem_Ico] at hn
      exact hx n hn.1
    calc γ {x | ∀ n, N ≤ n → |x n| ≤ M}
        ≤ γ (Set.pi (↑(Finset.Ico N (N + L))) (fun _ => {y : ℝ | |y| ≤ M})) := measure_mono hsub
      _ = ∏ i ∈ Finset.Ico N (N + L), gaussianReal 0 1 {y : ℝ | |y| ≤ M} := by
          unfold γ
          rw [Measure.infinitePi_pi]
          intro i _
          exact measurableSet_le measurable_abs measurable_const
      _ = p ^ L := by simp [p]
  have ht := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (p_lt M)
  exact le_antisymm (ge_of_tendsto' ht hle) bot_le

lemma big : γ {x | ∃ M : ℝ, ∃ N : ℕ, ∀ n, N ≤ n → |x n| ≤ M} = 0 := by
  have hsub : {x : ℕ → ℝ | ∃ M : ℝ, ∃ N : ℕ, ∀ n, N ≤ n → |x n| ≤ M} ⊆
      ⋃ M : ℕ, ⋃ N : ℕ, {x | ∀ n, N ≤ n → |x n| ≤ (M : ℝ)} := by
    intro x ⟨M, N, h⟩
    obtain ⟨K, hK⟩ := exists_nat_ge M
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    exact ⟨K, N, fun n hn => (h n hn).trans hK⟩
  apply measure_mono_null hsub
  rw [measure_iUnion_null_iff]
  intro M
  rw [measure_iUnion_null_iff]
  intro N
  exact key _ N

end OMA.S_mo_458769.Sol7

open OMA.S_mo_458769.Sol7 in
theorem OMA.solution : type_of% @OMA.S_mo_458769.main := by
  have B := big
  refine ⟨by unfold OMA.S_mo_458769.γ; exact measure_univ, B, ?_, ?_, ?_, ?_⟩
  · apply measure_mono_null _ B
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    have := (hx.eventually (Metric.closedBall_mem_nhds (0:ℝ) one_pos))
    obtain ⟨N, hN⟩ := eventually_atTop.1 this
    refine ⟨1, N, fun n hn => ?_⟩
    have := hN n hn
    simpa [Real.dist_eq] using this
  · apply measure_mono_null _ B
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    have h2 := hx.tendsto_atTop_zero
    have h3 : Tendsto (fun n => |x n|) atTop (𝓝 0) := by
      have := h2.sqrt
      simpa [Real.sqrt_sq_eq_abs] using this
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h3.eventually (Iic_mem_nhds one_pos))
    exact ⟨1, N, fun n hn => hN n hn⟩
  · apply measure_mono_null _ B
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    obtain ⟨C, hC⟩ := hx 0
    exact ⟨C, 0, fun n _ => by simpa using hC n⟩
  · apply measure_mono_null _ B
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    obtain ⟨N, hN⟩ := hx
    exact ⟨0, N, fun n hn => by simp [hN n hn]⟩
