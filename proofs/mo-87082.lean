import OMAStatements.S_mo_87082

open Filter TopologicalSpace
open scoped Manifold ContDiff
open OMA.S_mo_87082

theorem OMA.solution : type_of% @OMA.S_mo_87082.main := by
  intro U X _ _ _ _ π _ hπ_diff F ⟨hF_diff, hF_norm⟩
  refine ⟨?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact hπ_diff.comp (hF_diff f hf)
  · intro u hu
    choose v hv_mem hv_eq using hu
    obtain ⟨s, g, hs_mono, hg_diff, hg_unif⟩ := hF_norm v hv_mem
    refine ⟨s, π ∘ g, hs_mono, hπ_diff.comp hg_diff, ?_⟩
    intro K hK
    have hg_cont : Continuous g := hg_diff.continuous
    have hπ_cont : Continuous π := hπ_diff.continuous
    have hcomp_gK : IsCompact (g '' K) := hK.image hg_cont
    have hsub_ball : (Subtype.val '' (g '' K)) ⊆ Metric.ball (0 : ℂ) 1 := by
      rintro _ ⟨y, _, rfl⟩
      exact y.property
    have hcomp_val : IsCompact (Subtype.val '' (g '' K)) := hcomp_gK.image continuous_subtype_val
    obtain ⟨r, hr_lt, hr_sub⟩ : ∃ r : ℝ, r < 1 ∧ Subtype.val '' (g '' K) ⊆ Metric.closedBall (0 : ℂ) r := by
      by_cases hne : (Subtype.val '' (g '' K)).Nonempty
      · obtain ⟨z, hz_mem, hz_max⟩ := hcomp_val.exists_isMaxOn hne continuous_norm.continuousOn
        have hz_lt : ‖z‖ < 1 := by
          have := hsub_ball hz_mem
          simpa [Metric.mem_ball, dist_zero_right] using this
        refine ⟨(‖z‖ + 1) / 2, by linarith, ?_⟩
        intro w hw
        rw [Metric.mem_closedBall, dist_zero_right]
        have hle : ‖w‖ ≤ ‖z‖ := hz_max hw
        linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨0, by norm_num, by rw [hne]; exact Set.empty_subset _⟩
    let r' : ℝ := (r + 1) / 2
    have hr'_lt : r' < 1 := by dsimp only [r']; linarith
    have hr_lt_r' : r < r' := by dsimp only [r']; linarith
    let L : Set unitDisk := {y : unitDisk | ‖y.val‖ ≤ r'}
    have hL_comp : IsCompact L := by
      have h1 : IsCompact (Metric.closedBall (0 : ℂ) r') := isCompact_closedBall 0 r'
      have hL_eq : L = Subtype.val ⁻¹' Metric.closedBall (0 : ℂ) r' := by
        ext y; simp [L, Metric.mem_closedBall, dist_zero_right]
      rw [hL_eq]
      have hsub : Metric.closedBall (0 : ℂ) r' ⊆ (unitDisk : Set ℂ) := by
        intro z hz
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        change z ∈ Metric.ball (0 : ℂ) 1
        rw [Metric.mem_ball, dist_zero_right]
        linarith
      exact Topology.IsInducing.isCompact_preimage_iff Topology.IsInducing.subtypeVal
        (by rw [Subtype.range_coe]; exact hsub) |>.mpr h1
    have hπ_unif : UniformContinuousOn π L := hL_comp.uniformContinuousOn_of_continuous hπ_cont.continuousOn
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hπ_unif ε hε
    let δ' : ℝ := min δ (r' - r)
    have hδ'_pos : 0 < δ' := lt_min hδ_pos (by linarith)
    have h_ev := Metric.tendstoUniformlyOn_iff.mp (hg_unif K hK) δ' hδ'_pos
    filter_upwards [h_ev] with n hn x hx
    have hgx_r : ‖(g x).val‖ ≤ r := by
      have hmem : (g x).val ∈ Subtype.val '' (g '' K) := ⟨g x, ⟨x, hx, rfl⟩, rfl⟩
      have := hr_sub hmem
      simpa [Metric.mem_closedBall, dist_zero_right] using this
    have hgx_L : g x ∈ L := by
      change ‖(g x).val‖ ≤ r'
      linarith
    have hdist_v : dist (g x) (v (s n) x) < δ' := hn x hx
    have hvs_L : v (s n) x ∈ L := by
      change ‖(v (s n) x).val‖ ≤ r'
      have h1 : dist (g x).val (v (s n) x).val < r' - r :=
        lt_of_lt_of_le hdist_v (min_le_right _ _)
      rw [dist_eq_norm] at h1
      have h2 : ‖(v (s n) x).val‖ - ‖(g x).val‖ ≤ ‖(g x).val - (v (s n) x).val‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le _ _
      linarith
    have hdist_δ : dist (g x) (v (s n) x) < δ := lt_of_lt_of_le hdist_v (min_le_left _ _)
    have hres := hδ (g x) hgx_L (v (s n) x) hvs_L hdist_δ
    have hu_eq : (u ∘ s) n x = π (v (s n) x) := by
      change u (s n) x = π (v (s n) x)
      rw [← hv_eq (s n)]
      rfl
    simpa [hu_eq] using hres
