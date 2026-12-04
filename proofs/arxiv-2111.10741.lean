import OMAStatements.S_arxiv_2111_10741
import Mathlib

open OMA.S_arxiv_2111_10741 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_10741.main := by
  intro K _ _ _ π hπ hsmall
  have hr0 : 0 < ‖π‖ := norm_pos_iff.mpr hπ
  have hP : ProperSpace K := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
  have hpos : ∀ k : ℤ, 0 < ‖π‖ ^ k := fun k => zpow_pos hr0 k
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Metric.nhds_basis_closedBall.to_hasBasis ?_ ?_
    · intro ε hε
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hsmall
      refine ⟨(n : ℤ), trivial, ?_⟩
      unfold fractionalBall
      rw [zpow_natCast]
      exact Metric.closedBall_subset_closedBall hn.le
    · intro k _
      exact ⟨‖π‖ ^ k, hpos k, subset_rfl⟩
  · intro k
    unfold fractionalBall
    apply Metric.closedBall_subset_closedBall
    rw [zpow_add_one₀ hr0.ne']
    nlinarith [hpos k]
  · intro k
    unfold fractionalBall
    exact ⟨IsUltrametricDist.isOpen_closedBall _ (hpos k).ne', Metric.isClosed_closedBall,
      isCompact_closedBall _ _⟩
  · ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    unfold fractionalBall
    simp only [Metric.mem_closedBall, dist_zero_right]
    rcases eq_or_ne z 0 with rfl | hz
    · exact ⟨0, by simp⟩
    · have hz' : 0 < ‖z‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hz)
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hz' hsmall
      refine ⟨-(n : ℤ), ?_⟩
      rw [zpow_neg, zpow_natCast]
      have := pow_pos hr0 n
      rw [le_inv_comm₀ (norm_pos_iff.mpr hz) this]
      exact hn.le
  · ext z
    simp only [Set.mem_iInter, Set.mem_singleton_iff]
    unfold fractionalBall
    simp only [Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro h
      by_contra hz
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hz) hsmall
      have := h n
      rw [zpow_natCast] at this
      linarith
    · rintro rfl k
      simpa using (hpos k).le
