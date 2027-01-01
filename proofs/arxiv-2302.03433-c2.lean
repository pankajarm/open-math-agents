import OMAStatements.S_arxiv_2302_03433_c2
import Mathlib

namespace WF05Gleason

open Metric

theorem bound_dslope (f : ℂ → ℂ) (p : ℂ) (hf : DifferentiableOn ℂ f (ball 0 1))
    (M : ℝ) (hM : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M) (hp : ‖p‖ < 1) (hfp : f p = 0) :
    ∃ C, ∀ z ∈ ball (0 : ℂ) 1, ‖dslope f p z‖ ≤ C := by
  set δ : ℝ := (1 - ‖p‖) / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hsub : closedBall p δ ⊆ ball (0 : ℂ) 1 := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_zero_right]
    calc ‖z‖ = ‖(z - p) + p‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - p‖ + ‖p‖ := norm_add_le _ _
      _ < 1 := by rw [hδ] at hz; linarith
  have hdiff : DifferentiableOn ℂ (dslope f p) (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (by rwa [mem_ball, dist_zero_right]))).2 hf
  obtain ⟨C, hC⟩ := (isCompact_closedBall p δ).exists_bound_of_continuousOn
    (hdiff.continuousOn.mono hsub)
  refine ⟨max C (M / δ), fun z hz => ?_⟩
  by_cases hzδ : z ∈ closedBall p δ
  · exact le_trans (hC z hzδ) (le_max_left _ _)
  · rw [mem_closedBall, dist_eq_norm, not_le] at hzδ
    have hne : z ≠ p := by
      intro h; rw [h, sub_self, norm_zero] at hzδ; linarith
    have hpos : 0 < ‖z - p‖ := lt_trans hδpos hzδ
    have heq : dslope f p z = (z - p)⁻¹ * f z := by
      rw [dslope_of_ne _ hne, slope_def_field, hfp, sub_zero, div_eq_inv_mul]
    rw [heq, norm_mul, norm_inv]
    have hM0 : 0 ≤ ‖f z‖ := norm_nonneg _
    calc ‖z - p‖⁻¹ * ‖f z‖ ≤ δ⁻¹ * M := by
          apply mul_le_mul (inv_anti₀ hδpos hzδ.le) (hM z hz) hM0 (inv_nonneg.2 hδpos.le)
      _ = M / δ := by rw [div_eq_inv_mul]
      _ ≤ max C (M / δ) := le_max_right _ _

end WF05Gleason

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_03433_c2.main := by
  intro f p hf hb hp hfp
  obtain ⟨M, hM⟩ := hb
  have hM' : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M := fun z hz => hM ⟨z, hz, rfl⟩
  obtain ⟨C, hC⟩ := WF05Gleason.bound_dslope f p hf M hM' hp hfp
  refine ⟨dslope f p, ?_, ?_, ?_⟩
  · exact (Complex.differentiableOn_dslope
      (Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_zero_right]))).2 hf
  · refine ⟨C, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hC z hz
  · intro z _
    have h := sub_smul_dslope f p z
    rw [hfp, sub_zero, smul_eq_mul] at h
    exact h.symm
