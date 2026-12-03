import OMAStatements.S_mo_424934
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_424934.main := by
  intro X H _ _ _ _ _ P _ J hJ hinj T hT hcomp
  have hsymm : ∀ x y : X, RKHS.kernel H y x (1 : ℝ) = RKHS.kernel H x y (1 : ℝ) := by
    intro x y
    have h1 := RKHS.kernel_inner (H := H) y x (1 : ℝ) 1
    have h2 := RKHS.kernel_inner (H := H) x y (1 : ℝ) 1
    have h3 : inner ℝ (RKHS.kerFun H y (1:ℝ)) (RKHS.kerFun H x (1:ℝ))
        = inner ℝ (RKHS.kerFun H x (1:ℝ)) (RKHS.kerFun H y (1:ℝ)) := real_inner_comm _ _
    have e1 : ∀ a : ℝ, inner ℝ (1:ℝ) a = a := fun a => by simp
    have e2 : ∀ a : ℝ, inner ℝ a (1:ℝ) = a := fun a => by simp
    rw [e2] at h1
    rw [e2] at h2
    rw [h1, h2, h3]
  have hTadj : T = ContinuousLinearMap.adjoint J := by
    refine ContinuousLinearMap.ext fun f => ?_
    refine RKHS.ext (𝕜 := ℝ) fun x => ?_
    have e1 : (ContinuousLinearMap.adjoint J f) x
        = inner ℝ (ContinuousLinearMap.adjoint J f) (RKHS.kerFun H x (1 : ℝ)) := by
      rw [RKHS.inner_kerFun]; simp
    rw [e1, ContinuousLinearMap.adjoint_inner_left, MeasureTheory.L2.inner_def, hT]
    apply integral_congr_ae
    filter_upwards [hJ (RKHS.kerFun H x (1 : ℝ))] with y hy
    rw [hy, RKHS.kerFun_apply, hsymm]
    simp [mul_comm]
  constructor
  · rintro ⟨C, hC, hb⟩
    have hAcomp : IsCompactOperator (T.comp J) := hcomp.comp_clm J
    have hlow : ∀ h : H, ‖h‖ ≤ C ^ 2 * ‖(T.comp J) h‖ := by
      intro h
      have hin : inner ℝ ((T.comp J) h) h = ‖J h‖ ^ 2 := by
        rw [ContinuousLinearMap.comp_apply, hTadj, ContinuousLinearMap.adjoint_inner_left,
          real_inner_self_eq_norm_sq]
      have hcs := real_inner_le_norm ((T.comp J) h) h
      have hb1 := hb h
      have hsq : ‖h‖ ^ 2 ≤ C ^ 2 * ‖J h‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hb1 2
      rcases (norm_nonneg h).eq_or_lt with h0 | h0
      · rw [← h0]; positivity
      · have : ‖h‖ * ‖h‖ ≤ (C ^ 2 * ‖(T.comp J) h‖) * ‖h‖ := by nlinarith
        exact le_of_mul_le_mul_right this h0
    have hemb := ContinuousLinearMap.isUniformEmbedding_of_bound (T.comp J)
      (K := ⟨C ^ 2, by positivity⟩) hlow
    have hce := hemb.isClosedEmbedding
    obtain ⟨K, hK, hKn⟩ := hAcomp
    have hc : IsCompact ((T.comp J) ⁻¹' K) := hce.isCompact_preimage hK
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hKn
    refine FiniteDimensional.of_isCompact_closedBall₀ ℝ (half_pos hε)
      (hc.of_isClosed_subset Metric.isClosed_closedBall ?_)
    exact (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  · intro hfd
    obtain ⟨K, K0, hK⟩ := (J : H →ₗ[ℝ] Lp ℝ 2 P).exists_antilipschitzWith
      (LinearMap.ker_eq_bot.2 hinj)
    refine ⟨K, K0, fun f => ?_⟩
    have := hK.le_mul_dist f 0
    simpa [dist_eq_norm] using this
