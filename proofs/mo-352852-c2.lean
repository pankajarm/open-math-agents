import OMAStatements.S_mo_352852_c2
import Mathlib

namespace P5MO352852

open Filter Topology

/-- reflection across the x-axis -/
noncomputable def s1 : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))

/-- reflection across the line at angle π/3 -/
noncomputable def s2 : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ((-(1 / 2 : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (Real.sqrt 3 / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((Real.sqrt 3 / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem grad_zero (f : ℝ × ℝ → ℝ) (hd : DifferentiableAt ℝ f 0)
    (h1 : ∀ x y : ℝ, f (x, -y) = f (x, y))
    (h2 : ∀ x y : ℝ, f (-x / 2 + Real.sqrt 3 / 2 * y, Real.sqrt 3 / 2 * x + y / 2) = f (x, y)) :
    fderiv ℝ f 0 = 0 := by
  have e1 : f ∘ s1 = f := by
    funext z; obtain ⟨x, y⟩ := z; simp [s1, h1]
  have e2 : f ∘ s2 = f := by
    funext z; obtain ⟨x, y⟩ := z
    simp only [Function.comp, s2, ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [← h2 x y]; congr 1; ext <;> ring
  have hd1 : DifferentiableAt ℝ f (s1 0) := by simpa using hd
  have hd2 : DifferentiableAt ℝ f (s2 0) := by simpa using hd
  have c1 : fderiv ℝ f 0 = (fderiv ℝ f 0).comp s1 := by
    have := fderiv_comp (0 : ℝ × ℝ) hd1 s1.differentiableAt
    rw [e1, s1.fderiv, map_zero] at this
    exact this
  have c2 : fderiv ℝ f 0 = (fderiv ℝ f 0).comp s2 := by
    have := fderiv_comp (0 : ℝ × ℝ) hd2 s2.differentiableAt
    rw [e2, s2.fderiv, map_zero] at this
    exact this
  set L := fderiv ℝ f 0
  have hb : L (0, 1) = 0 := by
    have := congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ => M (0, 1)) c1
    simp only [ContinuousLinearMap.comp_apply, s1, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.neg_apply, ContinuousLinearMap.coe_snd'] at this
    have h' : ((0 : ℝ), -(1 : ℝ)) = -((0 : ℝ), (1 : ℝ)) := by simp
    rw [h', map_neg] at this
    linarith
  have hsplit : ∀ x y : ℝ, L (x, y) = x * L (1, 0) + y * L (0, 1) := by
    intro x y
    have : ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have ha : L (1, 0) = 0 := by
    have := congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ => M (1, 0)) c2
    simp only [ContinuousLinearMap.comp_apply, s2, ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul] at this
    rw [hsplit (-(1 / 2) * 1 + Real.sqrt 3 / 2 * 0), hb] at this
    linarith
  ext
  · simp [ha]
  · simp [hb]

theorem quad (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 2 f) (h0 : fderiv ℝ f 0 = 0) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ z : ℝ × ℝ, ‖z‖ < δ → |f z - f 0| ≤ C * ‖z‖ ^ 2 := by
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) 0) 0 :=
    ((h1.differentiable (by norm_num)) 0).hasFDerivAt
  have hO := hD.isBigO_sub
  obtain ⟨C, hC0, hCw⟩ := hO.exists_nonneg
  have hC := hCw.bound
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hC
  refine ⟨C, δ, hδ, fun z hz => ?_⟩
  have hsub : Metric.closedBall (0 : ℝ × ℝ) ‖z‖ ⊆ Metric.ball 0 δ := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hbound : ∀ y ∈ Metric.closedBall (0 : ℝ × ℝ) ‖z‖, ‖fderiv ℝ f y‖ ≤ C * ‖z‖ := by
    intro y hy
    have := hball y (hsub hy)
    rw [h0, sub_zero, sub_zero] at this
    have hy' : ‖y‖ ≤ ‖z‖ := by simpa using hy
    calc ‖fderiv ℝ f y‖ ≤ C * ‖y‖ := this
      _ ≤ C * ‖z‖ := mul_le_mul_of_nonneg_left hy' hC0
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (fun y _ => hdf y) hbound
    (convex_closedBall (0 : ℝ × ℝ) ‖z‖) (Metric.mem_closedBall_self (norm_nonneg z))
    (by simp : z ∈ Metric.closedBall (0 : ℝ × ℝ) ‖z‖)
  rw [sub_zero] at hmv
  rw [← Real.norm_eq_abs]
  calc ‖f z - f 0‖ ≤ C * ‖z‖ * ‖z‖ := hmv
    _ = C * ‖z‖ ^ 2 := by ring

end P5MO352852

theorem OMA.solution : type_of% @OMA.S_mo_352852_c2.main := by
  intro f hf h1 h2
  have h0 := P5MO352852.grad_zero f ((hf.differentiable (by norm_num)) 0) h1 h2
  exact ⟨h0, P5MO352852.quad f hf h0⟩
