import OMAStatements.S_arxiv_2610_41141_c2
import Mathlib

namespace Ke0Koop

open OMA.S_arxiv_2610_41141_c2

lemma gam_cont : Continuous gam := by
  unfold gam; fun_prop

/-- The derivative of `v` along a solution. -/
noncomputable def Dv (x₁ x₂ u : ℝ → ℝ) (t : ℝ) : ℝ :=
  x₁ t * (-x₁ t + x₂ t) +
    2 * x₂ t * (-x₁ t / 2 - x₂ t * (1 - gam (x₁ t) ^ 2) / 2 + gam (x₁ t) * u t)

lemma hasDeriv_V {x₁ x₂ u : ℝ → ℝ} (hs : IsSol x₁ x₂ u) (t : ℝ) :
    HasDerivAt (fun s => V (x₁ s) (x₂ s)) (Dv x₁ x₂ u t) t := by
  obtain ⟨h1, h2⟩ := hs t
  have := ((h1.pow 2).div_const 2).add (h2.pow 2)
  refine this.congr_deriv ?_
  unfold Dv; ring

lemma cont_x {x₁ x₂ u : ℝ → ℝ} (hs : IsSol x₁ x₂ u) : Continuous x₁ ∧ Continuous x₂ :=
  ⟨continuous_iff_continuousAt.2 fun t => (hs t).1.continuousAt,
    continuous_iff_continuousAt.2 fun t => (hs t).2.continuousAt⟩

lemma core {x₁ x₂ u : ℝ → ℝ} (hs : IsSol x₁ x₂ u) (hu : Continuous u) (T : ℝ) :
    (∫ t in (0 : ℝ)..T, (x₁ t ^ 2 + x₂ t ^ 2 + u t ^ 2)) + V (x₁ T) (x₂ T) =
      V (x₁ 0) (x₂ 0) + ∫ t in (0 : ℝ)..T, (u t + x₂ t * gam (x₁ t)) ^ 2 := by
  obtain ⟨c1, c2⟩ := cont_x hs
  have cg : Continuous fun t => gam (x₁ t) := gam_cont.comp c1
  have cD : Continuous (Dv x₁ x₂ u) := by
    unfold Dv; fun_prop
  have cS : Continuous fun t => (u t + x₂ t * gam (x₁ t)) ^ 2 := by fun_prop
  have hFTC : ∫ t in (0 : ℝ)..T, Dv x₁ x₂ u t = V (x₁ T) (x₂ T) - V (x₁ 0) (x₂ 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDeriv_V hs t)
      (cD.intervalIntegrable _ _)
  have hfun : (fun t => x₁ t ^ 2 + x₂ t ^ 2 + u t ^ 2) =
      fun t => (u t + x₂ t * gam (x₁ t)) ^ 2 - Dv x₁ x₂ u t := by
    funext t; simp only [Dv]; ring
  rw [hfun, intervalIntegral.integral_sub (cS.intervalIntegrable _ _)
    (cD.intervalIntegrable _ _), hFTC]
  ring

lemma decay {x₁ x₂ : ℝ → ℝ} (hs : IsSol x₁ x₂ (fun t => piTrue (x₁ t) (x₂ t))) (T : ℝ)
    (hT : 0 ≤ T) : V (x₁ T) (x₂ T) ≤ Real.exp (-T) * V (x₁ 0) (x₂ 0) := by
  set g : ℝ → ℝ := fun t => Real.exp t * V (x₁ t) (x₂ t) with hg
  have hd : ∀ t, HasDerivAt g (Real.exp t * V (x₁ t) (x₂ t) +
      Real.exp t * Dv x₁ x₂ (fun t => piTrue (x₁ t) (x₂ t)) t) t := by
    intro t
    exact (Real.hasDerivAt_exp t).mul (hasDeriv_V hs t)
  have hanti : Antitone g := by
    apply antitone_of_deriv_nonpos
    · exact fun t => (hd t).differentiableAt
    · intro t
      rw [(hd t).deriv]
      have key : V (x₁ t) (x₂ t) + Dv x₁ x₂ (fun t => piTrue (x₁ t) (x₂ t)) t =
          -(x₁ t ^ 2 / 2 + (x₂ t * gam (x₁ t)) ^ 2) := by
        simp only [V, Dv, piTrue]; ring
      have hneg : V (x₁ t) (x₂ t) + Dv x₁ x₂ (fun t => piTrue (x₁ t) (x₂ t)) t ≤ 0 := by
        rw [key]; nlinarith [sq_nonneg (x₁ t), sq_nonneg (x₂ t * gam (x₁ t))]
      have := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos t).le hneg
      linarith [this]
  have h := hanti hT
  simp only [hg, Real.exp_zero, one_mul] at h
  have hx : V (x₁ T) (x₂ T) = Real.exp (-T) * (Real.exp T * V (x₁ T) (x₂ T)) := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  rw [hx]
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

end Ke0Koop

open OMA.S_arxiv_2610_41141_c2 Ke0Koop in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_41141_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b; ring
  · intro x₁ x₂ u T hT hu hs
    rw [core hs hu T]
    have : 0 ≤ ∫ t in (0 : ℝ)..T, (u t + x₂ t * gam (x₁ t)) ^ 2 :=
      intervalIntegral.integral_nonneg hT (fun t _ => sq_nonneg _)
    linarith
  · intro x₁ x₂ T hT hs
    have hu : Continuous fun t => piTrue (x₁ t) (x₂ t) := by
      obtain ⟨c1, c2⟩ := cont_x hs
      have cg : Continuous fun t => gam (x₁ t) := gam_cont.comp c1
      unfold piTrue; fun_prop
    refine ⟨?_, decay hs T hT⟩
    rw [core hs hu T]
    have : (fun t => (piTrue (x₁ t) (x₂ t) + x₂ t * gam (x₁ t)) ^ 2) = fun _ => (0 : ℝ) := by
      funext t; simp only [piTrue]; ring
    rw [this]; simp
