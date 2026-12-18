import OMAStatements.S_mo_284602
import Mathlib
-- Credit: @pankajarm

open Filter Function.Periodic
open scoped Topology

namespace OMA.X242w1D

theorem qp_periodic : Function.Periodic (qParam 1) 1 := by
  intro z
  simp only [qParam, Complex.ofReal_one, div_one]
  rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem ev_im : ∀ᶠ z : ℂ in comap Complex.im atTop, 0 < z.im :=
  preimage_mem_comap (Ioi_mem_atTop 0)

theorem inv_im_pos {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1) (hq0 : q ≠ 0) :
    0 < (invQParam 1 q).im := by
  rw [im_invQParam]
  have h1 : ‖q‖ < 1 := by simpa using hq
  have h2 : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hlog : Real.log ‖q‖ < 0 := Real.log_neg h2 h1
  have : -(1 : ℝ) / (2 * Real.pi) < 0 := by
    apply div_neg_of_neg_of_pos (by norm_num) (by positivity)
  nlinarith

theorem tend (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) :
    Tendsto (F ∘ qParam 1) (comap Complex.im atTop) (𝓝 (F 0)) := by
  have hc : ContinuousAt F 0 :=
    (hF.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))).continuousAt
  exact hc.tendsto.comp ((qParam_tendsto one_pos).mono_right nhdsWithin_le_nhds)

theorem in_ball {z : ℂ} (hz : 0 < z.im) : qParam 1 z ∈ Metric.ball (0 : ℂ) 1 := by
  simpa using norm_qParam_lt_one one_pos hz

theorem res :
    (∀ f : ℂ → ℂ, OMA.S_mo_284602.form f ↔
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball 0 1) ∧
        f = F ∘ qParam 1) ∧
    ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball 0 1) →
      Tendsto (F ∘ qParam 1) (comap Complex.im atTop) (𝓝 (F 0)) ∧
      (∀ z : ℂ, 0 < z.im → HasSum
        (fun n : ℕ => (Nat.factorial n : ℂ)⁻¹ * (qParam 1 z)^n * iteratedDeriv n F 0)
        (F (qParam 1 z))) ∧
      (∀ G : ℂ → ℂ, DifferentiableOn ℂ G (Metric.ball 0 1) →
        (∀ z : ℂ, 0 < z.im → F (qParam 1 z) = G (qParam 1 z)) →
        Set.EqOn F G (Metric.ball 0 1)) := by
  refine ⟨fun f => ⟨?_, ?_⟩, fun F hF => ⟨tend F hF, ?_, ?_⟩⟩
  · rintro ⟨hper, hdiff, hbd⟩
    refine ⟨cuspFunction 1 f, ?_, funext fun z => (eq_cuspFunction one_ne_zero hper z).symm⟩
    intro q hq
    apply DifferentiableAt.differentiableWithinAt
    by_cases hq0 : q = 0
    · subst hq0
      exact differentiableAt_cuspFunction_zero one_pos hper
        (ev_im.mono fun z hz => hdiff z hz) hbd
    · rw [← qParam_right_inv one_ne_zero hq0]
      exact differentiableAt_cuspFunction one_ne_zero hper (hdiff _ (inv_im_pos hq hq0))
  · rintro ⟨F, hF, rfl⟩
    refine ⟨fun z => by simp only [Function.comp_apply]; rw [qp_periodic z], fun z hz => ?_, ?_⟩
    · exact (hF.differentiableAt (Metric.isOpen_ball.mem_nhds (in_ball hz))).comp z
        (differentiable_qParam z)
    · exact (tend F hF).isBigO_one ℝ
  · intro z hz
    have := Complex.hasSum_taylorSeries_on_ball hF (in_ball hz)
    simpa [smul_eq_mul, mul_assoc] using this
  · intro G hG hFG q hq
    by_cases hq0 : q = 0
    · subst hq0
      have : (comap Complex.im atTop).NeBot :=
        comap_neBot fun t ht => by
          obtain ⟨a, ha⟩ := Filter.mem_atTop_sets.mp ht
          exact ⟨Complex.I * a, ha a le_rfl |> fun h => by simpa using h⟩
      have h1 := tend F hF
      have h2 := tend G hG
      have h3 : F ∘ qParam 1 =ᶠ[comap Complex.im atTop] G ∘ qParam 1 :=
        ev_im.mono fun z hz => hFG z hz
      exact tendsto_nhds_unique (h1.congr' h3) h2
    · rw [← qParam_right_inv one_ne_zero hq0]
      exact hFG _ (inv_im_pos hq hq0)

end OMA.X242w1D

theorem OMA.solution : type_of% @OMA.S_mo_284602.main := OMA.X242w1D.res
