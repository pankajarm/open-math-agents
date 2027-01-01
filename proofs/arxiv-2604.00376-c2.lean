import OMAStatements.S_arxiv_2604_00376_c2
import Mathlib

namespace QSU

open MeasureTheory OMA.S_arxiv_2604_00376_c2

lemma norm_bdry {R : ℝ → ℝ} {t : ℝ} (h : 0 < R t) : ‖bdry R t‖ = R t := by
  rw [bdry, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg h.le]

lemma source_core {S : Set ℂ} (hS : Metric.closedBall (0 : ℂ) 1 ⊆ S) :
    ∫ z in S, source z = Real.pi := by
  rw [source, setIntegral_indicator Metric.isClosed_closedBall.measurableSet,
    Set.inter_eq_right.2 hS]
  simp [Measure.real]

lemma flux_le {a : ℝ} {g : ℂ → ℝ} (hg : ContinuousOn g {z | 1 ≤ ‖z‖})
    (hb : ∀ z : ℂ, 1 ≤ ‖z‖ → 0 < g z ∧ g z ≤ a / ‖z‖ ^ 2) {R R' : ℝ → ℝ} (hR : Continuous R)
    (hR' : Continuous R') (h1 : ∀ t, 1 ≤ R t) (ht : ∀ t, Real.sqrt (R t ^ 2 + R' t ^ 2) ≤ R t ^ 2) :
    bdryIntegral R R' g ≤ 2 * Real.pi * a := by
  have hn : ∀ t, ‖bdry R t‖ = R t := fun t => norm_bdry (by linarith [h1 t])
  have hc : Continuous (bdry R) := by unfold bdry; fun_prop
  have hgc : Continuous fun t => g (bdry R t) :=
    hg.comp_continuous hc fun t => by simp only [Set.mem_ofPred_eq, hn]; exact h1 t
  have hi : Continuous fun t => g (bdry R t) * Real.sqrt (R t ^ 2 + R' t ^ 2) :=
    hgc.mul (by fun_prop)
  calc bdryIntegral R R' g ≤ ∫ _t in (0 : ℝ)..(2 * Real.pi), a := by
        refine intervalIntegral.integral_mono_on (by positivity) (hi.intervalIntegrable _ _)
          (by simp) fun t _ => ?_
        have hz := hb (bdry R t) (by rw [hn]; exact h1 t)
        rw [hn] at hz
        have hp : 0 < R t ^ 2 := by have := h1 t; positivity
        calc g (bdry R t) * Real.sqrt (R t ^ 2 + R' t ^ 2) ≤ a / R t ^ 2 * R t ^ 2 :=
              mul_le_mul hz.2 (ht t) (Real.sqrt_nonneg _) (hz.1.le.trans hz.2)
          _ = a := div_mul_cancel₀ a hp.ne'
    _ = 2 * Real.pi * a := by simp

end QSU

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_00376_c2.main := by
  intro a g ha hg hb
  have hpi := Real.pi_pos
  have hlt : 2 * Real.pi * a < Real.pi := by nlinarith
  constructor
  · rw [QSU.source_core (subset_refl _)]
    exact (QSU.flux_le hg hb continuous_const continuous_const (fun _ => le_refl 1)
      (fun _ => by simp)).trans_lt hlt
  · rintro R R' ⟨hd, hc, _, h1, ht⟩ ⟨u, _, _, _, _, hu⟩
    have h := hu (fun _ => 1) contDiff_const
    have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ OMA.S_arxiv_2604_00376_c2.starDomain R := by
      intro z hz
      rw [mem_closedBall_zero_iff] at hz
      exact lt_of_le_of_lt hz (h1 _)
    simp only [mul_one, fderiv_const_apply, zero_apply, mul_zero, add_zero,
      MeasureTheory.integral_zero, zero_add] at h
    rw [QSU.source_core hsub] at h
    have hR : Continuous R := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
    have := QSU.flux_le hg hb hR hc (fun t => (h1 t).le) ht
    linarith
