import OMAStatements.S_mo_467114
import Mathlib
namespace OMA_H_O
open Filter Topology
theorem notan : ¬ AnalyticAt ℝ expNegInvGlue 0 := by
  intro h
  rcases h.eventually_eq_zero_or_eventually_ne_zero with h1 | h1
  · rw [Metric.eventually_nhds_iff] at h1
    obtain ⟨e, he, H⟩ := h1
    have := @H (e/2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
    have h2 := expNegInvGlue.pos_of_pos (show 0 < e/2 by linarith)
    linarith
  · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
    obtain ⟨e, he, H⟩ := h1
    refine @H (-(e/2)) ?_ ?_ (expNegInvGlue.zero_of_nonpos (by linarith))
    · rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h; linarith
end OMA_H_O
open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_467114.main := by
  intro E _ _ G l m v u hlv hmv hlu hmu hG
  have hc : ContDiff ℝ ∞ (fun x : E => expNegInvGlue (l x) • v) :=
    ((expNegInvGlue.contDiff (n := ⊤)).comp l.contDiff).smul contDiff_const
  refine ⟨fun x => x + expNegInvGlue (l x) • v, fun x => x - expNegInvGlue (l x) • v,
    ?_, ?_, contDiff_id.add hc, contDiff_id.sub hc, ?_, ?_⟩
  · intro x
    simp [hlv]
  · intro x
    simp [hlv]
  · intro x
    have hd : HasDerivAt expNegInvGlue (deriv expNegInvGlue (l x)) (l x) :=
      (((expNegInvGlue.contDiff (n := 1)).differentiable (by norm_num)) (l x)).hasDerivAt
    have h1 : HasFDerivAt (fun y : E => expNegInvGlue (l y)) (deriv expNegInvGlue (l x) • l) x :=
      hd.comp_hasFDerivAt x l.hasFDerivAt
    have h2 := (hasFDerivAt_id (𝕜 := ℝ) x).add (h1.smul_const v)
    have h3 : fderiv ℝ (fun x : E => x + expNegInvGlue (l x) • v) x = _ := h2.fderiv
    rw [h3]
    exact hG _
  · intro h
    apply OMA_H_O.notan
    have h1 : AnalyticAt ℝ (fun x : E => x + expNegInvGlue (l x) • v) (u 0) := by
      rw [map_zero]; exact h
    have h2 := (m.analyticAt _).comp (h1.comp (u.analyticAt 0))
    have h3 : (m ∘ ((fun x : E => x + expNegInvGlue (l x) • v) ∘ u)) = expNegInvGlue := by
      funext t
      simp [hlu, hmu, hmv]
    rw [← h3]
    exact h2
