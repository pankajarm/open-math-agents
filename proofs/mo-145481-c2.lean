import OMAStatements.S_mo_145481_c2

open Metric Set Topology
open scoped NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_145481_c2.main := by
  intro f p hf hp
  constructor
  · rintro ⟨U, g, hU, hcl, hg, heq⟩
    obtain ⟨δ, hδ, hs⟩ :=
      (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hU hcl
    rw [cthickening_closedBall hδ.le zero_le_one] at hs
    let R : ℝ≥0 := ⟨δ + 1, by positivity⟩
    have hr : 1 < R := by
      change (1 : ℝ) < δ + 1
      exact lt_add_of_pos_left _ hδ
    have hseries := (hg.mono hs).hasFPowerSeriesOnBall (R := R) (zero_lt_one.trans hr)
    have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), f z = g z := by
      filter_upwards [ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz using heq hz
    rw [hp.eq_formalMultilinearSeries_of_eventually hseries.hasFPowerSeriesAt hnear]
    exact lt_of_lt_of_le (ENNReal.one_lt_coe_iff.mpr hr) hseries.r_le
  · intro hr
    have hseries := p.hasFPowerSeriesOnBall (zero_lt_one.trans hr)
    have hs : closedBall (0 : ℂ) 1 ⊆ eball 0 p.radius := by
      intro z hz
      rw [mem_eball, edist_dist]
      exact lt_of_le_of_lt (by simpa using ENNReal.ofReal_le_ofReal (mem_closedBall.mp hz)) hr
    refine ⟨_, p.sum, isOpen_eball, hs, hseries.analyticOnNhd.differentiableOn, ?_⟩
    apply (hf.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (hseries.analyticOnNhd.mono (ball_subset_closedBall.trans hs))
      (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one)
    filter_upwards [hp.eventually_hasSum_sub,
      hseries.hasFPowerSeriesAt.eventually_hasSum_sub] with z hz hsz using hz.unique hsz
