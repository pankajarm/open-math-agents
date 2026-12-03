import OMAStatements.S_mo_406914
import Mathlib
open Set Metric in
theorem OMA.solution : type_of% @OMA.S_mo_406914.main := by
  intro f hc hd hre
  have ha := hd.analyticOnNhd isOpen_ball
  rcases ha.is_constant_or_isOpen (convex_ball (0:ℂ) 1).isPreconnected with ⟨w, hw⟩ | ho
  · refine ⟨w, ?_⟩
    have h : EqOn f (fun _ => w) (closedBall 0 1) :=
      Set.EqOn.of_subset_closure (fun z hz => hw z hz) hc continuousOn_const ball_subset_closedBall
        (by rw [closure_ball (0:ℂ) one_ne_zero])
    exact fun z hz => h hz
  · exfalso
    have hopen := ho (ball 0 1) subset_rfl isOpen_ball
    have h0 : f 0 ∈ f '' ball 0 1 := ⟨0, mem_ball_self one_pos, rfl⟩
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hopen (f 0) h0
    have hmem : f 0 + ((ε / 2 : ℝ) : ℂ) * Complex.I ∈ ball (f 0) ε := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    obtain ⟨z, hz, hfz⟩ := hb hmem
    have h1 := hre z (ball_subset_closedBall hz)
    have h2 := hre 0 (mem_closedBall_self zero_le_one)
    rw [hfz] at h1
    simp at h1
    rw [h2] at h1
    linarith
