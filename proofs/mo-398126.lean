import OMAStatements.S_mo_398126
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_398126.main := by
  intro n hn ℳ 𝒜 hpos rescale p h
  obtain ⟨ε, γ, hε, hγ0, hγ⟩ := rescale p
  have hd := h ε γ hε hγ0
  have heq : (𝒜 ∘ γ) =ᶠ[nhds 0] (fun t : ℝ => Real.exp (-(n : ℝ) / 2 * t) * 𝒜 p) := by
    have : Metric.ball (0 : ℝ) ε ∈ nhds (0 : ℝ) := Metric.ball_mem_nhds 0 hε
    filter_upwards [this] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    simp [hγ t ht]
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(n : ℝ) / 2 * t) * 𝒜 p)
      (Real.exp (-(n : ℝ) / 2 * 0) * (-(n : ℝ) / 2 * 1) * 𝒜 p) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).const_mul (-(n : ℝ) / 2)).exp
    simpa using this.mul_const (𝒜 p)
  have h3 := hd.congr_of_eventuallyEq heq.symm
  have := h3.unique h2
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have := hpos p
  simp at *
  rcases this with h0 | h0 <;> [omega; linarith [hpos p]]
