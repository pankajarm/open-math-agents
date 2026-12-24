import OMAStatements.S_mo_136408
import Mathlib

open Real Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_136408.main := by
  refine ⟨?_, ?_⟩
  · intro g hg s hs h
    have hg' : (2:ℝ) ≤ g := by exact_mod_cast hg
    have hc : Real.cosh (s/2) ≤ 2 * g - 1 := by
      have hp := Real.pi_pos
      have : 2 * π * (Real.cosh (s / 2) - 1) ≤ 2 * π * (2 * ((g:ℝ) - 1)) := by linarith
      have := le_of_mul_le_mul_left this (by positivity)
      linarith
    have he : Real.exp (s/2) ≤ 4 * g - 2 := by
      rw [Real.cosh_eq] at hc
      have := Real.exp_pos (-(s/2))
      linarith
    have h1 : s ≤ 2 * Real.log (4 * (g : ℝ) - 2) := by
      have := Real.log_le_log (Real.exp_pos _) he
      rw [Real.log_exp] at this
      linarith
    refine ⟨h1, ?_⟩
    have h2 : s ≤ 2 * Real.log (4 * (g : ℝ)) := by
      have := Real.log_le_log (by linarith : (0:ℝ) < 4 * g - 2) (by linarith : 4 * (g:ℝ) - 2 ≤ 4 * g)
      linarith
    have hl : 0 < Real.log g := Real.log_pos (by linarith)
    have hg1 : (0:ℝ) < g - 1 := by linarith
    have hs2 : s^2 ≤ (2 * Real.log (4 * (g : ℝ)))^2 := pow_le_pow_left₀ hs.le h2 2
    have hp := Real.pi_pos
    have : OMA.S_mo_136408.bound g = ((g : ℝ) / Real.log g ^ 2) * ((2 * Real.log (4 * (g : ℝ)))^2 / (4 * π * ((g : ℝ) - 1))) := by
      unfold OMA.S_mo_136408.bound
      field_simp
      ring
    rw [this]
    gcongr
  · have hlog : Tendsto (fun g : ℕ => Real.log g) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun g : ℕ => Real.log (4 * (g : ℝ)) / Real.log g) atTop (𝓝 1) := by
      have : Tendsto (fun g : ℕ => Real.log 4 / Real.log g + 1) atTop (𝓝 (0 + 1)) :=
        (tendsto_const_nhds.div_atTop hlog).add tendsto_const_nhds
      rw [zero_add] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with g hg
      have hg' : (2:ℝ) ≤ g := by exact_mod_cast hg
      have hl : 0 < Real.log g := Real.log_pos (by linarith)
      rw [Real.log_mul (by norm_num) (by positivity)]
      field_simp
    have h2 : Tendsto (fun g : ℕ => (g : ℝ) / ((g : ℝ) - 1)) atTop (𝓝 1) := by
      have : Tendsto (fun g : ℕ => 1 + 1 / ((g:ℝ) - 1)) atTop (𝓝 (1 + 0)) := by
        refine tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ?_)
        exact tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with g hg
      have hg' : (2:ℝ) ≤ g := by exact_mod_cast hg
      have : (g:ℝ) - 1 ≠ 0 := by intro; linarith
      field_simp
      ring
    have := ((h1.pow 2).const_mul (1/π)).mul h2
    simp only [one_pow, mul_one] at this
    exact this
