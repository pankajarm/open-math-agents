import OMAStatements.S_mo_264220
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

theorem OMA.solution : type_of% @OMA.S_mo_264220.main := by
  intro Λ ω ⟨s₀, hs₀⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := h s₀
    have h2 := h (1 - starRingEnd ℂ s₀)
    have e : (1 : ℂ) - starRingEnd ℂ (1 - starRingEnd ℂ s₀) = s₀ := by
      simp [map_sub, map_one]
    rw [e] at h2
    rw [h2, map_mul, Complex.conj_conj] at h1
    have h3 : ω * starRingEnd ℂ ω = 1 := by
      have : (ω * starRingEnd ℂ ω - 1) * Λ s₀ = 0 := by linear_combination -h1
      rcases mul_eq_zero.mp this with h | h
      · linear_combination h
      · exact absurd h hs₀
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h3
    have h4 : ‖ω‖ ^ 2 = 1 := by exact_mod_cast h3
    have h5 : 0 ≤ ‖ω‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖ω‖ - 1), sq_nonneg (‖ω‖ + 1)]
  · have h1 := h (1 - s₀)
    rw [sub_sub_cancel, h s₀] at h1
    have h3 : ω * ω = 1 := by
      have : (ω * ω - 1) * Λ s₀ = 0 := by linear_combination -h1
      rcases mul_eq_zero.mp this with h | h
      · linear_combination h
      · exact absurd h hs₀
    exact mul_self_eq_one_iff.mp h3
