import OMAStatements.S_mo_497559
import Mathlib

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_497559.main := by
  have h2 : ∀ t, Real.sin (t / 2) = 0 →
      Tendsto (fun k => OMA.S_mo_497559.fejer k t) atTop atTop := by
    intro t ht
    simp only [OMA.S_mo_497559.fejer, ht, if_true]
    exact tendsto_natCast_atTop_atTop
  refine ⟨?_, h2, ?_⟩
  · intro t ht
    have hs : 0 < Real.sin (t / 2) ^ 2 := by positivity
    have hlim : Tendsto (fun k : ℕ => (1 / Real.sin (t / 2) ^ 2) * (1 / (k : ℝ))) atTop (nhds 0) := by
      have := (tendsto_one_div_atTop_nhds_zero_nat).const_mul (1 / Real.sin (t / 2) ^ 2)
      rwa [mul_zero] at this
    apply squeeze_zero (fun k => ?_) (fun k => ?_) hlim
    · simp only [OMA.S_mo_497559.fejer, ht, if_false]
      positivity
    · simp only [OMA.S_mo_497559.fejer, ht, if_false]
      rw [div_pow]
      have hk : (0:ℝ) ≤ 1 / (k:ℝ) := by positivity
      have hsq : Real.sin ((k:ℝ) * t / 2) ^ 2 ≤ 1 := by
        have := Real.sin_sq_le_one ((k:ℝ) * t / 2); exact this
      calc 1 / (k:ℝ) * (Real.sin ((k:ℝ) * t / 2) ^ 2 / Real.sin (t / 2) ^ 2)
          ≤ 1 / (k:ℝ) * (1 / Real.sin (t / 2) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ hk
            exact div_le_div_of_nonneg_right hsq hs.le
        _ = _ := by ring
  · rintro ⟨F, hF⟩
    have h0 : Real.sin ((0:ℝ) / 2) = 0 := by simp
    exact not_tendsto_atTop_of_tendsto_nhds (hF 0) (h2 0 h0)
