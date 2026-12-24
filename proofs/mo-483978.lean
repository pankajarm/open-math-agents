import OMAStatements.S_mo_483978
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_483978.main := by
  intro d n _
  constructor
  · rintro ⟨m, h⟩
    refine ⟨m, ?_⟩
    by_contra hne
    have h0 : ((n:ℝ) - m*d) ≠ 0 := by
      intro e
      apply hne
      have : (n:ℝ) = d*m := by linarith
      exact_mod_cast this
    obtain ⟨k, hk⟩ := h (1 / (2 * ((n:ℝ) - m*d)))
    have : (n:ℝ) * (1 / (2 * ((n:ℝ) - m*d))) - m * (d * (1 / (2 * ((n:ℝ) - m*d)))) = 1/2 := by
      field_simp
    rw [this] at hk
    have : (2:ℝ) * k = 1 := by linarith
    have : (2:ℤ) * k = 1 := by exact_mod_cast this
    omega
  · rintro ⟨m, rfl⟩
    exact ⟨m, fun t => ⟨0, by push_cast; ring⟩⟩
