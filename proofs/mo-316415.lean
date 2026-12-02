import OMAStatements.S_mo_316415
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_316415.main := by
  intro a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ x₂ x₃ y₂ y₃ hne h1 h2 h3 h4 h5
  have hx : x₂ = 0 := by
    have : (a₁₂ * a₂₃ * a₃₁ - a₁₃ * a₂₁ * a₃₂) * x₂ = 0 := by
      linear_combination a₂₃ * a₃₁ * h1 - a₁₃ * a₃₂ * h2 - a₁₃ * a₂₃ * h3
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hne
    · exact h
  exact ⟨hx, fun h => h.1 hx⟩
