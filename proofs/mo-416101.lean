import OMAStatements.S_mo_416101
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_416101.main := by
  intro S V L I T ℓ β ρ₁ ρ₂ μ δ ρ α γ hD hμρ h1 h2
  have key : OMA.S_mo_416101.uCoefficient S V I T ℓ β ρ₁ ρ₂ μ δ ρ α γ *
      OMA.S_mo_416101.weightDenominator μ δ ℓ =
      δ * (ℓ * β * S * (I + ρ₁ * T) + ρ₂ * β * V * (I + ρ₁ * T) -
      (μ + δ) * L + ρ * T) + (μ + δ) * ((1 - ℓ) * β * S * (I + ρ₁ * T) + δ * L - (μ + α + γ) * I) := by
    unfold OMA.S_mo_416101.uCoefficient
    simp only
    field_simp
    unfold OMA.S_mo_416101.weightDenominator
    ring
  rw [h1, h2] at key
  simpa [hD] using key
