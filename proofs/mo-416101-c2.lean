import OMAStatements.S_mo_416101_c2
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_416101_c2.main := by
  intro S V L I T ℓ β ρ₁ ρ₂ μ δ ρ α γ hD hμρ hL hI D m₁ m₂ m₃ m₄ m₅
  have hD' : D ≠ 0 := hD
  have hden : D = (1 - ℓ) * (μ + δ) + δ * ℓ := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- xu term
    simp only [m₁, m₃, m₄]
    field_simp
    rw [hden]; ring
  · -- xv term
    simp only [m₁, m₃, m₄]
    field_simp
    rw [hden]; ring
  · -- z term
    simp only [m₃, m₄]
    field_simp
    ring
  · -- v term
    simp only [m₁, m₂, m₃, m₅]
    field_simp
    ring
  · -- yu term
    simp only [m₂, m₃]
    field_simp
    ring
  · -- yv term
    simp only [m₂, m₃]
    field_simp
    ring
  · -- u term
    simp only [m₁, m₂, m₄, m₅, OMA.S_mo_416101_c2.E₁, OMA.S_mo_416101_c2.E₂]
    field_simp
    rw [hden]; ring
