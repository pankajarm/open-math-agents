import OMAStatements.S_mo_370366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_370366.main := by
  intro K V _ _ _ f g
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨LinearEquiv.ofLinearMap f g (LinearMap.ext h2) (LinearMap.ext h1), LinearEquiv.refl K V, ?_, ?_⟩
    · intro x; rfl
    · intro x; exact h2 x
  · rintro ⟨e₀, e₁, h1, h2⟩
    constructor
    · intro x
      apply e₀.injective
      rw [h2, h1]
    · intro x
      apply e₁.injective
      rw [h1, h2]
