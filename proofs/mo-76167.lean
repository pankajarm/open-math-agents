import OMAStatements.S_mo_76167
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_76167.main := by
  classical
  intro X Y _ _
  refine ⟨?_, ?_, ?_⟩
  · intro A hA f₁ f₂ h₁ h₂
    refine ⟨fun x => if hx : x ∈ A then f₁ ⟨x, hx⟩ else f₂ ⟨x, hx⟩,
      ⟨Measurable.dite h₁ h₂ hA, fun x => by simp [x.2], fun x => dif_neg x.2⟩, ?_⟩
    rintro g ⟨_, hg1, hg2⟩
    funext x
    by_cases hx : x ∈ A
    · simpa [hx] using hg1 ⟨x, hx⟩
    · simpa [hx] using hg2 ⟨x, hx⟩
  · intro A hA y₀ f hf
    refine ⟨fun x => if hx : x ∈ A then f ⟨x, hx⟩ else (fun _ : (Aᶜ : Set X) => y₀) ⟨x, hx⟩,
      Measurable.dite hf measurable_const hA, fun x => by simp [x.2], fun x hx => dif_neg hx⟩
  · intro U hU
    exact ⟨disjointed U, MeasurableSet.disjointed hU, disjointed_subset U,
      disjoint_disjointed U, iUnion_disjointed⟩
