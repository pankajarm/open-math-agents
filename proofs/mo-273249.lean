import OMAStatements.S_mo_273249
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_273249.main := by
  intro C G W π ω iso s h1 h2 q
  have key : ∀ x y, q x = q y → ω x = ω y := fun x y h =>
    h2 x y (h1 x y (Quotient.exact h))
  refine ⟨fun r => ω (Classical.choose r.2), ?_, ?_⟩
  · intro x
    exact key _ _ (Classical.choose_spec (⟨x, rfl⟩ : ∃ y, q y = q x))
  · intro g hg
    funext ⟨v, x, hx⟩
    subst hx
    rw [hg x]
    exact (key _ _ (Classical.choose_spec (⟨x, rfl⟩ : ∃ y, q y = q x))).symm
