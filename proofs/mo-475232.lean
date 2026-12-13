import OMAStatements.S_mo_475232
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_475232.main := by
  intro N _
  have h1 : ∀ (A : Type _) [CommGroup A] (χ : N →* A), commutator N ≤ χ.ker := by
    intro A _ χ
    exact Abelianization.commutator_subset_ker χ
  refine ⟨h1, ?_⟩
  intro x
  constructor
  · intro hx A _ χ
    exact Abelianization.commutator_subset_ker χ hx
  · intro h
    have := h (Abelianization N) Abelianization.of
    rw [← Abelianization.ker_of]
    exact this
