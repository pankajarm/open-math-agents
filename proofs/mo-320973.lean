import OMAStatements.S_mo_320973
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_320973.main := by
  refine ⟨fun a => Tropical.add_self a, fun a b h => Tropical.add_eq_zero_iff.mp h, ?_⟩
  intro S R _ _ hS ⟨f, hf⟩ x y
  have h0 : ∀ z : S, z = 0 := fun z => hf (by
    have hz := congrArg f (hS z)
    rw [map_add] at hz
    rw [map_zero]
    simpa using hz)
  rw [h0 x, h0 y]
