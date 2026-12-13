import OMAStatements.S_mo_262884
import Mathlib
-- Credit: @pankajarm

open CategoryTheory

open OMA.S_mo_262884 in
theorem OMA.solution : type_of% @OMA.S_mo_262884.main := by
  intro C _ S T
  have gc : ∀ S T : Set (Arrow C), S ⊆ llp T ↔ T ⊆ rlp S := fun S T =>
    ⟨fun h g hg f hf => h hf g hg, fun h f hf g hg => h hg f hf⟩
  have h1 : ∀ S : Set (Arrow C), S ⊆ llp (rlp S) := fun S => (gc _ _).2 subset_rfl
  have h2 : ∀ S : Set (Arrow C), S ⊆ rlp (llp S) := fun S => (gc _ _).1 subset_rfl
  have a1 : ∀ S T : Set (Arrow C), S ⊆ T → llp T ⊆ llp S := fun S T h f hf g hg => hf g (h hg)
  have a2 : ∀ S T : Set (Arrow C), S ⊆ T → rlp T ⊆ rlp S := fun S T h f hf g hg => hf g (h hg)
  refine ⟨gc S T, ?_, ?_⟩
  · exact Set.Subset.antisymm (a1 _ _ (h2 S)) (h1 _)
  · exact Set.Subset.antisymm (a2 _ _ (h1 S)) (h2 _)
