import OMAStatements.S_mo_44676
import Mathlib
-- Credit: @pankajarm
-- Uses Mathlib's CategoryTheory.Adjunction.map_injective and Adjunction.map_projective.

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_44676.main := by
  refine ⟨?_, ?_⟩
  · intro C D _ _ L R adj _ X hX
    exact adj.map_injective X hX
  · intro C D _ _ L R adj _ X hX
    exact adj.map_projective X hX
