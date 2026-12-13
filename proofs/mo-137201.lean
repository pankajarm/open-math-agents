import OMAStatements.S_mo_137201
import Mathlib
-- Credit: @pankajarm
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_137201.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C _ X Y f g h1 h2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [reassoc_of% h1, reassoc_of% h2, h1, h2]
  · exact ⟨@Limits.IsInitial.ofUnique (Fin 2) (Preorder.smallCategory (Fin 2)) 0
      (fun Y => ⟨⟨homOfLE (Fin.zero_le Y)⟩, fun _ => Subsingleton.elim _ _⟩)⟩
  · exact ⟨@Limits.IsTerminal.ofUnique (Fin 2) (Preorder.smallCategory (Fin 2)) 1
      (fun Y => ⟨⟨homOfLE (Fin.le_last Y)⟩, fun _ => Subsingleton.elim _ _⟩)⟩
