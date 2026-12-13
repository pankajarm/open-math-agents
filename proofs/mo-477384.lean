import OMAStatements.S_mo_477384
import Mathlib
-- Credit: @pankajarm
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_477384.main := by
  intro P _
  refine ⟨fun x y => inferInstance, fun x₀ => ⟨fun ⟨h⟩ y => leOfHom (h.to y), fun h => ⟨?_⟩⟩,
    fun x₁ => ⟨fun ⟨h⟩ y => leOfHom (h.from y), fun h => ⟨?_⟩⟩⟩
  · exact IsInitial.ofUniqueHom (fun y => homOfLE (h y)) (fun _ _ => Subsingleton.elim _ _)
  · exact IsTerminal.ofUniqueHom (fun y => homOfLE (h y)) (fun _ _ => Subsingleton.elim _ _)
