import OMAStatements.S_mo_491065
import Mathlib

def OMA.W206.E (Γ : Finset (Fin 4)) (a : Fin 4) : Prop := Γ ⊆ {2} ∨ ∃ x ∈ Γ, x ≤ a

instance OMA.W206.decE (Γ : Finset (Fin 4)) (a : Fin 4) : Decidable (OMA.W206.E Γ a) := by
  unfold OMA.W206.E; infer_instance

theorem OMA.solution : type_of% @OMA.S_mo_491065.main := by
  refine ⟨OMA.W206.E, ?_, ⟨{2}, 1, 0, by decide +kernel, by decide +kernel⟩,
    ⟨1, 2, 0, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
  unfold OMA.S_mo_491065.Rules OMA.S_mo_491065.implication
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
