import OMAStatements.S_mo_159342
import Mathlib
-- Credit: @pankajarm

namespace OMA.P_mo_159342

open OMA.S_mo_159342

theorem main' : ∀ (A B C k1 k2 : ℕ), 0 < A → 0 < B → 0 < C →
    k1 + k2 = A * B * C →
    (∑ g : (grid A B C ≃g grid A B C),
      Fintype.card (MulAction.fixedBy (Set.powersetCard ((Fin A × Fin B) × Fin C) k1) g)) =
    Fintype.card (Quotient (MulAction.orbitRel (grid A B C ≃g grid A B C)
      (Set.powersetCard ((Fin A × Fin B) × Fin C) k1))) *
    Fintype.card (grid A B C ≃g grid A B C) := by
  intro A B C k1 k2 _ _ _ _
  convert MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (grid A B C ≃g grid A B C) (Set.powersetCard ((Fin A × Fin B) × Fin C) k1)

end OMA.P_mo_159342

theorem OMA.solution : type_of% @OMA.S_mo_159342.main := OMA.P_mo_159342.main'
