import OMAStatements.S_mo_491013
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491013.main) := by
  intro h
  have h1 := (h 0 1 le_rfl).mpr (Nat.zero_le 1)
  have h2 := h1.ne_zero (1 : Equiv.Perm (Fin 0))
  apply h2
  ext f
  exact (IsEmpty.false (f 0)).elim
