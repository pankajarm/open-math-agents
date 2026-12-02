import OMAStatements.S_mo_471139
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471139.main) := by
  intro H
  have h := H 0 1 1 1 0 (by decide) (by decide)
  exact absurd h (by decide)
