import OMAStatements.S_mo_76496
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_76496.main :=
  ⟨Ultrafilter.of Filter.cofinite, Ultrafilter.of_le _⟩
