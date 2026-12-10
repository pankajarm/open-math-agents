import OMAStatements.S_mo_337658
import Mathlib

/- Counterexample: n = 0, k = 0, c = 1. The left side is c of the empty set, which is 1,
while the right side is an empty sum over Fin 0, which is 0. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337658.main) := by
  intro h
  obtain ⟨m, w, L, hx⟩ := h 0 0 (fun _ => 1)
  have := hx (fun _ => 0)
  simp [OMA.S_mo_337658.squareFreeForm] at this
