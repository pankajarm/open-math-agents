import OMAStatements.S_mo_414606

open OMA.S_mo_414606

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414606.main) := by
  intro h
  have h0 := h [[2], [1], [1]] (by decide) (by decide) 2 (fun _ => 1)
  revert h0
  decide
