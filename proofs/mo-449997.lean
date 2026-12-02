import OMAStatements.S_mo_449997
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449997.main) := by
  intro h
  have := (h 2 ⊥).2 (fun e he => by simp at he)
  have h2 := this 0 (fun i => i.elim0) (fun i => i.elim0) (by
    ext a b; simp)
  simp at h2
