import OMAStatements.S_mo_472437
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472437.main) := by
  intro h
  obtain ⟨c, hc, h2⟩ := h 0 inferInstance (fun _ _ => 0)
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    
  have := h2 (fun _ => 0)
  simp [OMA.S_mo_472437.loss] at this
  linarith
