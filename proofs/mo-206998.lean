import OMAStatements.S_mo_206998
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_206998.main := by
  intro p n _ a c
  have h : (fun i => (OMA.S_mo_206998.minimizer p * a i).val) = fun _ => 0 := by
    funext i
    simp [OMA.S_mo_206998.minimizer]
  rw [h]
  simp
