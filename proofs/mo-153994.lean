import OMAStatements.S_mo_153994
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_153994.main := by
  intro V _ _ G _
  refine ⟨G.isSymm_adjMatrix, fun v => by simp, fun u v h => by simp [h]⟩
