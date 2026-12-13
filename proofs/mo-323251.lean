import OMAStatements.S_mo_323251
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_323251 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323251.main) := by
  intro h
  have h1 := h id id differentiable_id rfl differentiable_id
    (by simp)
    (by simp)
  have e1 : covDeriv1 id = fun _ => (1:ℝ) := by
    funext x; simp [covDeriv1]
  have e2 : covDeriv2 id id = fun x => -x := by
    funext x; simp [covDeriv2, e1]
  simp [covDeriv3, e2] at h1
