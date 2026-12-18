import OMAStatements.S_mo_130696
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_130696.main := by
  intro t ⟨B, hB⟩
  have h1 := hB (fun _ => 1) (fun _ => t) (fun _ => 0) (fun _ => 0)
    (differentiable_const _) (differentiable_const _) (differentiable_const _)
    (differentiable_const _) (by funext z; simp [OMA.S_mo_130696.tensorCoeff])
  have h2 := hB (fun _ => 1) (fun z => t - z) (fun z => z) (fun _ => 1)
    (differentiable_const _) ((differentiable_const _).sub differentiable_id)
    differentiable_id (differentiable_const _)
    (by funext z; simp [OMA.S_mo_130696.tensorCoeff])
  have e : OMA.S_mo_130696.tensorCoeff (fun _ => (1:ℂ)) (fun _ => t) (fun _ => 0) (fun _ => 0)
      = OMA.S_mo_130696.tensorCoeff (fun _ => 1) (fun z => t - z) (fun z => z) (fun _ => 1) := by
    funext z; simp [OMA.S_mo_130696.tensorCoeff]
  rw [e, h2] at h1
  have hd : deriv (fun z : ℂ => t - z) 0 = -1 := by
    rw [deriv_const_sub]; simp
  simp [hd] at h1
