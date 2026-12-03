import OMAStatements.S_mo_307750
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_307750.main := by
  intro y
  have h1 : deriv (fun x : ℝ => (x + y - 1) ^ 2) = fun x => 2 * (x + y - 1) := by
    funext x
    have : HasDerivAt (fun x : ℝ => (x + y - 1) ^ 2) (2 * (x + y - 1)) x :=
      ((((hasDerivAt_id x).add_const y).sub_const 1).pow 2).congr_deriv (by simp)
    exact this.deriv
  have h2 : deriv (fun x : ℝ => 2 * (x + y - 1)) = fun _ => 2 := by
    funext x
    have : HasDerivAt (fun x : ℝ => 2 * (x + y - 1)) 2 x :=
      ((((hasDerivAt_id x).add_const y).sub_const 1).const_mul 2).congr_deriv (by simp)
    exact this.deriv
  refine ⟨by ring, ?_, ?_⟩
  · rw [h1, h2]
  · simp
