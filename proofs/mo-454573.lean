import OMAStatements.S_mo_454573
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_454573 in
theorem OMA.solution : type_of% @OMA.S_mo_454573.main := by
  intro V hV hV'
  have hd : ∀ x, HasDerivAt (gibbs V) (Real.exp (-V x) * -deriv V x) x := fun x =>
    ((hV x).hasDerivAt.neg).exp
  have hfun : deriv (gibbs V) = fun t => -(gibbs V t * deriv V t) := by
    funext t
    rw [(hd t).deriv]
    simp [gibbs]
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [hfun]; ring
  · rw [hfun, show (fun t => -(gibbs V t * deriv V t)) = -(fun t => gibbs V t * deriv V t) from rfl,
      deriv.neg]; ring
