import OMAStatements.S_mo_209900
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_209900.main := by
  intro F D g hD hF hU
  apply not_differentiableAt_abs_zero
  have := hasDerivAt_of_tendstoUniformlyOnFilter (l := atTop) (g := fun x : ℝ => |x|) hU
    (Eventually.of_forall (fun n => hD n.1 n.2)) (Eventually.of_forall hF)
  exact this.differentiableAt
