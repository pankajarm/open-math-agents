import OMAStatements.S_mo_306825
import Mathlib
-- Credit: @pankajarm

namespace OMA.X212w8A

lemma deriv_psr (u : ℝ) : deriv OMA.S_mo_306825.pseudosphereRadius u = -Real.exp (-u) := by
  have h : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-u) * (-1)) u :=
    (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
  have : OMA.S_mo_306825.pseudosphereRadius = fun x : ℝ => Real.exp (-x) := rfl
  rw [this, h.deriv]; ring

end OMA.X212w8A

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306825.main) := by
  rintro ⟨u, -, h⟩
  unfold OMA.S_mo_306825.parallelGeodesicCurvature at h
  rw [OMA.X212w8A.deriv_psr] at h
  have hp : (0:ℝ) < Real.exp (-u) := Real.exp_pos _
  unfold OMA.S_mo_306825.pseudosphereRadius at h
  rw [neg_neg, div_self hp.ne'] at h
  exact one_ne_zero h
