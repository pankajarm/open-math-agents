import OMAStatements.S_mo_465941
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

theorem OMA.solution : type_of% @OMA.S_mo_465941.main := by
  intro E _ _ b u u' t hb hu
  have h0 : HasDerivAt (fun s => b (u s)) (b u') t :=
    (b.hasFDerivAt).comp_hasDerivAt t hu
  have h1 := h0.clm_apply hu
  have h2 : HasDerivAt (fun s => b (u s) (u s)) (2 * b u' (u t)) t := by
    have e : b u' (u t) + b (u t) u' = 2 * b u' (u t) := by
      rw [hb (u t) u']; ring
    rw [← e]; exact h1
  refine ⟨h2, ?_⟩
  rw [h2.deriv]; ring
