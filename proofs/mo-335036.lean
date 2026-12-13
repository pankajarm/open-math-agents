import OMAStatements.S_mo_335036
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_335036.main := by
  intro G _
  have hc : IsClosed (OMA.S_mo_335036.charSet G) := by
    have : OMA.S_mo_335036.charSet G =
        {f : G → Circle | f 0 = 1} ∩ ⋂ x : G, ⋂ y : G, {f | f (x + y) = f x * f y} := by
      ext f
      simp [OMA.S_mo_335036.charSet]
    rw [this]
    refine IsClosed.inter (isClosed_eq (continuous_apply 0) continuous_const) ?_
    refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
    exact isClosed_eq (continuous_apply _) ((continuous_apply x).mul (continuous_apply y))
  have hk : IsCompact (OMA.S_mo_335036.charSet G) := hc.isCompact
  exact ⟨hc, hk, isCompact_iff_compactSpace.mp hk, inferInstance⟩
