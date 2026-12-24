import OMAStatements.S_mo_356680
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_356680.main := by
  intro F B _ _ U a b e hU
  refine ⟨hU.preimage continuous_snd, ?_⟩
  let h : {q : F × B | q.2 ∈ U} ≃ₜ F × Set.Ioo a b :=
    { toFun := fun q => (q.1.1, e ⟨q.1.2, q.2⟩)
      invFun := fun p => ⟨(p.1, (e.symm p.2).1), (e.symm p.2).2⟩
      left_inv := fun q => by
        apply Subtype.ext
        simp
      right_inv := fun p => by simp
      continuous_toFun := by
        refine (continuous_fst.comp continuous_subtype_val).prodMk (e.continuous.comp ?_)
        exact (continuous_snd.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_fst.prodMk ?_) _
        exact continuous_subtype_val.comp (e.symm.continuous.comp continuous_snd) }
  refine ⟨h, fun q => rfl, fun q r => ?_⟩
  change e ⟨q.1.2, q.2⟩ = e ⟨r.1.2, r.2⟩ ↔ _
  rw [e.injective.eq_iff, Subtype.mk.injEq]
