import OMAStatements.S_mo_339089
import Mathlib.Tactic
import Mathlib.Analysis.Normed.Operator.Basic

theorem OMA.solution : type_of% @OMA.S_mo_339089.main := by
  intro E _ _
  refine ⟨fun x => SeparationQuotient.norm_mk x, fun q => norm_eq_zero, fun x y => ?_, ?_, ?_⟩
  · rw [← sub_eq_zero, ← SeparationQuotient.mk_sub, SeparationQuotient.mk_eq_zero_iff]
  · exact isClosed_eq continuous_norm continuous_const
  · intro F _ _ f C hC hf
    let fc : E →L[ℝ] F := f.mkContinuous C hf
    have hins : ∀ x y, Inseparable x y → fc x = fc y := by
      intro x y hxy
      have h0 : ‖x - y‖ = 0 := by
        rw [← SeparationQuotient.mk_eq_zero_iff, SeparationQuotient.mk_sub, sub_eq_zero]
        exact SeparationQuotient.mk_eq_mk.mpr hxy
      have h2 : ‖f (x - y)‖ ≤ 0 := by
        have := hf (x - y); rw [h0, mul_zero] at this; exact this
      have h1 : f (x - y) = 0 := norm_le_zero_iff.mp h2
      rw [map_sub, sub_eq_zero] at h1
      exact h1
    let g : SeparationQuotient E →ₗ[ℝ] F := (SeparationQuotient.liftCLM fc hins).toLinearMap
    refine ⟨g, ⟨fun x => rfl, ?_⟩, ?_⟩
    · intro q
      obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
      show ‖f x‖ ≤ C * ‖SeparationQuotient.mk x‖
      rw [SeparationQuotient.norm_mk]
      exact hf x
    · rintro g' ⟨hg', _⟩
      apply LinearMap.ext
      intro q
      obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
      rw [hg']
      rfl
