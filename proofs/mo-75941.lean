import OMAStatements.S_mo_75941
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_75941.main := by
  intro G α _ N hN ϑ hϑ
  refine ⟨{ carrier := {g : G | ∀ h : N, ϑ ⟨g * h.1 * g⁻¹, hN.conj_mem h.1 h.2 g⟩ = ϑ h}
            mul_mem' := ?_
            one_mem' := ?_
            inv_mem' := ?_ }, fun g => Iff.rfl, ?_⟩
  · intro a b ha hb h
    have e1 := ha ⟨b * h.1 * b⁻¹, hN.conj_mem h.1 h.2 b⟩
    have e2 := hb h
    rw [← e2, ← e1]
    congr 1
    apply Subtype.ext
    simp [mul_assoc, mul_inv_rev]
  · intro h
    congr 1
    apply Subtype.ext
    simp
  · intro a ha h
    have e := ha ⟨a⁻¹ * h.1 * a⁻¹⁻¹, hN.conj_mem h.1 h.2 a⁻¹⟩
    rw [← e]
    congr 1
    · apply Subtype.ext
      simp [mul_assoc]
  · intro g hg h
    have := hϑ h ⟨g, hg⟩
    exact this
