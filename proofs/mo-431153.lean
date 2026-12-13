import OMAStatements.S_mo_431153
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_431153.main := by
  intro T t σ hts f g f' g' hf hg
  unfold OMA.S_mo_431153.HasDeltaDerivAt at *
  by_cases h : t < σ
  · rw [if_pos h] at hf hg
    rw [if_pos h, if_pos h, if_pos h]
    have hne : σ - t ≠ 0 := sub_ne_zero.2 (ne_of_gt h)
    subst hf hg
    refine ⟨?_, ?_, ?_⟩
    · field_simp; ring
    · field_simp; ring
    · field_simp; ring
  · rw [if_neg h] at hf hg
    rw [if_neg h, if_neg h, if_neg h]
    have hst : σ = t := le_antisymm (not_lt.1 h) hts
    subst hst
    refine ⟨hf.add hg, hf.mul hg, ?_⟩
    rw [add_comm]
    exact hf.mul hg
