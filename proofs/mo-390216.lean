import OMAStatements.S_mo_390216
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_390216.main := by
  intro a b ha hb a0 b0 h
  refine ⟨fun p => a p.1 + (b p.1 - a p.1) * p.2, ?_, ?_, ?_⟩
  · exact (ha.comp continuous_fst).add (((hb.comp continuous_fst).sub (ha.comp continuous_fst)).mul continuous_snd)
  · intro x; simp [a0, b0]
  · intro t
    have hne : b t - a t ≠ 0 := (sub_pos.2 (h t)).ne'
    refine ⟨by simp, by simp, ?_, ?_⟩
    · intro x y hxy
      exact mul_left_cancel₀ hne (add_left_cancel hxy)
    · intro y
      refine ⟨(y - a t) / (b t - a t), ?_⟩
      show a t + (b t - a t) * ((y - a t) / (b t - a t)) = y
      rw [mul_div_cancel₀ _ hne]; ring
