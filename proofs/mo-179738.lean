import OMAStatements.S_mo_179738
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_179738.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · intro x y hxy
      simp only [OMA.S_mo_179738.plateau]
      split_ifs <;> linarith
    · simp only [OMA.S_mo_179738.plateau]; norm_num
    · simp only [OMA.S_mo_179738.plateau]; norm_num
  · intro a b c d e f h h'
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨h1', h2', h3', h4'⟩ := h'
    refine ⟨⟨by positivity, by nlinarith, by nlinarith, by nlinarith⟩, ?_⟩
    intro x
    simp only [OMA.S_mo_179738.plateau]
    split_ifs <;> ring
  · intro a b c h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
    intro x
    simp only [OMA.S_mo_179738.plateau]
    split_ifs <;> linarith
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h
    have h1 := congrFun h (3 / 10)
    have h2 := congrFun h (1 / 2)
    have h3 := congrFun h (7 / 10)
    simp only [OMA.S_mo_179738.plateau] at h1 h2 h3
    norm_num at h1 h2 h3
    rw [h1, h2, h3]
