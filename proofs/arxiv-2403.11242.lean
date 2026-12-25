import OMAStatements.S_arxiv_2403_11242
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_11242.main := by
  intro e p w he hp hw
  have hs : Real.sqrt (p^2 + w^2) ^ 2 = p^2 + w^2 := Real.sq_sqrt (by positivity)
  have hpos : 0 < Real.sqrt (p^2 + w^2) := Real.sqrt_pos.2 (by positivity)
  have hp2 : 0 < p^2 := by positivity
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, OMA.S_arxiv_2403_11242.losslessPermittivity]
  constructor
  · rintro ⟨hx, hne, h⟩
    have hd : w^2 - x^2 ≠ 0 := sub_ne_zero.2 hne
    have h1 : 1 + p^2 / (w^2 - x^2) = 0 := (mul_eq_zero.1 h).resolve_left he.ne'
    have h2 : x^2 = p^2 + w^2 := by
      field_simp at h1
      linarith
    rw [← h2, Real.sqrt_sq hx.le]
  · intro h
    subst h
    have hd : w^2 - (p^2 + w^2) = -p^2 := by ring
    refine ⟨hpos, ?_, ?_⟩
    · rw [hs]
      intro h
      linarith
    · rw [hs, hd, div_neg, div_self hp2.ne']
      ring
