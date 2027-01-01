import OMAStatements.S_arxiv_2004_01679_c2
import Mathlib

open OMA.S_arxiv_2004_01679_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2004_01679_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h1 : ((1 : ℝ), (0 : ℝ)) ∈ quadrant := by simp [quadrant]
    have h2 : ((0 : ℝ), (1 : ℝ)) ∈ quadrant := by simp [quadrant]
    have := h.2 h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [xi, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at this
    norm_num at this
  · intro h
    have h1 : ((0 : ℝ), (0 : ℝ)) ∈ quadrant := by simp [quadrant]
    have h2 : ((2 : ℝ), (2 : ℝ)) ∈ quadrant := by simp [quadrant]
    have := h.2 h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [xi, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at this
    norm_num at this
  · intro p q
    refine ⟨?_, fun a => ?_, fun b => ?_⟩
    · unfold L; ring
    · unfold L
      nlinarith [sq_nonneg (a - (p + q) / 2)]
    · unfold L
      nlinarith [sq_nonneg (b - (p - q) / 2)]
