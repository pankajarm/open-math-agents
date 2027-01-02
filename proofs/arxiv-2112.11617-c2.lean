import OMAStatements.S_arxiv_2112_11617_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2112_11617_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_11617_c2.main := by
  intro x y z c22 c4 b β scale hx hy dim euler hc4 hc22 graph norm pos
  have mid : z = 46 + 10*x - y := by
    linarith only [euler, hc4]
  have quad : (x-23)*(x+4) + 2*y ≤ 0 := by
    linarith only [mid, dim]
  have upper : x ≤ 23 := by
    apply le_of_not_gt
    intro h
    have left : 0 < x-23 := sub_pos.mpr h
    have right : 0 < x+4 := by linarith only [hx]
    linarith only [quad, hy, mul_pos left right]
  have value : b = -512 + 16*x - 4*y := by
    linarith only [hc4, hc22, graph]
  have neg : b ≤ -144 := by
    linarith only [upper, hy, value]
  refine ⟨upper, neg, ?_, ?_⟩
  · constructor
    · intro he
      constructor <;> linarith only [upper, hy, value, he]
    · rintro ⟨rfl, rfl⟩
      linarith only [value]
  · apply lt_of_not_ge
    intro hβ
    have nonneg := mul_nonneg pos.le hβ
    linarith only [norm, neg, nonneg]
