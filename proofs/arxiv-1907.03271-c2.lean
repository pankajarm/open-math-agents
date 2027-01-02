import OMAStatements.S_arxiv_1907_03271_c2
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Set.Basic

open OMA.S_arxiv_1907_03271_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_03271_c2.main := by
  classical
  intro A F k J U W u1 u2 w1 w2 p q e r f reflQ transQ natural split hf
  let g := fun i => if i ⊆ J then (f J).comp (r.comp (q i J)) else (0 : W i →ₗ[F] F)
  have sub : ∀ i, i ⊆ J → ∀ y, g i y = f J (r (q i J y)) := by
    intro i h y
    simp [g,h]
  have out : ∀ i, ¬ i ⊆ J → g i = 0 := by
    intro i h
    simp [g,h]
  refine ⟨g, ⟨⟨out, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro i j ij jj x
    rw [sub j jj, sub i (Set.Subset.trans ij jj), transQ i j J ij jj]
  · intro i x
    by_cases h : i ⊆ J
    · rw [sub i h, natural i J h, split, hf.2 i J h (Set.Subset.rfl)]
    · rw [out i h, hf.1 i h]
      rfl
  · intro y
    rw [sub J Set.Subset.rfl, reflQ]
  · rintro v ⟨hv,_,top⟩
    funext i
    by_cases h : i ⊆ J
    · apply LinearMap.ext
      intro x
      rw [← hv.2 i J h Set.Subset.rfl, top, sub i h]
    · rw [hv.1 i h, out i h]
