import OMAStatements.S_arxiv_2604_26696
import Mathlib
namespace OMA_H_O
open OMA.S_arxiv_2604_26696
lemma r0 (c s : ℝ) (x : FrameVector) : rotate c s x 0 = c * x 0 - s * x 1 := rfl
lemma r1 (c s : ℝ) (x : FrameVector) : rotate c s x 1 = s * x 0 + c * x 1 := rfl
lemma r2 (c s : ℝ) (x : FrameVector) : rotate c s x 2 = c * x 2 - s * x 3 := rfl
lemma r3 (c s : ℝ) (x : FrameVector) : rotate c s x 3 = s * x 2 + c * x 3 := rfl
lemma w1 (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (x y : FrameVector) :
    wedgeCoord (rotate c s x) (rotate c s y) 2 3 = wedgeCoord x y 2 3 := by
  simp only [wedgeCoord, r2, r3]
  linear_combination (x 2 * y 3 - x 3 * y 2) * h
lemma w2 (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (x y : FrameVector) :
    wedgeCoord (rotate c s x) (rotate c s y) 0 1 = wedgeCoord x y 0 1 := by
  simp only [wedgeCoord, r0, r1]
  linear_combination (x 0 * y 1 - x 1 * y 0) * h
lemma w3 (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (x y : FrameVector) :
    wedgeCoord (rotate c s x) (rotate c s y) 0 2 + wedgeCoord (rotate c s x) (rotate c s y) 1 3
      = wedgeCoord x y 0 2 + wedgeCoord x y 1 3 := by
  simp only [wedgeCoord, r0, r1, r2, r3]
  linear_combination (x 0 * y 2 - x 2 * y 0 + x 1 * y 3 - x 3 * y 1) * h
lemma w4 (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (x y : FrameVector) :
    wedgeCoord (rotate c s x) (rotate c s y) 0 3 - wedgeCoord (rotate c s x) (rotate c s y) 1 2
      = wedgeCoord x y 0 3 - wedgeCoord x y 1 2 := by
  simp only [wedgeCoord, r0, r1, r2, r3]
  linear_combination (x 0 * y 3 - x 3 * y 0 - x 1 * y 2 + x 2 * y 1) * h
end OMA_H_O
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_26696.main := by
  intro lam σ c s h
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    simp only [OMA.S_arxiv_2604_26696.metric, OMA_H_O.r0, OMA_H_O.r1, OMA_H_O.r2, OMA_H_O.r3]
    linear_combination (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3) * h
  · intro x
    ext i
    fin_cases i <;>
      simp [OMA.S_arxiv_2604_26696.rotate, OMA.S_arxiv_2604_26696.complexStructure] <;> ring
  · intro x y z w
    simp only [OMA.S_arxiv_2604_26696.curvature, OMA_H_O.w1 c s h, OMA_H_O.w2 c s h,
      OMA_H_O.w3 c s h, OMA_H_O.w4 c s h]
