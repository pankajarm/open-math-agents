import OMAStatements.S_arxiv_2311_04347_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2311_04347_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_04347_c2.main := by
  intro b m₂ m₄ J tail hb hz hr h2 h4 hi
  have a := hr 0
  have c := hr 1
  have d := hr 2
  have e := hr 3
  norm_num [hz] at a c d e
  have j1 : J 1 = b := by linarith
  have j2 : J 2 = (2*b+1)*b/2 := by rw [j1] at c; linarith
  have j3 : J 3 = (2*b+2)*((2*b+1)*b/2)/2 := by rw [j2] at d; linarith
  have j4 : J 4 = (2*b+3)*((2*b+2)*((2*b+1)*b/2)/2)/2 := by rw [j3] at e; linarith
  have u : m₂ = b/2 := by rw [h2,j1,j2]; ring
  have v : m₄ = b*(3*b+1)/4 := by rw [h4,j1,j2,j3,j4]; ring
  refine ⟨u,v,?_⟩
  intro T ht
  have bound := hi (-(2*b^2)) (8*b) (-1) (16*b^2) T (by
    intro x
    unfold outside
    split
    · nlinarith [sq_nonneg (x^2-4*b)]
    · rename_i hn
      have h : 4*x^2 ≤ b := by linarith [le_of_not_gt hn]
      nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ b by linarith), sq_nonneg (x^2)])
  rw [u,v] at bound
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 16*b^2 by nlinarith)
  nlinarith [mul_nonneg (show 0 ≤ b by linarith) (show 0 ≤ b-1 by linarith)]
