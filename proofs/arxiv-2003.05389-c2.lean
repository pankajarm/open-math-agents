import OMAStatements.S_arxiv_2003_05389_c2
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2003_05389_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_05389_c2.main := by
  intro X _ _ Q F B D g z x nn error mono smooth step
  have contraction (n : Nat) : F (x (n+1))-F z ≤ (7/8)*(F (x n)-F z) := by
    obtain ⟨y,t,dy,proj,next⟩ := step n
    have ref := mono (x n) y
    rw [dy,sub_sub_cancel] at ref
    have estimated := smooth (x n) (y-x n) t
    rw [←next] at estimated
    have mult := congrArg (fun a : ℝ => t*a) proj
    have nonneg := mul_nonneg (sq_nonneg (t-1/2)) (nn (y-x n))
    linarith only [estimated,ref.1,ref.2,(error (x n)).2,proj,mult,nonneg]
  refine ⟨contraction,?_⟩
  intro ε ep
  have weighted (k : Nat) : ((k:ℝ)+8)*(F (x k)-F z) ≤ 8*(F (x 0)-F z) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      have positive : 0 ≤ F (x k)-F z := by linarith only [nn (x k-z),(error (x k)).1]
      have kp : (0:ℝ) ≤ k := Nat.cast_nonneg _
      have h := mul_le_mul_of_nonneg_left (contraction k) (show 0 ≤ (k:ℝ)+1+8 by linarith)
      linarith only [ih,h,positive,mul_nonneg kp positive]
  obtain ⟨N,hN⟩ := exists_nat_gt (32*(F (x 0)-F z)/ε)
  refine ⟨N,?_⟩
  intro n hn
  have big := (div_lt_iff₀ ep).mp hN
  have ne : (N:ℝ) ≤ n := Nat.cast_le.mpr hn
  have pos : 0 < (n:ℝ)+8 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  apply lt_of_not_ge
  intro bad
  have lo := mul_le_mul_of_nonneg_left bad pos.le
  linarith only [weighted n, big, mul_le_mul_of_nonneg_right ne ep.le, ep,
    mul_le_mul_of_nonneg_left (error (x n)).1 pos.le,lo]
