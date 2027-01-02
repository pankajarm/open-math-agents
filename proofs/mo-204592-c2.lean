import OMAStatements.S_mo_204592_c2
import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

open OMA.S_mo_204592_c2

private theorem cyc (x y : M) : tr (x*y) = tr (y*x) := by
  simp only [tr, Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp [mul_comm]

private theorem sub (x y : M) : tr (x-y) = tr x - tr y := by
  simp only [tr, Matrix.sub_apply, Finset.sum_sub_distrib]

private theorem mext {x y : M} :
    x 0 0 = y 0 0 →
    x 0 1 = y 0 1 →
    x 0 2 = y 0 2 →
    x 1 0 = y 1 0 →
    x 1 1 = y 1 1 →
    x 1 2 = y 1 2 →
    x 2 0 = y 2 0 →
    x 2 1 = y 2 1 →
    x 2 2 = y 2 2 → x = y := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private noncomputable def blk (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℝ) : M :=
  Matrix.of ![![a0,a1,a2],![a3,a4,a5],![a6,a7,a8]]

private theorem bracketBlocks (a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : ℝ) :
    br (blk a0 a1 a2 a3 a4 a5 a6 a7 a8) (blk b0 b1 b2 b3 b4 b5 b6 b7 b8) =
    blk (a0*b0 + a1*b3 + a2*b6 - (b0*a0 + b1*a3 + b2*a6))
      (a0*b1 + a1*b4 + a2*b7 - (b0*a1 + b1*a4 + b2*a7))
      (a0*b2 + a1*b5 + a2*b8 - (b0*a2 + b1*a5 + b2*a8))
      (a3*b0 + a4*b3 + a5*b6 - (b3*a0 + b4*a3 + b5*a6))
      (a3*b1 + a4*b4 + a5*b7 - (b3*a1 + b4*a4 + b5*a7))
      (a3*b2 + a4*b5 + a5*b8 - (b3*a2 + b4*a5 + b5*a8))
      (a6*b0 + a7*b3 + a8*b6 - (b6*a0 + b7*a3 + b8*a6))
      (a6*b1 + a7*b4 + a8*b7 - (b6*a1 + b7*a4 + b8*a7))
      (a6*b2 + a7*b5 + a8*b8 - (b6*a2 + b7*a5 + b8*a8)) := by
  apply mext <;> simp only [br, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three] <;> rfl

private theorem addBlocks (a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : ℝ) :
    blk a0 a1 a2 a3 a4 a5 a6 a7 a8 + blk b0 b1 b2 b3 b4 b5 b6 b7 b8 =
    blk (a0+b0) (a1+b1) (a2+b2) (a3+b3) (a4+b4) (a5+b5) (a6+b6) (a7+b7) (a8+b8) := by
  apply mext <;> rfl

private theorem eBlk : E = blk 0 1 0 0 0 1 0 0 0 := rfl
private theorem fBlk : F = blk 0 0 0 2 0 0 0 2 0 := rfl
private theorem hBlk : H = blk 2 0 0 0 0 0 0 0 (-2) := rfl
private theorem wBlk (a b c d e : ℝ) :
    W a b c d e = blk (2*c) (-2*b) a (4*d) (-4*c) (2*b) (4*e) (-4*d) (2*c) := rfl

theorem OMA.solution : type_of% @OMA.S_mo_204592_c2.main := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x y
    exact ⟨by rw [br,sub,cyc,sub_self],cyc x y⟩
  · intro x y z
    constructor
    · unfold br
      noncomm_ring
    · rw [br,br,sub_mul,mul_sub,sub,sub,mul_assoc,mul_assoc,cyc y,mul_assoc]
  · intro x h e
    have h' := e (Matrix.transpose x) h
    have hs : ∑ i, ∑ j, x i j * x i j = 0 := by
      simpa only [tr,Matrix.mul_apply,Matrix.transpose_apply] using h'
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg (fun j _ => mul_self_nonneg (x i j)))).mp hs i
      (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_self_nonneg (x i j))).mp hi j (Finset.mem_univ j)
    exact (mul_self_eq_zero.mp hj)
  · refine ⟨?_,?_,?_⟩ <;>
      simp only [eBlk,fBlk,hBlk,bracketBlocks,addBlocks] <;> congr 1 <;> ring
  · intro a b c d e
    refine ⟨?_,?_,?_,?_⟩
    · rw [tr,Fin.sum_univ_three]
      change 2*c + -4*c + 2*c = 0
      ring
    all_goals
      simp only [eBlk,fBlk,hBlk,wBlk,bracketBlocks] <;> congr 1 <;> ring
  · simp only [hBlk,wBlk,bracketBlocks,addBlocks] <;> congr 1 <;> ring
