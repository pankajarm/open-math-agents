import OMAStatements.S_arxiv_1903_03869_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open OMA.S_arxiv_1903_03869_c2

private theorem power (a : ℝ) (n : Nat) : powJ (1,a) n = (1,n*a) := by
  induction n with
  | zero => simp [powJ]
  | succ n ih =>
    rw [powJ,ih]
    simp [mulJ,Nat.cast_succ]
    ring

private theorem coeff (n : Nat) (y : ℝ) :
    rhs n y = (n+2:ℝ)*(y+y⁻¹) + 20 - 2*n := by
  simp only [rhs,power,factors,mulJ,one_mul]
  norm_num
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_03869_c2.main := by
  intro n y hy
  refine ⟨?_, coeff n y, ?_⟩
  · rw [coeff]
    dsimp [genus,rr,mulJ]
    field_simp
    ring
  · rw [coeff,coeff,inv_inv]
    ring
