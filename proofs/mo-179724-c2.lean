import OMAStatements.S_mo_179724_c2
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

open OMA.S_mo_179724_c2

theorem OMA.solution : type_of% @OMA.S_mo_179724_c2.main := by
  intro S _ q r
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    cases i <;> cases j <;>
      simp (disch := decide) [E, F, H, a, b, serre, sub_mul, mul_sub,
        Matrix.single_mul_single_of_ne] <;> abel
  · intro i
    unfold K H
    rw [smul_sub]
    simp only [sub_smul, one_smul]
    abel
  · intro A hE hF
    have p : Matrix.single 0 1 (1 : S) ∈ A := hE false
    have s : Matrix.single 1 2 (1 : S) ∈ A := hE true
    have t : Matrix.single 1 0 (1 : S) ∈ A := hF false
    have u : Matrix.single 2 1 (1 : S) ∈ A := hF true
    have word (i j : Fin 3) : Matrix.single i j (1 : S) ∈ A := by
      fin_cases i <;> fin_cases j
      · simpa using A.mul_mem p t
      · exact p
      · simpa using A.mul_mem p s
      · exact t
      · simpa using A.mul_mem t p
      · exact s
      · simpa using A.mul_mem u t
      · exact u
      · simpa using A.mul_mem u s
    intro x
    rw [Matrix.matrix_eq_sum_single x]
    refine A.sum_mem fun i _ => A.sum_mem fun j _ => ?_
    simpa [Matrix.smul_single] using A.smul_mem (word i j) (x i j)
