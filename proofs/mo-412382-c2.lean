import OMAStatements.S_mo_412382_c2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open Matrix OMA.S_mo_412382_c2

theorem OMA.solution : type_of% @OMA.S_mo_412382_c2.main := by
  classical
  intro K X I _ m U R T lift i x hx
  let E : Matrix (Fin 2) (Fin 2) K := !![0, 1; -1, 0]
  have pow_mul (A B : Matrix (Fin 2) (Fin 2) K) :
      tensorPower m (A * B) = tensorPower m A * tensorPower m B := by
    apply Matrix.ext
    intro u v
    simp only [tensorPower, Matrix.of_apply, Matrix.mul_apply]
    rw [Fintype.prod_sum]
    simp only [Finset.prod_mul_distrib]
  have scale (A : Matrix (Fin 2) (Fin 2) K) :
      (tensorPower m A)ᵀ * tensorPower m E * tensorPower m A =
      (A.det ^ m) • tensorPower m E := by
    have basic : Aᵀ * E * A = A.det • E := by
      apply Matrix.ext
      intro u v
      fin_cases u <;> fin_cases v <;>
        simp [E, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring
    have tr : (tensorPower m A)ᵀ = tensorPower m Aᵀ := rfl
    rw [tr, ← pow_mul, ← pow_mul, basic]
    apply Matrix.ext
    intro u v
    simp [tensorPower, Finset.prod_mul_distrib]
  let pair (a b : Word m → K) := a ⬝ᵥ tensorPower m E *ᵥ b
  have change (A : Matrix (Fin 2) (Fin 2) K) (a b : Word m → K) :
      pair (tensorPower m A *ᵥ a) (tensorPower m A *ᵥ b) = A.det ^ m * pair a b := by
    unfold pair
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      scale, smul_mulVec, dotProduct_smul, smul_eq_mul]
  obtain ⟨f,fr,fg,fx⟩ := lift i x hx 0
  obtain ⟨g,gr,gg,gx⟩ := lift i x hx 1
  refine ⟨fun j y => pair (f j y) (g j y), ?_, ?_, ?_⟩
  · intro j
    have expn : (fun y => pair (f j y) (g j y)) =
        ∑ u : Word m, (fun y => f j y u) *
          ∑ v : Word m, (algebraMap K (X → K) (tensorPower m E u v)) *
            (fun y => g j y v) := by
      funext y
      simp [pair, Matrix.mulVec, dotProduct, Finset.sum_apply]
    dsimp only
    rw [expn]
    apply (R j).sum_mem
    intro u _
    apply (R j).mul_mem (fr j u)
    apply (R j).sum_mem
    intro v _
    exact (R j).mul_mem ((R j).algebraMap_mem _) (gr j v)
  · intro j l y hj hl
    dsimp only
    rw [fg j l y hj hl, gg j l y hj hl]
    exact change _ _ _
  · dsimp only
    rw [fx, gx]
    simp [pair, Matrix.mulVec, tensorPower, E]
