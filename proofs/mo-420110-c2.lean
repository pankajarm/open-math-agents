import OMAStatements.S_mo_420110_c2
import Mathlib

open Matrix
open scoped ComplexOrder

namespace HermSpec

theorem diag_single_mul (n : ℕ) (i j : Fin n) :
    diagonal (Pi.single i (1 : ℂ)) * diagonal (Pi.single j 1) =
      if i = j then diagonal (Pi.single i 1) else 0 := by
  rw [diagonal_mul_diagonal]
  split_ifs with h
  · subst h
    congr 1
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  · rw [← diagonal_zero]
    congr 1
    funext k
    by_cases hk : k = i
    · subst hk; simp [Ne.symm h]
    · simp [hk]

theorem sum_diag_single (n : ℕ) : ∑ i : Fin n, diagonal (Pi.single i (1 : ℂ)) = 1 := by
  ext a b
  simp [Matrix.sum_apply, diagonal, Pi.single_apply, one_apply]

theorem diag_eq_sum (n : ℕ) (d : Fin n → ℂ) :
    diagonal d = ∑ i, d i • diagonal (Pi.single i 1) := by
  ext a b
  simp [Matrix.sum_apply, diagonal, Pi.single_apply]

end HermSpec

theorem OMA.solution : type_of% @OMA.S_mo_420110_c2.main := by
  intro n A hA
  set U : Matrix (Fin n) (Fin n) ℂ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) with hUdef
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self _
  have key : ∀ i j, (U * diagonal (Pi.single i (1 : ℂ)) * star U) *
      (U * diagonal (Pi.single j 1) * star U) =
      if i = j then U * diagonal (Pi.single i 1) * star U else 0 := by
    intro i j
    have : (U * diagonal (Pi.single i (1 : ℂ)) * star U) * (U * diagonal (Pi.single j 1) * star U)
        = U * (diagonal (Pi.single i (1 : ℂ)) * diagonal (Pi.single j 1)) * star U := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, hU1, Matrix.one_mul]
    rw [this, HermSpec.diag_single_mul]
    split_ifs <;> simp
  refine ⟨hA.eigenvalues, fun i => U * diagonal (Pi.single i 1) * star U, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨by rw [key, if_pos rfl], ?_⟩
    rw [star_mul, star_mul, star_star, ← Matrix.mul_assoc]
    congr 2
    rw [star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  · intro i j h
    rw [key, if_neg h]
  · rw [← Finset.sum_mul, ← Finset.mul_sum, HermSpec.sum_diag_single, Matrix.mul_one, hU2]
  · conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, HermSpec.diag_eq_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hUdef]
  · intro hP i
    exact hP.eigenvalues_nonneg i
