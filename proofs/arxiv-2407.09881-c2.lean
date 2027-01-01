import OMAStatements.S_arxiv_2407_09881_c2
import Mathlib

namespace W03Knot

open Polynomial OMA.S_arxiv_2407_09881_c2

theorem eq_rev {F : Type} [Field F] {d : ℕ} (A : Matrix (Fin d) (Fin d) F) :
    meridianFactor A = (-1) ^ d * A.charpolyRev := by
  unfold meridianFactor Matrix.charpolyRev
  rw [show ((X : F[X]) • A.map C - 1 : Matrix (Fin d) (Fin d) F[X]) = -(1 - X • A.map C) by abel,
    Matrix.det_neg, Fintype.card_fin]

theorem all (F : Type) [Field F] (d : ℕ) (A : Matrix (Fin d) (Fin d) F) (hA : A.det ≠ 0) :
    (meridianFactor A).natDegree = d ∧ (meridianFactor A).leadingCoeff = A.det ∧
    (meridianFactor A).coeff 0 = (-1) ^ d ∧
    ∀ N D : F[X], N ≠ 0 → D ≠ 0 →
      ((N ^ 2 * meridianFactor A).natDegree : ℤ) - (D ^ 2).natDegree =
        2 * ((N.natDegree : ℤ) - D.natDegree) + d := by
  have hc0 : A.charpoly.coeff 0 = (-1) ^ d * A.det := by
    have := Matrix.det_eq_sign_charpoly_coeff A
    rw [Fintype.card_fin] at this
    rw [this, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
  have hc0ne : A.charpoly.coeff 0 ≠ 0 := by
    rw [hc0]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hA
  have htr : A.charpoly.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr hc0ne)
  have hdeg : A.charpolyRev.natDegree = d := by
    rw [← Matrix.reverse_charpoly, reverse_natDegree, htr, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]; rfl
  have hlead : A.charpolyRev.leadingCoeff = (-1) ^ d * A.det := by
    rw [← Matrix.reverse_charpoly, reverse_leadingCoeff, trailingCoeff, htr, hc0]
  have hu : ((-1 : F[X]) ^ d) = C ((-1) ^ d) := by simp
  have hnd : (meridianFactor A).natDegree = d := by
    rw [eq_rev, hu, natDegree_C_mul (pow_ne_zero _ (by norm_num)), hdeg]
  refine ⟨hnd, ?_, ?_, ?_⟩
  · rw [eq_rev, hu, leadingCoeff_C_mul_of_isUnit (by simp), hlead, ← mul_assoc, ← pow_add,
      ← two_mul, pow_mul]; simp
  · rw [eq_rev, hu, coeff_C_mul, coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev, mul_one]
  · intro N D hN hD
    have hq : meridianFactor A ≠ 0 := by
      intro h
      have : (meridianFactor A).leadingCoeff = 0 := by rw [h]; simp
      rw [eq_rev, hu, leadingCoeff_C_mul_of_isUnit (by simp), hlead] at this
      exact hA (by simpa using this)
    rw [natDegree_mul (pow_ne_zero _ hN) hq, natDegree_pow, natDegree_pow, hnd]
    push_cast; ring

end W03Knot

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_09881_c2.main := by
  intro F _ d A hA
  exact W03Knot.all F d A hA
