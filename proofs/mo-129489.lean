import OMAStatements.S_mo_129489
import Mathlib
-- Credit: @pankajarm

theorem OMA.repr_129489 {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (Matrix.stdBasis R (Fin n) (Fin n)).repr A (i, j) = A i j := by
  simp [Matrix.stdBasis]

theorem OMA.entry_129489 {R : Type*} [CommRing R] {n : ℕ} (P Q : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (P * Matrix.single i j (1 : R) * Q) i j = P i i * Q j j := by
  simp only [Matrix.mul_apply, Matrix.single_apply, ite_and]
  simp [Finset.sum_ite_eq]

theorem OMA.trace_formula_129489 {R : Type*} [CommRing R] {n : ℕ}
    (f : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R) :
    LinearMap.trace R _ f = ∑ i : Fin n, ∑ j : Fin n, f (Matrix.single i j 1) i j := by
  rw [LinearMap.trace_eq_matrix_trace R (Matrix.stdBasis R (Fin n) (Fin n)), Matrix.trace]
  rw [Fintype.sum_prod_type]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, OMA.repr_129489, Matrix.stdBasis_eq_single]

theorem OMA.sandwich_129489 {R : Type*} [CommRing R] {n : ℕ} (P Q : Matrix (Fin n) (Fin n) R) :
    ∑ i : Fin n, ∑ j : Fin n, (P * Matrix.single i j (1 : R) * Q) i j = P.trace * Q.trace := by
  simp only [OMA.entry_129489, Matrix.trace, Matrix.diag, Finset.sum_mul_sum]

theorem OMA.solution : type_of% @OMA.S_mo_129489.main := by
  intro R _ n X Y hX hY
  rw [OMA.trace_formula_129489]
  have key : ∀ i j : Fin n, (OMA.S_mo_129489.ad X ∘ₗ OMA.S_mo_129489.ad Y) (Matrix.single i j 1) i j
      = ((X * Y) * Matrix.single i j (1 : R) * (1 : Matrix (Fin n) (Fin n) R)) i j - (X * Matrix.single i j (1 : R) * Y) i j
        - (Y * Matrix.single i j (1 : R) * X) i j + ((1 : Matrix (Fin n) (Fin n) R) * Matrix.single i j (1 : R) * (Y * X)) i j := by
    intro i j
    simp only [LinearMap.comp_apply, OMA.S_mo_129489.ad, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Matrix.sub_apply, ← Matrix.sub_apply, ← Matrix.add_apply]
    refine congrFun (congrFun ?_ i) j
    noncomm_ring
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, OMA.sandwich_129489, hX, hY,
    Matrix.trace_one, Fintype.card_fin, Matrix.trace_mul_comm Y X]
  ring
