import OMAStatements.S_mo_230836
import Mathlib
theorem OMA.mapD_mul {R : Type} [CommRing R] (D : Derivation ℤ R R) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) :
    (A * B).map D = A.map D * B + A * B.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem OMA.mapD_one {R : Type} [CommRing R] (D : Derivation ℤ R R) {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) R).map D = 0 := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

theorem OMA.solution : type_of% @OMA.S_mo_230836.main := by
  intro R _ D n x
  refine ⟨?_, fun g h => ?_⟩
  · simp [OMA.S_mo_230836.act, OMA.mapD_one]
  · simp only [OMA.S_mo_230836.act, mul_inv_rev, Units.val_mul, OMA.mapD_mul]
    have hh : ((h : Matrix (Fin n) (Fin n) R)) * ((h⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    simp only [add_mul, mul_add, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (h : Matrix (Fin n) (Fin n) R) (((h⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)), hh,
      Matrix.one_mul]
    abel

