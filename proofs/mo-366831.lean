import OMAStatements.S_mo_366831
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_366831.main := by
  have h2d : ∀ (K : Type) [Field K] (A : Matrix (Fin 2) (Fin 2) K),
      2 * A.det = A.trace ^ 2 - (A ^ 2).trace := by
    intro K _ A
    simp [Matrix.det_fin_two, Matrix.trace_fin_two, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ h2 A B
    refine ⟨h2d K A, fun ht hs => ?_⟩
    have hd : A.det = B.det := by
      apply mul_left_cancel₀ h2
      rw [h2d K A, h2d K B, ht, hs]
    rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, ht, hd]
  · intro K _ A
    simp [Matrix.det_fin_three, Matrix.trace_fin_three, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  · intro K _ A
    exact Matrix.charpoly_fin_two A
  · intro K _ n k g A
    rw [Units.conj_pow, Matrix.trace_units_conj]
