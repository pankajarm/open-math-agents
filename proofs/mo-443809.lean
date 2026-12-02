import OMAStatements.S_mo_443809
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443809.main) := by
  intro h
  obtain ⟨c, hc⟩ := h 2 !![1, 0; 0, -1] (by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]; norm_num)
  have h1 := hc (1 - c) (by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, Algebra.algebraMap_eq_smul_one]
    have : (1 - c) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (1 - c • !![1, 0; 0, -1]) = !![0, 0; 0, -2 * c] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [this, Matrix.det_fin_two_of]; simp)
  have h2 := hc (1 + c) (by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, Algebra.algebraMap_eq_smul_one]
    have : (1 + c) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (1 - c • !![1, 0; 0, -1]) = !![2 * c, 0; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [this, Matrix.det_fin_two_of]; simp)
  have : ‖(1 - c) + (1 + c)‖ ≤ ‖1 - c‖ + ‖1 + c‖ := norm_add_le _ _
  have e : (1 - c) + (1 + c) = (2 : ℂ) := by ring
  rw [e] at this
  norm_num at this
  linarith
