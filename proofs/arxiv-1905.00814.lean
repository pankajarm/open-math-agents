import OMAStatements.S_arxiv_1905_00814
import Mathlib

open Complex

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_00814.main := by
  intro h z d1 d2
  refine ⟨?_, ?_⟩
  · rw [← LinearMap.det_toMatrix Complex.basisOneI]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI, d1, d2]
  · rw [Matrix.det_fin_two_of]
    have e1 : ‖(d1 - I * d2) / 2‖ ^ 2 = Complex.normSq ((d1 - I * d2) / 2) := by
      rw [Complex.normSq_eq_norm_sq]
    have e2 : ‖(d1 + I * d2) / 2‖ ^ 2 = Complex.normSq ((d1 + I * d2) / 2) := by
      rw [Complex.normSq_eq_norm_sq]
    rw [e1, e2]
    simp [Complex.normSq_apply]
    ring
