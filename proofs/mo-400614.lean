import OMAStatements.S_mo_400614

namespace OMA.S_mo_400614.Sol1
open Matrix
end OMA.S_mo_400614.Sol1

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_400614.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ A B
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_400614.sym2Mat]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [OMA.S_mo_400614.sym2Mat, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
    · simp [OMA.S_mo_400614.sym2Mat, Matrix.trace_fin_three, Matrix.trace_fin_two,
        Matrix.det_fin_two]
      ring
    · simp [OMA.S_mo_400614.sym2Mat, Matrix.det_fin_three, Matrix.det_fin_two]
      ring
  · intro K _ A
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_400614.sym2Form]
    · simp [OMA.S_mo_400614.sym2Form, Matrix.det_fin_three]
      norm_num
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [OMA.S_mo_400614.sym2Mat, OMA.S_mo_400614.sym2Form, Matrix.mul_apply,
          Fin.sum_univ_succ, Matrix.det_fin_two] <;> ring
  · intro K _ α hα
    simp only [OMA.S_mo_400614.chi2, OMA.S_mo_400614.chi4]
    field_simp
    ring
  · intro K _ α X hα
    have h : α * α⁻¹ = 1 := mul_inv_cancel₀ hα
    have h2 : α ^ 2 * α⁻¹ ^ 2 = 1 := by rw [← mul_pow, h, one_pow]
    have h3 : α⁻¹ ^ 2 * α ^ 2 = 1 := by rw [mul_comm, h2]
    have h4 : α ^ 2 * α ^ 2 = α ^ 4 := by ring
    have h5 : α⁻¹ ^ 2 * α⁻¹ ^ 2 = α⁻¹ ^ 4 := by ring
    rw [h2, h3, h4, h5]
    ring
  · intro G K V W _ _ _ _ _ _ ρ σ τ ⟨v, hv⟩ hw ⟨e, he⟩
    apply hv
    apply e.injective
    rw [he, hw]
