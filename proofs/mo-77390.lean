import OMAStatements.S_mo_77390
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_77390.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro n M q z - ⟨hz, -, hres⟩
    have hr : OMA.S_mo_77390.residual M q z = 0 := by
      funext i
      exact hres i (Finset.notMem_empty i)
    refine ⟨hz, fun i => by rw [hr]; rfl, ?_⟩
    rw [hr, dotProduct_zero]
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_77390.exampleMatrix]
    · intro x hx
      have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        by_contra hneg
        apply hx
        have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
        have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
        have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
        funext i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
      simp [OMA.S_mo_77390.exampleMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      nlinarith [sq_nonneg (x 0 + 260 / 599 * x 1 + 370 / 599 * x 2),
        sq_nonneg (x 1 + 77510 / 147441 * x 2), sq_nonneg (x 2)]
  · refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num [OMA.S_mo_77390.examplePrimal]
    · intro i
      fin_cases i <;> norm_num [OMA.S_mo_77390.residual, OMA.S_mo_77390.exampleMatrix,
        OMA.S_mo_77390.examplePrimal, OMA.S_mo_77390.exampleOffset, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three]
    · norm_num [OMA.S_mo_77390.residual, OMA.S_mo_77390.exampleMatrix,
        OMA.S_mo_77390.examplePrimal, OMA.S_mo_77390.exampleOffset, Matrix.mulVec,
        dotProduct, Fin.sum_univ_succ]
  · rintro ⟨z, hz, -, hres⟩
    have e0 := hres 0 (Finset.notMem_empty _)
    have e1 := hres 1 (Finset.notMem_empty _)
    have e2 := hres 2 (Finset.notMem_empty _)
    simp [OMA.S_mo_77390.residual, OMA.S_mo_77390.exampleMatrix,
        OMA.S_mo_77390.exampleOffset, dotProduct, Fin.sum_univ_three] at e0 e1 e2
    linarith [hz 0, hz 1, hz 2]
