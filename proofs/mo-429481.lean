import OMAStatements.S_mo_429481
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429481.main := by
  refine ⟨?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_429481.frame] <;> fun_prop
  intro x hx
  have hk : (1 + x 2 ^ 2) ≠ 0 := by positivity
  set κ := (1 + x 2 ^ 2)⁻¹ with hκdef
  have hκ : κ * (1 + x 2 ^ 2) = 1 := inv_mul_cancel₀ hk
  refine ⟨?_, ?_⟩
  · intro v
    simp only [OMA.S_mo_429481.tangentPair, OMA.S_mo_429481.frame, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ]
    simp
    constructor
    · linear_combination -(x 0 * v 0 - x 1 * v 1) * hx
    · linear_combination -(x 0 * v 1 + x 1 * v 0) * hx
  · intro w hw
    obtain ⟨ht1, ht2⟩ := hw
    refine ⟨fun j => κ * ∑ i, OMA.S_mo_429481.frame x i j * w i, ?_, ?_⟩
    · funext i
      fin_cases i <;>
        simp [OMA.S_mo_429481.frame, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      · linear_combination w 0 * hκ + κ * ((x 0 ^ 3 + x 0 * x 1 ^ 2 - 2 * x 0) * ht1 + (- w 4) * hx)
      · linear_combination w 1 * hκ + κ * ((-x 1 * x 2 ^ 2 - x 1) * ht1 + (x 0 * x 1 * w 0 + x 1 ^ 2 * w 1 + x 1 * x 2 * w 2 + w 3) * hx)
      · linear_combination w 2 * hκ + κ * ((x 0 ^ 2 * x 2 + x 1 ^ 2 * x 2 - 2 * x 2) * ht1 + w 2 * hx)
      · linear_combination w 3 * hκ + κ * ((x 0 ^ 3 + x 0 * x 1 ^ 2 - 2 * x 0) * ht2 + w 1 * hx)
      · linear_combination w 4 * hκ + κ * ((-x 1 * x 2 ^ 2 - x 1) * ht2 + (x 0 * x 1 * w 3 + x 1 ^ 2 * w 4 + x 1 * x 2 * w 5 - w 0) * hx)
      · linear_combination w 5 * hκ + κ * ((x 0 ^ 2 * x 2 + x 1 ^ 2 * x 2 - 2 * x 2) * ht2 + w 5 * hx)
    · intro v hv
      subst hv
      funext j
      fin_cases j <;>
        simp [OMA.S_mo_429481.frame, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      · linear_combination -(v 0) * hκ - κ * (x 0 ^ 2 + x 1 ^ 2 - 1) * v 0 * hx
      · linear_combination -(v 1) * hκ - κ * (x 0 ^ 2 + x 1 ^ 2 - 1) * v 1 * hx
      · linear_combination -(v 2) * hκ - κ * v 2 * hx
      · linear_combination -(v 3) * hκ - κ * v 3 * hx

