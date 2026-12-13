import OMAStatements.S_mo_279391
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_279391

theorem x207_su2_inv (A : SU2) (h : A * A = 1) (h1 : A ≠ 1) :
    (A.1.1 : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  have hm : (A.1.1 : Matrix (Fin 2) (Fin 2) ℂ) * A.1.1 = 1 := by
    have := congrArg (fun z : SU2 => (z.1.1 : Matrix (Fin 2) (Fin 2) ℂ)) h
    simpa using this
  have hdet : (A.1.1 : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := A.2
  set M := (A.1.1 : Matrix (Fin 2) (Fin 2) ℂ) with hM
  rw [Matrix.det_fin_two] at hdet
  have e00 := congrFun (congrFun hm 0) 0
  have e01 := congrFun (congrFun hm 0) 1
  have e10 := congrFun (congrFun hm 1) 0
  have e11 := congrFun (congrFun hm 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  have ht : (M 0 0 + M 1 1) ^ 2 = 4 := by
    linear_combination e00 + e11 + 2 * hdet
  have ht0 : M 0 0 + M 1 1 ≠ 0 := by
    intro h0; rw [h0] at ht; norm_num at ht
  have hb : M 0 1 = 0 := by
    have : M 0 1 * (M 0 0 + M 1 1) = 0 := by linear_combination e01
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h ht0
  have hc : M 1 0 = 0 := by
    have : M 1 0 * (M 0 0 + M 1 1) = 0 := by linear_combination e10
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h ht0
  rw [hb] at hdet e00 e11
  have had : M 0 0 = M 1 1 := by
    linear_combination (-(M 0 0)) * hdet + M 1 1 * e00
  have ha : M 0 0 = 1 ∨ M 0 0 = -1 := by
    have : (M 0 0 - 1) * (M 0 0 + 1) = 0 := by linear_combination e00
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · right; linear_combination h
  rcases ha with ha | ha
  · exfalso; apply h1
    apply Subtype.ext; apply Subtype.ext
    show M = 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, ha, ← had]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, ha, ← had]

def x207_D1 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, -1]
def x207_D2 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, -1, 1]

theorem x207_D1_mem : x207_D1 ∈ Matrix.unitaryGroup (Fin 3) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [x207_D1, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal]

theorem x207_D2_mem : x207_D2 ∈ Matrix.unitaryGroup (Fin 3) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [x207_D2, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal]

def x207_g1 : SO3 := ⟨⟨x207_D1, x207_D1_mem⟩, by
  show x207_D1.det = 1
  simp [x207_D1, Matrix.det_diagonal, Fin.prod_univ_three]⟩

def x207_g2 : SO3 := ⟨⟨x207_D2, x207_D2_mem⟩, by
  show x207_D2.det = 1
  simp [x207_D2, Matrix.det_diagonal, Fin.prod_univ_three]⟩

theorem x207_g1_sq : x207_g1 * x207_g1 = 1 := by
  apply Subtype.ext; apply Subtype.ext
  show x207_D1 * x207_D1 = 1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [x207_D1, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal]

theorem x207_g2_sq : x207_g2 * x207_g2 = 1 := by
  apply Subtype.ext; apply Subtype.ext
  show x207_D2 * x207_D2 = 1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [x207_D2, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal]

theorem x207_g1_ne : x207_g1 ≠ 1 := by
  intro h
  have := congrArg (fun z : SO3 => (z.1.1 : Matrix (Fin 3) (Fin 3) ℝ) 1 1) h
  simp [x207_g1, x207_D1] at this
  norm_num at this

theorem x207_g2_ne : x207_g2 ≠ 1 := by
  intro h
  have := congrArg (fun z : SO3 => (z.1.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0) h
  simp [x207_g2, x207_D2] at this
  norm_num at this

theorem x207_g12 : x207_g1 ≠ x207_g2 := by
  intro h
  have := congrArg (fun z : SO3 => (z.1.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0) h
  simp [x207_g1, x207_g2, x207_D1, x207_D2] at this
  norm_num at this

theorem x207_dis : ¬ Nonempty (SU2 ≃* SO3) := by
  rintro ⟨φ⟩
  have k1 : φ.symm x207_g1 * φ.symm x207_g1 = 1 := by rw [← map_mul, x207_g1_sq, map_one]
  have k2 : φ.symm x207_g2 * φ.symm x207_g2 = 1 := by rw [← map_mul, x207_g2_sq, map_one]
  have n1 : φ.symm x207_g1 ≠ 1 := by
    intro h; apply x207_g1_ne; simpa using congrArg φ h
  have n2 : φ.symm x207_g2 ≠ 1 := by
    intro h; apply x207_g2_ne; simpa using congrArg φ h
  have e1 := x207_su2_inv _ k1 n1
  have e2 := x207_su2_inv _ k2 n2
  have : φ.symm x207_g1 = φ.symm x207_g2 := by
    apply Subtype.ext; apply Subtype.ext; rw [e1, e2]
  exact x207_g12 (φ.symm.injective this)

end OMA.S_mo_279391

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279391.main) := OMA.S_mo_279391.x207_dis
