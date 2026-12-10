import OMAStatements.S_mo_426031
import Mathlib

open Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426031.main) := by
  intro h
  have hJ : (!![1, 1; -2, -1] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 1; -2, -1] = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hA : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ).transpose * !![1, 0; 0, -1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hL : OMA.S_mo_426031.linearPart (!![1, 1; -2, -1] : Matrix (Fin 2) (Fin 2) ℝ)
      !![1, 0; 0, -1] = !![-1, -1; 2, 1] := by
    unfold OMA.S_mo_426031.linearPart
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hker : ∀ v : Fin 2 → ℝ,
      (OMA.S_mo_426031.linearPart (!![1, 1; -2, -1] : Matrix (Fin 2) (Fin 2) ℝ)
        !![1, 0; 0, -1]).transpose *ᵥ v = 0 ↔
      v ∈ Submodule.span ℝ (Set.range (Fin.elim0 : Fin 0 → Fin 2 → ℝ)) := by
    intro v
    rw [hL, Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot]
    constructor
    · intro hv
      have h0 := congrFun hv 0
      have h1 := congrFun hv 1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
      have h1' : v 1 = 0 := by linarith
      have h0' : v 0 = 0 := by linarith
      ext i; fin_cases i
      · simpa using h0'
      · simpa using h1'
    · rintro rfl; simp
  have := h 2 0 !![1, 1; -2, -1] !![1, 0; 0, -1] Fin.elim0 Fin.elim0 hJ hA
    (linearIndependent_empty_type) (fun i => i.elim0) hker (fun i => i.elim0)
  have h2 := this.2.1
  simp [Matrix.det_fin_two] at h2
  norm_num at h2

