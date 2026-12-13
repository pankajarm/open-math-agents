import OMAStatements.S_mo_316754
import Mathlib
-- Credit: @pankajarm
open Matrix

noncomputable def x197w4_fwd (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ![p.1 i, p.2 i, (crossProduct p.1 p.2) i] j

theorem x197w4_fwd_cont : Continuous x197w4_fwd := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [x197w4_fwd, cross_apply] <;> fun_prop

theorem x197w4_fwd_mem (p : OMA.S_mo_316754.POC) :
    x197w4_fwd p.1 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  obtain ⟨⟨x, v⟩, hx, hv, hxv⟩ := p
  simp only [dotProduct, Fin.sum_univ_three] at hx hv hxv
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [x197w4_fwd, cross_apply, Matrix.mul_apply, Fin.sum_univ_three] <;>
      first
      | linear_combination hx
      | linear_combination hv
      | linear_combination hxv
      | ring1
      | linear_combination (x 0 * v 0 + x 1 * v 1 + x 2 * v 2) * hxv
      | linear_combination (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) * hx + hv
          - (x 0 * v 0 + x 1 * v 1 + x 2 * v 2 + 0) * hxv
  · rw [Matrix.det_fin_three]
    simp [x197w4_fwd, cross_apply]
    linear_combination (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) * hx + hv
          - (x 0 * v 0 + x 1 * v 1 + x 2 * v 2 + 0) * hxv

theorem x197w4_col2 (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (i : Fin 3) :
    A i 2 = crossProduct (fun k => A k 0) (fun k => A k 1) i := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff'] at hA
  obtain ⟨h1, h2⟩ := hA
  have hadj : A.adjugate = Aᵀ := by
    have h3 : A * A.adjugate = 1 := by rw [Matrix.mul_adjugate, h2, one_smul]
    calc A.adjugate = (Aᵀ * A) * A.adjugate := by rw [h1, Matrix.one_mul]
      _ = Aᵀ * (A * A.adjugate) := by rw [Matrix.mul_assoc]
      _ = Aᵀ := by rw [h3, Matrix.mul_one]
  have := congrFun (congrFun hadj 2) i
  rw [Matrix.adjugate_fin_three] at this
  fin_cases i <;> simp [cross_apply] at this ⊢ <;> linarith

theorem x197w4_inv_mem (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    dotProduct (fun k => A k 0) (fun k => A k 0) = 1 ∧
    dotProduct (fun k => A k 1) (fun k => A k 1) = 1 ∧
    dotProduct (fun k => A k 0) (fun k => A k 1) = 0 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff'] at hA
  have h1 := hA.1
  have e00 := congrFun (congrFun h1 0) 0
  have e11 := congrFun (congrFun h1 1) 1
  have e01 := congrFun (congrFun h1 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_three] at e00 e11 e01
  simp only [dotProduct, Fin.sum_univ_three]
  exact ⟨by linarith, by linarith, by linarith⟩

noncomputable def x197w4_homeo :
    OMA.S_mo_316754.POC ≃ₜ Matrix.specialOrthogonalGroup (Fin 3) ℝ where
  toFun p := ⟨x197w4_fwd p.1, x197w4_fwd_mem p⟩
  invFun A := ⟨((fun k => A.1 k 0), (fun k => A.1 k 1)), x197w4_inv_mem A.1 A.2⟩
  left_inv p := by
    obtain ⟨⟨x, v⟩, h⟩ := p
    rfl
  right_inv A := by
    obtain ⟨A, hA⟩ := A
    apply Subtype.ext
    ext i j
    fin_cases j
    · rfl
    · rfl
    · exact (x197w4_col2 A hA i).symm
  continuous_toFun := (x197w4_fwd_cont.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk ?_ ?_ <;>
      exact continuous_pi fun k => (continuous_apply_apply k _).comp continuous_subtype_val

theorem OMA.solution : type_of% @OMA.S_mo_316754.main := ⟨x197w4_homeo⟩
