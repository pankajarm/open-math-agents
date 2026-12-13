import OMAStatements.S_mo_295199
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_295199 Matrix ComplexConjugate

namespace OMA.X216w1D

def toMat (z : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![z.1, -conj z.2; z.2, conj z.1]

lemma toMat_mem (z : ℂ × ℂ) (hz : z ∈ S3) : toMat z ∈ SU 2 := by
  have h : (Complex.normSq z.1 : ℂ) + Complex.normSq z.2 = 1 := by
    have := hz; simp only [S3, Set.mem_ofPred_eq] at this; exact_mod_cast this
  rw [← Complex.mul_conj, ← Complex.mul_conj] at h
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [toMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;>
      first | ring1 | (rw [Complex.ext_iff] at h ⊢; simp at h ⊢; constructor <;> first | ring1 | linarith [h.1])
  · rw [Matrix.det_fin_two]
    simp [toMat]
    linear_combination h

lemma col_mem (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ SU 2) : (U 0 0, U 1 0) ∈ S3 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.1 hU.1) 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] at h
  simp only [S3, Set.mem_ofPred_eq]
  have h2 : ((Complex.normSq (U 0 0) + Complex.normSq (U 1 0) : ℝ) : ℂ) = 1 := by
    push_cast
    rw [← Complex.mul_conj, ← Complex.mul_conj]
    linear_combination h
  exact_mod_cast h2

lemma star_eq_adj (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ SU 2) : star U = U.adjugate := by
  have h1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU.1
  have h2 : U * U.adjugate = 1 := by rw [Matrix.mul_adjugate, hU.2, one_smul]
  calc star U = star U * (U * U.adjugate) := by rw [h2, Matrix.mul_one]
    _ = U.adjugate := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

lemma su_form (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ SU 2) : toMat (U 0 0, U 1 0) = U := by
  have h := star_eq_adj U hU
  rw [Matrix.adjugate_fin_two] at h
  have e01 : star (U 1 0) = - U 0 1 := by
    have := congrFun (congrFun h 0) 1; simpa [Matrix.star_apply] using this
  have e11 : star (U 0 0) = U 1 1 := by
    have := congrFun (congrFun h 0) 0; simpa [Matrix.star_apply] using this
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMat]
  · rw [Complex.star_def] at e01; rw [e01]; ring
  · rw [Complex.star_def] at e11; exact e11

lemma su1 : Subsingleton (SU 1) := by
  constructor
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  have hA1 : A 0 0 = 1 := by have := hA.2; rwa [Matrix.det_unique] at this
  have hB1 : B 0 0 = 1 := by have := hB.2; rwa [Matrix.det_unique] at this
  apply Subtype.ext
  ext i j
  fin_cases i; fin_cases j
  simp [hA1, hB1]

end OMA.X216w1D

open OMA.X216w1D in
theorem OMA.solution : type_of% @OMA.S_mo_295199.main := by
  refine ⟨su1, ⟨?_⟩⟩
  exact
    { toFun := fun z => ⟨toMat z.1, toMat_mem z.1 z.2⟩
      invFun := fun U => ⟨(U.1 0 0, U.1 1 0), col_mem U.1 U.2⟩
      left_inv := by
        rintro ⟨z, hz⟩
        apply Subtype.ext
        simp [toMat]
      right_inv := by
        rintro ⟨U, hU⟩
        apply Subtype.ext
        exact su_form U hU }
