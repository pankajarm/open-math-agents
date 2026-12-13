import OMAStatements.S_mo_271504
import Mathlib.Tactic

namespace OMA.W10m271504
open scoped Matrix
open OMA.S_mo_271504

noncomputable def fwdM (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.mk ((A 0 0 + A 1 1) / 2) ((A 0 1 - A 1 0) / 2),
     Complex.mk ((A 0 0 - A 1 1) / 2) (-(A 0 1 + A 1 0) / 2);
     Complex.mk ((A 0 0 - A 1 1) / 2) ((A 0 1 + A 1 0) / 2),
     Complex.mk ((A 0 0 + A 1 1) / 2) (-(A 0 1 - A 1 0) / 2)]

noncomputable def bwdM (B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(B 0 0).re + (B 0 1).re, (B 0 0).im - (B 0 1).im;
     -(B 0 0).im - (B 0 1).im, (B 0 0).re - (B 0 1).re]

lemma fwd_det (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) : (fwdM A.1).det = 1 := by
  have h := A.2
  rw [Matrix.det_fin_two] at h
  rw [fwdM, Matrix.det_fin_two_of]
  apply Complex.ext
  · simp [Complex.mul_re, Complex.mul_im]
    linear_combination h
  · simp [Complex.mul_re, Complex.mul_im]
    ring

lemma fwd_mem (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (fwdM A.1)ᴴ * hermForm * fwdM A.1 = hermForm := by
  have h := A.2
  rw [Matrix.det_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fwdM, hermForm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;>
    first | ring1 | linear_combination h | linear_combination -h

lemma fwd_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) : fwdM (A * B) = fwdM A * fwdM B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fwdM, Matrix.mul_apply, Fin.sum_univ_two] <;>
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

lemma bwd_fwd (A : Matrix (Fin 2) (Fin 2) ℝ) : bwdM (fwdM A) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fwdM, bwdM] <;> ring

lemma su_struct (B : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hB : B.1ᴴ * hermForm * B.1 = hermForm) :
    B.1 1 1 = (starRingEnd ℂ) (B.1 0 0) ∧ B.1 1 0 = (starRingEnd ℂ) (B.1 0 1) := by
  have e4 := B.2
  rw [Matrix.det_fin_two] at e4
  have e1 := congrFun (congrFun hB 0) 0
  have e2 := congrFun (congrFun hB 0) 1
  have e2' := congrFun (congrFun hB 1) 0
  have e3 := congrFun (congrFun hB 1) 1
  simp [hermForm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at e1 e2 e2' e3
  constructor
  · linear_combination (-(B.1 1 1)) * e1 + ((starRingEnd ℂ) (B.1 0 0)) * e4 + (B.1 1 0) * e2
  · linear_combination ((starRingEnd ℂ) (B.1 0 1)) * e4 - (B.1 1 1) * e2' + (B.1 1 0) * e3

lemma bwd_det (B : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hB : B.1ᴴ * hermForm * B.1 = hermForm) : (bwdM B.1).det = 1 := by
  obtain ⟨hs, hr⟩ := su_struct B hB
  have e4 := B.2
  rw [Matrix.det_fin_two, hs, hr] at e4
  have := congrArg Complex.re e4
  simp [Complex.mul_re] at this
  rw [bwdM, Matrix.det_fin_two_of]
  linear_combination this

lemma fwd_bwd (B : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hB : B.1ᴴ * hermForm * B.1 = hermForm) : fwdM (bwdM B.1) = B.1 := by
  obtain ⟨hs, hr⟩ := su_struct B hB
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fwdM, bwdM, hs, hr] <;>
    apply Complex.ext <;> simp <;> ring

end OMA.W10m271504

theorem OMA.solution : type_of% @OMA.S_mo_271504.main := by
  exact ⟨{ toFun := fun A => ⟨⟨OMA.W10m271504.fwdM A.1, OMA.W10m271504.fwd_det A⟩,
              OMA.W10m271504.fwd_mem A⟩
           invFun := fun B => ⟨OMA.W10m271504.bwdM B.1.1, OMA.W10m271504.bwd_det B.1 B.2⟩
           left_inv := fun A => Subtype.ext (OMA.W10m271504.bwd_fwd A.1)
           right_inv := fun B => Subtype.ext (Subtype.ext (OMA.W10m271504.fwd_bwd B.1 B.2))
           map_mul' := fun A B => Subtype.ext (Subtype.ext (OMA.W10m271504.fwd_mul A.1 B.1)) }⟩
