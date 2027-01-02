import OMAStatements.S_mo_307106_c2
import Mathlib

namespace JarlW3

open OMA.S_mo_307106_c2 Complex

lemma key (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (z w : Fin 3 → ℝ) :
    (Matrix.diagonal (fun i => (z i : ℂ)) * (U * Matrix.diagonal (fun k => (w k : ℂ)) * star U) -
      (U * Matrix.diagonal (fun k => (w k : ℂ)) * star U) * Matrix.diagonal (fun i => (z i : ℂ))).det
      = 2 * Complex.I * (jarlskog U * vdm z * vdm w : ℝ) := by
  have h1 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have h2 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have e : ∀ (M : Matrix (Fin 3) (Fin 3) ℂ) i j, M = 1 → M i j = if i = j then 1 else 0 := by
    intro M i j hM; rw [hM, Matrix.one_apply]
  have r01 := e _ 0 1 h1
  have r10 := e _ 1 0 h1
  have r12 := e _ 1 2 h1
  have r21 := e _ 2 1 h1
  have r20 := e _ 2 0 h1
  have r02 := e _ 0 2 h1
  have c01 := e _ 0 1 h2
  have c10 := e _ 1 0 h2
  have c00 := e _ 0 0 h2
  have c11 := e _ 1 1 h2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, RCLike.star_def] at r01 r10 r12 r21 r20 r02 c01 c10 c00 c11
  simp only [Fin.isValue, Fin.reduceEq, if_false, if_true] at r01 r10 r12 r21 r20 r02 c01 c10 c00 c11
  set W := U * Matrix.diagonal (fun k => (w k : ℂ)) * star U with hW
  have hWe : ∀ i j, W i j = U i 0 * (w 0 : ℂ) * (starRingEnd ℂ) (U j 0) +
      U i 1 * (w 1 : ℂ) * (starRingEnd ℂ) (U j 1) + U i 2 * (w 2 : ℂ) * (starRingEnd ℂ) (U j 2) := by
    intro i j
    simp [hW, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply]
  have hC : ∀ i j, (Matrix.diagonal (fun i => (z i : ℂ)) * W - W * Matrix.diagonal (fun i => (z i : ℂ))) i j
      = ((z i : ℂ) - z j) * W i j := by
    intro i j
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
  rw [Matrix.det_fin_three]
  simp only [hC, sub_self, zero_mul, mul_zero, zero_add, sub_zero]
  simp only [hWe]
  have hJ : (2 * Complex.I * (jarlskog U : ℂ)) =
      U 0 0 * U 1 1 * (starRingEnd ℂ) (U 0 1) * (starRingEnd ℂ) (U 1 0) -
        (starRingEnd ℂ) (U 0 0 * U 1 1 * (starRingEnd ℂ) (U 0 1) * (starRingEnd ℂ) (U 1 0)) := by
    rw [Complex.sub_conj, jarlskog]; push_cast; ring
  simp only [map_mul, Complex.conj_conj] at hJ
  have hJ' : (2 * Complex.I * (jarlskog U * vdm z * vdm w : ℝ) : ℂ) =
      (2 * Complex.I * (jarlskog U : ℂ)) * (vdm z : ℂ) * (vdm w : ℂ) := by push_cast; ring
  rw [hJ', hJ]
  simp only [vdm]
  push_cast
  generalize (starRingEnd ℂ) (U 0 0) = v00 at *
  generalize (starRingEnd ℂ) (U 0 1) = v01 at *
  generalize (starRingEnd ℂ) (U 0 2) = v02 at *
  generalize (starRingEnd ℂ) (U 1 0) = v10 at *
  generalize (starRingEnd ℂ) (U 1 1) = v11 at *
  generalize (starRingEnd ℂ) (U 1 2) = v12 at *
  generalize (starRingEnd ℂ) (U 2 0) = v20 at *
  generalize (starRingEnd ℂ) (U 2 1) = v21 at *
  generalize (starRingEnd ℂ) (U 2 2) = v22 at *
  generalize U 0 0 = u00 at *
  generalize U 0 1 = u01 at *
  generalize U 0 2 = u02 at *
  generalize U 1 0 = u10 at *
  generalize U 1 1 = u11 at *
  generalize U 1 2 = u12 at *
  generalize U 2 0 = u20 at *
  generalize U 2 1 = u21 at *
  generalize U 2 2 = u22 at *
  generalize ((w 0 : ℝ) : ℂ) = w0 at *
  generalize ((z 0 : ℝ) : ℂ) = z0 at *
  generalize ((w 1 : ℝ) : ℂ) = w1 at *
  generalize ((z 1 : ℝ) : ℂ) = z1 at *
  generalize ((w 2 : ℝ) : ℂ) = w2 at *
  generalize ((z 2 : ℝ) : ℂ) = z2 at *
  linear_combination ((z0 - z1) * (z1 - z2) * (z2 - z0)) * (w2 * (u10 * w0 * v20 + u11 * w1 * v21 + u12 * w2 * v22) * (u20 * w0 * v00 + u21 * w1 * v01 + u22 * w2 * v02) * r01 + w2 * ((w0 - w2) * u00 * v10 + (w1 - w2) * u01 * v11) * (u20 * w0 * v00 + u21 * w1 * v01 + u22 * w2 * v02) * r12 + w2 * ((w0 - w2) * u00 * v10 + (w1 - w2) * u01 * v11) * ((w0 - w2) * u10 * v20 + (w1 - w2) * u11 * v21) * r20 - w2 * (u20 * w0 * v10 + u21 * w1 * v11 + u22 * w2 * v12) * (u00 * w0 * v20 + u01 * w1 * v21 + u02 * w2 * v22) * r10 - w2 * ((w0 - w2) * u10 * v00 + (w1 - w2) * u11 * v01) * (u00 * w0 * v20 + u01 * w1 * v21 + u02 * w2 * v22) * r21 - w2 * ((w0 - w2) * u10 * v00 + (w1 - w2) * u11 * v01) * ((w0 - w2) * u20 * v10 + (w1 - w2) * u21 * v11) * r02 + (w0 - w2)^2 * (w1 - w2) * ((u10 * v10) * ((u00 * v01) * c01 - (v00 * u01) * c10) + (u00 * v00) * ((v10 * u11) * c10 - (u10 * v11) * c01) + (v00 * v11 * u01 * u10 - u00 * u11 * v01 * v10) * c00) + (w0 - w2) * (w1 - w2)^2 * (-(u11 * v11) * ((u00 * v01) * c01 - (v00 * u01) * c10) - (u01 * v01) * ((v10 * u11) * c10 - (u10 * v11) * c01) - (v00 * v11 * u01 * u10 - u00 * u11 * v01 * v10) * c11))

end JarlW3

theorem OMA.solution : type_of% @OMA.S_mo_307106_c2.main := by
  intro U hU z w
  have hk := JarlW3.key U hU z w
  refine ⟨hk, ?_⟩
  rw [hk]
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [mul_eq_zero, Complex.ofReal_eq_zero]
  simp only [h2I, false_or, mul_eq_zero, or_assoc]
