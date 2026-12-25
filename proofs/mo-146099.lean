import OMAStatements.S_mo_146099
import Mathlib

namespace OMA_H_S

variable {R : Type*} [CommRing R]

lemma tr_eq (M : Matrix.SpecialLinearGroup (Fin 2) R) :
    OMA.S_mo_146099.slTrace M = M.1 0 0 + M.1 1 1 := by
  simp [OMA.S_mo_146099.slTrace, Matrix.trace_fin_two]

lemma det1 (M : Matrix.SpecialLinearGroup (Fin 2) R) :
    M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
  rw [← Matrix.det_fin_two]; exact M.2

lemma t1 (A B : Matrix.SpecialLinearGroup (Fin 2) R) :
    OMA.S_mo_146099.slTrace (A * B) + OMA.S_mo_146099.slTrace (A * B⁻¹)
      = OMA.S_mo_146099.slTrace A * OMA.S_mo_146099.slTrace B := by
  simp only [tr_eq, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.empty_val',
    Matrix.cons_val_fin_one]
  ring

lemma tinv (A : Matrix.SpecialLinearGroup (Fin 2) R) :
    OMA.S_mo_146099.slTrace A⁻¹ = OMA.S_mo_146099.slTrace A := by
  simp [tr_eq, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, add_comm]

lemma comm (A B : Matrix.SpecialLinearGroup (Fin 2) R) :
    OMA.S_mo_146099.slTrace (A * B) = OMA.S_mo_146099.slTrace (B * A) := by
  unfold OMA.S_mo_146099.slTrace
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm]

lemma fr (A B : Matrix.SpecialLinearGroup (Fin 2) R) :
    OMA.S_mo_146099.slTrace (A * B * A⁻¹ * B⁻¹) =
      OMA.S_mo_146099.slTrace A ^ 2 + OMA.S_mo_146099.slTrace B ^ 2
        + OMA.S_mo_146099.slTrace (A * B) ^ 2 -
        OMA.S_mo_146099.slTrace A * OMA.S_mo_146099.slTrace B * OMA.S_mo_146099.slTrace (A * B) - 2 := by
  have h1 := t1 (A * B * A⁻¹) B
  have h2 : OMA.S_mo_146099.slTrace (A * B * A⁻¹) = OMA.S_mo_146099.slTrace B := by
    rw [comm, inv_mul_cancel_left]
  have h3 := t1 (A * B) (A⁻¹ * B)
  have h4 : A * B * (A⁻¹ * B) = A * B * A⁻¹ * B := by group
  have h5 : A * B * (A⁻¹ * B)⁻¹ = A * A := by group
  have h6 := t1 A A
  rw [mul_inv_cancel] at h6
  have h7 := t1 B A⁻¹
  rw [inv_inv, tinv, comm B A⁻¹, comm B A] at h7
  have h8 : OMA.S_mo_146099.slTrace (1 : Matrix.SpecialLinearGroup (Fin 2) R) = 2 := by
    simp [tr_eq]; norm_num
  rw [h4, h5] at h3
  rw [h2] at h1
  rw [h8] at h6
  have h9 : OMA.S_mo_146099.slTrace (A⁻¹ * B) =
      OMA.S_mo_146099.slTrace A * OMA.S_mo_146099.slTrace B - OMA.S_mo_146099.slTrace (A * B) := by
    linear_combination h7
  rw [h9] at h3
  linear_combination h1 - h3 + h6

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_146099.main := by
  refine ⟨fun R _ A B => OMA_H_S.t1 A B, fun R _ A B => OMA_H_S.fr A B, ?_⟩
  intro R _ A B C D h a b c d x y z
  have hD : D = (A * B * C)⁻¹ := eq_inv_of_mul_eq_one_right h
  have hd : d = OMA.S_mo_146099.slTrace (A * B * C) := by
    show OMA.S_mo_146099.slTrace D = _
    rw [hD, OMA_H_S.tinv]
  simp only [a, b, c, x, y, z]
  rw [hd]
  have hA := OMA_H_S.det1 A
  have hB := OMA_H_S.det1 B
  have hC := OMA_H_S.det1 C
  simp only [OMA_H_S.tr_eq, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_apply, Fin.sum_univ_two]
  generalize A.1 0 0 = a1 at *
  generalize A.1 0 1 = a2 at *
  generalize A.1 1 0 = a3 at *
  generalize A.1 1 1 = a4 at *
  generalize B.1 0 0 = b1 at *
  generalize B.1 0 1 = b2 at *
  generalize B.1 1 0 = b3 at *
  generalize B.1 1 1 = b4 at *
  generalize C.1 0 0 = c1 at *
  generalize C.1 0 1 = c2 at *
  generalize C.1 1 0 = c3 at *
  generalize C.1 1 1 = c4 at *
  linear_combination (b1^2*c1*c4 - b1^2 - b1*b2*c1*c3 + b1*b2*c3*c4 - b1*b3*c1*c2 + b1*b3*c2*c4 + b1*b4*c1^2 - 2*b1*b4*c1*c4 + b1*b4*c4^2 - b2^2*c3^2 + b2*b4*c1*c3 - b2*b4*c3*c4 - b3^2*c2^2 + b3*b4*c1*c2 - b3*b4*c2*c4 + b4^2*c1*c4 - b4^2 - c1^2 - c4^2 + 2) * hA + (a1^2*c1*c4 - a1^2 - a1*a2*c1*c3 + a1*a2*c3*c4 - a1*a3*c1*c2 + a1*a3*c2*c4 - a2^2*c3^2 + a2*a3*c1^2 - 2*a2*a3*c1*c4 + a2*a3*c4^2 + a2*a4*c1*c3 - a2*a4*c3*c4 - a3^2*c2^2 + a3*a4*c1*c2 - a3*a4*c2*c4 + a4^2*c1*c4 - a4^2 - 2*c1*c4 + 2) * hB + (a1^2*b2*b3 - a1*a2*b1*b3 + a1*a2*b3*b4 - a1*a3*b1*b2 + a1*a3*b2*b4 - a2^2*b3^2 + a2*a3*b1^2 - 2*a2*a3*b2*b3 + a2*a3*b4^2 - 2*a2*a3 + a2*a4*b1*b3 - a2*a4*b3*b4 - a3^2*b2^2 + a3*a4*b1*b2 - a3*a4*b2*b4 + a4^2*b2*b3 - 2*b2*b3) * hC
