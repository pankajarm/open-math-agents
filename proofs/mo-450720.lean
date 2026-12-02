import OMAStatements.S_mo_450720
import Mathlib

namespace OMA.W450720
open OMA.S_mo_450720
@[simp] lemma φre (q : Quaternion ℝ) : (φ q).re = q.re := rfl
@[simp] lemma φI (q : Quaternion ℝ) : (φ q).imI = -q.imI := rfl
@[simp] lemma φJ (q : Quaternion ℝ) : (φ q).imJ = q.imJ := rfl
@[simp] lemma φK (q : Quaternion ℝ) : (φ q).imK = q.imK := rfl
@[simp] lemma o1 : QuaternionAlgebra.re (1 : Quaternion ℝ) = 1 := rfl
@[simp] lemma o2 : QuaternionAlgebra.imI (1 : Quaternion ℝ) = 0 := rfl
@[simp] lemma o3 : QuaternionAlgebra.imJ (1 : Quaternion ℝ) = 0 := rfl
@[simp] lemma o4 : QuaternionAlgebra.imK (1 : Quaternion ℝ) = 0 := rfl
@[simp] lemma z2 : QuaternionAlgebra.imI (0 : Quaternion ℝ) = 0 := rfl
@[simp] lemma qire : qi.re = 0 := rfl
@[simp] lemma qiI : qi.imI = 1 := rfl
@[simp] lemma qiJ : qi.imJ = 0 := rfl
@[simp] lemma qiK : qi.imK = 0 := rfl
lemma qiinv : qi⁻¹ * qi = 1 ∧ qi * star qi = 1 := by
  constructor
  · apply inv_mul_cancel₀
    intro h
    have := congrArg QuaternionAlgebra.imI h
    simp at this
  · ext <;> simp
lemma inv_eq : qi⁻¹ = star qi := by
  have h1 : qi ≠ 0 := by
    intro h
    have := congrArg QuaternionAlgebra.imI h
    simp at this
  exact (eq_inv_of_mul_eq_one_right qiinv.2).symm
end OMA.W450720

theorem OMA.solution : type_of% @OMA.S_mo_450720.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q; ext <;> simp <;> ring
  · intro r q; ext <;> simp
  · ext <;> simp
  · intro p q; ext <;> simp <;> ring
  · intro q; ext <;> simp
  · intro q; rw [OMA.W450720.inv_eq]; ext <;> simp <;> ring
