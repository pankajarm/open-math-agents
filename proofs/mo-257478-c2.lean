import OMAStatements.S_mo_257478_c2
import Mathlib

namespace T6mo257478

open Matrix OMA.S_mo_257478_c2

/-- The rotation by a right angle, as a matrix. -/
def Jm : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

lemma Jm_mul_self : Jm * Jm = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Jm, Matrix.mul_apply, Fin.sum_univ_two]

lemma Jm_det : Jm.det = 1 := by
  simp [Jm, Matrix.det_fin_two]

/-- The right-angle rotation as a unit. -/
def Ju : GL (Fin 2) ℝ :=
  ⟨Jm, -Jm, by rw [Matrix.mul_neg, Jm_mul_self, neg_neg], by rw [Matrix.neg_mul, Jm_mul_self, neg_neg]⟩

lemma Ju_val : (Ju : Matrix (Fin 2) (Fin 2) ℝ) = Jm := rfl

lemma Ju_mem : Ju ∈ SO2 := by
  refine ⟨?_, ?_⟩
  · simp [RotShape, Ju_val, Jm]
  · rw [Ju_val, Jm_det]

/-- Rotation shape is the same as commuting with the right-angle rotation. -/
lemma rotShape_iff (M : Matrix (Fin 2) (Fin 2) ℝ) : RotShape M ↔ M * Jm = Jm * M := by
  constructor
  · rintro ⟨h1, h2⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Jm, Matrix.mul_apply, Fin.sum_univ_two, h1, h2]
  · intro h
    have e00 := congrFun (congrFun h 0) 0
    have e10 := congrFun (congrFun h 1) 0
    simp [Jm, Matrix.mul_apply, Fin.sum_univ_two] at e00 e10
    exact ⟨by linarith, by linarith⟩

lemma memTc_iff (g : GL (Fin 2) ℝ) : g ∈ Tc ↔ g * Ju = Ju * g := by
  show RotShape _ ↔ _
  rw [rotShape_iff, Units.ext_iff, Units.val_mul, Units.val_mul, Ju_val]

lemma rot_comm (M N : Matrix (Fin 2) (Fin 2) ℝ) (hM : RotShape M) (hN : RotShape N) :
    M * N = N * M := by
  obtain ⟨h1, h2⟩ := hM
  obtain ⟨k1, k2⟩ := hN
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, k1, k2] <;> ring

end T6mo257478

open T6mo257478 OMA.S_mo_257478_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_257478_c2.main := by
  refine ⟨fun g hg => hg.1, ?_, ?_, ?_⟩
  · intro g hg h hh
    have cg := (memTc_iff g).1 hg
    have ch := (memTc_iff h).1 hh
    refine ⟨?_, ?_, ?_⟩
    · rw [memTc_iff]
      rw [mul_assoc, ch, ← mul_assoc, cg, mul_assoc]
    · rw [memTc_iff]
      have hc : Commute g Ju := cg
      exact hc.inv_left.eq
    · apply Units.ext
      rw [Units.val_mul, Units.val_mul]
      exact rot_comm _ _ hg hh
  · intro H hSO hcomm a ha
    rw [memTc_iff]
    exact hcomm a ha Ju (hSO Ju Ju_mem)
  · refine ⟨Ju, Ju_mem, ?_⟩
    intro P d hd
    have hsq : ((P * Ju * P⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
        ((P * Ju * P⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
      rw [← Units.val_mul]
      have : P * Ju * P⁻¹ * (P * Ju * P⁻¹) = P * (Ju * Ju) * P⁻¹ := by group
      rw [this, Units.val_mul, Units.val_mul, Units.val_mul, Ju_val, Jm_mul_self]
      rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, ← Units.val_mul, mul_inv_cancel,
        Units.val_one]
    rw [hd, Matrix.diagonal_mul_diagonal] at hsq
    have e := congrFun (congrFun hsq 0) 0
    simp at e
    nlinarith [mul_self_nonneg (d 0)]
