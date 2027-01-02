import OMAStatements.S_mo_154975_c2
import Mathlib

namespace W154975

open OMA.S_mo_154975_c2

lemma q_tan (a y : Quaternion ℝ) : (star y * (a * y)).re = Quaternion.normSq y * a.re := by
  rw [Quaternion.normSq_def']
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  ring

lemma q_pair (a b y : Quaternion ℝ) :
    (star (a * y) * (b * y)).re = Quaternion.normSq y * (star a * b).re := by
  rw [Quaternion.normSq_def']
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    star_mul]
  ring

lemma q_self (y : Quaternion ℝ) : (star y * y).re = Quaternion.normSq y := by
  rw [Quaternion.normSq_def']
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  ring

lemma star_re (a b : Quaternion ℝ) :
    (star a * b).re = a.re * b.re + a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK := by
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  ring

lemma re_comm (a b : Quaternion ℝ) : (b * a - a * b).re = 0 := by
  simp only [Quaternion.re_sub, Quaternion.re_mul]
  ring

lemma decomp (w : Quaternion ℝ) (hw : w.re = 0) :
    w = ∑ r, ![w.imI, w.imJ, w.imK] r • OMA.S_mo_154975_c2.units3 r := by
  ext <;> simp only [OMA.S_mo_154975_c2.units3, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Quaternion.re_add,
    Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_smul,
    Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul, hw] <;>
    simp

/-- `lmul a` as a continuous real-linear map. -/
noncomputable def lmulL (n : ℕ) (a : Quaternion ℝ) : (Fin n → Quaternion ℝ) →L[ℝ] (Fin n → Quaternion ℝ) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.pi fun t => (LinearMap.mulLeft ℝ a).comp (LinearMap.proj t))

lemma lmulL_eq (n : ℕ) (a : Quaternion ℝ) : ⇑(lmulL n a) = lmul a := by
  funext x t
  rfl

lemma fderiv_lmul (n : ℕ) (a : Quaternion ℝ) (x : Fin n → Quaternion ℝ) :
    fderiv ℝ (lmul a) x = lmulL n a := by
  rw [← lmulL_eq]
  exact (lmulL n a).fderiv

end W154975

open W154975 in
theorem OMA.solution : type_of% @OMA.S_mo_154975_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n x hx
    have hs : ∀ y : ℂ, (star y * (Complex.I * y)).re = 0 := fun y => by
      simp [Complex.mul_re, Complex.mul_im]; ring
    have hp : ∀ y : ℂ, (star (Complex.I * y) * (Complex.I * y)).re = (star y * y).re := fun y => by
      simp [Complex.mul_re, Complex.mul_im]
    refine ⟨?_, ?_⟩
    · simp only [OMA.S_mo_154975_c2.cip, hs, Finset.sum_const_zero]
    · rw [← hx]
      simp only [OMA.S_mo_154975_c2.cip, hp]
  · intro n x hx a b ha
    have hx' : ∑ t, Quaternion.normSq (x t) = 1 := by
      rw [← hx]; simp only [OMA.S_mo_154975_c2.ip, q_self]
    refine ⟨?_, ?_⟩
    · simp only [OMA.S_mo_154975_c2.ip, OMA.S_mo_154975_c2.lmul, q_tan, ha, mul_zero,
        Finset.sum_const_zero]
    · simp only [OMA.S_mo_154975_c2.ip, OMA.S_mo_154975_c2.lmul, q_pair]
      rw [← Finset.sum_mul, hx', one_mul]
  · intro p q
    refine ⟨?_, ?_, ?_⟩
    · fin_cases p <;> rfl
    · rw [star_re]
      fin_cases p <;> fin_cases q <;> simp [OMA.S_mo_154975_c2.units3]
    · exact ⟨_, decomp _ (re_comm _ _)⟩
  · intro n a b x
    rw [fderiv_lmul, fderiv_lmul, lmulL_eq, lmulL_eq]
    funext t
    simp only [OMA.S_mo_154975_c2.lmul, Pi.sub_apply, sub_mul, mul_assoc]
