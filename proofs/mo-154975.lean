import OMAStatements.S_mo_154975
import Mathlib
-- Credit: @pankajarm

open scoped Matrix

open OMA.S_mo_154975

noncomputable def x214w7M (q : Quaternion ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]

theorem x214w7M_mul (p q : Quaternion ℝ) : x214w7M (p * q) = x214w7M p * x214w7M q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [x214w7M, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> constructor <;> ring

theorem x214w7M_det (q : Quaternion ℝ) : (x214w7M q).det = (q.normSq : ℂ) := by
  rw [Matrix.det_fin_two, Quaternion.normSq_def']
  simp [x214w7M, Complex.ext_iff, pow_two]
  constructor <;> ring

theorem x214w7M_unit (q : Quaternion ℝ) (h : q.normSq = 1) : (x214w7M q)ᴴ * x214w7M q = 1 := by
  rw [Quaternion.normSq_def'] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [x214w7M, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> constructor <;> first | linear_combination h | ring

theorem x214w7_form (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) (h : A.1ᴴ * A.1 = 1) :
    A.1 1 0 = -star (A.1 0 1) ∧ A.1 1 1 = star (A.1 0 0) := by
  have hinv : A.1⁻¹ = A.1ᴴ := Matrix.inv_eq_left_inv h
  have hadj : A.1⁻¹ = Matrix.adjugate A.1 := by
    rw [Matrix.inv_def, A.2, Ring.inverse_one, one_smul]
  rw [hinv, Matrix.adjugate_fin_two] at hadj
  have e00 := congrFun (congrFun hadj 0) 0
  have e10 := congrFun (congrFun hadj 1) 0
  simp [Matrix.conjTranspose_apply] at e00 e10
  refine ⟨?_, e00.symm⟩
  have : star (A.1 0 1) = -A.1 1 0 := e10
  rw [this, neg_neg]

noncomputable def x214w7Q (A : Matrix (Fin 2) (Fin 2) ℂ) : Quaternion ℝ :=
  ⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩

theorem x214w7Q_M (q : Quaternion ℝ) : x214w7Q (x214w7M q) = q := by
  ext <;> simp [x214w7Q, x214w7M]

theorem x214w7M_Q (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) (h : A.1ᴴ * A.1 = 1) :
    x214w7M (x214w7Q A.1) = A.1 := by
  obtain ⟨h1, h2⟩ := x214w7_form A h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [x214w7M, x214w7Q, h1, h2, Complex.ext_iff]

theorem x214w7Q_norm (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) (h : A.1ᴴ * A.1 = 1) :
    (x214w7Q A.1).normSq = 1 := by
  have hd : (x214w7M (x214w7Q A.1)).det = 1 := by rw [x214w7M_Q A h]; exact A.2
  rw [x214w7M_det] at hd
  exact_mod_cast hd

noncomputable def x214w7Equiv : UnitQuaternions ≃* SU2 where
  toFun q := ⟨⟨x214w7M q.1, by rw [x214w7M_det, q.2]; simp⟩, x214w7M_unit q.1 q.2⟩
  invFun A := ⟨x214w7Q A.1.1, x214w7Q_norm A.1 A.2⟩
  left_inv q := by
    apply Subtype.ext
    exact x214w7Q_M q.1
  right_inv A := by
    apply Subtype.ext; apply Subtype.ext
    exact x214w7M_Q A.1 A.2
  map_mul' p q := by
    apply Subtype.ext; apply Subtype.ext
    exact x214w7M_mul p.1 q.1

theorem OMA.solution : type_of% @OMA.S_mo_154975.main := ⟨x214w7Equiv⟩
