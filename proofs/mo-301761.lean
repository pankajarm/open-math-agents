import OMAStatements.S_mo_301761
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_301761 Matrix

noncomputable def x301M (A : Matrix.GeneralLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℚ :=
  A.val.map (Int.cast : ℤ → ℚ)

theorem x301M_mul (A B : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    x301M (A * B) = x301M A * x301M B := by
  unfold x301M
  rw [Units.val_mul]
  exact Matrix.map_mul (f := Int.castRingHom ℚ)

theorem x301M_one : x301M 1 = 1 := by
  unfold x301M
  rw [Units.val_one]
  exact Matrix.map_one _ Int.cast_zero Int.cast_one

theorem x301_ne (A : Matrix.GeneralLinearGroup (Fin 2) ℤ) (v : Fin 2 → ℚ) (hv : v ≠ 0) :
    x301M A *ᵥ v ≠ 0 := by
  intro h
  apply hv
  have : x301M A⁻¹ *ᵥ (x301M A *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, ← x301M_mul, inv_mul_cancel, x301M_one, Matrix.one_mulVec]
  rw [← this, h, Matrix.mulVec_zero]

noncomputable def x301act (A : Matrix.GeneralLinearGroup (Fin 2) ℤ) : P1Q → P1Q :=
  Quotient.map' (fun v => ⟨x301M A *ᵥ v.1, x301_ne A v.1 v.2⟩) (by
    rintro u v ⟨c, hc, h⟩
    exact ⟨c, hc, by
      show x301M A *ᵥ u.1 = c • (x301M A *ᵥ v.1)
      rw [h, Matrix.mulVec_smul]⟩)

noncomputable instance x301inst : MulAction (Matrix.GeneralLinearGroup (Fin 2) ℤ) P1Q where
  smul A x := x301act A x
  one_smul x := by
    induction x using Quotient.inductionOn' with
    | h v =>
      show Quotient.mk'' _ = Quotient.mk'' v
      congr 1
      apply Subtype.ext
      show x301M 1 *ᵥ v.1 = v.1
      rw [x301M_one, Matrix.one_mulVec]
  mul_smul A B x := by
    induction x using Quotient.inductionOn' with
    | h v =>
      show Quotient.mk'' _ = Quotient.mk'' _
      congr 1
      apply Subtype.ext
      show x301M (A * B) *ᵥ v.1 = x301M A *ᵥ (x301M B *ᵥ v.1)
      rw [x301M_mul, Matrix.mulVec_mulVec]

theorem OMA.solution : type_of% @OMA.S_mo_301761.main := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨MulAction.toPermHom _ _, ?_, ?_⟩
  · ext x
    induction x using Quotient.inductionOn' with
    | h v =>
      show Quotient.mk'' _ = Quotient.mk'' v
      apply Quotient.sound'
      refine ⟨-1, by norm_num, ?_⟩
      show x301M (-1) *ᵥ v.1 = (-1 : ℚ) • v.1
      have : x301M (-1) = -1 := by
        unfold x301M
        rw [Units.val_neg, Units.val_one]
        ext i j
        simp [Matrix.one_apply]

      rw [this, Matrix.neg_mulVec, Matrix.one_mulVec, neg_one_smul]
  · intro A v hv
    rfl
