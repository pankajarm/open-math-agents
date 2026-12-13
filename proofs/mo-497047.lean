import OMAStatements.S_mo_497047
import Mathlib

-- Credit: @pankajarm

theorem OMA.x202w5_apply {R : Type} [CommRing R] (φ : R ≃ₗ[R] R) (a : R) : φ a = a * φ 1 := by
  conv_lhs => rw [show a = a • (1 : R) by simp]
  rw [map_smul, smul_eq_mul]

def OMA.x202w5_toUnit {R : Type} [CommRing R] (φ : R ≃ₗ[R] R) : Rˣ where
  val := φ 1
  inv := φ.symm 1
  val_inv := by
    have := OMA.x202w5_apply φ (φ.symm 1)
    rw [LinearEquiv.apply_symm_apply] at this
    rw [mul_comm]; exact this.symm
  inv_val := by
    have := OMA.x202w5_apply φ (φ.symm 1)
    rw [LinearEquiv.apply_symm_apply] at this
    exact this.symm

def OMA.x202w5_e (R : Type) [CommRing R] : (R ≃ₗ[R] R) ≃* Rˣ where
  toFun := OMA.x202w5_toUnit
  invFun u := LinearEquiv.smulOfUnit u
  left_inv φ := by
    ext x
    change (OMA.x202w5_toUnit φ : R) * x = φ x
    rw [OMA.x202w5_apply φ x, mul_comm]
    rfl
  right_inv u := by
    ext
    change (u : R) * 1 = u
    rw [mul_one]
  map_mul' φ ψ := by
    ext
    simp only [OMA.x202w5_toUnit, Units.val_mul, LinearEquiv.mul_apply]
    rw [OMA.x202w5_apply φ (ψ 1), mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_497047.main := by
  intro R _
  exact ⟨OMA.x202w5_e R, fun φ => rfl⟩
