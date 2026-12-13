import OMAStatements.S_mo_482247
import Mathlib
-- Credit: @pankajarm
open scoped TensorProduct

noncomputable def x214w8_ev {k V : Type} [Field k] [AddCommGroup V] [Module k V] {n : ℕ}
    (b0 : Module.Basis (Fin n) k V) : (V [⋀^Fin n]→ₗ[k] k) ≃ₗ[k] k where
  toFun ω := ω b0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := c • b0.det
  left_inv ω := (ω.eq_smul_basis_det b0).symm
  right_inv c := by
    simp only [AlternatingMap.smul_apply, Module.Basis.det_self, smul_eq_mul, mul_one]

theorem x214w8_indep {k V : Type} [Field k] [AddCommGroup V] [Module k V] {n : ℕ}
    (B : LinearMap.BilinForm k V) (b0 b : Module.Basis (Fin n) k V)
    (hD : (LinearMap.BilinForm.toMatrix b0 B).det ≠ 0) (ω₁ ω₂ : V [⋀^Fin n]→ₗ[k] k) :
    ω₁ b0 * ω₂ b0 / (LinearMap.BilinForm.toMatrix b0 B).det =
      ω₁ b * ω₂ b / (LinearMap.BilinForm.toMatrix b B).det := by
  have h1 : ω₁ b = ω₁ b0 * b0.det b := by
    conv_lhs => rw [ω₁.eq_smul_basis_det b0]
    rfl
  have h2 : ω₂ b = ω₂ b0 * b0.det b := by
    conv_lhs => rw [ω₂.eq_smul_basis_det b0]
    rfl
  have hG : (LinearMap.BilinForm.toMatrix b B).det =
      (b0.det b) * (b0.det b) * (LinearMap.BilinForm.toMatrix b0 B).det := by
    rw [← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b0 b B, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, Module.Basis.det_apply]
    ring
  have hδ : b0.det b ≠ 0 := (b0.isUnit_det b).ne_zero
  rw [h1, h2, hG]
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_482247.main := by
  intro k V _ _ _ _ n hn B hB
  let b0 : Module.Basis (Fin n) k V := Module.finBasisOfFinrankEq k V hn
  have hD : (LinearMap.BilinForm.toMatrix b0 B).det ≠ 0 :=
    Matrix.nondegenerate_iff_det_ne_zero.mp
      ((LinearMap.BilinForm.nondegenerate_toMatrix_iff b0).mpr hB)
  let e := ((TensorProduct.congr (x214w8_ev b0) (x214w8_ev b0)).trans
    (TensorProduct.lid k k)).trans
    (LinearEquiv.smulOfNeZero k k _ (inv_ne_zero hD))
  refine ⟨e, ?_⟩
  intro b ω₁ ω₂
  rw [← x214w8_indep B b0 b hD ω₁ ω₂]
  simp only [e, LinearEquiv.trans_apply, TensorProduct.congr_tmul, TensorProduct.lid_tmul,
    LinearEquiv.smulOfNeZero_apply, smul_eq_mul]
  simp only [x214w8_ev, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [div_eq_inv_mul]
