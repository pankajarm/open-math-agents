import OMAStatements.S_mo_81417_c2
import Mathlib

namespace OMAW6.mo81417

open Complex OMA.S_mo_81417_c2

theorem S_law (τ : ℂ) (hτ : 0 < τ.im) : theta4 (-1 / τ) = -τ ^ 2 * theta4 τ := by
  have h := jacobiTheta_S_smul ⟨τ, hτ⟩
  rw [UpperHalfPlane.modular_S_smul] at h
  have e : ((UpperHalfPlane.mk (-((⟨τ, hτ⟩ : UpperHalfPlane) : ℂ))⁻¹ (UpperHalfPlane.im_inv_neg_coe_pos _)) : ℂ) = -1 / τ := by
    simp [neg_div, inv_neg]
  rw [e] at h
  have e2 : (((⟨τ, hτ⟩ : UpperHalfPlane)) : ℂ) = τ := rfl
  rw [e2] at h
  unfold theta4
  rw [h, mul_pow]
  have hp : ((-I * τ) ^ (1 / 2 : ℂ)) ^ 4 = -τ ^ 2 := by
    have : ((-I * τ) ^ (1 / 2 : ℂ)) ^ 4 = (((-I * τ) ^ ((2 : ℂ)⁻¹)) ^ 2) ^ 2 := by
      rw [one_div, ← pow_mul]
    rw [this, cpow_ofNat_inv_pow]
    ring_nf
    rw [I_sq]
    ring
  rw [hp]

theorem T2_law (τ : ℂ) : theta4 (τ + 2) = theta4 τ := by
  unfold theta4; rw [add_comm, jacobiTheta_two_add]

theorem im_neg_inv (τ : ℂ) (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  have h := UpperHalfPlane.im_inv_neg_coe_pos ⟨τ, hτ⟩
  have e : (-((⟨τ, hτ⟩ : UpperHalfPlane) : ℂ))⁻¹ = -1 / τ := by
    show (-τ)⁻¹ = -1 / τ
    rw [neg_div, inv_neg, one_div]
  rwa [e] at h

theorem nonzero (τ : ℂ) (hτ : 1 ≤ τ.im) : theta4 τ ≠ 0 := by
  have hpos : 0 < τ.im := by linarith
  have hb := norm_jacobiTheta_sub_one_le hpos
  set e := Real.exp (-Real.pi * τ.im) with he
  have he0 : 0 < e := Real.exp_pos _
  have hpi : (4 : ℝ) < Real.exp Real.pi := by
    have := Real.add_one_le_exp Real.pi
    linarith [Real.pi_gt_three]
  have he1 : e < 1 / 4 := by
    have h1 : e ≤ Real.exp (-Real.pi) := by
      rw [he]; apply Real.exp_le_exp.mpr; nlinarith [Real.pi_pos]
    have h2 : Real.exp (-Real.pi) = (Real.exp Real.pi)⁻¹ := Real.exp_neg _
    have h3 : (Real.exp Real.pi)⁻¹ < 1 / 4 := by
      rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; norm_num; linarith
    linarith
  have hbound : 2 / (1 - e) * e < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one (by linarith)]
    linarith
  have hlt : ‖jacobiTheta τ - 1‖ < 1 := lt_of_le_of_lt hb hbound
  unfold theta4
  apply pow_ne_zero
  intro h0
  rw [h0, zero_sub, norm_neg, norm_one] at hlt
  exact lt_irrefl _ hlt

end OMAW6.mo81417

open OMAW6.mo81417 OMA.S_mo_81417_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_81417_c2.main := by
  intro τ hτ
  refine ⟨T2_law τ, ?_, S_law τ hτ, nonzero τ⟩
  -- write τ / (1 - 2τ) as -1 / (u + 2) with u = -1 / τ
  have hτ0 : τ ≠ 0 := by
    intro h; rw [h] at hτ; simp at hτ
  have h12 : 1 - 2 * τ ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  set u := -1 / τ with hu
  have hupos : 0 < u.im := im_neg_inv τ hτ
  have hu2pos : 0 < (u + 2).im := by simpa using hupos
  have hu2 : u + 2 ≠ 0 := by
    intro h; rw [h] at hu2pos; simp at hu2pos
  have key : τ / (1 - 2 * τ) = -1 / (u + 2) := by
    rw [eq_div_iff hu2, hu, div_add' _ _ _ hτ0, div_mul_div_comm]
    rw [div_eq_iff (mul_ne_zero h12 hτ0)]
    ring
  rw [key, S_law (u + 2) hu2pos, T2_law, hu, S_law τ hτ]
  field_simp
  ring
