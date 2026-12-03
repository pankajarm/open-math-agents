import OMAStatements.S_mo_412889
import Mathlib

theorem OMA.W293.key {G : Type*} [AddCommGroup G] [Fintype G] (h : G) (χ ψ : AddChar G ℂ) :
    ∑ g, χ (-g) * ψ (-(h - g)) = if χ = ψ then (Fintype.card G : ℂ) * ψ (-h) else 0 := by
  have e : ∀ g, χ (-g) * ψ (-(h - g)) = (χ⁻¹ * ψ) g * ψ (-h) := by
    intro g
    rw [AddChar.mul_apply, AddChar.inv_apply, neg_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp_rw [e]
  rw [← Finset.sum_mul]
  classical
  rw [AddChar.sum_eq_ite]
  have hz : (χ⁻¹ * ψ = 0) ↔ χ = ψ := by
    rw [← AddChar.one_eq_zero, inv_mul_eq_one]
  by_cases hc : χ = ψ
  · rw [if_pos (hz.mpr hc), if_pos hc]
  · rw [if_neg (fun hh => hc (hz.mp hh)), if_neg hc, zero_mul]

theorem OMA.solution : type_of% @OMA.S_mo_412889.main := by
  intro G _ _ X h
  classical
  set N : ℂ := (Fintype.card G : ℂ) with hN
  have hN0 : N ≠ 0 := by rw [hN]; exact_mod_cast Fintype.card_ne_zero
  set E : AddChar G ℂ → ℂ := fun χ => Complex.exp (∑ s, χ s * X s) with hE
  have hE2 : ∀ χ : AddChar G ℂ, Complex.exp (∑ s, χ s * (2 * X s)) = E χ * E χ := by
    intro χ
    rw [hE]; dsimp only
    rw [← Complex.exp_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    ring
  calc ∑ g, OMA.S_mo_412889.tau g X * OMA.S_mo_412889.tau (h - g) X
      = ∑ g, ∑ χ, ∑ ψ, (N⁻¹ * N⁻¹) * (E χ * E ψ) * (χ (-g) * ψ (-(h - g))) := by
        apply Finset.sum_congr rfl
        intro g _
        simp only [OMA.S_mo_412889.tau]
        rw [mul_mul_mul_comm, Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro χ _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ψ _
        rw [hN, hE]
        ring
    _ = ∑ χ, ∑ ψ, (N⁻¹ * N⁻¹) * (E χ * E ψ) * ∑ g, (χ (-g) * ψ (-(h - g))) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro χ _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro ψ _
        rw [Finset.mul_sum]
    _ = ∑ χ, (N⁻¹ * N⁻¹) * (E χ * E χ) * (N * χ (-h)) := by
        apply Finset.sum_congr rfl
        intro χ _
        simp_rw [OMA.W293.key, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq]
        simp [hN]
    _ = OMA.S_mo_412889.tau h (fun s => 2 * X s) := by
        simp only [OMA.S_mo_412889.tau, hE2]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro χ _
        rw [← hN]
        field_simp

