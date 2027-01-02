import OMAStatements.S_mo_325252_c2
import Mathlib

namespace P4Mo325252

open OMA.S_mo_325252_c2

variable {G V : Type} [AddCommGroup G] [Fintype G] [AddCommGroup V] [Module ℂ V]

theorem card_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero

theorem inversion (α : G → V →ₗ[ℂ] V) (a : V) (g : G) :
    α g a = ∑ ψ : AddChar G ℂ, ψ g • orbitCoeff α a ψ := by
  classical
  simp only [orbitCoeff, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have : ∀ h : G, ∑ ψ : AddChar G ℂ, (ψ g * ((Fintype.card G : ℂ)⁻¹ * ψ (-h))) • α h a =
      ((Fintype.card G : ℂ)⁻¹ * ∑ ψ : AddChar G ℂ, ψ (g - h)) • α h a := by
    intro h
    rw [Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul]; ring_nf
  simp only [this, AddChar.sum_apply_eq_ite, sub_eq_zero]
  rw [Finset.sum_eq_single g]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem equivariant (α : G → V →ₗ[ℂ] V) (hα : ∀ g h v, α (g + h) v = α g (α h v)) (a : V)
    (ψ : AddChar G ℂ) (g : G) : α g (orbitCoeff α a ψ) = ψ g • orbitCoeff α a ψ := by
  simp only [orbitCoeff, map_smul, map_sum, smul_comm (ψ g) ((Fintype.card G : ℂ)⁻¹)]
  congr 1
  simp only [← hα, Finset.smul_sum, smul_smul]
  refine Fintype.sum_equiv (Equiv.addLeft g) _ _ fun h => ?_
  simp only [Equiv.coe_addLeft, neg_add, AddChar.map_add_eq_mul]
  rw [← mul_assoc, ← AddChar.map_add_eq_mul]
  simp

theorem unique (α : G → V →ₗ[ℂ] V) (a : V) (b : AddChar G ℂ → V)
    (hb : ∀ g : G, α g a = ∑ ψ : AddChar G ℂ, ψ g • b ψ) (ψ : AddChar G ℂ) :
    b ψ = orbitCoeff α a ψ := by
  classical
  have key : ∑ h : G, ψ (-h) • ∑ φ : AddChar G ℂ, φ h • b φ =
      (Fintype.card G : ℂ) • b ψ := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    calc _ = ∑ φ : AddChar G ℂ, (∑ h : G, (φ - ψ) h) • b φ := by
          refine Finset.sum_congr rfl fun φ _ => ?_
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [AddChar.sub_apply, mul_comm]
      _ = _ := by
          simp only [AddChar.sum_eq_ite, sub_eq_zero]
          rw [Finset.sum_eq_single ψ]
          · simp
          · intro φ _ hφ; simp [hφ]
          · simp
  unfold orbitCoeff
  simp only [← hb] at key
  rw [key, smul_smul, inv_mul_cancel₀ card_ne, one_smul]

end P4Mo325252

theorem OMA.solution : type_of% @OMA.S_mo_325252_c2.main := by
  intro G V _ _ _ _ α hα a
  exact ⟨P4Mo325252.inversion α a, P4Mo325252.equivariant α hα a,
    P4Mo325252.unique α a⟩
