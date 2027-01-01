import OMAStatements.S_mo_51002_c2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.BigOperators

open OMA.S_mo_51002_c2

theorem OMA.solution : type_of% @OMA.S_mo_51002_c2.main := by
  intro G K _ _ _ σ χ x action fixed independent
  have nz : period σ χ x ≠ 0 := by
    intro z
    have e := independent (fun g => χ g⁻¹) (fun h g => fixed h g⁻¹) z 1
    simp at e
  have law (h : G) : σ h (period σ χ x) = χ h * period σ χ x := by
    unfold period
    rw [map_sum, Finset.mul_sum]
    let shift : G ≃ G :=
      ⟨fun g => h*g, fun g => h⁻¹*g, fun g => inv_mul_cancel_left h g,
        fun g => mul_inv_cancel_left h g⟩
    apply Fintype.sum_equiv shift
    intro g
    change σ h (χ g⁻¹ * σ g x) = χ h * (χ (h*g)⁻¹ * σ (h*g) x)
    have cancel : h * (h*g)⁻¹ = h*g⁻¹*h⁻¹ := by rw [mul_inv_rev, mul_assoc]
    have scalar : χ h * χ (h*g)⁻¹ = χ g⁻¹ := by
      rw [← map_mul, cancel, map_mul, map_mul, mul_comm (χ h), mul_assoc, ← map_mul,
        mul_inv_cancel, map_one, mul_one]
    rw [map_mul, fixed, action, ← mul_assoc, scalar]
  refine ⟨nz, law, ?_⟩
  intro y eig
  refine ⟨y / period σ χ x, ?_, (div_mul_cancel₀ y nz).symm⟩
  intro h
  have nonzero : χ h ≠ 0 := by
    intro z
    have e : χ h * χ h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    simp [z] at e
  apply mul_right_cancel₀ nz
  apply mul_left_cancel₀ nonzero
  rw [div_mul_cancel₀ y nz, mul_left_comm, ← law, ← map_mul,
      div_mul_cancel₀ y nz, eig]
