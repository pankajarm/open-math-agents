import OMAStatements.S_mo_472221_c2
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_472221_c2

theorem OMA.solution : type_of% @OMA.S_mo_472221_c2.main := by
  intro F W f a m x y h indep hx hy
  let u := (h x)⁻¹ • x
  let v := -(h y)⁻¹ • y
  have hu : h u = 1 := by
    simp [u, hx]
  have hv : h v = -1 := by
    simp [v, hy]
  refine ⟨u, v, ⟨⟨_, inv_ne_zero hx, rfl⟩,
    ⟨_, neg_ne_zero.mpr (inv_ne_zero hy), rfl⟩, ?_⟩, ?_⟩
  · rw [map_add, hu, hv, add_neg_cancel]
  · rintro p q ⟨⟨α,hα,rfl⟩,⟨β,hβ,rfl⟩,he⟩
    constructor
    · intro s t eq
      rw [smul_smul, smul_smul] at eq
      obtain ⟨hs,ht⟩ := indep _ _ eq
      exact ⟨(mul_eq_zero.mp hs).resolve_right hα, (mul_eq_zero.mp ht).resolve_right hβ⟩
    · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at he
      refine ⟨α*h x, ⟨mul_ne_zero hα hx, ?_, ?_⟩, ?_⟩
      · unfold u
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ hx, mul_one]
      · unfold v
        rw [eq_neg_of_add_eq_zero_left he, smul_smul, neg_mul_neg, mul_assoc,
          mul_inv_cancel₀ hy, mul_one]
      · rintro c ⟨_, hc, _⟩
        have e := congrArg h hc
        rw [map_smul, map_smul, hu, smul_eq_mul, smul_eq_mul, mul_one] at e
        exact e.symm
