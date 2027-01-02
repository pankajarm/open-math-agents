import OMAStatements.S_mo_291031_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_291031_c2

theorem OMA.solution : type_of% @OMA.S_mo_291031_c2.main := by
  intro n G E _ _ _ _ s ρ p hb hp hs
  have stab (g : G) (x : E) (hx : p x = x) : p (ρ g*x) = ρ g*x := by
    have hg := hb.2.2 g
    induction hg with
    | empty => simpa
    | pos i _ ih =>
      rw [map_mul ρ,mul_assoc]
      exact (hs i _ ih).1
    | neg i _ ih =>
      rw [map_mul ρ,mul_assoc]
      exact (hs i _ ih).2
  let a := (Fintype.card G : ℂ)⁻¹
  let P : E →ₗ[ℂ] E := {
    toFun := fun x => a • ∑ g : G, ρ g * p (ρ (g⁻¹)*x)
    map_add' := by
      intro x y
      simp [mul_add,Finset.sum_add_distrib,smul_add]
    map_smul' := by
      intro c x
      simp [mul_smul_comm,← Finset.smul_sum,smul_comm a c] }
  have him (x : E) : p (P x) = P x := by
    change p (a • ∑ g : G, ρ g * p (ρ (g⁻¹)*x)) = _
    rw [map_smul,map_sum]
    exact congrArg (a • ·) (Finset.sum_congr rfl (fun g _ => stab g _ (hp _)))
  have hfix (x : E) (hx : p x = x) : P x = x := by
    have h (g : G) : ρ g * p (ρ (g⁻¹)*x) = x := by
      rw [stab _ _ hx,← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul]
    change a • ∑ g : G, ρ g * p (ρ (g⁻¹)*x) = x
    rw [Finset.sum_congr rfl (fun g _ => h g),Finset.sum_const,Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
    have hne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    unfold a
    rw [inv_mul_cancel₀ hne,one_smul]
  have equiv (h : G) (x : E) : P (ρ h*x) = ρ h*P x := by
    change a • ∑ g : G, ρ g * p (ρ (g⁻¹)*(ρ h*x)) =
      ρ h*(a • ∑ g : G, ρ g * p (ρ (g⁻¹)*x))
    rw [mul_smul_comm,Finset.mul_sum]
    apply congrArg (a • ·)
    refine Fintype.sum_equiv (Equiv.mulLeft h).symm _ _ ?_
    intro g
    change ρ g * p (ρ (g⁻¹)*(ρ h*x)) =
      ρ h * (ρ (h⁻¹*g) * p (ρ ((h⁻¹*g)⁻¹)*x))
    rw [← mul_assoc,← mul_assoc,← map_mul,← map_mul]
    simp [mul_assoc]
  refine ⟨P,fun x => hfix _ (him x),?_,?_,?_⟩
  · intro x
    exact ⟨fun hx => by simpa [hx] using him x,hfix x⟩
  · intro c x
    simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,equiv]
  · intro x
    refine ⟨(P x,x-P x),⟨him x,by simp [hfix _ (him x)],by simp⟩,?_⟩
    rintro ⟨u,v⟩ ⟨hu,hv,hx⟩
    change x = u+v at hx
    change p u = u at hu
    change P v = 0 at hv
    subst x
    simp [hv,hfix u hu]
