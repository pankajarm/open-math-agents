import OMAStatements.S_mo_222839_c2
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_222839_c2

theorem OMA.solution : type_of% @OMA.S_mo_222839_c2.main := by
  intro R _ m n d τ A t hA ht hτ
  have hd (x : Coordinates R m) (y : Coordinates R n) :
      (d (x,y)).1 = A x + (d (0,y)).1 := by
    have h := congrArg Prod.fst (d.map_add (x,0) (0,y))
    simpa [hA] using h
  have hr (x : Coordinates R m) (s : R) : τ (x,s) = τ (x,0) + (t : R)*s := by
    have h := τ.map_add (x,0) (0,s)
    simpa [ht] using h
  let U : (Coordinates R m × Coordinates R n) ≃ₗ[R] (Coordinates R m × Coordinates R n) :=
    { toFun := fun w => ((d w).1, w.2)
      invFun := fun w => (A.symm (w.1 - (d (0,w.2)).1),w.2)
      left_inv := by rintro ⟨x,y⟩; simp [hd x y]
      right_inv := by
        rintro ⟨x,y⟩
        change ((d (A.symm (x - (d (0,y)).1),y)).1,y) = (x,y)
        rw [hd,A.apply_symm_apply,sub_add_cancel]
      map_add' := by intro w z; simp
      map_smul' := by intro c w; simp }
  let V : (Coordinates R m × R) ≃ₗ[R] (Coordinates R m × R) :=
    { toFun := fun v => (v.1,τ v)
      invFun := fun v => (v.1,(↑t⁻¹ : R)*(v.2 - τ (v.1,0)))
      left_inv := by
        rintro ⟨x,s⟩
        change (x,(↑t⁻¹ : R)*(τ (x,s) - τ (x,0))) = (x,s)
        rw [hr x s,add_sub_cancel_left,← mul_assoc,Units.inv_mul,one_mul]
      right_inv := by
        rintro ⟨x,s⟩
        change (x,τ (x,(↑t⁻¹ : R)*(s - τ (x,0)))) = (x,s)
        rw [hr x _,← mul_assoc,Units.mul_inv,one_mul,add_sub_cancel]
      map_add' := by intro v w; simp
      map_smul' := by intro c v; simp }
  have normal (x y) : V (d (U.symm (x,y))) = (x,0) :=
    by
      have hx := congrArg Prod.fst (U.apply_symm_apply (x,y))
      exact Prod.ext hx (hτ _)
  have last (x r) : τ (V.symm (x,r)) = r :=
    congrArg Prod.snd (V.apply_symm_apply (x,r))
  refine ⟨U,V,normal,last,?_,?_,fun r => ⟨V.symm (0,r),last 0 r⟩⟩
  · intro w
    constructor
    · intro h
      refine ⟨w.2,?_,?_⟩
      · apply U.injective
        rw [U.apply_symm_apply]
        change ((d w).1,w.2) = (0,w.2)
        rw [h]; rfl
      · intro y hy
        subst w
        rfl
    · rintro ⟨y,rfl,_⟩
      apply V.injective
      rw [normal,map_zero]
      rfl
  · intro v
    constructor
    · intro h
      refine ⟨U.symm (v.1,0),?_⟩
      apply V.injective
      rw [normal]
      change (v.1,0) = (v.1,τ v)
      rw [h]
    · rintro ⟨w,rfl⟩
      exact hτ w
