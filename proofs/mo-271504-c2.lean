import OMAStatements.S_mo_271504_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_271504_c2

theorem OMA.solution : type_of% @OMA.S_mo_271504_c2.main := by
  intro K _ σ O s a invol hs fs h2 one sub mul star half
  have zero : O 0 := by simpa using sub 1 1 one one
  have add : ∀ x y, O x → O y → O (x+y) := by
    intro x y hx hy
    simpa using sub _ _ hx (sub _ _ zero hy)
  constructor
  · intro h
    let c := (a+σ a) * (2:K)⁻¹
    let t := (a-c)/s
    have hc : O c := mul _ _ h half
    have ht : σ t = -t := by
      dsimp [t,c]
      rw [map_div₀,map_sub,map_mul,map_add,invol,map_inv₀,map_ofNat,fs]
      field_simp
      ring
    have ts : t*s = a-c := div_mul_cancel₀ _ hs
    refine ⟨t, ?_, ?_⟩
    · intro x y z w
      unfold herm
      rw [map_add,map_mul,ht]
      ring
    intro x y
    constructor
    · rintro ⟨u,v,hu,hv,rfl,rfl⟩
      refine ⟨u-c*v,v,sub _ _ hu (mul _ _ hc hv),hv,?_,rfl⟩
      rw [← mul_assoc t,ts]
      ring
    · rintro ⟨u,v,hu,hv,hx,rfl⟩
      refine ⟨u+c*v,v,add _ _ hu (mul _ _ hc hv),hv,?_,rfl⟩
      rw [← mul_assoc t,ts] at hx
      rw [eq_sub_iff_add_eq.mpr hx]
      ring
  · rintro ⟨t,iso,im⟩
    have et : σ t = -t := by
      have r := iso 0 1 0 1
      simp [herm] at r
      exact eq_neg_of_add_eq_zero_left r
    have h : lattice O 0 s (a-t*s) s := by
      apply (im _ _).mpr
      exact ⟨0,1,zero,one,by ring,by ring⟩
    obtain ⟨u,v,hu,_,e,_⟩ := h
    have g : O (a-t*s) := by simpa [e] using hu
    have h' := add _ _ g (star _ g)
    rw [map_sub,map_mul,et,fs] at h'
    convert h' using 1
    ring
