import OMAStatements.S_mo_179084_c2
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Field.Basic

open OMA.S_mo_179084_c2

theorem OMA.solution : type_of% @OMA.S_mo_179084_c2.main := by
  intro R _ _ a ha
  constructor
  · rintro ⟨x,y⟩
    change a*x = 0 ↔ ∃ z, (x,y) = (0,z)
    constructor
    · intro h
      rw [(mul_eq_zero.mp h).resolve_left ha]
      exact ⟨y,rfl⟩
    · rintro ⟨z,hz⟩
      have hx : x = 0 := congrArg Prod.fst hz
      rw [hx,mul_zero]
  intro K _ f t
  have vanish (h : t ≠ 0) (x : ann t) : x = 0 := by
    apply Subtype.ext
    exact (mul_eq_zero.mp (show t*x.val = 0 from x.property)).resolve_left h
  refine ⟨?_,?_,?_,?_⟩
  · by_cases ht : t = 0
    · let q : K →ₗ[K] ann t :=
        { toFun := fun z => ⟨z, show t*z = 0 by rw [ht,zero_mul]⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      refine ⟨q,fun y => ⟨y.val,rfl⟩,?_⟩
      intro z
      constructor
      · intro h
        exact ⟨(0,0),(mul_zero t).trans (congrArg Subtype.val h).symm⟩
      · rintro ⟨p,hp⟩
        apply Subtype.ext
        exact hp.symm.trans (by rw [ht,zero_mul];rfl)
    · refine ⟨0,fun y => ⟨0,(vanish ht y).symm⟩,?_⟩
      intro z
      constructor
      · intro _
        exact ⟨(z/t,0),mul_div_cancel₀ z ht⟩
      · intro _
        rfl
  · exact ⟨{
      toFun := fun x => (x.val.2,⟨x.val.1,x.property⟩)
      invFun := fun p => ⟨(p.2.val,p.1),p.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }⟩
  · intro ht
    exact ⟨fun x y => (vanish ht x).trans (vanish ht y).symm⟩
  · intro ht
    refine ⟨show t*1 = 0 by rw [ht,zero_mul], ?_⟩
    rintro ⟨p,hp,hf⟩
    have hz := (mul_eq_zero.mp hp).resolve_left ha
    have he : f p.1 = 1 := congrArg Prod.fst hf
    rw [hz,map_zero] at he
    exact zero_ne_one he
