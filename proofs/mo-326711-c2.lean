import OMAStatements.S_mo_326711_c2
import Mathlib.Algebra.Group.Subgroup.Lattice

open OMA.S_mo_326711_c2

theorem OMA.solution : type_of% @OMA.S_mo_326711_c2.main := by
  intro G X Y _ H K a b ha hb
  constructor
  · intro g h x y
    constructor
    · rintro ⟨r,u,hu,v,hv,e,f⟩
      exact ⟨r,a u⁻¹ x,b v⁻¹ y,⟨u,hu,e,(ha u hu x).symm⟩,v,hv,f,(hb v hv y).symm⟩
    · rintro ⟨r,w,z,⟨u,hu,e,_⟩,v,hv,f,_⟩
      exact ⟨r,u,hu,v,hv,e,f⟩
  · intro g h x y w z
    constructor
    · rintro ⟨⟨u,hu,e,hx⟩,v,hv,f,hy⟩
      have huv := mul_left_cancel (e.symm.trans f)
      subst v
      exact ⟨u,⟨hu,hv⟩,e,Prod.ext hx hy⟩
    · rintro ⟨u,⟨hu,hv⟩,e,eq⟩
      exact ⟨⟨u,hu,e,congrArg Prod.fst eq⟩,u,hv,e,congrArg Prod.snd eq⟩
