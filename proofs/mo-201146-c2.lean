import OMAStatements.S_mo_201146_c2
import Mathlib.Topology.Defs.Basic
import Mathlib.Algebra.Group.Subgroup.Basic

open OMA.S_mo_201146_c2

theorem OMA.solution : type_of% @OMA.S_mo_201146_c2.main := by
  intro I F grp total fiber C mulOpen slice irreducible U hU incl ids
  have eq : products U U = neutral C := by
    apply Set.ext
    rintro ⟨i,y⟩
    constructor
    · rintro ⟨a,b,ha,hb,he⟩
      change a*b = y at he
      change y ∈ C i
      rw [← he]
      have ca : a ∈ C i := incl ha
      have cb : b ∈ C i := incl hb
      exact (C i).mul_mem ca cb
    · intro hy
      change y ∈ C i at hy
      obtain ⟨op, tr⟩ := slice U hU i
      have left : ∃ x ∈ C i, (⟨i,x⟩ : Σ i, F i) ∈ U :=
        ⟨1, (C i).one_mem, ids i⟩
      have right : ∃ x ∈ C i, (⟨i,x⁻¹*y⟩ : Σ i, F i) ∈ U := by
        refine ⟨y,hy,?_⟩
        rw [inv_mul_cancel]
        exact ids i
      obtain ⟨x,_,hx,hxy⟩ := irreducible i _ _ op (tr y) left right
      exact ⟨x,x⁻¹*y,hx,hxy,mul_inv_cancel_left x y⟩
  exact ⟨eq, eq ▸ mulOpen U U hU hU⟩
