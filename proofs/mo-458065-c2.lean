import OMAStatements.S_mo_458065_c2
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Lattice

open OMA.S_mo_458065_c2

theorem OMA.solution : type_of% @OMA.S_mo_458065_c2.main := by
  intro k U V _ _ _ _ _ cu cv u v rel
  have kill (h : splits u v) : u = 0 ∧ v = 0 := by
    have sub : stable u v ⊥ (LinearMap.ker v) := by
      constructor
      · intro x hx
        rw [(Submodule.mem_bot k).mp hx,map_zero]
        exact Submodule.zero_mem _
      intro y hy
      exact (Submodule.mem_bot k).mpr (LinearMap.mem_ker.mp hy)
    obtain ⟨A,B,ha,hb,st⟩ := h _ _ sub
    have a : A = ⊤ := by simpa using ha.sup_eq_top
    have z : u = 0 := by
      apply LinearMap.ext
      intro x
      exact Submodule.disjoint_def.mp hb.disjoint (u x) (LinearMap.mem_ker.mpr (rel x))
        (st.1 x (by simp [a]))
    have sub' : stable u v ⊤ ⊥ := by
      constructor
      · intro x _
        simp [z]
      intro _ _
      exact Submodule.mem_top
    obtain ⟨C,D,hc,hd,st'⟩ := h _ _ sub'
    have c : C = ⊥ := by simpa using hc.inf_eq_bot
    have d : D = ⊤ := by simpa using hd.sup_eq_top
    refine ⟨z,?_⟩
    apply LinearMap.ext
    intro y
    exact (Submodule.mem_bot k).mp (by simpa only [c] using st'.2 y (by simp [d]))
  refine ⟨⟨kill,?_⟩,?_⟩
  · rintro ⟨rfl,rfl⟩ P Q _
    obtain ⟨A,ha⟩ := cu P
    obtain ⟨B,hb⟩ := cv Q
    exact ⟨A,B,ha,hb,by simp [stable]⟩
  intro h U' V' _ _ _ _ f g
  obtain ⟨hu,hv⟩ := kill h
  simp [hu,hv]
