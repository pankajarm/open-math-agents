import OMAStatements.S_mo_461026_c2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod

open Module LinearMap

theorem OMA.solution : type_of% @OMA.S_mo_461026_c2.main := by
  intro K V T W _ _ _ _ _ _ _ _ _ _ d hd hv ht hw r u P
  have mem (v : V) : v ∈ P ↔ ∃ t : T, r v + u t = 0 := by
    constructor
    · rintro ⟨⟨v',t⟩,h,e⟩
      change v' = v at e
      subst v'
      exact ⟨t, mem_ker.mp h⟩
    · rintro ⟨t,h⟩
      exact ⟨(v,t), mem_ker.mpr h, rfl⟩
  have bound : finrank K P + finrank K (range r) ≤ 330 + 5*d := by
    have proj : finrank K P ≤ finrank K (ker (r.coprod u)) :=
      Submodule.finrank_map_le _ _
    have hinc : range r ≤ range (r.coprod u) := by
      rw [range_coprod]
      exact le_sup_left
    have hmono := Submodule.finrank_mono hinc
    have eqn := (r.coprod u).finrank_range_add_finrank_ker
    rw [finrank_prod] at eqn
    omega
  have deficit (h : ∀ v : V, ∃ t : T, r v + u t = 0) :
      finrank K (range r) + 2*d ≤ finrank K W := by
    have top : P = ⊤ := eq_top_iff.mpr fun v _ => (mem v).mpr (h v)
    rw [top, finrank_top] at bound
    omega
  refine ⟨mem, bound, deficit, ?_⟩
  intro hr
  have full : finrank K (range r) = finrank K W := by
    rw [range_eq_top.mpr hr, finrank_top]
  refine ⟨by omega, ?_⟩
  by_contra! h
  have := deficit h
  omega
