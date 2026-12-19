import OMAStatements.S_mo_492457
import Mathlib

namespace OMA.W3007

theorem sqrt2_not_mem : (Real.sqrt 2) ∉ OMA.S_mo_492457.rationalSubgroup := by
  rintro ⟨q, hq⟩
  exact irrational_sqrt_two ⟨q, hq⟩

theorem proj_sqrt2_ne : OMA.S_mo_492457.projection (Real.sqrt 2) ≠ 0 := by
  intro h
  apply sqrt2_not_mem
  have := (QuotientAddGroup.eq_zero_iff (N := OMA.S_mo_492457.rationalSubgroup)
    (Real.sqrt 2)).1 h
  exact this

theorem rat_mem (q : ℚ) : ((q : ℝ)) ∈ OMA.S_mo_492457.rationalSubgroup :=
  ⟨q, rfl⟩

end OMA.W3007

open Filter Set Topology in
theorem OMA.solution : type_of% @OMA.S_mo_492457.main := by
  refine ⟨⟨OMA.S_mo_492457.projection (Real.sqrt 2), OMA.S_mo_492457.projection (Real.sqrt 2),
    0, 0, fun _ => 0, 0, fun _ => 0, contDiffOn_const, rfl, rfl, rfl, rfl,
    fun _ _ => ⟨rfl, rfl⟩, tendsto_const_nhds, tendsto_const_nhds,
    fun h => OMA.W3007.proj_sqrt2_ne h.symm, fun h => OMA.W3007.proj_sqrt2_ne h.symm⟩, ?_⟩
  intro τ hcont hT2
  have hclosed : @IsClosed _ τ ({0} : Set OMA.S_mo_492457.Character) := by
    exact @isClosed_singleton _ τ (@T2Space.t1Space _ τ hT2) 0
  have hpre : IsClosed (OMA.S_mo_492457.projection ⁻¹' {0}) := hclosed.preimage hcont
  have hsub : Set.range ((↑) : ℚ → ℝ) ⊆ OMA.S_mo_492457.projection ⁻¹' {0} := by
    rintro _ ⟨q, rfl⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact (QuotientAddGroup.eq_zero_iff _).2 (OMA.W3007.rat_mem q)
  have hall : closure (Set.range ((↑) : ℚ → ℝ)) ⊆ OMA.S_mo_492457.projection ⁻¹' {0} :=
    closure_minimal hsub hpre
  rw [Rat.denseRange_cast.closure_range] at hall
  exact OMA.W3007.proj_sqrt2_ne (hall (Set.mem_univ (Real.sqrt 2)))
