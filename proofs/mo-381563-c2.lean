import OMAStatements.S_mo_381563_c2
import Mathlib.RingTheory.Nakayama
import Mathlib.Topology.Algebra.MulAction
import Mathlib.LinearAlgebra.Pi
import Mathlib.Topology.Separation.Hausdorff

theorem OMA.solution : type_of% @OMA.S_mo_381563_c2.main := by
  intro R I _ _ _ _ M _ _ _ _ _ N P S e T J Q he hJ hnorm hfg hcof
  constructor
  · intro gen j _ x hx
    rw [gen] at hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    refine ⟨r, ?_⟩
    rw [Pi.smul_apply, sub_self]
    exact Submodule.zero_mem _
  intro test
  have localgen (j : I) (hj : j ∈ T) : Q j ≤ Submodule.span R {e j} := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (hfg j hj) hJ
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, hr⟩ := test j hj x hx
    exact Submodule.mem_sup.mpr
      ⟨r • e j, Submodule.mem_span_singleton.mpr ⟨r, rfl⟩,
        x j - r • e j, hr, add_sub_cancel _ _⟩
  have ev (x : ∀ i, M i) (hx : x ∈ S) (i : I) : x i ∈ Q i := ⟨x, hx, rfl⟩
  apply le_antisymm _ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he))
  intro x hx
  let fiber (i : I) := {r : R | r • e i = x i}
  have closed (i : I) : IsClosed (fiber i) :=
    isClosed_eq (continuous_id.smul continuous_const) continuous_const
  have joint (b : Finset I) : (Set.univ ∩ ⋂ i ∈ b, fiber i).Nonempty := by
    obtain ⟨j, hj, above⟩ := hcof b
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (localgen j hj (ev x hx j))
    refine ⟨r, Set.mem_univ _, Set.mem_iInter.mpr fun i =>
      Set.mem_iInter.mpr fun hi => ?_⟩
    obtain ⟨hij, inj⟩ := above i hi
    apply inj ((Q i).smul_mem r (ev e he i)) (ev x hx i)
    rw [map_smul, ← hnorm e he i j hij, ← hnorm x hx i j hij, ← map_smul, hr]
  obtain ⟨r, _, hr⟩ := isCompact_univ.inter_iInter_nonempty fiber closed joint
  exact Submodule.mem_span_singleton.mpr ⟨r, funext fun i => Set.mem_iInter.mp hr i⟩
