import OMAStatements.S_mo_405305
import Mathlib

theorem OMA.aux405 {Ω : Type} (P : Set (Set Ω)) (hd : P.PairwiseDisjoint id) (S : Set Ω)
    (hS : (MeasurableSpace.DynkinSystem.generate P).Has S) :
    ∀ B ∈ P, B ⊆ S ∨ Disjoint B S := by
  induction hS with
  | basic t ht =>
    intro B hB
    by_cases h : B = t
    · left; rw [h]
    · right; exact hd hB ht h
  | empty => intro B hB; right; simp
  | compl h ih =>
    intro B hB
    rcases ih B hB with h1 | h1
    · right; exact Set.disjoint_compl_right_iff_subset.mpr h1
    · left; exact Set.subset_compl_iff_disjoint_right.mpr h1
  | @iUnion f hdis h ih =>
    intro B hB
    by_cases hx : ∃ i, B ⊆ f i
    · obtain ⟨i, hi⟩ := hx
      left; exact hi.trans (Set.subset_iUnion _ i)
    · right
      rw [Set.disjoint_iUnion_right]
      intro i
      rcases ih i B hB with h1 | h1
      · exact absurd ⟨i, h1⟩ hx
      · exact h1

theorem OMA.solution : type_of% @OMA.S_mo_405305.main := by
  intro Ω _ P hne hd hcov
  ext S
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hS, ⟨x, hx⟩, hmin⟩
    have hxu : x ∈ ⋃₀ P := by rw [hcov]; trivial
    obtain ⟨B, hB, hxB⟩ := hxu
    have hBS : B ⊆ S := by
      rcases OMA.aux405 P hd S hS B hB with h | h
      · exact h
      · exact absurd hx (Set.disjoint_left.mp h hxB)
    have := hmin B (MeasurableSpace.DynkinSystem.GenerateHas.basic B hB) (hne B hB) hBS
    rw [← this]; exact hB
  · intro hS
    refine ⟨MeasurableSpace.DynkinSystem.GenerateHas.basic S hS, hne S hS, ?_⟩
    intro T hT hTne hTS
    rcases OMA.aux405 P hd T hT S hS with h | h
    · exact Set.Subset.antisymm hTS h
    · obtain ⟨y, hy⟩ := hTne
      exact absurd hy (Set.disjoint_left.mp h (hTS hy))
