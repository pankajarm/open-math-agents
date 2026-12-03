import OMAStatements.S_mo_348574
import Mathlib

namespace OMA.W279

lemma open_cases {X : Type} (s : Set X)
    (hs : @IsOpen X (TopologicalSpace.generateFrom {U : Set X | @IsCompact X ⊥ Uᶜ}) s) :
    s = ∅ ∨ sᶜ.Finite := by
  induction hs with
  | basic u hu =>
    right
    let : TopologicalSpace X := ⊥
    have : DiscreteTopology X := ⟨rfl⟩
    exact IsCompact.finite_of_discrete hu
  | univ => right; simp
  | inter u v _ _ ihu ihv =>
    rcases ihu with h | h
    · left; simp [h]
    rcases ihv with h' | h'
    · left; simp [h']
    right
    rw [Set.compl_inter]
    exact h.union h'
  | sUnion S _ ih =>
    by_cases hne : ∃ u ∈ S, u ≠ ∅
    · obtain ⟨u, huS, hu⟩ := hne
      right
      rcases ih u huS with h | h
      · exact absurd h hu
      · apply h.subset
        apply Set.compl_subset_compl.mpr
        exact Set.subset_sUnion_of_mem huS
    · left
      simp only [not_exists, not_and, not_not] at hne
      exact Set.sUnion_eq_empty.mpr hne

end OMA.W279

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348574.main) := by
  intro h
  have hb : OMA.S_mo_348574.IsBetaStructure (X := OnePoint ℕ) ⊥ inferInstance := by
    refine ⟨⟨inferInstance, inferInstance⟩, bot_le, ?_⟩
    intro x U _ hx
    refine ⟨{x}, ?_, rfl, ?_⟩
    · let : TopologicalSpace (OnePoint ℕ) := ⊥
      have : DiscreteTopology (OnePoint ℕ) := ⟨rfl⟩
      exact isOpen_discrete _
    rw [closure_singleton]
    simpa using hx
  have h2 := (h (OnePoint ℕ) ⊥ ⟨_, hb⟩).1.2
  let t : TopologicalSpace (OnePoint ℕ) :=
    TopologicalSpace.generateFrom {U : Set (OnePoint ℕ) | @IsCompact (OnePoint ℕ) ⊥ Uᶜ}
  have : T2Space (OnePoint ℕ) := h2
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ :=
    t2_separation (x := OnePoint.some 0) (y := OnePoint.some 1) (by simp)
  rcases OMA.W279.open_cases u hu with h1 | h1
  · rw [h1] at hxu; exact hxu
  rcases OMA.W279.open_cases v hv with h2 | h2
  · rw [h2] at hyv; exact hyv
  have hfin : (Set.univ : Set (OnePoint ℕ)).Finite := by
    have : (u ∩ v)ᶜ = Set.univ := by
      rw [Set.disjoint_iff_inter_eq_empty.mp huv]; simp
    rw [← this, Set.compl_inter]
    exact h1.union h2
  exact Set.infinite_univ hfin
