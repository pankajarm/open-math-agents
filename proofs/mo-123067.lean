import OMAStatements.S_mo_123067
import Mathlib

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_123067.main := by
  intro X _ s
  let Q : Set X → Prop := fun s =>
    (∃ u : ℕ → Set X, (∀ i, Bornology.IsBounded (u i)) ∧ s = ⋃ i, u i) ∨
      (∃ u : ℕ → Set X, (∀ i, Bornology.IsBounded (u i)) ∧ sᶜ = ⋃ i, u i)
  change _ ↔ Q s
  constructor
  · intro hs
    induction hs with
    | basic t ht => exact Or.inl ⟨fun _ => t, fun _ => ht, (iUnion_const t).symm⟩
    | empty => exact Or.inl ⟨fun _ => ∅, fun _ => Bornology.isBounded_empty, by simp⟩
    | compl t _ ih =>
      rcases ih with ⟨u, hu, h⟩ | ⟨u, hu, h⟩
      · exact Or.inr ⟨u, hu, by rw [compl_compl, h]⟩
      · exact Or.inl ⟨u, hu, h⟩
    | iUnion f _ ih =>
      by_cases hall : ∀ i, ∃ u : ℕ → Set X, (∀ j, Bornology.IsBounded (u j)) ∧ f i = ⋃ j, u j
      · choose u hu h using hall
        refine Or.inl ⟨fun n => u (Nat.unpair n).1 (Nat.unpair n).2,
          fun n => hu _ _, ?_⟩
        ext x
        simp only [mem_iUnion, h]
        constructor
        · rintro ⟨i, j, hx⟩
          exact ⟨Nat.pair i j, by simpa using hx⟩
        · rintro ⟨n, hx⟩
          exact ⟨_, _, hx⟩
      · push Not at hall
        obtain ⟨i, hi⟩ := hall
        rcases ih i with ⟨u, hu, h⟩ | ⟨u, hu, h⟩
        · exact absurd h (hi u hu)
        · refine Or.inr ⟨fun j => u j ∩ (⋃ k, f k)ᶜ, fun j => (hu j).subset inter_subset_left, ?_⟩
          rw [← iUnion_inter, ← h]
          ext x
          simp only [mem_inter_iff, mem_compl_iff, mem_iUnion, not_exists]
          exact ⟨fun hx => ⟨hx i, hx⟩, fun hx => hx.2⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, h⟩)
    · exact MeasurableSet.iUnion fun i => MeasurableSpace.measurableSet_generateFrom (hu i)
    · rw [← compl_compl s, h]
      apply MeasurableSet.compl
      exact MeasurableSet.iUnion fun i => MeasurableSpace.measurableSet_generateFrom (hu i)
