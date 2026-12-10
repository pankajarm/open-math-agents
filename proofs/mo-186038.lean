import OMAStatements.S_mo_186038
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_186038.main := by
  refine ⟨fun x => x.Finite, ?_, ?_⟩
  · intro block x y hxy hout
    apply propext
    constructor
    · intro hx
      apply (hx.union block.finite_toSet).subset
      intro n hn
      by_cases hb : n ∈ block
      · exact Or.inr hb
      · exact Or.inl ((hout n hb).mpr hn)
    · intro hy
      exact hy.subset hxy
  · intro h
    have := h ∅ Set.univ (Set.empty_subset _)
    have h2 : (Set.univ : Set ℕ).Finite := by
      have h3 : (∅ : Set ℕ).Finite = (Set.univ : Set ℕ).Finite := this
      rw [← h3]; exact Set.finite_empty
    exact Set.infinite_univ h2
