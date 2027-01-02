import OMAStatements.S_mo_380999_c2
import Mathlib

namespace W380

open Set

/-- The complement of a `G_δ` set is a countable union of closed sets. -/
theorem compl_of_isGδ {X : Type} [TopologicalSpace X] {s : Set X} (hs : IsGδ s) :
    ∃ C : Set (Set X), C.Countable ∧ (∀ c ∈ C, IsClosed c) ∧ sᶜ = ⋃₀ C := by
  obtain ⟨T, hTo, hTc, rfl⟩ := hs
  refine ⟨compl '' T, hTc.image _, ?_, ?_⟩
  · rintro c ⟨t, ht, rfl⟩
    exact (hTo t ht).isClosed_compl
  · rw [compl_sInter]

end W380

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_380999_c2.main := by
  intro X _ _ A hK hfin
  have hA : ∀ q : ℚ, IsGδ (A q) := fun q => by
    simpa using hK {q} isCompact_singleton
  refine ⟨⟨range A, countable_range A, ?_, by rw [sUnion_range]⟩, ?_⟩
  · rintro s ⟨q, rfl⟩
    exact hA q
  -- the open-set part: points avoiding the closures of all `A q` with `q ∉ F`
  set O : Finset ℚ → Set X := fun F => ⋂ (q : ℚ) (_ : q ∉ F), (closure (A q))ᶜ with hO
  have hOg : ∀ F, IsGδ (O F) := fun F =>
    IsGδ.iInter fun q => IsGδ.iInter fun _ => isClosed_closure.isOpen_compl.isGδ
  -- the finite part: the union of `A q` over `q ∈ F` is `G_δ`
  have hB : ∀ F : Finset ℚ, IsGδ (⋃ q ∈ (F : Set ℚ), A q) := fun F =>
    hK _ F.finite_toSet.isCompact
  choose TB hTBo hTBc hTBeq using hB
  set T : Set (Set X) := ⋃ F : Finset ℚ, (fun t => (O F ∩ tᶜ)ᶜ) '' TB F with hT
  refine ⟨T, ?_, ?_, ?_⟩
  · exact countable_iUnion fun F => (hTBc F).image _
  · intro u hu
    simp only [hT, mem_iUnion, mem_image] at hu
    obtain ⟨F, t, ht, rfl⟩ := hu
    exact W380.compl_of_isGδ ((hOg F).inter (hTBo F t ht).isClosed_compl.isGδ)
  · ext x
    simp only [mem_iUnion, mem_sInter, hT, mem_image]
    constructor
    · rintro ⟨q0, hq0⟩ u ⟨F, t, ht, rfl⟩
      rintro ⟨hxO, hxt⟩
      by_cases hq : q0 ∈ F
      · apply hxt
        have hxB : x ∈ ⋃ q ∈ (F : Set ℚ), A q := mem_biUnion (by simpa using hq) hq0
        rw [hTBeq F] at hxB
        exact hxB t ht
      · have : x ∈ (closure (A q0))ᶜ := by
          simp only [hO, mem_iInter] at hxO
          exact hxO q0 hq
        exact this (subset_closure hq0)
    · intro hx
      by_contra hne
      push_neg at hne
      set F : Finset ℚ := (hfin x).toFinset with hF
      have hxO : x ∈ O F := by
        simp only [hO, mem_iInter]
        intro q hq hxq
        exact hq (by simpa [hF] using hxq)
      have hxB : x ∉ ⋃ q ∈ (F : Set ℚ), A q := by
        simp only [mem_iUnion, not_exists]
        intro q _ hxq
        exact hne q hxq
      rw [hTBeq F] at hxB
      simp only [mem_sInter, not_forall] at hxB
      obtain ⟨t, ht, hxt⟩ := hxB
      exact hx _ ⟨F, t, ht, rfl⟩ ⟨hxO, hxt⟩
