import OMAStatements.S_mo_467528

theorem OMA.solution : type_of% @OMA.S_mo_467528.main := by
  intro G K _ m χ
  have part1 : ∀ z₁ z₂ : Fin (m + 1) → K,
      (∀ i : Fin (m + 1), z₁ i ≠ 0 ↔ z₂ i ≠ 0) →
      OMA.S_mo_467528.projStab χ z₁ = OMA.S_mo_467528.projStab χ z₂ := by
    have half : ∀ z₁ z₂ : Fin (m + 1) → K,
        (∀ i : Fin (m + 1), z₁ i ≠ 0 ↔ z₂ i ≠ 0) →
        OMA.S_mo_467528.projStab χ z₁ ⊆ OMA.S_mo_467528.projStab χ z₂ := by
      intro z₁ z₂ hs g hg
      obtain ⟨c, hc, h⟩ := hg
      refine ⟨c, hc, fun i => ?_⟩
      by_cases hz : z₂ i = 0
      · rw [hz, mul_zero, mul_zero]
      · have hz1 : z₁ i ≠ 0 := (hs i).mpr hz
        have h2 : χ i g = c := mul_right_cancel₀ hz1 (h i)
        rw [h2]
    intro z₁ z₂ hs
    exact Set.Subset.antisymm (half z₁ z₂ hs) (half z₂ z₁ (fun i => (hs i).symm))
  refine ⟨part1, fun S hS => ?_⟩
  classical
  let f : Finset (Fin (m + 1)) → Set G := fun s =>
    OMA.S_mo_467528.projStab χ (fun i => if i ∈ s then (1 : K) else 0)
  have hsub : S ⊆ (Finset.univ.powerset.erase ∅).image f := by
    intro H hH
    obtain ⟨z, hz, rfl⟩ := hS H hH
    rw [Finset.mem_image]
    refine ⟨Finset.univ.filter (fun i => z i ≠ 0), ?_, ?_⟩
    · rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
      intro hempty
      apply hz
      funext i
      by_contra hi
      have : i ∈ Finset.univ.filter (fun i => z i ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      rw [hempty] at this
      simp at this
    · apply part1
      intro i
      simp
  have hcard : (Finset.univ.powerset.erase (∅ : Finset (Fin (m + 1)))).card =
      2 ^ (m + 1) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.empty_subset _)),
      Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
  have h1 : S.card ≤ 2 ^ (m + 1) - 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hcard.le)
  have h2 : 0 < 2 ^ (m + 1) := Nat.two_pow_pos _
  exact ⟨h1, by omega⟩
