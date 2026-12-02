import OMAStatements.S_mo_451314
import Mathlib

theorem OMA.mo451314_sup {L : Type} [CompleteBooleanAlgebra L]
    (hccc : ∀ A : Set L, (⊥ : L) ∉ A → A.PairwiseDisjoint id → A.Countable) (S : Set L) :
    ∃ C ⊆ S, C.Countable ∧ sSup C = sSup S := by
  classical
  let P : Set L := {x | x ≠ ⊥ ∧ ∃ s ∈ S, x ≤ s}
  obtain ⟨W, hWm⟩ := zorn_subset {A : Set L | A ⊆ P ∧ A.PairwiseDisjoint id} (by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun s hs => (hc hs).1,
      (hchain.pairwiseDisjoint_sUnion id).2 fun s hs => (hc hs).2⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩)
  have hWP : W ⊆ P := hWm.prop.1
  have hWd : W.PairwiseDisjoint id := hWm.prop.2
  have hWc : W.Countable := hccc W (fun h => (hWP h).1 rfl) hWd
  have hg : ∀ w : W, ∃ s ∈ S, (w : L) ≤ s := fun w => (hWP w.2).2
  choose g hgS hgle using hg
  have : Countable W := hWc.to_subtype
  refine ⟨Set.range g, Set.range_subset_iff.2 hgS, Set.countable_range g, ?_⟩
  refine le_antisymm (sSup_le_sSup (Set.range_subset_iff.2 hgS)) (sSup_le fun s hs => ?_)
  by_contra hns
  set y := s ⊓ (sSup (Set.range g))ᶜ with hy
  have hy0 : y ≠ ⊥ := by
    intro h
    apply hns
    have hd : Disjoint s (sSup (Set.range g))ᶜ := disjoint_iff.2 h
    exact disjoint_compl_right_iff.1 hd
  have hWle : ∀ w ∈ W, w ≤ sSup (Set.range g) := fun w hw =>
    (hgle ⟨w, hw⟩).trans (le_sSup (Set.mem_range_self _))
  have hins : insert y W ∈ {A : Set L | A ⊆ P ∧ A.PairwiseDisjoint id} := by
    refine ⟨Set.insert_subset ⟨hy0, s, hs, inf_le_left⟩ hWP, hWd.insert fun j hj _ => ?_⟩
    exact (disjoint_compl_left.mono_left inf_le_right).mono_right (hWle j hj)
  have hyW : y ∈ W := hWm.2 hins (Set.subset_insert _ _) (Set.mem_insert _ _)
  exact hy0 (Disjoint.eq_bot_of_le (disjoint_compl_left.mono_left inf_le_right) (hWle y hyW))

theorem OMA.solution : type_of% @OMA.S_mo_451314.main := by
  intro L _
  constructor
  · intro h A hbot hA
    obtain ⟨C, hCA, hCc, hCs⟩ := (h A).1
    refine hCc.mono fun a ha => ?_
    by_contra haC
    have hd : Disjoint a (sSup C) := disjoint_sSup_iff.2 fun c hc =>
      hA ha (hCA hc) (fun e => haC (e ▸ hc))
    have hle : a ≤ sSup C := hCs ▸ le_sSup ha
    exact hbot (hd.eq_bot_of_le hle ▸ ha)
  · intro hccc S
    refine ⟨OMA.mo451314_sup hccc S, ?_⟩
    obtain ⟨C, hCS, hCc, hCs⟩ := OMA.mo451314_sup hccc (compl '' S)
    refine ⟨compl '' C, ?_, hCc.image _, ?_⟩
    · rintro _ ⟨c, hc, rfl⟩
      obtain ⟨s, hs, rfl⟩ := hCS hc
      simpa using hs
    · rw [← compl_sSup', hCs, compl_sSup', Set.image_image]
      simp
