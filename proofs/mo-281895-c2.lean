import OMAStatements.S_mo_281895_c2
import Mathlib

namespace W_pg00_281895

open OMA.S_mo_281895_c2

theorem lub_eq {α : Type} {S : Set (Set α)} {a : Set α} (ha : IsLUB S a) : a = ⋃₀ S := by
  have h2 : IsLUB S (sSup S) := isLUB_sSup S
  rw [ha.unique h2, Set.sSup_eq_sUnion]

theorem kan_pres {α D : Type} [CompleteLattice D] (f : Set α →o D) : Pres (kanFin f) := by
  intro S hne hdir a ha
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (kanFin f).monotone (ha.1 hx)
  · intro b hb
    show (⨆ (t : Finset α) (_ : (t : Set α) ⊆ a), f t) ≤ b
    refine iSup₂_le fun t ht => ?_
    have ht' : (t : Set α) ⊆ ⋃ i ∈ S, id i := by
      rw [lub_eq ha, Set.sUnion_eq_biUnion] at ht
      exact ht
    obtain ⟨i, hiS, hti⟩ :=
      DirectedOn.exists_mem_subset_of_finset_subset_biUnion (f := id) hne hdir ht'
    have h1 : f t ≤ kanFin f i := by
      show f t ≤ ⨆ (u : Finset α) (_ : (u : Set α) ⊆ i), f u
      exact le_iSup₂_of_le t hti le_rfl
    exact h1.trans (hb ⟨i, hiS, rfl⟩)

theorem kan_le {α D : Type} [CompleteLattice D] (f : Set α →o D) : kanFin f ≤ f := by
  intro s
  show (⨆ (t : Finset α) (_ : (t : Set α) ⊆ s), f t) ≤ f s
  exact iSup₂_le fun t ht => f.monotone ht

theorem kan_greatest {α D : Type} [CompleteLattice D] (f : Set α →o D) (g : Set α →o D)
    (hg : Pres g) (hgf : g ≤ f) : g ≤ kanFin f := by
  classical
  intro s
  let S : Set (Set α) := {u | ∃ t : Finset α, (t : Set α) ⊆ s ∧ u = t}
  have hne : S.Nonempty := ⟨((∅ : Finset α) : Set α), ∅, by simp, rfl⟩
  have hdir : DirectedOn (· ≤ ·) S := by
    rintro _ ⟨t₁, h₁, rfl⟩ _ ⟨t₂, h₂, rfl⟩
    refine ⟨((t₁ ∪ t₂ : Finset α) : Set α), ⟨t₁ ∪ t₂, ?_, rfl⟩, ?_, ?_⟩
    · rw [Finset.coe_union]; exact Set.union_subset h₁ h₂
    · rw [Finset.coe_union]; exact Set.subset_union_left
    · rw [Finset.coe_union]; exact Set.subset_union_right
  have hlub : IsLUB S s := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ht
    · intro b hb x hx
      have hmem : (({x} : Finset α) : Set α) ∈ S := ⟨{x}, by simpa using hx, rfl⟩
      have := hb hmem
      exact this (by simp)
  refine (hg S hne hdir s hlub).2 ?_
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  have h1 : f t ≤ kanFin f s := by
    show f t ≤ ⨆ (u : Finset α) (_ : (u : Set α) ⊆ s), f u
    exact le_iSup₂_of_le t ht le_rfl
  exact (hgf _).trans h1

theorem kan_fin {α D : Type} [CompleteLattice D] (f : Set α →o D) (t : Finset α) :
    kanFin f t = f t := by
  refine le_antisymm (kan_le f _) ?_
  show f t ≤ ⨆ (u : Finset α) (_ : (u : Set α) ⊆ (t : Set α)), f u
  exact le_iSup₂_of_le t subset_rfl le_rfl

end W_pg00_281895

open W_pg00_281895 in
theorem OMA.solution : type_of% @OMA.S_mo_281895_c2.main := by
  intro α D _ f
  refine ⟨kan_pres f, kan_le f, kan_greatest f, kan_fin f, ?_⟩
  constructor
  · intro hf
    exact le_antisymm (kan_le f) (kan_greatest f f hf le_rfl)
  · intro h
    have := kan_pres f
    rw [h] at this
    exact this
