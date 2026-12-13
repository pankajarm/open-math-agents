import OMAStatements.S_mo_321774
import Mathlib

-- Credit: @pankajarm

open SimpleGraph

theorem OMA.aux_common_nbr (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V)
    (hdeg : ∀ u v : V, u ≠ v → ¬ G.Adj u v → Fintype.card V - 1 ≤ G.degree u + G.degree v) :
    ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj w v := by
  intro u v huv hnadj
  by_contra hcon
  have hdisj : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w hu hv
    rw [mem_neighborFinset] at hu hv
    exact hcon ⟨w, hu, hv.symm⟩
  have hsub : G.neighborFinset u ∪ G.neighborFinset v ⊆ (Finset.univ.erase u).erase v := by
    intro w hw
    rw [Finset.mem_union, mem_neighborFinset, mem_neighborFinset] at hw
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    rcases hw with h | h
    · exact ⟨by rintro rfl; exact hnadj h, by rintro rfl; exact h.ne rfl⟩
    · exact ⟨by rintro rfl; exact h.ne rfl, by rintro rfl; exact hnadj h.symm⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, card_neighborFinset_eq_degree,
    card_neighborFinset_eq_degree] at h1
  have hvu : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩
  rw [Finset.card_erase_of_mem hvu, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ] at h1
  have := hdeg u v huv hnadj
  omega

theorem OMA.solution : type_of% @OMA.S_mo_321774.main := by
  intro V _ _ G _ hcard hdeg
  have key := OMA.aux_common_nbr V G hcard hdeg
  refine ⟨key, ?_⟩
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨fun u v => ?_⟩
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl u
  by_cases hadj : G.Adj u v
  · exact hadj.reachable
  obtain ⟨w, h1, h2⟩ := key u v huv hadj
  exact h1.reachable.trans h2.reachable
