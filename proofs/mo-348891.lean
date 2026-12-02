import OMAStatements.S_mo_348891
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_348891.main := by
  refine ⟨?_, ?_⟩
  · intro n G H queried hG hH hcard hagree
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    have key : u ∈ queried ∨ v ∈ queried := by
      by_contra hc
      push Not at hc
      have hsub : queried ⊆ (Finset.univ.erase u).erase v := by
        intro x hx
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => hc.2 (h ▸ hx), fun h => hc.1 (h ▸ hx)⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (by simp [Ne.symm huv]), Finset.card_erase_of_mem (by simp),
        Finset.card_univ, Fintype.card_fin] at h1
      have : 2 ≤ n := by
        have := Finset.card_le_univ ({u, v} : Finset (Fin n))
        rw [Finset.card_pair huv, Fintype.card_fin] at this
        exact this
      omega
    rcases key with hu | hv
    · rw [← SimpleGraph.dist_eq_one_iff_adj, ← SimpleGraph.dist_eq_one_iff_adj, hagree u hu v]
    · rw [SimpleGraph.adj_comm G, SimpleGraph.adj_comm H, ← SimpleGraph.dist_eq_one_iff_adj,
        ← SimpleGraph.dist_eq_one_iff_adj, hagree v hv u]
  · intro n queried hn hcard
    have hc2 : 1 < (Finset.univ \ queried).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc2
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at ha hb
    let H : SimpleGraph (Fin n) := SimpleGraph.fromRel (fun x y => ¬ (x = a ∧ y = b) ∧ ¬ (x = b ∧ y = a))
    have hadj : ∀ x y, H.Adj x y ↔ x ≠ y ∧ ¬ (x = a ∧ y = b) ∧ ¬ (x = b ∧ y = a) := by
      intro x y
      simp only [H, SimpleGraph.fromRel_adj]
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · exact ⟨h1, h2⟩
        · exact ⟨h1, fun h => h2.2 ⟨h.2, h.1⟩, fun h => h2.1 ⟨h.2, h.1⟩⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, Or.inl h2⟩
    obtain ⟨c, hca, hcb⟩ : ∃ c : Fin n, c ≠ a ∧ c ≠ b := by
      by_contra hc
      push Not at hc
      have hsub : (Finset.univ : Finset (Fin n)) ⊆ {a, b} := by
        intro x _
        by_cases hx : x = a
        · simp [hx]
        · simp [hc x hx]
      have := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at this
      have := Finset.card_le_two (a := a) (b := b)
      omega
    refine ⟨H, ?_, ?_, ?_⟩
    · have : Nonempty (Fin n) := ⟨c⟩
      refine SimpleGraph.Connected.mk ?_
      have hr : ∀ x, H.Reachable c x := by
        intro x
        by_cases hx : x = c
        · subst hx; rfl
        · apply SimpleGraph.Adj.reachable
          rw [hadj]
          exact ⟨Ne.symm hx, fun h => hca h.1, fun h => hcb h.1⟩
      intro x y
      exact (hr x).symm.trans (hr y)
    · intro h
      have : H.Adj a b := by rw [h]; exact hab
      rw [hadj] at this
      exact this.2.1 ⟨rfl, rfl⟩
    · intro u hu v
      have hua : u ≠ a := fun h => ha (h ▸ hu)
      have hub : u ≠ b := fun h => hb (h ▸ hu)
      by_cases huv : u = v
      · subst huv; simp
      · have h1 : (⊤ : SimpleGraph (Fin n)).dist u v = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr huv
        have h2 : H.dist u v = 1 := by
          rw [SimpleGraph.dist_eq_one_iff_adj, hadj]
          exact ⟨huv, fun h => hua h.1, fun h => hub h.1⟩
        rw [h1, h2]
