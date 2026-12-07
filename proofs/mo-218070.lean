import OMAStatements.S_mo_218070
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_218070.main := by
  intro s k m ell hell _ p hdist hblocks hint
  constructor
  · have hinj : Function.Injective p := by
      intro i j h
      by_contra hne
      exact hdist i j hne (by rw [h])
    have := Fintype.card_le_of_injective p hinj
    simpa [Fintype.card_fun, Fintype.card_fin] using this
  · classical
    let B : Fin m × Fin k → Finset (Fin (s * k)) := fun ia =>
      (Finset.univ : Finset (Fin (s * k))).filter fun x => p ia.1 x = ia.2
    have hdisj : ∀ x ∈ (Finset.univ : Finset (Fin m × Fin k)),
        ∀ y ∈ (Finset.univ : Finset (Fin m × Fin k)), x ≠ y →
        Disjoint ((B x).powersetCard (ell + 1)) ((B y).powersetCard (ell + 1)) := by
      rintro ⟨i, a⟩ - ⟨j, b⟩ - hne
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      rw [Finset.mem_powersetCard] at ht1 ht2
      by_cases hij : i = j
      · subst hij
        have hab : a ≠ b := fun h => hne (by rw [h])
        have hne' : t.Nonempty := by
          rw [← Finset.card_pos, ht1.2]; omega
        obtain ⟨x, hx⟩ := hne'
        have h1 := ht1.1 hx
        have h2 := ht2.1 hx
        simp only [B, Finset.mem_filter] at h1 h2
        exact hab (h1.2.symm.trans h2.2)
      · have hsub : t ⊆ (Finset.univ : Finset (Fin (s * k))).filter
            fun x => p i x = a ∧ p j x = b := by
          intro x hx
          have h1 := ht1.1 hx
          have h2 := ht2.1 hx
          simp only [B, Finset.mem_filter] at h1 h2
          simp [h1.2, h2.2]
        have := Finset.card_le_card hsub
        have := hint i j hij a b
        omega
    have hcard := Finset.card_biUnion hdisj
    have hsum : ∑ ia ∈ (Finset.univ : Finset (Fin m × Fin k)),
        ((B ia).powersetCard (ell + 1)).card = m * k * s.choose (ell + 1) := by
      simp only [Finset.card_powersetCard]
      have : ∀ ia : Fin m × Fin k, (B ia).card = s := fun ia => hblocks ia.1 ia.2
      simp [this, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have hsub : ((Finset.univ : Finset (Fin m × Fin k)).biUnion
        fun ia => (B ia).powersetCard (ell + 1)) ⊆
        (Finset.univ : Finset (Fin (s * k))).powersetCard (ell + 1) := by
      intro t ht
      rw [Finset.mem_biUnion] at ht
      obtain ⟨ia, -, ht⟩ := ht
      rw [Finset.mem_powersetCard] at ht ⊢
      exact ⟨Finset.subset_univ _, ht.2⟩
    have := Finset.card_le_card hsub
    rw [hcard, hsum, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at this
    exact this
