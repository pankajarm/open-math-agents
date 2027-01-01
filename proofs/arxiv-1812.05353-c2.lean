import OMAStatements.S_arxiv_1812_05353_c2
import Mathlib

namespace OMA.P_arxiv_1812_05353_c2

lemma mem_cn {V : Type} (G : SimpleGraph V) (u v w : V) :
    w ∈ G.commonNeighbors u v ↔ G.Adj u w ∧ G.Adj v w :=
  G.mem_commonNeighbors

lemma card_zero_iff {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (u v : V) :
    Fintype.card (G.commonNeighbors u v) = 0 ↔ ∀ w, ¬ (G.Adj u w ∧ G.Adj v w) := by
  rw [Fintype.card_eq_zero_iff, isEmpty_subtype]
  simp only [mem_cn]

lemma card_pos_iff' {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (u v : V) :
    0 < Fintype.card (G.commonNeighbors u v) ↔ ∃ w, G.Adj u w ∧ G.Adj v w := by
  rw [Fintype.card_pos_iff, nonempty_subtype]
  simp only [mem_cn]

end OMA.P_arxiv_1812_05353_c2

open OMA.P_arxiv_1812_05353_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1812_05353_c2.main := by
  intro V _ _ _ G _
  refine ⟨⟨fun h => ?_, fun ⟨hreg, htri, hle, hge⟩ => ?_⟩, fun h => ?_⟩
  · refine ⟨h.regular, ?_, ?_, ?_⟩
    · intro u v w huv hvw huw
      have h0 := h.of_adj u w huw
      rw [card_zero_iff] at h0
      exact h0 v ⟨huv, hvw.symm⟩
    · intro u v hne
      by_cases ha : G.Adj u v
      · rw [h.of_adj u v ha]; omega
      · rw [h.of_not_adj hne ha]
    · intro u v hne ha
      have h1 := h.of_not_adj hne ha
      have : 0 < Fintype.card (G.commonNeighbors u v) := by omega
      obtain ⟨w, h1, h2⟩ := (card_pos_iff' G u v).1 this
      exact ⟨w, h1, h2.symm⟩
  · refine ⟨rfl, hreg, ?_, ?_⟩
    · intro u v ha
      rw [card_zero_iff]
      rintro w ⟨h1, h2⟩
      exact htri u w v h1 h2.symm ha
    · intro u v hne ha
      have h1 := hle u v hne
      obtain ⟨w, h2, h3⟩ := hge u v hne ha
      have : 0 < Fintype.card (G.commonNeighbors u v) :=
        (card_pos_iff' G u v).2 ⟨w, h2, h3.symm⟩
      omega
  · have hn : 0 < Fintype.card V := Fintype.card_pos
    have hp := h.param_eq G hn
    have hc : Fintype.card V = 3250 := by omega
    refine ⟨hc, ?_⟩
    have hs := G.sum_degrees_eq_twice_card_edges
    have hd : ∀ v, G.degree v = 57 := h.regular
    simp only [hd, Finset.sum_const, Finset.card_univ, hc, smul_eq_mul] at hs
    omega
