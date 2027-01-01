import OMAStatements.S_arxiv_2410_19295_c2
import Mathlib

namespace OMAProofO2410

open OMA.S_arxiv_2410_19295_c2

theorem connected_of_pairwise {V : Type} (G : SimpleGraph V) (S : Set V) (hne : S.Nonempty)
    (h : ∀ x ∈ S, ∀ y ∈ S, x = y ∨ G.Adj x y) : (G.induce S).Connected := by
  have : Nonempty S := ⟨⟨hne.some, hne.some_mem⟩⟩
  refine SimpleGraph.Connected.mk ?_
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  rcases h x hx y hy with rfl | hxy
  · rfl
  · exact SimpleGraph.Adj.reachable (by simpa using hxy)

theorem minor (a b s : ℕ) (hs : s ≤ min a b) :
    HasCliqueMinor (completeBipartiteGraph (Fin a) (Fin b)) s := by
  have ha : s ≤ a := le_trans hs (min_le_left _ _)
  have hb : s ≤ b := le_trans hs (min_le_right _ _)
  refine ⟨fun u => {Sum.inl ⟨u.1, by omega⟩, Sum.inr ⟨u.1, by omega⟩}, ?_, ?_, ?_⟩
  · intro u
    apply connected_of_pairwise
    · exact ⟨_, Set.mem_insert _ _⟩
    · intro x hx y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
  · intro u v huv
    rw [Set.disjoint_left]
    intro x hx hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    apply huv
    rcases hx with rfl | rfl <;> rcases hy with h | h <;> simp_all [Fin.ext_iff]
  · intro u v _
    exact ⟨Sum.inl ⟨u.1, by omega⟩, Set.mem_insert _ _, Sum.inr ⟨v.1, by omega⟩,
      by simp, by simp⟩

theorem decomp_left (a b : ℕ) (hab : a ≤ b) :
    HasPathDecomp (completeBipartiteGraph (Fin a) (Fin b)) a := by
  classical
  refine ⟨b, fun j => Finset.univ.map Function.Embedding.inl ∪ {Sum.inr j}, ?_, ?_, ?_, ?_⟩
  · rintro (i | j)
    · have : 0 < b := by have := i.2; omega
      exact ⟨⟨0, this⟩, by simp⟩
    · exact ⟨j, by simp⟩
  · rintro (i | j) (i' | j') h
    · simp at h
    · exact ⟨j', by simp⟩
    · exact ⟨j, by simp⟩
    · simp at h
  · rintro (x | x) i j k hij hjk hi hk
    · simp
    · simp at hi hk
      subst hi; subst hk
      simp [le_antisymm hjk hij]
  · intro j
    calc (Finset.univ.map Function.Embedding.inl ∪ {Sum.inr j}).card
        ≤ (Finset.univ.map (Function.Embedding.inl : Fin a ↪ Fin a ⊕ Fin b)).card +
          ({Sum.inr j} : Finset (Fin a ⊕ Fin b)).card := Finset.card_union_le _ _
      _ = a + 1 := by simp

theorem decomp_right (a b : ℕ) (hab : b ≤ a) :
    HasPathDecomp (completeBipartiteGraph (Fin a) (Fin b)) b := by
  classical
  refine ⟨a, fun i => {Sum.inl i} ∪ Finset.univ.map Function.Embedding.inr, ?_, ?_, ?_, ?_⟩
  · rintro (i | j)
    · exact ⟨i, by simp⟩
    · have : 0 < a := by have := j.2; omega
      exact ⟨⟨0, this⟩, by simp⟩
  · rintro (i | j) (i' | j') h
    · simp at h
    · exact ⟨i, by simp⟩
    · exact ⟨i', by simp⟩
    · simp at h
  · rintro (x | x) i j k hij hjk hi hk
    · simp at hi hk
      subst hi; subst hk
      simp [le_antisymm hjk hij]
    · simp
  · intro i
    calc ({Sum.inl i} ∪ Finset.univ.map Function.Embedding.inr).card
        ≤ ({Sum.inl i} : Finset (Fin a ⊕ Fin b)).card +
          (Finset.univ.map (Function.Embedding.inr : Fin b ↪ Fin a ⊕ Fin b)).card :=
          Finset.card_union_le _ _
      _ = b + 1 := by simp; omega

theorem decomp_mono {V : Type} (G : SimpleGraph V) (s t : ℕ) (hst : s ≤ t)
    (h : HasPathDecomp G s) : HasPathDecomp G t := by
  obtain ⟨m, bag, h1, h2, h3, h4⟩ := h
  exact ⟨m, bag, h1, h2, h3, fun i => le_trans (h4 i) (by omega)⟩

theorem decomp (a b : ℕ) : HasPathDecomp (completeBipartiteGraph (Fin a) (Fin b)) (min a b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]; exact decomp_left a b h
  · rw [min_eq_right h]; exact decomp_right a b h

end OMAProofO2410

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_19295_c2.main := by
  intro a b
  refine ⟨fun s hs => OMAProofO2410.minor a b s hs, OMAProofO2410.decomp a b, ?_⟩
  intro t ht
  apply OMAProofO2410.decomp_mono _ (min a b) t _ (OMAProofO2410.decomp a b)
  by_contra hlt
  exact ht (OMAProofO2410.minor a b (t + 1) (by omega))
