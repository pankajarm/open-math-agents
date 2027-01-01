import OMAStatements.S_mo_138408_c2
import Mathlib

open OMA.S_mo_138408_c2 Finset

namespace W138408

lemma small {n : ℕ} (w : Fin n → ℕ) (k M : ℕ) (hM : ∀ i, w i ≤ M) (s : Finset (Fin n))
    (hs : k ≤ weight w s) : ∃ K ⊆ s, k ≤ weight w K ∧ weight w K ≤ k + M := by
  obtain ⟨K, hK, hmin⟩ := exists_min_image ((s.powerset).filter fun K => k ≤ weight w K) card
    ⟨s, by simp [hs]⟩
  simp only [mem_filter, mem_powerset] at hK hmin
  refine ⟨K, hK.1, hK.2, ?_⟩
  by_contra hc
  push Not at hc
  have hne : K.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl; simp [weight] at hc
  obtain ⟨x, hx⟩ := hne
  have e : weight w K = weight w (K.erase x) + w x := by
    unfold weight; rw [← sum_erase_add _ _ hx]
  have h1 := hmin (K.erase x) ⟨fun y hy => hK.1 (mem_of_mem_erase hy), by have := hM x; omega⟩
  have h2 := card_erase_lt_of_mem hx
  omega

lemma two {α : Type*} {G : SimpleGraph α} {a b c : α} (h1 : a = b ∨ G.Adj a b) (h2 : b = c ∨ G.Adj b c) :
    G.Reachable a c ∧ G.dist a c ≤ 2 := by
  have : ∃ p : G.Walk a c, p.length ≤ 2 := by
    rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
    · exact ⟨SimpleGraph.Walk.nil, by simp⟩
    · exact ⟨SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil, by simp⟩
    · exact ⟨SimpleGraph.Walk.cons h1 SimpleGraph.Walk.nil, by simp⟩
    · exact ⟨SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil), by simp⟩
  obtain ⟨p, hp⟩ := this
  exact ⟨⟨p⟩, (SimpleGraph.dist_le p).trans hp⟩

lemma mono {n : ℕ} (w : Fin n → ℕ) {a b : Finset (Fin n)} (h : a ⊆ b) : weight w a ≤ weight w b :=
  sum_le_sum_of_subset h

end W138408

open W138408 in
theorem OMA.solution : type_of% @OMA.S_mo_138408_c2.main := by
  intro n w k c M hM hc s t hs1 hs2 ht1 ht2
  obtain ⟨K, hKs, hK1, hK2⟩ := small w k M hM s hs1
  obtain ⟨L, hLt, hL1, hL2⟩ := small w k M hM t ht1
  have hU : weight w (K ∪ L) ≤ c := by
    have : weight w (K ∪ L) ≤ weight w K + weight w L := by
      unfold weight; have := sum_union_inter (s₁ := K) (s₂ := L) (f := w); omega
    omega
  apply two (b := K ∪ L)
  · by_cases h : s = K ∪ L
    · exact Or.inl h
    · refine Or.inr (show s ≠ K ∪ L ∧ _ ∧ _ ∧ _ from ⟨h, hs2, hU, ?_⟩)
      exact hK1.trans (mono w (subset_inter hKs subset_union_left))
  · by_cases h : K ∪ L = t
    · exact Or.inl h
    · refine Or.inr (show K ∪ L ≠ t ∧ _ ∧ _ ∧ _ from ⟨h, hU, ht2, ?_⟩)
      exact hL1.trans (mono w (subset_inter subset_union_right hLt))
