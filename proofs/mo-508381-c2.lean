import OMAStatements.S_mo_508381_c2
import Mathlib

namespace TSPSub

open SimpleGraph

theorem general (W : Type) [DecidableEq W] (H : SimpleGraph W) (v a b c : W)
    (ha : H.Adj v a) (hb : H.Adj v b) (hc : H.Adj v c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hdeg : ∀ x, (x = a ∨ x = b ∨ x = c) → ∃ y z : W, ∀ w, H.Adj x w → w = y ∨ w = z)
    (u : W) (p : H.Walk u u) : ¬ p.IsHamiltonianCycle := by
  intro hp
  have hcyc := hp.isCycle
  -- each of a, b, c is joined to v along the cycle
  have key : ∀ x, (x = a ∨ x = b ∨ x = c) → H.Adj v x → p.toSubgraph.Adj v x := by
    intro x hx hvx
    obtain ⟨y, z, hyz⟩ := hdeg x hx
    have h2 := hcyc.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support x)
    by_contra hnot
    have hsub : p.toSubgraph.neighborSet x ⊆ ({y, z} : Set W) \ {v} := by
      intro w hw
      have hw' : p.toSubgraph.Adj x w := hw
      refine ⟨?_, ?_⟩
      · rcases hyz w hw'.adj_sub with h | h <;> simp [h]
      · rintro rfl
        exact hnot hw'.symm
    have hv : v = y ∨ v = z := hyz v hvx.symm
    have hle : (({y, z} : Set W) \ {v}).ncard ≤ 1 := by
      rcases hv with rfl | rfl
      · calc (({v, z} : Set W) \ {v}).ncard ≤ ({z} : Set W).ncard := by
              apply Set.ncard_le_ncard
              intro w hw
              rcases hw with ⟨hw1, hw2⟩
              rcases hw1 with h | h
              · exact absurd h hw2
              · exact h
              · exact Set.finite_singleton z
          _ = 1 := Set.ncard_singleton z
      · calc (({y, v} : Set W) \ {v}).ncard ≤ ({y} : Set W).ncard := by
              apply Set.ncard_le_ncard
              intro w hw
              rcases hw with ⟨hw1, hw2⟩
              rcases hw1 with h | h
              · exact h
              · exact absurd h hw2
              · exact Set.finite_singleton y
          _ = 1 := Set.ncard_singleton y
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  have hA := key a (Or.inl rfl) ha
  have hB := key b (Or.inr (Or.inl rfl)) hb
  have hC := key c (Or.inr (Or.inr rfl)) hc
  have h2 := hcyc.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support v)
  have hsub : ({a, b, c} : Set W) ⊆ p.toSubgraph.neighborSet v := by
    intro w hw
    rcases hw with rfl | rfl | rfl
    · exact hA
    · exact hB
    · exact hC
  have h3 : ({a, b, c} : Set W).ncard = 3 := Set.ncard_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
  have := Set.ncard_le_ncard hsub (p.finite_neighborSet_toSubgraph)
  omega

open OMA.S_mo_508381_c2 in
theorem sub (V : Type) [DecidableEq V] (G : SimpleGraph V) (v a b c : V)
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (u : V ⊕ G.edgeSet) (p : (subdivide G).Walk u u) : ¬ p.IsHamiltonianCycle := by
  let ea : G.edgeSet := ⟨s(v, a), ha⟩
  let eb : G.edgeSet := ⟨s(v, b), hb⟩
  let ec : G.edgeSet := ⟨s(v, c), hc⟩
  have adj : ∀ (e : G.edgeSet), v ∈ (e : Sym2 V) → (subdivide G).Adj (Sum.inl v) (Sum.inr e) :=
    fun e he => by show _ ∨ _; exact Or.inl ⟨v, e, rfl, rfl, he⟩
  have hne : ∀ x y : V, x ≠ y → ∀ (hx : G.Adj v x) (hy : G.Adj v y),
      (Sum.inr ⟨s(v, x), hx⟩ : V ⊕ G.edgeSet) ≠ Sum.inr ⟨s(v, y), hy⟩ := by
    intro x y hxy hx hy h
    have h' : s(v, x) = s(v, y) := by
      have := Sum.inr.inj h
      exact congrArg Subtype.val this
    rcases Sym2.eq_iff.mp h' with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact hxy h
    · exact hxy (h2.trans h1)
  apply general (V ⊕ G.edgeSet) (subdivide G) (Sum.inl v) (Sum.inr ea) (Sum.inr eb) (Sum.inr ec)
    (adj ea (Sym2.mem_mk_left v a)) (adj eb (Sym2.mem_mk_left v b)) (adj ec (Sym2.mem_mk_left v c))
    (hne a b hab ha hb) (hne a c hac ha hc) (hne b c hbc hb hc)
  · intro x hx
    have : ∃ x' y' : V, ∃ h : G.Adj x' y', x = Sum.inr ⟨s(x', y'), h⟩ := by
      rcases hx with rfl | rfl | rfl
      · exact ⟨v, a, ha, rfl⟩
      · exact ⟨v, b, hb, rfl⟩
      · exact ⟨v, c, hc, rfl⟩
    obtain ⟨x', y', h, rfl⟩ := this
    refine ⟨Sum.inl x', Sum.inl y', ?_⟩
    intro w hw
    change _ ∨ _ at hw
    rcases hw with ⟨v', e, h1, _, _⟩ | ⟨v', e, h1, h2, h3⟩
    · cases h1
    · subst h1
      have := Sum.inr.inj h2
      subst this
      rcases Sym2.mem_iff.mp h3 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl

end TSPSub

theorem OMA.solution : type_of% @OMA.S_mo_508381_c2.main := by
  refine ⟨TSPSub.general, TSPSub.sub, ?_⟩
  intro V _ _ _ G _ hreg u p
  obtain ⟨v⟩ := ‹Nonempty V›
  have hd : G.degree v = 3 := hreg v
  rw [← G.card_neighborFinset_eq_degree] at hd
  obtain ⟨a, b, c, hab, hac, hbc, hs⟩ := Finset.card_eq_three.mp hd
  have ha : G.Adj v a := by rw [← SimpleGraph.mem_neighborFinset, hs]; simp
  have hb : G.Adj v b := by rw [← SimpleGraph.mem_neighborFinset, hs]; simp
  have hc : G.Adj v c := by rw [← SimpleGraph.mem_neighborFinset, hs]; simp
  exact TSPSub.sub V G v a b c ha hb hc hab hac hbc u p
