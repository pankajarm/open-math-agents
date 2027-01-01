import OMAStatements.S_mo_219302_c2
import Mathlib

namespace W4cMo219302

/-- Adjacency of the Möbius ladder on `Fin 8`: steps `±1` and the rungs `+4`. -/
def mAdj (x y : Fin 8) : Prop := x - y = 1 ∨ y - x = 1 ∨ x - y = 4

instance : DecidableRel mAdj := fun x y => by unfold mAdj; infer_instance

theorem mAdj_symm : ∀ x y, mAdj x y → mAdj y x := by
  decide

theorem mAdj_irrefl : ∀ x, ¬ mAdj x x := by
  decide

def moebius : SimpleGraph (Fin 8) where
  Adj := mAdj
  symm := ⟨mAdj_symm⟩
  loopless := ⟨mAdj_irrefl⟩

instance : DecidableRel moebius.Adj := fun x y => (inferInstance : Decidable (mAdj x y))

theorem bip_bound (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Bool) (Δ : ℕ) (u v : V) (hc : ∀ x y, G.Adj x y → c x ≠ c y) (huv : G.Adj u v)
    (hd : ∀ x y, x = y ∨ G.Adj x y ∨ ∃ z, G.Adj x z ∧ G.Adj z y)
    (hΔ : ∀ x, (Finset.univ.filter (G.Adj x)).card ≤ Δ) : Fintype.card V ≤ 2 * Δ := by
  have hcuv := hc u v huv
  have cover : (Finset.univ : Finset V) ⊆
      Finset.univ.filter (G.Adj u) ∪ Finset.univ.filter (G.Adj v) := by
    intro w _
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hd u w with rfl | h | ⟨z, h1, h2⟩
    · exact Or.inr huv.symm
    · exact Or.inl h
    · -- w has the colour of u, hence not that of v
      have hw : c w = c u := by
        have a := hc u z h1
        have b := hc z w h2
        revert a b; cases c u <;> cases c z <;> cases c w <;> simp
      rcases hd v w with rfl | h' | ⟨z', h1', h2'⟩
      · exact absurd hw.symm hcuv
      · exact Or.inr h'
      · exfalso
        have a := hc v z' h1'
        have b := hc z' w h2'
        revert a b hw hcuv; cases c u <;> cases c v <;> cases c z' <;> cases c w <;> simp
  calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ ≤ (Finset.univ.filter (G.Adj u) ∪ Finset.univ.filter (G.Adj v)).card :=
        Finset.card_le_card cover
    _ ≤ (Finset.univ.filter (G.Adj u)).card + (Finset.univ.filter (G.Adj v)).card :=
        Finset.card_union_le _ _
    _ ≤ Δ + Δ := add_le_add (hΔ u) (hΔ v)
    _ = 2 * Δ := by ring

theorem tf_bound (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ : ℕ) (u v : V) (huv : G.Adj u v) (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hδ : ∀ x, δ ≤ (Finset.univ.filter (G.Adj x)).card) : 2 * δ ≤ Fintype.card V := by
  have disj : Disjoint (Finset.univ.filter (G.Adj u)) (Finset.univ.filter (G.Adj v)) := by
    rw [Finset.disjoint_left]
    intro w hu hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact htf u v w huv hv.symm.symm hu
  calc 2 * δ = δ + δ := by ring
    _ ≤ (Finset.univ.filter (G.Adj u)).card + (Finset.univ.filter (G.Adj v)).card :=
        add_le_add (hδ u) (hδ v)
    _ = (Finset.univ.filter (G.Adj u) ∪ Finset.univ.filter (G.Adj v)).card :=
        (Finset.card_union_of_disjoint disj).symm
    _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card V := Finset.card_univ

theorem odd_cycle (col : Fin 8 → Bool) : ∃ x y, moebius.Adj x y ∧ col x = col y := by
  by_contra h
  push Not at h
  have h01 := h 0 1 (by decide)
  have h12 := h 1 2 (by decide)
  have h23 := h 2 3 (by decide)
  have h34 := h 3 4 (by decide)
  have h40 := h 4 0 (by decide)
  revert h01 h12 h23 h34 h40
  cases col 0 <;> cases col 1 <;> cases col 2 <;> cases col 3 <;> cases col 4 <;> simp

end W4cMo219302

open W4cMo219302 in
theorem OMA.solution : type_of% @OMA.S_mo_219302_c2.main := by
  refine ⟨bip_bound, tf_bound, moebius, inferInstance, ?_, ?_, odd_cycle, ?_, ?_, by simp⟩
  · decide
  · exact ⟨0, 1, 5, 4, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
