import OMAStatements.S_mo_326936_c2
import Mathlib

namespace OMA.P_mo_326936_c2

open Finset

section Greedy

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The colors that the hyperedge `e` forbids at the vertex `v` for the partial assignment `c`:
those carried by every vertex of `e` other than `v`. -/
noncomputable def forbidden (B : ℕ) (c : V → Finset ℕ) (e : Finset V) (v : V) : Finset ℕ := by
  classical
  exact (Finset.range B).filter (fun x => ∀ u ∈ e.erase v, x ∈ c u)

/-- A hyperedge forbids at most the weight of its lightest vertex other than `v`. -/
theorem card_forbidden_le (B : ℕ) (c : V → Finset ℕ) (w : V → ℕ)
    (hc : ∀ u, (c u).card ≤ w u) (e : Finset V) (v : V) (hv : v ∈ e) (he : 2 ≤ e.card) :
    (forbidden B c e v).card ≤ OMA.S_mo_326936_c2.minOff w e v := by
  classical
  have hne : (e.erase v).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hv]
    omega
  obtain ⟨u0, hu0, hu0eq⟩ := Finset.exists_mem_eq_inf' hne w
  have hmin : OMA.S_mo_326936_c2.minOff w e v = w u0 := by
    unfold OMA.S_mo_326936_c2.minOff
    rw [dif_pos hne, hu0eq]
  have hsub : forbidden B c e v ⊆ c u0 := by
    intro x hx
    unfold forbidden at hx
    simp only [Finset.mem_filter] at hx
    exact hx.2 u0 hu0
  calc (forbidden B c e v).card ≤ (c u0).card := Finset.card_le_card hsub
    _ ≤ w u0 := hc u0
    _ = _ := hmin.symm

/-- The greedy construction: after `k` rounds the vertices of rank below `k` carry their full
quota of colors, nobody carries more, and no hyperedge is monochromatic. -/
theorem greedy (E : Finset (Finset V)) (w : V → ℕ) (hE : ∀ e ∈ E, 2 ≤ e.card)
    (r : V → ℕ) (hr : Function.Injective r) (k : ℕ) :
    ∃ c : V → Finset ℕ,
      (∀ v, (c v).card ≤ w v) ∧
      (∀ v, r v < k → (c v).card = w v) ∧
      (∀ v, c v ⊆ Finset.range (OMA.S_mo_326936_c2.hyperBound E w)) ∧
      (∀ e ∈ E, ∀ x : ℕ, ∃ u ∈ e, x ∉ c u) := by
  classical
  set B := OMA.S_mo_326936_c2.hyperBound E w with hB
  induction k with
  | zero =>
      refine ⟨fun _ => ∅, fun v => by simp, fun v hv => by omega, fun v => by simp, ?_⟩
      intro e he x
      have : e.Nonempty := by
        rw [← Finset.card_pos]
        have := hE e he
        omega
      obtain ⟨u, hu⟩ := this
      exact ⟨u, hu, by simp⟩
  | succ k ih =>
      obtain ⟨c, h1, h2, h3, h4⟩ := ih
      by_cases hk : ∃ v : V, r v = k
      · obtain ⟨v, hvk⟩ := hk
        set Ev := E.filter (fun e => v ∈ e) with hEv
        set Bad := Ev.biUnion (fun e => forbidden B c e v) with hBad
        have hcardBad : Bad.card ≤ ∑ e ∈ Ev, OMA.S_mo_326936_c2.minOff w e v := by
          refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum ?_)
          intro e he
          rw [hEv, Finset.mem_filter] at he
          exact card_forbidden_le B c w h1 e v he.2 (hE e he.1)
        have hBound : w v + ∑ e ∈ Ev, OMA.S_mo_326936_c2.minOff w e v ≤ B := by
          rw [hB]
          unfold OMA.S_mo_326936_c2.hyperBound
          exact Finset.le_sup
            (f := fun v => w v + ∑ e ∈ E.filter (fun e => v ∈ e),
              OMA.S_mo_326936_c2.minOff w e v) (Finset.mem_univ v)
        have hBadsub : Bad ⊆ Finset.range B := by
          intro x hx
          rw [hBad, Finset.mem_biUnion] at hx
          obtain ⟨e, _, hxe⟩ := hx
          unfold forbidden at hxe
          exact (Finset.mem_filter.mp hxe).1
        have hroom : w v ≤ ((Finset.range B) \ Bad).card := by
          rw [Finset.card_sdiff_of_subset hBadsub, Finset.card_range]
          omega
        obtain ⟨t, htsub, htcard⟩ := Finset.exists_subset_card_eq hroom
        refine ⟨Function.update c v t, ?_, ?_, ?_, ?_⟩
        · intro u
          by_cases h : u = v
          · subst h; rw [Function.update_self, htcard]
          · rw [Function.update_of_ne h]; exact h1 u
        · intro u hu
          by_cases h : u = v
          · subst h; rw [Function.update_self, htcard]
          · rw [Function.update_of_ne h]
            refine h2 u ?_
            rcases Nat.lt_succ_iff_lt_or_eq.mp hu with h' | h'
            · exact h'
            · exact absurd (hr (h'.trans hvk.symm)) h
        · intro u
          by_cases h : u = v
          · subst h
            rw [Function.update_self]
            exact htsub.trans Finset.sdiff_subset
          · rw [Function.update_of_ne h]; exact h3 u
        · intro e he x
          by_cases hve : v ∈ e
          · by_cases hxt : x ∈ t
            · have hxnb : x ∉ Bad := (Finset.mem_sdiff.mp (htsub hxt)).2
              have : ¬ (∀ u ∈ e.erase v, x ∈ c u) := by
                intro hall
                refine hxnb ?_
                rw [hBad, Finset.mem_biUnion]
                refine ⟨e, ?_, ?_⟩
                · rw [hEv, Finset.mem_filter]; exact ⟨he, hve⟩
                · unfold forbidden
                  rw [Finset.mem_filter]
                  exact ⟨(Finset.mem_sdiff.mp (htsub hxt)).1, hall⟩
              push_neg at this
              obtain ⟨u, hu, hxu⟩ := this
              refine ⟨u, Finset.mem_of_mem_erase hu, ?_⟩
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
              exact hxu
            · exact ⟨v, hve, by rw [Function.update_self]; exact hxt⟩
          · obtain ⟨u, hue, hxu⟩ := h4 e he x
            refine ⟨u, hue, ?_⟩
            have hne : u ≠ v := fun h => hve (h ▸ hue)
            rw [Function.update_of_ne hne]
            exact hxu
      · refine ⟨c, h1, ?_, h3, h4⟩
        intro u hu
        refine h2 u ?_
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with h' | h'
        · exact h'
        · exact absurd ⟨u, h'⟩ hk

/-- The greedy construction for graphs: after `k` rounds the vertices of rank below `k` carry
their full quota of colors, nobody carries more, and adjacent vertices carry disjoint sets. -/
theorem greedyGraph (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ)
    (r : V → ℕ) (hr : Function.Injective r) (k : ℕ) :
    ∃ c : V → Finset ℕ,
      (∀ v, (c v).card ≤ w v) ∧
      (∀ v, r v < k → (c v).card = w v) ∧
      (∀ v, c v ⊆ Finset.range
        (Finset.univ.sup fun x => w x + ∑ u ∈ G.neighborFinset x, w u)) ∧
      (∀ u v, G.Adj u v → Disjoint (c u) (c v)) := by
  classical
  set B := Finset.univ.sup (fun x => w x + ∑ u ∈ G.neighborFinset x, w u) with hB
  induction k with
  | zero =>
      exact ⟨fun _ => ∅, fun v => by simp, fun v hv => by omega, fun v => by simp,
        fun u v _ => by simp⟩
  | succ k ih =>
      obtain ⟨c, h1, h2, h3, h4⟩ := ih
      by_cases hk : ∃ v : V, r v = k
      · obtain ⟨v, hvk⟩ := hk
        set Bad := (G.neighborFinset v).biUnion c with hBad
        have hcardBad : Bad.card ≤ ∑ u ∈ G.neighborFinset v, w u :=
          le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun u _ => h1 u)
        have hBound : w v + ∑ u ∈ G.neighborFinset v, w u ≤ B := by
          rw [hB]
          exact Finset.le_sup
            (f := fun x => w x + ∑ u ∈ G.neighborFinset x, w u) (Finset.mem_univ v)
        have hroom : w v ≤ ((Finset.range B) \ Bad).card := by
          have hle : (Bad ∩ Finset.range B).card ≤ Bad.card :=
            Finset.card_le_card Finset.inter_subset_left
          rw [Finset.card_sdiff, Finset.card_range]
          omega
        obtain ⟨t, htsub, htcard⟩ := Finset.exists_subset_card_eq hroom
        have htB : t ⊆ Finset.range B := htsub.trans Finset.sdiff_subset
        have htdisj : ∀ u ∈ G.neighborFinset v, Disjoint t (c u) := by
          intro u hu
          rw [Finset.disjoint_left]
          intro x hx hxu
          have : x ∉ Bad := (Finset.mem_sdiff.mp (htsub hx)).2
          exact this (by rw [hBad, Finset.mem_biUnion]; exact ⟨u, hu, hxu⟩)
        refine ⟨Function.update c v t, ?_, ?_, ?_, ?_⟩
        · intro u
          by_cases h : u = v
          · subst h; rw [Function.update_self, htcard]
          · rw [Function.update_of_ne h]; exact h1 u
        · intro u hu
          by_cases h : u = v
          · subst h; rw [Function.update_self, htcard]
          · rw [Function.update_of_ne h]
            refine h2 u ?_
            rcases Nat.lt_succ_iff_lt_or_eq.mp hu with h' | h'
            · exact h'
            · exact absurd (hr (h'.trans hvk.symm)) h
        · intro u
          by_cases h : u = v
          · subst h; rw [Function.update_self]; exact htB
          · rw [Function.update_of_ne h]; exact h3 u
        · intro a b hab
          have hne : a ≠ b := G.ne_of_adj hab
          by_cases ha : a = v
          · subst ha
            rw [Function.update_self, Function.update_of_ne (Ne.symm hne)]
            exact htdisj b (by rw [SimpleGraph.mem_neighborFinset]; exact hab)
          · by_cases hb : b = v
            · subst hb
              rw [Function.update_self, Function.update_of_ne ha]
              exact (htdisj a (by rw [SimpleGraph.mem_neighborFinset]; exact hab.symm)).symm
            · rw [Function.update_of_ne ha, Function.update_of_ne hb]
              exact h4 a b hab
      · refine ⟨c, h1, ?_, h3, h4⟩
        intro u hu
        refine h2 u ?_
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with h' | h'
        · exact h'
        · exact absurd ⟨u, h'⟩ hk

end Greedy

theorem rankInjective (V : Type) [Fintype V] :
    Function.Injective (fun v : V => (Fintype.equivFin V v : ℕ)) := by
  intro a b hab
  exact (Fintype.equivFin V).injective (Fin.ext hab)

theorem final :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (w : V → ℕ),
      ∃ c : V → Finset ℕ,
        (∀ v, (c v).card = w v) ∧
        (∀ u v, G.Adj u v → Disjoint (c u) (c v)) ∧
        (∀ v, c v ⊆ Finset.range
          (Finset.univ.sup fun x => w x + ∑ u ∈ G.neighborFinset x, w u))) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (Finset V)) (w : V → ℕ),
      (∀ e ∈ E, 2 ≤ e.card) →
      ∃ c : V → Finset ℕ,
        (∀ v, (c v).card = w v) ∧
        (∀ e ∈ E, ∀ x : ℕ, ∃ u ∈ e, x ∉ c u) ∧
        (∀ v, c v ⊆ Finset.range (OMA.S_mo_326936_c2.hyperBound E w))) := by
  constructor
  · intro V _ _ G _ w
    classical
    obtain ⟨c, h1, h2, h3, h4⟩ :=
      greedyGraph G w (fun v => (Fintype.equivFin V v : ℕ)) (rankInjective V) (Fintype.card V)
    exact ⟨c, fun v => h2 v (Fintype.equivFin V v).isLt, h4, h3⟩
  · intro V _ _ E w hE
    classical
    obtain ⟨c, h1, h2, h3, h4⟩ :=
      greedy E w hE (fun v => (Fintype.equivFin V v : ℕ)) (rankInjective V) (Fintype.card V)
    exact ⟨c, fun v => h2 v (Fintype.equivFin V v).isLt, h4, h3⟩

end OMA.P_mo_326936_c2

theorem OMA.solution : type_of% @OMA.S_mo_326936_c2.main :=
  OMA.P_mo_326936_c2.final
