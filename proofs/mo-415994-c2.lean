import OMAStatements.S_mo_415994_c2
import Mathlib

namespace MO415994C2

open SimpleGraph

variable {V : Type} [Finite V]

/-- Tree exchange: adding a non-edge `uv` to a tree and deleting an edge of the tree path from `v`
to `u` gives a tree. -/
theorem exchange (T : SimpleGraph V) (hT : T.IsTree) (u v : V) (huv : u ≠ v)
    (hnot : ¬ T.Adj u v) (p : T.Walk v u) (hp : p.IsPath) (f : Sym2 V) (hf : f ∈ p.edges) :
    ((T ⊔ edge u v).deleteEdges {f}).IsTree := by
  have hfT : f ∈ T.edgeSet := p.edges_subset_edgeSet hf
  have he : s(u, v) ∉ T.edgeSet := by simpa using hnot
  have hadj : (T ⊔ edge u v).Adj u v := by simp [edge_adj, huv]
  have hcyc : (Walk.cons hadj (p.mapLe le_sup_left)).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨(Walk.isPath_mapLe _).mpr hp, ?_⟩
    rw [Walk.edges_mapLe_eq_edges]
    exact fun h => he (p.edges_subset_edgeSet h)
  have hfc : f ∈ (Walk.cons hadj (p.mapLe le_sup_left)).edges := by
    rw [Walk.edges_cons, Walk.edges_mapLe_eq_edges]
    exact List.mem_cons_of_mem _ hf
  have hnb : ¬ (T ⊔ edge u v).IsBridge f := fun hb => hb.notMem_edges_of_isCycle hcyc hfc
  have hconn : (T ⊔ edge u v).Connected := hT.connected.mono le_sup_left
  rw [isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · induction f with
    | h x y => exact hconn.connected_delete_edge_of_not_isBridge hnb
  · have hcard := (isTree_iff_connected_and_card.mp hT).2
    rw [Nat.card_coe_set_eq] at hcard ⊢
    rw [edgeSet_deleteEdges, edgeSet_sup, edgeSet_edge_of_ne huv, Set.union_singleton,
      Set.ncard_sdiff_singleton_of_mem (Set.mem_insert_of_mem _ hfT), Set.ncard_insert_of_notMem he]
    omega

theorem le_eq (T₁ T₂ : SimpleGraph V) (h₁ : T₁.IsTree) (h₂ : T₂.IsTree) (hle : T₁ ≤ T₂) :
    T₁ = T₂ := by
  have c₁ := (isTree_iff_connected_and_card.mp h₁).2
  have c₂ := (isTree_iff_connected_and_card.mp h₂).2
  rw [Nat.card_coe_set_eq] at c₁ c₂
  apply edgeSet_injective
  exact Set.eq_of_subset_of_ncard_le (edgeSet_subset_edgeSet.mpr hle) (by omega) (Set.toFinite _)

theorem three (G T₁ T₂ : SimpleGraph V) (h₁G : T₁ ≤ G) (h₁ : T₁.IsTree) (h₂G : T₂ ≤ G)
    (h₂ : T₂.IsTree) (hne : T₁ ≠ T₂) :
    ∃ A B : SimpleGraph V, (A ≤ G ∧ A.IsTree) ∧ (B ≤ G ∧ B.IsTree) ∧
      A ≠ T₂ ∧ B ≠ T₂ ∧ A ≠ B := by
  have hnle : ¬ T₁ ≤ T₂ := fun h => hne (le_eq T₁ T₂ h₁ h₂ h)
  obtain ⟨u, v, huv1, huv2⟩ : ∃ u v, T₁.Adj u v ∧ ¬ T₂.Adj u v := by
    by_contra hcon
    push_neg at hcon
    exact hnle (fun a b h => hcon a b h)
  have huv : u ≠ v := huv1.ne
  have hGuv : G.Adj u v := h₁G huv1
  obtain ⟨p, hp⟩ := h₂.connected.preconnected.exists_isPath v u
  have he : s(u, v) ∉ T₂.edgeSet := by simpa using huv2
  -- the path has two distinct edges
  obtain ⟨f₁, f₂, hf₁, hf₂, hf12⟩ : ∃ f₁ f₂, f₁ ∈ p.edges ∧ f₂ ∈ p.edges ∧ f₁ ≠ f₂ := by
    cases p with
    | nil => exact absurd rfl huv
    | cons h q =>
      cases q with
      | nil => exact absurd h.symm huv2
      | cons h' r =>
        have hnd := hp.isTrail.edges_nodup
        simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd
        simp only [Walk.edges_cons]
        exact ⟨_, _, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
          fun heq => hnd.1 (Or.inl heq)⟩
  have hf₁T : f₁ ∈ T₂.edgeSet := p.edges_subset_edgeSet hf₁
  have hf₂T : f₂ ∈ T₂.edgeSet := p.edges_subset_edgeSet hf₂
  have hsupG : T₂ ⊔ edge u v ≤ G := sup_le h₂G (by rw [edge_le_iff]; exact Or.inr hGuv)
  refine ⟨(T₂ ⊔ edge u v).deleteEdges {f₁}, (T₂ ⊔ edge u v).deleteEdges {f₂},
    ⟨(deleteEdges_le _).trans hsupG, exchange T₂ h₂ u v huv huv2 p hp f₁ hf₁⟩,
    ⟨(deleteEdges_le _).trans hsupG, exchange T₂ h₂ u v huv huv2 p hp f₂ hf₂⟩, ?_, ?_, ?_⟩
  · intro h
    apply he
    rw [← h, edgeSet_deleteEdges, edgeSet_sup, edgeSet_edge_of_ne huv]
    refine ⟨Or.inr rfl, fun h' => he ?_⟩
    rw [Set.mem_singleton_iff.mp h']; exact hf₁T
  · intro h
    apply he
    rw [← h, edgeSet_deleteEdges, edgeSet_sup, edgeSet_edge_of_ne huv]
    refine ⟨Or.inr rfl, fun h' => he ?_⟩
    rw [Set.mem_singleton_iff.mp h']; exact hf₂T
  · intro h
    have hmem : f₂ ∈ ((T₂ ⊔ edge u v).deleteEdges {f₁}).edgeSet := by
      rw [edgeSet_deleteEdges, edgeSet_sup]
      exact ⟨Or.inl hf₂T, fun h' => hf12 (Set.mem_singleton_iff.mp h').symm⟩
    rw [h, edgeSet_deleteEdges] at hmem
    exact hmem.2 rfl

end MO415994C2

theorem OMA.solution : type_of% @OMA.S_mo_415994_c2.main := by
  intro n G h
  unfold OMA.S_mo_415994_c2.spanningTrees at h
  obtain ⟨x, y, hxy, -⟩ := Nat.card_eq_two_iff.mp h
  obtain ⟨A, B, hA, hB, hA2, hB2, hAB⟩ :=
    MO415994C2.three G x.1 y.1 x.2.1 x.2.2 y.2.1 y.2.2 (fun h' => hxy (Subtype.ext h'))
  have h3 : ({y, ⟨A, hA⟩, ⟨B, hB⟩} : Set {H : SimpleGraph (Fin n) // H ≤ G ∧ H.IsTree}).ncard = 3 := by
    rw [Set.ncard_eq_three]
    refine ⟨y, ⟨A, hA⟩, ⟨B, hB⟩, ?_, ?_, ?_, rfl⟩
    · intro h'; exact hA2 (congrArg Subtype.val h').symm
    · intro h'; exact hB2 (congrArg Subtype.val h').symm
    · intro h'; exact hAB (congrArg Subtype.val h')
  have hle : ({y, ⟨A, hA⟩, ⟨B, hB⟩} : Set {H : SimpleGraph (Fin n) // H ≤ G ∧ H.IsTree}).ncard ≤ Nat.card {H : SimpleGraph (Fin n) // H ≤ G ∧ H.IsTree} := by
    rw [← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _)
  omega
