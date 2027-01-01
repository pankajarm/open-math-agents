import OMAStatements.S_mo_144528_c2
import Mathlib

namespace Trees144528

open SimpleGraph OMA.S_mo_144528_c2

section general
variable {V : Type} [Fintype V]

lemma tree_iff (G : SimpleGraph V) :
    G.IsTree ↔ G.Connected ∧ G.edgeSet.ncard + 1 = Fintype.card V := by
  rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card (α := V)]
  rfl

lemma edge_del (H : SimpleGraph V) (f : Sym2 V) :
    (H.deleteEdges {f}).edgeSet = H.edgeSet \ {f} := by
  simp

/-- Spanning trees of a connected graph with as many edges as vertices. -/
lemma count_unicyclic (H : SimpleGraph V) (hH : H.Connected)
    (hc : H.edgeSet.ncard = Fintype.card V) :
    {T : SimpleGraph V | T ≤ H ∧ T.IsTree}.ncard = {f | f ∈ H.edgeSet ∧ ¬ H.IsBridge f}.ncard := by
  classical
  have hinj : Set.InjOn (fun f => H.deleteEdges {f}) {f | f ∈ H.edgeSet ∧ ¬ H.IsBridge f} := by
    rintro f ⟨hf, -⟩ g ⟨hg, -⟩ hfg
    have h1 := congrArg SimpleGraph.edgeSet hfg
    simp only [edge_del] at h1
    by_contra hne
    have : f ∈ H.edgeSet \ {g} := ⟨hf, hne⟩
    rw [← h1] at this
    exact this.2 rfl
  rw [← Set.ncard_image_of_injOn hinj]
  congr 1
  ext T
  constructor
  · rintro ⟨hle, hT⟩
    have hTc := (tree_iff T).1 hT
    have hsub : T.edgeSet ⊆ H.edgeSet := edgeSet_subset_edgeSet.2 hle
    have hd : (H.edgeSet \ T.edgeSet).ncard = 1 := by
      have := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)
      omega
    obtain ⟨f, hf⟩ := Set.ncard_eq_one.1 hd
    have hfm : f ∈ H.edgeSet \ T.edgeSet := by rw [hf]; rfl
    have hTe : T = H.deleteEdges {f} := by
      apply edgeSet_injective
      rw [edge_del, ← hf, Set.sdiff_sdiff_cancel_left hsub]
    refine ⟨f, ⟨hfm.1, ?_⟩, hTe.symm⟩
    intro hb
    induction f using Sym2.ind with
    | _ u v =>
      rw [isBridge_iff] at hb
      apply hb
      rw [← hTe]
      exact hTc.1.preconnected u v
  · rintro ⟨f, ⟨hf, hb⟩, rfl⟩
    refine ⟨deleteEdges_le _, (tree_iff _).2 ⟨?_, ?_⟩⟩
    · induction f using Sym2.ind with
      | _ u v => exact hH.connected_delete_edge_of_not_isBridge hb
    · rw [edge_del]
      have := Set.ncard_sdiff_singleton_add_one hf (Set.toFinite _)
      omega

/-- A connected graph with as many edges as vertices has at least three non-bridges. -/
lemma three_le (H : SimpleGraph V) (hH : H.Connected)
    (hc : H.edgeSet.ncard = Fintype.card V) :
    3 ≤ {f | f ∈ H.edgeSet ∧ ¬ H.IsBridge f}.ncard := by
  classical
  have hna : ¬ H.IsAcyclic := by
    intro ha
    have := ((tree_iff H).1 ⟨hH, ha⟩).2
    omega
  simp only [IsAcyclic, not_forall, not_not] at hna
  obtain ⟨v, c, hcyc⟩ := hna
  have h1 : (c.edges.toFinset : Set (Sym2 V)) ⊆ {f | f ∈ H.edgeSet ∧ ¬ H.IsBridge f} := by
    intro f hf
    have hf' : f ∈ c.edges := by simpa using hf
    exact ⟨c.edges_subset_edgeSet hf', fun hb => hb.notMem_edges_of_isCycle hcyc hf'⟩
  have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hcyc.edges_nodup, Walk.length_edges] at h2
  exact hcyc.three_le_length.trans h2

lemma sup_edge_card (T : SimpleGraph V) {u v : V} (huv : u ≠ v) (hn : ¬ T.Adj u v) :
    (T ⊔ edge u v).edgeSet.ncard = T.edgeSet.ncard + 1 := by
  have h : (T ⊔ edge u v).edgeSet = insert s(u, v) T.edgeSet := by
    rw [edgeSet_sup, edgeSet_edge_of_ne huv, Set.union_singleton]
  rw [h, Set.ncard_insert_of_notMem (by simpa using hn) (Set.toFinite _)]

lemma not_two (G : SimpleGraph V) : {T : SimpleGraph V | T ≤ G ∧ T.IsTree}.ncard ≠ 2 := by
  classical
  intro h
  obtain ⟨S, T, hne, hST⟩ := Set.ncard_eq_two.1 h
  have hS : S ≤ G ∧ S.IsTree := by
    have : S ∈ {T : SimpleGraph V | T ≤ G ∧ T.IsTree} := by rw [hST]; simp
    exact this
  have hT : T ≤ G ∧ T.IsTree := by
    have : T ∈ {T : SimpleGraph V | T ≤ G ∧ T.IsTree} := by rw [hST]; simp
    exact this
  have hnle : ¬ T ≤ S := by
    intro hle
    apply hne
    symm
    apply edgeSet_injective
    apply Set.eq_of_subset_of_ncard_le (edgeSet_subset_edgeSet.2 hle) _ (Set.toFinite _)
    have h1 := ((tree_iff S).1 hS.2).2
    have h2 := ((tree_iff T).1 hT.2).2
    omega
  have : ∃ u v, T.Adj u v ∧ ¬ S.Adj u v := by
    by_contra hcon
    push Not at hcon
    exact hnle fun u v huv => hcon u v huv
  obtain ⟨u, v, huv, hnuv⟩ := this
  have hH : (S ⊔ edge u v).Connected := hS.2.connected.mono le_sup_left
  have hc : (S ⊔ edge u v).edgeSet.ncard = Fintype.card V := by
    rw [sup_edge_card S huv.ne hnuv]
    exact ((tree_iff S).1 hS.2).2
  have h3 := three_le _ hH hc
  rw [← count_unicyclic _ hH hc] at h3
  have hle : S ⊔ edge u v ≤ G := by
    refine sup_le hS.1 ?_
    rw [edge_le_iff]
    exact Or.inr (hT.1 huv)
  have h4 : {T : SimpleGraph V | T ≤ S ⊔ edge u v ∧ T.IsTree} ⊆ {T | T ≤ G ∧ T.IsTree} :=
    fun X hX => ⟨hX.1.trans hle, hX.2⟩
  have h5 := Set.ncard_le_ncard h4 (Set.toFinite _)
  omega

end general

lemma seg {n : ℕ} (G : SimpleGraph (Fin n)) (a : ℕ) : ∀ b (hb : b < n) (hab : a ≤ b),
    (∀ j (_ : a ≤ j) (h : j < b), G.Adj ⟨j, by omega⟩ ⟨j + 1, by omega⟩) →
    G.Reachable ⟨a, by omega⟩ ⟨b, hb⟩ := by
  intro b
  induction b with
  | zero =>
    intro hb hab _
    obtain rfl : a = 0 := by omega
    exact Reachable.refl _
  | succ b ih =>
    intro hb hab h
    rcases Nat.lt_or_ge b a with h1 | h1
    · obtain rfl : a = b + 1 := by omega
      exact Reachable.refl _
    · exact (ih (by omega) h1 fun j h2 h3 => h j h2 (by omega)).trans
        (h b h1 (by omega)).reachable

lemma path_edges {n : ℕ} : (pathGraph (n + 1)).edgeSet =
    Set.range (fun i : Fin n => s(i.castSucc, i.succ)) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeSet, pathGraph_adj]
    constructor
    · rintro (h | h)
      · exact ⟨⟨u, by omega⟩, by
          apply Sym2.eq_iff.2; left; constructor <;> ext <;> simp [h]⟩
      · exact ⟨⟨v, by omega⟩, by
          apply Sym2.eq_iff.2; right; constructor <;> ext <;> simp [h]⟩
    · rintro ⟨i, hi⟩
      rcases Sym2.eq_iff.1 hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

lemma path_inj {n : ℕ} : Function.Injective (fun i : Fin n => s(i.castSucc, i.succ)) := by
  intro i j h
  have h := Sym2.eq_iff.1 h
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h
  ext; omega

lemma path_tree (n : ℕ) : (pathGraph (n + 1)).IsTree := by
  rw [tree_iff]
  refine ⟨pathGraph_connected n, ?_⟩
  rw [path_edges, ← Set.image_univ, Set.ncard_image_of_injective _ path_inj]
  simp [Set.ncard_univ]

lemma count_zero (n : ℕ) : spanningTreeCount (⊥ : SimpleGraph (Fin (n + 2))) = 0 := by
  unfold spanningTreeCount
  rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
  rintro T ⟨h1, h2⟩
  obtain rfl : T = ⊥ := le_bot_iff.1 h1
  have := ((tree_iff _).1 h2).2
  simp at this

lemma count_one (n : ℕ) : spanningTreeCount (pathGraph (n + 1)) = 1 := by
  unfold spanningTreeCount
  rw [Set.ncard_eq_one]
  refine ⟨pathGraph (n + 1), ?_⟩
  ext T
  constructor
  · rintro ⟨h1, h2⟩
    apply edgeSet_injective
    apply Set.eq_of_subset_of_ncard_le (edgeSet_subset_edgeSet.2 h1) _ (Set.toFinite _)
    have h3 := ((tree_iff _).1 h2).2
    have h4 := ((tree_iff _).1 (path_tree n)).2
    omega
  · rintro rfl
    exact ⟨le_refl _, path_tree n⟩

/-- A path on `n+1` vertices with one extra edge closing a cycle through the first `m+1`. -/
lemma count_cycle (n m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) :
    spanningTreeCount (pathGraph (n + 1) ⊔ edge 0 ⟨m, by omega⟩) = m + 1 := by
  classical
  set z : Fin (n + 1) := ⟨m, by omega⟩ with hz
  have h0z : (0 : Fin (n + 1)) ≠ z := by
    intro h; have := congrArg Fin.val h; simp [hz] at this; omega
  have hn : ¬ (pathGraph (n + 1)).Adj 0 z := by
    rw [pathGraph_adj]; simp [hz]; omega
  set H := pathGraph (n + 1) ⊔ edge 0 z with hH
  have hconn : H.Connected := (pathGraph_connected n).mono le_sup_left
  have hcard : H.edgeSet.ncard = Fintype.card (Fin (n + 1)) := by
    rw [hH, sup_edge_card _ h0z hn]
    exact ((tree_iff _).1 (path_tree n)).2
  have hadj : ∀ u v : Fin (n + 1), H.Adj u v ↔
      (u.val + 1 = v.val ∨ v.val + 1 = u.val) ∨ (u.val = 0 ∧ v.val = m) ∨
        (u.val = m ∧ v.val = 0) := by
    intro u v
    rw [hH, sup_adj, pathGraph_adj, edge_adj]
    simp only [Fin.ext_iff, hz, Fin.val_zero]
    have : u ≠ v ↔ u.val ≠ v.val := by rw [Ne, Fin.ext_iff]
    rw [this]
    omega
  unfold spanningTreeCount
  rw [count_unicyclic H hconn hcard]
  let g : Fin (m + 1) → Sym2 (Fin (n + 1)) := fun i =>
    if h : i.val < m then s(⟨i, by omega⟩, ⟨i + 1, by omega⟩) else s(0, z)
  have hg : Function.Injective g := by
    intro i j hij
    simp only [g] at hij
    split_ifs at hij <;> simp only [Sym2.eq_iff, Fin.ext_iff, hz, Fin.val_zero] at hij <;>
      ext <;> omega
  have hset : {f | f ∈ H.edgeSet ∧ ¬ H.IsBridge f} = Set.range g := by
    ext f
    constructor
    · rintro ⟨hf, hb⟩
      have key : ∀ u v : Fin (n + 1), u.val + 1 = v.val → ¬ H.IsBridge s(u, v) → u.val < m := by
        intro u v huv hb
        by_contra hlt
        apply hb
        rw [isBridge_iff]
        rintro ⟨p⟩
        have inv : ∀ (a b : Fin (n + 1)), (H.deleteEdges {s(u, v)}).Walk a b →
            a.val ≤ u.val → b.val ≤ u.val := by
          intro a b p
          induction p with
          | nil => exact id
          | @cons a b c h _ ih =>
            intro ha
            apply ih
            rw [deleteEdges_adj, hadj] at h
            obtain ⟨h1, h2⟩ := h
            by_contra hb
            apply h2
            have e1 : a = u := by ext; omega
            have e2 : b = v := by ext; omega
            rw [e1, e2]; rfl
        have := inv u v p le_rfl
        omega
      induction f using Sym2.ind with
      | _ u v =>
        rw [mem_edgeSet, hadj] at hf
        rcases hf with (h | h) | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := key u v h hb
          refine ⟨⟨u, by omega⟩, ?_⟩
          simp only [g, this, dif_pos]
          apply Sym2.eq_iff.2; left; constructor <;> ext <;> simp [h]
        · have := key v u h (by rwa [Sym2.eq_swap])
          refine ⟨⟨v, by omega⟩, ?_⟩
          simp only [g, this, dif_pos]
          apply Sym2.eq_iff.2; right; constructor <;> ext <;> simp [h]
        · refine ⟨⟨m, by omega⟩, ?_⟩
          simp only [g, lt_irrefl, dif_neg, not_false_eq_true]
          apply Sym2.eq_iff.2; left; constructor <;> ext <;> simp [h1, h2, hz]
        · refine ⟨⟨m, by omega⟩, ?_⟩
          simp only [g, lt_irrefl, dif_neg, not_false_eq_true]
          apply Sym2.eq_iff.2; right; constructor <;> ext <;> simp [h1, h2, hz]
    · rintro ⟨i, rfl⟩
      by_cases h : i.val < m
      · simp only [g, h, dif_pos]
        refine ⟨by rw [mem_edgeSet, hadj]; simp, ?_⟩
        rw [isBridge_iff, not_not]
        set D := H.deleteEdges {s((⟨i, by omega⟩ : Fin (n + 1)), ⟨i + 1, by omega⟩)} with hD
        have hDa : ∀ u v : Fin (n + 1), D.Adj u v ↔ H.Adj u v ∧
            ¬ ((u.val = i.val ∧ v.val = i.val + 1) ∨ (u.val = i.val + 1 ∧ v.val = i.val)) := by
          intro u v
          rw [hD, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
          simp only [Fin.ext_iff]
        have r1 := seg D 0 i.val (by omega) (by omega) (by
          intro j _ hj; rw [hDa, hadj]; simp; omega)
        have r2 := seg D (i.val + 1) m (by omega) (by omega) (by
          intro j _ hj; rw [hDa, hadj]; simp; omega)
        have r3 : D.Adj ⟨0, by omega⟩ ⟨m, by omega⟩ := by
          rw [hDa, hadj]; simp; omega
        exact r1.symm.trans (r3.reachable.trans r2.symm)
      · simp only [g, h, dif_neg, not_false_eq_true]
        refine ⟨by rw [mem_edgeSet, hadj]; simp [hz], ?_⟩
        rw [isBridge_iff, not_not]
        apply seg _ 0 m (by omega) (by omega)
        intro j _ hj
        rw [deleteEdges_adj, hadj, Set.mem_singleton_iff, Sym2.eq_iff]
        simp only [Fin.ext_iff]
        change ((True ∨ j + 1 + 1 = j) ∨ (j = 0 ∧ j + 1 = m) ∨ (j = m ∧ j + 1 = 0)) ∧
          ¬ ((j = 0 ∧ j + 1 = m) ∨ (j = m ∧ j + 1 = 0))
        refine ⟨Or.inl (Or.inl trivial), ?_⟩
        omega
  rw [hset, ← Set.image_univ, Set.ncard_image_of_injective _ hg]
  simp [Set.ncard_univ]

lemma attained (n k : ℕ) (hn : 2 ≤ n) (hk : k ≤ n) (h2 : k ≠ 2) : k ∈ treeCounts n := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rcases Nat.lt_or_ge k 3 with h | h
  · interval_cases k
    · exact ⟨_, count_zero n⟩
    · exact ⟨_, count_one (n + 1)⟩
    · exact absurd rfl h2
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact ⟨_, count_cycle (n + 1) m (by omega) (by omega)⟩

lemma two_notMem (n : ℕ) : 2 ∉ treeCounts n := by
  rintro ⟨G, hG⟩
  exact not_two G hG

end Trees144528

open Trees144528 in
theorem OMA.solution : type_of% @OMA.S_mo_144528_c2.main := by
  refine ⟨two_notMem, ?_, ?_⟩
  · intro n hn
    ext k
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, fun h => two_notMem n (h ▸ h1)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨attained n k hn h1.2 h2, h1⟩
  · ext k
    simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, hn⟩ rfl
      exact two_notMem n hn
    · intro h
      exact ⟨max k 2, attained _ k (le_max_right _ _) (le_max_left _ _) h⟩
