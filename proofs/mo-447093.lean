import OMAStatements.S_mo_447093
import Mathlib

namespace OMA.W241
open OMA.S_mo_447093

def topR (S : Finset (List Bool)) : List Bool → List Bool
  | [] => []
  | b :: r => if r.reverse ∈ S then (b :: r).reverse else topR S r

def top (S : Finset (List Bool)) (v : List Bool) : List Bool := topR S v.reverse

theorem top_nil (S : Finset (List Bool)) : top S [] = [] := rfl

theorem top_snoc (S : Finset (List Bool)) (v : List Bool) (b : Bool) :
    top S (v ++ [b]) = if v ∈ S then v ++ [b] else top S v := by
  simp [top, topR]

theorem top_ext (S : Finset (List Bool)) (v : List Bool) : ∃ r, top S v ++ r = v := by
  induction v using List.reverseRecOn with
  | nil => exact ⟨[], rfl⟩
  | append_singleton v b ih =>
    rw [top_snoc]
    split_ifs
    · exact ⟨[], by simp⟩
    · obtain ⟨r, hr⟩ := ih
      exact ⟨r ++ [b], by rw [← List.append_assoc, hr]⟩

theorem top_len (S : Finset (List Bool)) (v : List Bool) : (top S v).length ≤ v.length := by
  obtain ⟨r, hr⟩ := top_ext S v
  have := congrArg List.length hr
  simp only [List.length_append] at this
  omega

theorem top_top (S : Finset (List Bool)) (v : List Bool) : top S (top S v) = top S v := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v b ih =>
    rw [top_snoc]
    split_ifs with h
    · rw [top_snoc, if_pos h]
    · exact ih

theorem eq_of_ext {t t' : List Bool} (h1 : ∃ r, t ++ r = t') (h2 : ∃ r, t' ++ r = t) :
    t = t' := by
  obtain ⟨r, rfl⟩ := h1
  obtain ⟨r', hr'⟩ := h2
  have : (t ++ r ++ r').length = t.length := by rw [hr']
  simp only [List.length_append] at this
  have : r = [] := by
    apply List.eq_nil_of_length_eq_zero; omega
  simp [this]

theorem cons_mem (l r : FBT) (a : Bool) (v : List Bool) :
    (a :: v) ∈ (FBT.node l r).nodes ↔ v ∈ (cond a r l).nodes := by
  cases a <;> simp [FBT.nodes]

theorem nil_mem (T : FBT) : [] ∈ T.nodes := by
  cases T <;> simp [FBT.nodes]

theorem snoc_mem (T : FBT) (v : List Bool) (b : Bool) (h : v ++ [b] ∈ T.nodes) : v ∈ T.nodes := by
  induction T generalizing v with
  | leaf => simp [FBT.nodes] at h
  | node l r ihl ihr =>
    cases v with
    | nil => exact nil_mem _
    | cons a v =>
      rw [List.cons_append, cons_mem] at h
      rw [cons_mem]
      cases a
      · exact ihl v h
      · exact ihr v h

theorem ext_mem (T : FBT) (t r : List Bool) (h : t ++ r ∈ T.nodes) : t ∈ T.nodes := by
  induction r using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton r b ih =>
    apply ih
    rw [← List.append_assoc] at h
    exact snoc_mem T _ b h

theorem children (T : FBT) (v : List Bool) :
    v ++ [false] ∈ T.nodes ↔ v ++ [true] ∈ T.nodes := by
  induction T generalizing v with
  | leaf => simp [FBT.nodes]
  | node l r ihl ihr =>
    cases v with
    | nil => simp only [List.nil_append, cons_mem, cond]; simp [nil_mem]
    | cons a v =>
      rw [List.cons_append, List.cons_append, cons_mem, cons_mem]
      cases a
      · exact ihl v
      · exact ihr v

def internalNodes (T : FBT) : Finset (List Bool) := T.nodes.filter (fun v => v ++ [false] ∈ T.nodes)

theorem internal_node (l r : FBT) : internalNodes (FBT.node l r) =
    insert [] ((internalNodes l).image (List.cons false) ∪ (internalNodes r).image (List.cons true)) := by
  ext v
  cases v with
  | nil => simp [internalNodes, nil_mem, cons_mem]
  | cons a v =>
    cases a <;> simp [internalNodes, cons_mem]

theorem card_internal (T : FBT) : (internalNodes T).card = T.internal := by
  induction T with
  | leaf => simp [internalNodes, FBT.nodes, FBT.internal]
  | node l r ihl ihr =>
    rw [internal_node, Finset.card_insert_of_notMem, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ (List.cons_injective),
      Finset.card_image_of_injective _ (List.cons_injective), ihl, ihr, FBT.internal]
    · rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_image] at hx hx'
      obtain ⟨y, _, rfl⟩ := hx
      obtain ⟨z, _, h⟩ := hx'
      simp at h
    · simp


theorem top_ne_snoc (S : Finset (List Bool)) (v : List Bool) (b : Bool) : top S v ≠ v ++ [b] := by
  intro h
  have := top_len S v
  rw [h] at this
  simp at this

noncomputable def cutSet {T : FBT} (P : Finpartition T.nodes) : Finset (List Bool) :=
  (internalNodes T).filter (fun v => v ++ [false] ∉ P.part v)

theorem cutSet_sub {T : FBT} (P : Finpartition T.nodes) : cutSet P ⊆ internalNodes T :=
  Finset.filter_subset _ _

theorem dec_top {T : FBT} (P : Finpartition T.nodes) (D : IsDecomposition P) (v : List Bool)
    (hv : v ∈ T.nodes) :
    top (cutSet P) v ∈ P.part v ∧ ∀ w ∈ P.part v, ∃ r, top (cutSet P) v ++ r = w := by
  induction v using List.reverseRecOn with
  | nil =>
    refine ⟨P.mem_part hv, fun w _ => ⟨w, rfl⟩⟩
  | append_singleton w b ih =>
    have hw : w ∈ T.nodes := snoc_mem T w b hv
    have hwi : w ∈ internalNodes T := by
      simp only [internalNodes, Finset.mem_filter]
      refine ⟨hw, ?_⟩
      cases b
      · exact hv
      · exact (children T w).2 hv
    rw [top_snoc]
    by_cases hS : w ∈ cutSet P
    · rw [if_pos hS]
      have hS' : w ++ [false] ∉ P.part w := (Finset.mem_filter.1 hS).2
      have hB : P.part (w ++ [b]) ∈ P.parts := P.part_mem.2 hv
      obtain ⟨t, htB, hpre, hpar, hch⟩ := D _ hB
      have hvB : w ++ [b] ∈ P.part (w ++ [b]) := P.mem_part hv
      have hwB : w ∉ P.part (w ++ [b]) := by
        intro hwB
        have e : P.part w = P.part (w ++ [b]) := P.part_eq_of_mem hB hwB
        apply hS'
        rw [e]
        have := hch w hwB
        cases b
        · exact hvB
        · exact this.2 hvB
      have ht : t = w ++ [b] := by
        by_contra hne
        have := hpar (w ++ [b]) hvB (Ne.symm hne)
        rw [List.dropLast_concat] at this
        exact hwB this
      subst ht
      exact ⟨hvB, fun u hu => by obtain ⟨r, hr⟩ := hpre u hu; exact ⟨r, hr⟩⟩
    · rw [if_neg hS]
      have h1 : w ++ [false] ∈ P.part w := by
        by_contra hc
        exact hS (Finset.mem_filter.2 ⟨hwi, hc⟩)
      have hBw : P.part w ∈ P.parts := P.part_mem.2 hw
      obtain ⟨t, htB, hpre, hpar, hch⟩ := D _ hBw
      have h2 : w ++ [b] ∈ P.part w := by
        cases b
        · exact h1
        · exact (hch w (P.mem_part hw)).1 h1
      have e : P.part (w ++ [b]) = P.part w := P.part_eq_of_mem hBw h2
      rw [e]
      exact ih hw

theorem same_iff {T : FBT} (P : Finpartition T.nodes) (D : IsDecomposition P) (u v : List Bool)
    (hu : u ∈ T.nodes) (hv : v ∈ T.nodes) :
    u ∈ P.part v ↔ top (cutSet P) u = top (cutSet P) v := by
  have A := dec_top P D u hu
  have B := dec_top P D v hv
  constructor
  · intro h
    have e : P.part u = P.part v := (P.mem_part_iff_part_eq_part hu hv).1 h
    apply eq_of_ext
    · apply A.2; rw [e]; exact B.1
    · apply B.2; rw [← e]; exact A.1
  · intro h
    rw [P.mem_part_iff_part_eq_part hu hv]
    have e1 : P.part (top (cutSet P) u) = P.part u := P.part_eq_of_mem (P.part_mem.2 hu) A.1
    have e2 : P.part (top (cutSet P) v) = P.part v := P.part_eq_of_mem (P.part_mem.2 hv) B.1
    rw [← e1, ← e2, h]

theorem parts_sub {T : FBT} (P Q : Finpartition T.nodes)
    (h : ∀ v ∈ T.nodes, P.part v = Q.part v) : P.parts ⊆ Q.parts := by
  intro B hB
  obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts hB
  have e := P.part_eq_of_mem hB ha
  have ha' : a ∈ T.nodes := P.le hB ha
  rw [← e, h a ha']
  exact Q.part_mem.2 ha'

theorem dec_inj {T : FBT} (P Q : Finpartition T.nodes) (DP : IsDecomposition P)
    (DQ : IsDecomposition Q) (h : cutSet P = cutSet Q) : P = Q := by
  have hp : ∀ v ∈ T.nodes, P.part v = Q.part v := by
    intro v hv
    ext u
    by_cases hu : u ∈ T.nodes
    · rw [same_iff P DP u v hu hv, same_iff Q DQ u v hu hv, h]
    · constructor
      · intro h'; exact absurd (P.part_subset v h') hu
      · intro h'; exact absurd (Q.part_subset v h') hu
  ext1
  apply Finset.Subset.antisymm
  · exact parts_sub P Q hp
  · exact parts_sub Q P (fun v hv => (hp v hv).symm)

noncomputable def mk (T : FBT) (S : Finset (List Bool)) : Finpartition T.nodes :=
  @Finpartition.ofSetSetoid _ _ (Setoid.ker (top S)) T.nodes
    (fun a b => decidable_of_iff (top S a = top S b) Setoid.ker_def.symm)

theorem mem_mk (T : FBT) (S : Finset (List Bool)) (u v : List Bool) :
    u ∈ (mk T S).part v ↔ v ∈ T.nodes ∧ u ∈ T.nodes ∧ top S v = top S u := by
  unfold mk
  rw [Finpartition.mem_part_ofSetSetoid_iff_rel, Setoid.ker_def]

theorem mk_dec (T : FBT) (S : Finset (List Bool)) : IsDecomposition (mk T S) := by
  intro B hB
  obtain ⟨v, hvB⟩ := (mk T S).nonempty_of_mem_parts hB
  have e := (mk T S).part_eq_of_mem hB hvB
  have hv : v ∈ T.nodes := (mk T S).le hB hvB
  rw [← e]
  refine ⟨top S v, ?_, ?_, ?_, ?_⟩
  · rw [mem_mk]
    obtain ⟨r, hr⟩ := top_ext S v
    exact ⟨hv, ext_mem T _ r (by rw [hr]; exact hv), (top_top S v).symm⟩
  · intro u hu
    rw [mem_mk] at hu
    rw [hu.2.2]
    obtain ⟨r, hr⟩ := top_ext S u
    exact ⟨r, hr⟩
  · intro u hu hne
    rw [mem_mk] at hu ⊢
    obtain ⟨_, hu1, hu2⟩ := hu
    induction u using List.reverseRecOn with
    | nil => exact absurd (by rw [hu2]; rfl) hne
    | append_singleton w b _ =>
      rw [top_snoc] at hu2
      rw [List.dropLast_concat]
      by_cases hS : w ∈ S
      · rw [if_pos hS] at hu2
        exact absurd hu2.symm hne
      · rw [if_neg hS] at hu2
        exact ⟨hv, snoc_mem T w b hu1, hu2⟩
  · intro u hu
    rw [mem_mk] at hu
    rw [mem_mk, mem_mk, top_snoc, top_snoc, ← hu.2.2]
    by_cases hS : u ∈ S
    · rw [if_pos hS, if_pos hS, hu.2.2]
      simp only [top_ne_snoc, and_false]
    · rw [if_neg hS, if_neg hS, children T u]

theorem cut_mk (T : FBT) (S : Finset (List Bool)) (hS : S ⊆ internalNodes T) :
    cutSet (mk T S) = S := by
  ext v
  simp only [cutSet, Finset.mem_filter, mem_mk, top_snoc]
  constructor
  · rintro ⟨hi, hn⟩
    by_contra hvS
    rw [if_neg hvS] at hn
    simp only [internalNodes, Finset.mem_filter] at hi
    exact hn ⟨hi.1, hi.2, rfl⟩
  · intro hvS
    refine ⟨hS hvS, ?_⟩
    rw [if_pos hvS]
    rintro ⟨_, _, h⟩
    exact top_ne_snoc S v false h

noncomputable def decEquiv (T : FBT) :
    {P : Finpartition T.nodes // IsDecomposition P} ≃ {S // S ∈ (internalNodes T).powerset} where
  toFun P := ⟨cutSet P.1, Finset.mem_powerset.2 (cutSet_sub P.1)⟩
  invFun S := ⟨mk T S.1, mk_dec T S.1⟩
  left_inv P := by
    apply Subtype.ext
    apply dec_inj _ _ (mk_dec T _) P.2
    exact cut_mk T _ (cutSet_sub P.1)
  right_inv S := by
    apply Subtype.ext
    exact cut_mk T S.1 (Finset.mem_powerset.1 S.2)


theorem nodes_ne (T : FBT) : T.nodes ≠ ⊥ := by
  intro h
  have := nil_mem T
  rw [h] at this
  simp at this

theorem ind_dec (T : FBT) : IsDecomposition (Finpartition.indiscrete (nodes_ne T)) := by
  intro B hB
  simp only [Finpartition.indiscrete, Finset.mem_singleton] at hB
  subst hB
  refine ⟨[], nil_mem T, fun v _ => ⟨v, rfl⟩, ?_, fun v _ => children T v⟩
  intro v hv hne
  apply snoc_mem T _ (v.getLast hne)
  rw [List.dropLast_append_getLast hne]
  exact hv

theorem small_eq (T : FBT) (P : Finpartition T.nodes) (h : ¬ 2 ≤ P.parts.card) :
    P = Finpartition.indiscrete (nodes_ne T) := by
  have hne := P.parts_nonempty (nodes_ne T)
  have h1 : P.parts.card = 1 := by
    have := hne.card_pos
    omega
  obtain ⟨B, hB⟩ := Finset.card_eq_one.1 h1
  have hs := P.sup_parts
  rw [hB, Finset.sup_singleton] at hs
  ext1
  rw [hB]
  simp only [id] at hs
  rw [hs]
  rfl

theorem final (T : FBT) :
    Fintype.card {P : Finpartition T.nodes // IsDecomposition P ∧ 2 ≤ P.parts.card} =
        2 ^ T.internal - 1 ∧
      Fintype.card {P : Finpartition T.nodes // IsDecomposition P} = 2 ^ T.internal := by
  have htot : Fintype.card {P : Finpartition T.nodes // IsDecomposition P} = 2 ^ T.internal := by
    rw [Fintype.card_congr (decEquiv T)]
    simp [Finset.card_powerset, card_internal]
  refine ⟨?_, htot⟩
  rw [← htot, Fintype.card_subtype, Fintype.card_subtype]
  have key := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun P : Finpartition T.nodes => IsDecomposition P))
    (fun P : Finpartition T.nodes => 2 ≤ P.parts.card)
  rw [Finset.filter_filter, Finset.filter_filter] at key
  have hone : (Finset.univ.filter
      (fun P : Finpartition T.nodes => IsDecomposition P ∧ ¬ 2 ≤ P.parts.card)).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨Finpartition.indiscrete (nodes_ne T), ?_⟩
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h⟩
      exact small_eq T P h
    · rintro rfl
      refine ⟨ind_dec T, ?_⟩
      simp [Finpartition.indiscrete]
  omega

end OMA.W241

theorem OMA.solution : type_of% @OMA.S_mo_447093.main := OMA.W241.final
