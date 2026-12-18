import OMAStatements.S_mo_265308

namespace OMA.Mo265308

open OMA.S_mo_265308

/-! ## Section 1: Basic Lemmas on `leavesList`, `normChild`, `normList`, `IsReduced` -/

private theorem leavesList_append {L : Type} (cs₁ cs₂ : List (Child L)) :
    leavesList (cs₁ ++ cs₂) = leavesList cs₁ + leavesList cs₂ := by
  induction cs₁ with
  | nil => simp [leavesList]
  | cons c cs ih => simp [leavesList, ih]; omega

private theorem normList_append {L : Type} (S : EdgeScale L) (cs₁ cs₂ : List (Child L)) :
    normList S (cs₁ ++ cs₂) = normList S cs₁ ++ normList S cs₂ := by
  induction cs₁ with
  | nil => rfl
  | cons c cs ih => simp [normList, ih]

private theorem isReducedList_append {L : Type} (S : EdgeScale L) {cs₁ cs₂ : List (Child L)}
    (h₁ : IsReducedList S cs₁) (h₂ : IsReducedList S cs₂) :
    IsReducedList S (cs₁ ++ cs₂) := by
  induction cs₁ with
  | nil => exact h₂
  | cons c cs ih => exact ⟨h₁.1, ih h₁.2⟩

mutual
  private theorem normChild_rel {L : Type} (S : EdgeScale L) :
      ∀ (c : Child L), ListRel S true [c] (normChild S c)
    | .leaf => ListRel.refl [.leaf]
    | .edge t ds => by
      have hds := normList_rel S ds
      have hedge : ListRel S true [.edge t ds] [.edge t (normList S ds)] :=
        ListRel.edge_congr t hds
      simp only [normChild]
      cases h : normList S ds with
      | nil =>
        rw [h] at hedge
        exact ListRel.trans hedge (ListRel.prune_stump t rfl)
      | cons d ds' =>
        cases ds' with
        | nil =>
          rw [h] at hedge
          cases d with
          | leaf => exact ListRel.trans hedge (ListRel.elim_unary_leaf t)
          | edge t₂ es => exact ListRel.trans hedge (ListRel.elim_unary_edge t t₂ es)
        | cons d₂ ds₂ =>
          rw [h] at hedge
          cases hdec : S.decEq t S.zero with
          | isTrue ht =>
            subst ht
            exact ListRel.trans hedge (ListRel.contract_zero (d :: d₂ :: ds₂))
          | isFalse _ =>
            exact hedge

  private theorem normList_rel {L : Type} (S : EdgeScale L) :
      ∀ (cs : List (Child L)), ListRel S true cs (normList S cs)
    | [] => ListRel.refl []
    | c :: cs => by
      have hc := normChild_rel S c
      have hcs := normList_rel S cs
      have happ := ListRel.append hc hcs
      simpa [normList] using happ
end

private theorem normalize_rel {L : Type} (S : EdgeScale L) (T : PTree L) :
    TreeRel S true T (normalize S T) := by
  cases T with
  | leaf => exact TreeRel.refl .leaf
  | node cs =>
    have hcs : TreeRel S true (.node cs) (.node (normList S cs)) :=
      TreeRel.node_congr (normList_rel S cs)
    simp only [normalize]
    cases h : normList S cs with
    | nil => rw [h] at hcs; exact hcs
    | cons c cs' =>
      cases cs' with
      | nil =>
        rw [h] at hcs
        cases c with
        | leaf => exact TreeRel.trans hcs TreeRel.elim_root_leaf
        | edge t ds => exact TreeRel.trans hcs (TreeRel.elim_root_edge t ds)
      | cons c₂ cs₂ =>
        rw [h] at hcs; exact hcs

mutual
  private theorem normChild_reduced {L : Type} (S : EdgeScale L) :
      ∀ (c : Child L), IsReducedList S (normChild S c)
    | .leaf => ⟨trivial, trivial⟩
    | .edge t ds => by
      have hds := normList_reduced S ds
      simp only [normChild]
      cases h : normList S ds with
      | nil => trivial
      | cons d ds' =>
        cases ds' with
        | nil =>
          rw [h] at hds
          cases d with
          | leaf => exact ⟨trivial, trivial⟩
          | edge t₂ es =>
            refine ⟨⟨?_, hds.1.2.1, hds.1.2.2⟩, trivial⟩
            intro hmax
            exact hds.1.1 (S.max_eq_zero t t₂ hmax).2
        | cons d₂ ds₂ =>
          rw [h] at hds
          cases hdec : S.decEq t S.zero with
          | isTrue _ => exact hds
          | isFalse ht =>
            exact ⟨⟨ht, by simp, hds⟩, trivial⟩

  private theorem normList_reduced {L : Type} (S : EdgeScale L) :
      ∀ (cs : List (Child L)), IsReducedList S (normList S cs)
    | [] => trivial
    | c :: cs => isReducedList_append S (normChild_reduced S c) (normList_reduced S cs)
end

private theorem normalize_reduced {L : Type} (S : EdgeScale L) (T : PTree L) :
    IsReduced S (normalize S T) := by
  cases T with
  | leaf => trivial
  | node cs =>
    have hcs := normList_reduced S cs
    simp only [normalize]
    cases h : normList S cs with
    | nil => trivial
    | cons c cs' =>
      cases cs' with
      | nil =>
        rw [h] at hcs
        cases c with
        | leaf => trivial
        | edge t ds =>
          have hlen : ds.length ≥ 2 := hcs.1.2.1
          cases ds with
          | nil => simp at hlen
          | cons d ds' => exact ⟨hlen, hcs.1.2.2⟩
      | cons c₂ cs₂ =>
        rw [h] at hcs
        exact ⟨by simp, hcs⟩

mutual
  private theorem normChild_of_reduced {L : Type} (S : EdgeScale L) :
      ∀ (c : Child L), IsReducedChild S c → normChild S c = [c]
    | .leaf, _ => rfl
    | .edge t ds, ⟨ht, hlen, hds⟩ => by
      have hnl := normList_of_reduced S ds hds
      simp only [normChild, hnl]
      cases ds with
      | nil => simp at hlen
      | cons d₁ ds₁ =>
        cases ds₁ with
        | nil => simp at hlen
        | cons d₂ ds₂ =>
          cases hdec : S.decEq t S.zero with
          | isTrue heq => exact absurd heq ht
          | isFalse _ => rfl

  private theorem normList_of_reduced {L : Type} (S : EdgeScale L) :
      ∀ (cs : List (Child L)), IsReducedList S cs → normList S cs = cs
    | [], _ => rfl
    | c :: cs, ⟨hc, hcs⟩ => by
      simp [normList, normChild_of_reduced S c hc, normList_of_reduced S cs hcs]
end

private theorem normList_idemp {L : Type} (S : EdgeScale L) (cs : List (Child L)) :
    normList S (normList S cs) = normList S cs :=
  normList_of_reduced S (normList S cs) (normList_reduced S cs)

private theorem listRel_normList {L : Type} (S : EdgeScale L) {cs₁ cs₂ : List (Child L)}
    (h : ListRel S true cs₁ cs₂) : normList S cs₁ = normList S cs₂ := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | append _ _ ih₁ ih₂ => rw [normList_append, normList_append, ih₁, ih₂]
  | edge_congr t _ ih =>
    simp only [normList, normChild, List.append_nil, ih]
  | contract_zero ds =>
    simp only [normList, normChild, List.append_nil]
    cases h : normList S ds with
    | nil => rfl
    | cons d ds' =>
      cases ds' with
      | nil =>
        cases d with
        | leaf => rfl
        | edge t₂ es => simp [S.max_zero_left]
      | cons d₂ ds₂ =>
        cases hdec : S.decEq S.zero S.zero with
        | isTrue _ => rfl
        | isFalse hne => exact absurd rfl hne
  | elim_unary_leaf t =>
    simp [normList, normChild]
  | elim_unary_edge t₁ t₂ ds =>
    simp only [normList, normChild, List.append_nil]
    cases h : normList S ds with
    | nil => rfl
    | cons d ds' =>
      cases ds' with
      | nil =>
        cases d with
        | leaf => rfl
        | edge t₃ es => simp [normList, normChild, S.max_assoc]
      | cons d₂ ds₂ =>
        have hred : IsReducedList S (d :: d₂ :: ds₂) := h ▸ normList_reduced S ds
        cases hdec₂ : S.decEq t₂ S.zero with
        | isTrue ht₂ =>
          subst ht₂
          rw [S.max_zero_right]
        | isFalse ht₂ =>
          cases hdec₁₂ : S.decEq (S.max t₁ t₂) S.zero with
          | isTrue hmax => exact absurd (S.max_eq_zero t₁ t₂ hmax).2 ht₂
          | isFalse _ => rfl
  | prune_stump t _ =>
    simp [normList, normChild]

private theorem treeRel_normalize {L : Type} (S : EdgeScale L) {T₁ T₂ : PTree L}
    (h : TreeRel S true T₁ T₂) : normalize S T₁ = normalize S T₂ := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | node_congr hcs =>
    simp only [normalize, listRel_normList S hcs]
  | elim_root_leaf =>
    simp [normalize, normList, normChild]
  | elim_root_edge t ds =>
    simp only [normalize, normList, normChild, List.append_nil]
    cases h : normList S ds with
    | nil => rfl
    | cons d ds' =>
      cases ds' with
      | nil =>
        cases d with
        | leaf => rfl
        | edge t₂ es => rfl
      | cons d₂ ds₂ =>
        cases S.decEq t S.zero <;> rfl

private theorem treeRel_iff_normalize {L : Type} (S : EdgeScale L) (T₁ T₂ : PTree L) :
    TreeRel S true T₁ T₂ ↔ normalize S T₁ = normalize S T₂ := by
  constructor
  · exact treeRel_normalize S
  · intro h
    exact TreeRel.trans (normalize_rel S T₁) (h ▸ TreeRel.symm (normalize_rel S T₂))

mutual
  private theorem normChild_leaves {L : Type} (S : EdgeScale L) :
      ∀ (c : Child L), leavesList (normChild S c) = c.leaves
    | .leaf => rfl
    | .edge t ds => by
      have hds := normList_leaves S ds
      simp only [normChild, Child.leaves, ← hds]
      cases h : normList S ds with
      | nil => rfl
      | cons d ds' =>
        cases ds' with
        | nil =>
          cases d with
          | leaf => rfl
          | edge t₂ es => rfl
        | cons d₂ ds₂ =>
          cases S.decEq t S.zero <;> simp [leavesList, Child.leaves]

  private theorem normList_leaves {L : Type} (S : EdgeScale L) :
      ∀ (cs : List (Child L)), leavesList (normList S cs) = leavesList cs
    | [] => rfl
    | c :: cs => by
      simp [normList, leavesList_append, normChild_leaves S c, normList_leaves S cs, leavesList]
end

private theorem normalize_leaves {L : Type} (S : EdgeScale L) (T : PTree L) :
    (normalize S T).leaves = T.leaves := by
  cases T with
  | leaf => rfl
  | node cs =>
    have hcs := normList_leaves S cs
    simp only [normalize, PTree.leaves, ← hcs]
    cases normList S cs with
    | nil => rfl
    | cons c cs' =>
      cases cs' with
      | nil =>
        cases c with
        | leaf => simp [leavesList, Child.leaves, PTree.leaves]
        | edge t ds => simp [leavesList, Child.leaves, PTree.leaves]
      | cons c₂ cs₂ => rfl

private theorem treeRel_leaves {L : Type} (S : EdgeScale L) {T₁ T₂ : PTree L}
    (h : TreeRel S true T₁ T₂) : T₁.leaves = T₂.leaves := by
  rw [← normalize_leaves S T₁, ← normalize_leaves S T₂, treeRel_normalize S h]

/-! ## Section 2: Part 2 (Operadic Grafting, Associativity, and Unitality) -/

private theorem graftList_append {L : Type} (S : EdgeScale L) (ds cs₁ cs₂ : List (Child L)) (i : Nat) :
    graftList S ds (cs₁ ++ cs₂) i =
      if i < leavesList cs₁ then graftList S ds cs₁ i ++ cs₂
      else cs₁ ++ graftList S ds cs₂ (i - leavesList cs₁) := by
  induction cs₁ generalizing i with
  | nil => simp [graftList, leavesList]
  | cons c cs ih =>
    simp only [List.cons_append, graftList, leavesList]
    by_cases h1 : i < c.leaves
    · have h2 : i < c.leaves + leavesList cs := by omega
      simp [h1, h2]
    · rw [if_neg h1, ih (i - c.leaves)]
      by_cases h2 : i < c.leaves + leavesList cs
      · have h3 : i - c.leaves < leavesList cs := by omega
        simp [h1, h2, h3]
      · have h3 : ¬ (i - c.leaves < leavesList cs) := by omega
        have hsub : i - c.leaves - leavesList cs = i - (c.leaves + leavesList cs) := by omega
        simp [h1, h2, h3, hsub]

mutual
  private theorem graftChild_leaves {L : Type} (S : EdgeScale L) (ds : List (Child L)) :
      ∀ (c : Child L) (i : Nat), i < c.leaves → (c.graft S ds i).leaves = c.leaves + leavesList ds - 1
    | .leaf, 0, _ => by simp [Child.graft, Child.leaves]
    | .leaf, _ + 1, hi => by simp [Child.leaves] at hi
    | .edge t cs, i, hi => by
      simp only [Child.graft, Child.leaves] at hi ⊢
      exact graftList_leaves S ds cs i hi

  private theorem graftList_leaves {L : Type} (S : EdgeScale L) (ds : List (Child L)) :
      ∀ (cs : List (Child L)) (i : Nat), i < leavesList cs →
        leavesList (graftList S ds cs i) = leavesList cs + leavesList ds - 1
    | [], _, hi => by simp [leavesList] at hi
    | c :: cs, i, hi => by
      simp only [graftList, leavesList] at hi ⊢
      by_cases hc : i < c.leaves
      · rw [if_pos hc, leavesList, graftChild_leaves S ds c i hc]
        omega
      · rw [if_neg hc, leavesList, graftList_leaves S ds cs (i - c.leaves) (by omega)]
        omega
end

private theorem listRel_leaves {L : Type} (S : EdgeScale L) {cs₁ cs₂ : List (Child L)}
    (h : ListRel S true cs₁ cs₂) : leavesList cs₁ = leavesList cs₂ := by
  rw [← normList_leaves S cs₁, ← normList_leaves S cs₂, listRel_normList S h]

mutual
  private theorem graftChild_congr_right {L : Type} (S : EdgeScale L) {ds₁ ds₂ : List (Child L)}
      (h : ListRel S true ds₁ ds₂) :
      ∀ (c : Child L) (i : Nat), ListRel S true [c.graft S ds₁ i] [c.graft S ds₂ i]
    | .leaf, 0 => ListRel.edge_congr S.one h
    | .leaf, _ + 1 => ListRel.refl [.leaf]
    | .edge t cs, i => ListRel.edge_congr t (graftList_congr_right S h cs i)

  private theorem graftList_congr_right {L : Type} (S : EdgeScale L) {ds₁ ds₂ : List (Child L)}
      (h : ListRel S true ds₁ ds₂) :
      ∀ (cs : List (Child L)) (i : Nat), ListRel S true (graftList S ds₁ cs i) (graftList S ds₂ cs i)
    | [], _ => ListRel.refl []
    | c :: cs, i => by
      simp only [graftList]
      by_cases hc : i < c.leaves
      · rw [if_pos hc, if_pos hc]
        simpa using ListRel.append (graftChild_congr_right S h c i) (ListRel.refl cs)
      · rw [if_neg hc, if_neg hc]
        simpa using ListRel.append (ListRel.refl [c]) (graftList_congr_right S h cs (i - c.leaves))
end

private theorem graftList_congr_left {L : Type} (S : EdgeScale L) (ds : List (Child L))
    {cs₁ cs₂ : List (Child L)} (h : ListRel S true cs₁ cs₂) :
    ∀ (i : Nat), i < leavesList cs₁ → ListRel S true (graftList S ds cs₁ i) (graftList S ds cs₂ i) := by
  induction h with
  | refl => intro _ _; exact ListRel.refl _
  | symm h ih =>
    intro i hi
    exact ListRel.symm (ih i (listRel_leaves S h ▸ hi))
  | trans h₁ _ ih₁ ih₂ =>
    intro i hi
    exact ListRel.trans (ih₁ i hi) (ih₂ i (listRel_leaves S h₁ ▸ hi))
  | append h₁ h₂ ih₁ ih₂ =>
    rename_i pre₁ pre₂ post₁ post₂
    intro i hi
    rw [graftList_append, graftList_append, ← listRel_leaves S h₁]
    by_cases hlt : i < leavesList pre₁
    · rw [if_pos hlt, if_pos hlt]
      exact ListRel.append (ih₁ i hlt) h₂
    · rw [if_neg hlt, if_neg hlt]
      rw [leavesList_append] at hi
      exact ListRel.append h₁ (ih₂ (i - leavesList pre₁) (by omega))
  | edge_congr t hds ih =>
    intro i hi
    simp only [leavesList, Child.leaves, Nat.add_zero] at hi
    have hi₂ : i < leavesList _ := listRel_leaves S hds ▸ hi
    simp [graftList, Child.leaves, Child.graft, hi, hi₂]
    exact ListRel.edge_congr t (ih i hi)
  | contract_zero cs =>
    intro i hi
    simp only [leavesList, Child.leaves, Nat.add_zero] at hi
    simp [graftList, Child.leaves, Child.graft, hi]
    exact ListRel.contract_zero (graftList S ds cs i)
  | elim_unary_leaf t =>
    intro i hi
    simp only [leavesList, Child.leaves] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [graftList, Child.leaves, Nat.zero_lt_one, ↓reduceIte, Child.graft]
    have hmax := S.max_one_right t
    have h1 : ListRel S true [.edge t [.edge S.one ds]] [.edge (S.max t S.one) ds] :=
      ListRel.elim_unary_edge t S.one ds
    rw [hmax] at h1
    exact h1
  | elim_unary_edge t₁ t₂ cs =>
    intro i hi
    simp only [leavesList, Child.leaves, Nat.add_zero] at hi
    simp [graftList, Child.leaves, leavesList, Child.graft, hi]
    exact ListRel.elim_unary_edge t₁ t₂ (graftList S ds cs i)
  | prune_stump t _ =>
    intro i hi
    simp [leavesList, Child.leaves] at hi

mutual
  private theorem graftChild_unary_leaf {L : Type} (S : EdgeScale L) :
      ∀ (c : Child L) (i : Nat), ListRel S true [c.graft S [.leaf] i] [c]
    | .leaf, 0 => ListRel.elim_unary_leaf S.one
    | .leaf, _ + 1 => ListRel.refl [.leaf]
    | .edge t cs, i => ListRel.edge_congr t (graftList_unary_leaf S cs i)

  private theorem graftList_unary_leaf {L : Type} (S : EdgeScale L) :
      ∀ (cs : List (Child L)) (i : Nat), ListRel S true (graftList S [.leaf] cs i) cs
    | [], _ => ListRel.refl []
    | c :: cs, i => by
      simp only [graftList]
      by_cases hc : i < c.leaves
      · rw [if_pos hc]
        simpa using ListRel.append (graftChild_unary_leaf S c i) (ListRel.refl cs)
      · rw [if_neg hc]
        simpa using ListRel.append (ListRel.refl [c]) (graftList_unary_leaf S cs (i - c.leaves))
end

mutual
  private theorem graftChild_unary_edge {L : Type} (S : EdgeScale L) (t : L) (ds : List (Child L)) :
      ∀ (c : Child L) (i : Nat), ListRel S true [c.graft S [.edge t ds] i] [c.graft S ds i]
    | .leaf, 0 => by
      simp only [Child.graft]
      have h : ListRel S true [.edge S.one [.edge t ds]] [.edge (S.max S.one t) ds] :=
        ListRel.elim_unary_edge S.one t ds
      rwa [S.max_one_left] at h
    | .leaf, _ + 1 => ListRel.refl [.leaf]
    | .edge t' cs, i => ListRel.edge_congr t' (graftList_unary_edge S t ds cs i)

  private theorem graftList_unary_edge {L : Type} (S : EdgeScale L) (t : L) (ds : List (Child L)) :
      ∀ (cs : List (Child L)) (i : Nat), ListRel S true (graftList S [.edge t ds] cs i) (graftList S ds cs i)
    | [], _ => ListRel.refl []
    | c :: cs, i => by
      simp only [graftList]
      by_cases hc : i < c.leaves
      · rw [if_pos hc, if_pos hc]
        simpa using ListRel.append (graftChild_unary_edge S t ds c i) (ListRel.refl cs)
      · rw [if_neg hc, if_neg hc]
        simpa using ListRel.append (ListRel.refl [c]) (graftList_unary_edge S t ds cs (i - c.leaves))
end

private theorem graft_congr_right {L : Type} (S : EdgeScale L) (T₁ : PTree L) {T₂ T₂' : PTree L}
    (h : TreeRel S true T₂ T₂') (i : Nat) (hi : i < T₁.leaves) :
    TreeRel S true (T₁.graft S i T₂) (T₁.graft S i T₂') := by
  induction h with
  | refl => exact TreeRel.refl _
  | symm _ ih => exact TreeRel.symm ih
  | trans _ _ ih₁ ih₂ => exact TreeRel.trans ih₁ ih₂
  | node_congr hds =>
    cases T₁ with
    | leaf =>
      have hi0 : i = 0 := by simp [PTree.leaves] at hi; omega
      subst hi0
      exact TreeRel.node_congr hds
    | node cs =>
      exact TreeRel.node_congr (graftList_congr_right S hds cs i)
  | elim_root_leaf =>
    cases T₁ with
    | leaf =>
      have hi0 : i = 0 := by simp [PTree.leaves] at hi; omega
      subst hi0
      exact TreeRel.elim_root_leaf
    | node cs =>
      exact TreeRel.node_congr (graftList_unary_leaf S cs i)
  | elim_root_edge t ds =>
    cases T₁ with
    | leaf =>
      have hi0 : i = 0 := by simp [PTree.leaves] at hi; omega
      subst hi0
      exact TreeRel.elim_root_edge t ds
    | node cs =>
      exact TreeRel.node_congr (graftList_unary_edge S t ds cs i)

private theorem graft_congr_left {L : Type} (S : EdgeScale L) {T₁ T₁' : PTree L}
    (h : TreeRel S true T₁ T₁') (T₂ : PTree L) :
    ∀ (i : Nat), i < T₁.leaves → TreeRel S true (T₁.graft S i T₂) (T₁'.graft S i T₂) := by
  induction h with
  | refl => intro _ _; exact TreeRel.refl _
  | symm h ih =>
    intro i hi
    exact TreeRel.symm (ih i (treeRel_leaves S h ▸ hi))
  | trans h₁ _ ih₁ ih₂ =>
    intro i hi
    exact TreeRel.trans (ih₁ i hi) (ih₂ i (treeRel_leaves S h₁ ▸ hi))
  | node_congr hcs =>
    intro i hi
    cases T₂ with
    | leaf => exact TreeRel.node_congr hcs
    | node ds => exact TreeRel.node_congr (graftList_congr_left S ds hcs i hi)
  | elim_root_leaf =>
    intro i hi
    have hi0 : i = 0 := by simp [PTree.leaves, leavesList, Child.leaves] at hi; omega
    subst hi0
    cases T₂ with
    | leaf => exact TreeRel.elim_root_leaf
    | node ds =>
      simp only [PTree.graft, graftList, Child.leaves, Nat.zero_lt_one, ↓reduceIte, Child.graft]
      exact TreeRel.elim_root_edge S.one ds
  | elim_root_edge t ds₁ =>
    intro i hi
    simp only [PTree.leaves, leavesList, Child.leaves, Nat.add_zero] at hi
    cases T₂ with
    | leaf => exact TreeRel.elim_root_edge t ds₁
    | node ds₂ =>
      simp [PTree.graft, graftList, Child.leaves, Child.graft, hi]
      exact TreeRel.elim_root_edge t (graftList S ds₂ ds₁ i)

private theorem graft_congr {L : Type} (S : EdgeScale L)
    (T₁ T₁' T₂ T₂' : PTree L) (i : Nat) (hi : i < T₁.leaves)
    (h₁ : TreeRel S true T₁ T₁') (h₂ : TreeRel S true T₂ T₂') :
    TreeRel S true (T₁.graft S i T₂) (T₁'.graft S i T₂') :=
  TreeRel.trans (graft_congr_left S h₁ T₂ i hi)
    (graft_congr_right S T₁' h₂ i (treeRel_leaves S h₁ ▸ hi))

mutual
  private theorem graftChild_assoc_seq {L : Type} (S : EdgeScale L) (ds₂ ds₃ : List (Child L)) :
      ∀ (c : Child L) (i j : Nat), i < c.leaves → j < leavesList ds₂ →
        (c.graft S ds₂ i).graft S ds₃ (i + j) = c.graft S (graftList S ds₃ ds₂ j) i
    | .leaf, 0, j, _, _ => by simp [Child.graft]
    | .leaf, _ + 1, _, hi, _ => by simp [Child.leaves] at hi
    | .edge t cs, i, j, hi, hj => by
      simp only [Child.graft, Child.leaves] at hi ⊢
      rw [graftList_assoc_seq S ds₂ ds₃ cs i j hi hj]

  private theorem graftList_assoc_seq {L : Type} (S : EdgeScale L) (ds₂ ds₃ : List (Child L)) :
      ∀ (cs : List (Child L)) (i j : Nat), i < leavesList cs → j < leavesList ds₂ →
        graftList S ds₃ (graftList S ds₂ cs i) (i + j) = graftList S (graftList S ds₃ ds₂ j) cs i
    | [], _, _, hi, _ => by simp [leavesList] at hi
    | c :: cs, i, j, hi, hj => by
      simp only [graftList, leavesList] at hi ⊢
      by_cases hc : i < c.leaves
      · have hlt : i + j < (c.graft S ds₂ i).leaves := by
          rw [graftChild_leaves S ds₂ c i hc]; omega
        rw [if_pos hc, if_pos hc, graftList, if_pos hlt, graftChild_assoc_seq S ds₂ ds₃ c i j hc hj]
      · have hge : ¬ (i + j < c.leaves) := by omega
        have hsub : i + j - c.leaves = (i - c.leaves) + j := by omega
        rw [if_neg hc, if_neg hc, graftList, if_neg hge, hsub,
            graftList_assoc_seq S ds₂ ds₃ cs (i - c.leaves) j (by omega) hj]
end

private theorem graft_assoc_seq {L : Type} (S : EdgeScale L)
    (T₁ T₂ T₃ : PTree L) (i j : Nat) (hi : i < T₁.leaves) (hj : j < T₂.leaves) :
    TreeRel S true ((T₁.graft S i T₂).graft S (i + j) T₃)
      (T₁.graft S i (T₂.graft S j T₃)) := by
  cases T₁ with
  | leaf =>
    have hi0 : i = 0 := by simp [PTree.leaves] at hi; omega
    subst hi0
    simp [PTree.graft]
    exact TreeRel.refl _
  | node cs₁ =>
    cases T₂ with
    | leaf =>
      have hj0 : j = 0 := by simp [PTree.leaves] at hj; omega
      subst hj0
      simp [PTree.graft]
      exact TreeRel.refl _
    | node ds₂ =>
      cases T₃ with
      | leaf =>
        simp [PTree.graft]
        exact TreeRel.refl _
      | node ds₃ =>
        simp only [PTree.graft]
        rw [graftList_assoc_seq S ds₂ ds₃ cs₁ i j hi hj]
        exact TreeRel.refl _

mutual
  private theorem graftChild_assoc_par {L : Type} (S : EdgeScale L) (ds₂ ds₃ : List (Child L)) :
      ∀ (c : Child L) (i j : Nat), i < j → j < c.leaves →
        (c.graft S ds₂ i).graft S ds₃ (j + leavesList ds₂ - 1) = (c.graft S ds₃ j).graft S ds₂ i
    | .leaf, _, _, hij, hj => by simp [Child.leaves] at hj; omega
    | .edge t cs, i, j, hij, hj => by
      simp only [Child.graft, Child.leaves] at hj ⊢
      rw [graftList_assoc_par S ds₂ ds₃ cs i j hij hj]

  private theorem graftList_assoc_par {L : Type} (S : EdgeScale L) (ds₂ ds₃ : List (Child L)) :
      ∀ (cs : List (Child L)) (i j : Nat), i < j → j < leavesList cs →
        graftList S ds₃ (graftList S ds₂ cs i) (j + leavesList ds₂ - 1) =
          graftList S ds₂ (graftList S ds₃ cs j) i
    | [], _, _, _, hj => by simp [leavesList] at hj
    | c :: cs, i, j, hij, hj => by
      simp only [graftList, leavesList] at hj ⊢
      by_cases hi : i < c.leaves
      · by_cases hjc : j < c.leaves
        · have hj1 : j + leavesList ds₂ - 1 < (c.graft S ds₂ i).leaves := by
            rw [graftChild_leaves S ds₂ c i hi]; omega
          have hi1 : i < (c.graft S ds₃ j).leaves := by
            rw [graftChild_leaves S ds₃ c j hjc]; omega
          rw [if_pos hi, if_pos hjc, graftList, graftList, if_pos hj1, if_pos hi1,
              graftChild_assoc_par S ds₂ ds₃ c i j hij hjc]
        · have hj1 : ¬ (j + leavesList ds₂ - 1 < (c.graft S ds₂ i).leaves) := by
            rw [graftChild_leaves S ds₂ c i hi]; omega
          have hsub : j + leavesList ds₂ - 1 - (c.graft S ds₂ i).leaves = j - c.leaves := by
            rw [graftChild_leaves S ds₂ c i hi]; omega
          rw [if_pos hi, if_neg hjc, graftList, graftList, if_neg hj1, if_pos hi, hsub]
      · have hjc : ¬ (j < c.leaves) := by omega
        have hj1 : ¬ (j + leavesList ds₂ - 1 < c.leaves) := by omega
        have hsub : j + leavesList ds₂ - 1 - c.leaves = (j - c.leaves) + leavesList ds₂ - 1 := by omega
        rw [if_neg hi, if_neg hjc, graftList, graftList, if_neg hj1, if_neg hi, hsub,
            graftList_assoc_par S ds₂ ds₃ cs (i - c.leaves) (j - c.leaves) (by omega) (by omega)]
end

private theorem graft_assoc_par {L : Type} (S : EdgeScale L)
    (T₁ T₂ T₃ : PTree L) (i j : Nat) (hij : i < j) (hj : j < T₁.leaves) :
    TreeRel S true ((T₁.graft S i T₂).graft S (j + T₂.leaves - 1) T₃)
      ((T₁.graft S j T₃).graft S i T₂) := by
  cases T₁ with
  | leaf => simp [PTree.leaves] at hj; omega
  | node cs₁ =>
    cases T₂ with
    | leaf =>
      have h1 : j + (PTree.leaf : PTree L).leaves - 1 = j := by simp [PTree.leaves]
      rw [h1]
      cases T₃ <;> simp [PTree.graft] <;> exact TreeRel.refl _
    | node ds₂ =>
      cases T₃ with
      | leaf =>
        simp [PTree.graft]
        exact TreeRel.refl _
      | node ds₃ =>
        simp only [PTree.graft, PTree.leaves]
        rw [graftList_assoc_par S ds₂ ds₃ cs₁ i j hij hj]
        exact TreeRel.refl _

mutual
  private theorem reducedChild_leaves_pos {L : Type} (S : EdgeScale L) :
      ∀ (c : Child L), IsReducedChild S c → c.leaves ≥ 1
    | .leaf, _ => Nat.le_refl 1
    | .edge _ ds, ⟨_, hlen, hds⟩ => by
      cases ds with
      | nil => simp at hlen
      | cons d ds' =>
        have hd := reducedChild_leaves_pos S d hds.1
        simp only [Child.leaves, leavesList]
        omega

  private theorem reducedList_leaves_ge_len {L : Type} (S : EdgeScale L) :
      ∀ (cs : List (Child L)), IsReducedList S cs → leavesList cs ≥ cs.length
    | [], _ => Nat.le_refl 0
    | c :: cs, ⟨hc, hcs⟩ => by
      have h1 := reducedChild_leaves_pos S c hc
      have h2 := reducedList_leaves_ge_len S cs hcs
      simp only [leavesList, List.length_cons]
      omega
end

private theorem leaves_zero_rel_stump {L : Type} (S : EdgeScale L) (T : PTree L)
    (h : T.leaves = 0) : TreeRel S true T stump := by
  rw [treeRel_iff_normalize]
  have hred := normalize_reduced S T
  have hl : (normalize S T).leaves = 0 := by rw [normalize_leaves, h]
  cases hn : normalize S T with
  | leaf => rw [hn] at hl; simp [PTree.leaves] at hl
  | node cs =>
    cases cs with
    | nil => rfl
    | cons c cs' =>
      rw [hn] at hred hl
      have hge := reducedList_leaves_ge_len S (c :: cs') hred.2
      simp only [PTree.leaves, List.length_cons] at hl hge
      omega

/-! ## Section 3: Part 3 (Sharp Separation from `W(As)`) -/

mutual
  private def hasPosZeroChild {L : Type} (S : EdgeScale L) : Child L → Bool
    | .leaf => false
    | .edge t ds =>
      (match S.decEq t S.zero with | isTrue _ => false | isFalse _ => decide (leavesList ds = 0)) ||
      hasPosZeroList S ds

  private def hasPosZeroList {L : Type} (S : EdgeScale L) : List (Child L) → Bool
    | [] => false
    | c :: cs => hasPosZeroChild S c || hasPosZeroList S cs
end

private theorem hasPosZeroList_append {L : Type} (S : EdgeScale L) (cs₁ cs₂ : List (Child L)) :
    hasPosZeroList S (cs₁ ++ cs₂) = (hasPosZeroList S cs₁ || hasPosZeroList S cs₂) := by
  induction cs₁ with
  | nil => simp [hasPosZeroList]
  | cons c cs ih => simp [hasPosZeroList, ih, Bool.or_assoc]

private theorem listRel_false_leaves {L : Type} (S : EdgeScale L) {cs₁ cs₂ : List (Child L)}
    (h : ListRel S false cs₁ cs₂) : leavesList cs₁ = leavesList cs₂ := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | append _ _ ih₁ ih₂ => rw [leavesList_append, leavesList_append, ih₁, ih₂]
  | edge_congr _ _ ih => simp [leavesList, Child.leaves, ih]
  | contract_zero => simp [leavesList, Child.leaves]
  | elim_unary_leaf => simp [leavesList, Child.leaves]
  | elim_unary_edge => simp [leavesList, Child.leaves]
  | prune_stump _ h => cases h

private theorem listRel_false_hasPosZero {L : Type} (S : EdgeScale L) {cs₁ cs₂ : List (Child L)}
    (h : ListRel S false cs₁ cs₂) : hasPosZeroList S cs₁ = hasPosZeroList S cs₂ := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | append _ _ ih₁ ih₂ => rw [hasPosZeroList_append, hasPosZeroList_append, ih₁, ih₂]
  | edge_congr t hds ih =>
    simp only [hasPosZeroList, hasPosZeroChild, Bool.or_false, listRel_false_leaves S hds, ih]
  | contract_zero ds =>
    simp only [hasPosZeroList, hasPosZeroChild, Bool.or_false]
    cases hdec : S.decEq S.zero S.zero with
    | isTrue _ => simp
    | isFalse hne => exact absurd rfl hne
  | elim_unary_leaf t =>
    simp only [hasPosZeroList, hasPosZeroChild, leavesList, Child.leaves, Bool.or_false]
    cases S.decEq t S.zero <;> rfl
  | elim_unary_edge t₁ t₂ ds =>
    simp only [hasPosZeroList, hasPosZeroChild, leavesList, Child.leaves, Nat.add_zero, Bool.or_false]
    by_cases h0 : leavesList ds = 0
    · simp only [h0, decide_true]
      cases h1 : S.decEq t₁ S.zero with
      | isTrue ht₁ =>
        subst ht₁; rw [S.max_zero_left]
        simp
      | isFalse ht₁ =>
        cases hmax : S.decEq (S.max t₁ t₂) S.zero with
        | isTrue hm => exact absurd (S.max_eq_zero t₁ t₂ hm).1 ht₁
        | isFalse _ => simp
    · simp only [h0, decide_false]
      cases S.decEq t₁ S.zero <;> cases S.decEq t₂ S.zero <;> cases S.decEq (S.max t₁ t₂) S.zero <;> simp
  | prune_stump _ h => cases h

private def hasPosZeroTree {L : Type} (S : EdgeScale L) : PTree L → Bool
  | .leaf => false
  | .node cs => hasPosZeroList S cs

private theorem treeRel_false_leaves {L : Type} (S : EdgeScale L) {T₁ T₂ : PTree L}
    (h : TreeRel S false T₁ T₂) : T₁.leaves = T₂.leaves := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | node_congr hcs => exact listRel_false_leaves S hcs
  | elim_root_leaf => simp [PTree.leaves, leavesList, Child.leaves]
  | elim_root_edge => simp [PTree.leaves, leavesList, Child.leaves]

private theorem treeRel_false_hasPosZero {L : Type} (S : EdgeScale L) {T₁ T₂ : PTree L}
    (h : TreeRel S false T₁ T₂) (hl : T₁.leaves ≥ 1) :
    hasPosZeroTree S T₁ = hasPosZeroTree S T₂ := by
  induction h with
  | refl => rfl
  | symm h ih => exact (ih (treeRel_false_leaves S h ▸ hl)).symm
  | trans h₁ _ ih₁ ih₂ => exact (ih₁ hl).trans (ih₂ (treeRel_false_leaves S h₁ ▸ hl))
  | node_congr hcs => exact listRel_false_hasPosZero S hcs
  | elim_root_leaf => rfl
  | elim_root_edge t ds =>
    simp only [PTree.leaves, leavesList, Child.leaves, Nat.add_zero] at hl
    have hne : leavesList ds ≠ 0 := by omega
    simp only [hasPosZeroTree, hasPosZeroList, hasPosZeroChild, Bool.or_false, hne, decide_false]
    cases S.decEq t S.zero <;> simp

private theorem part3 {L : Type} (S : EdgeScale L) :
    ¬ TreeRel S false ((corolla 2).graft S 0 stump) .leaf ∧
    ¬ TreeRel S false ((corolla 2).graft S 1 stump) .leaf := by
  constructor
  · intro h
    have hinv := treeRel_false_hasPosZero S h (Nat.le_refl 1)
    change hasPosZeroTree S (.node [.edge S.one [], .leaf]) = false at hinv
    simp only [hasPosZeroTree, hasPosZeroList, hasPosZeroChild, leavesList, decide_true, Bool.or_false] at hinv
    cases hdec : S.decEq S.one S.zero with
    | isTrue heq => exact S.zero_ne_one heq.symm
    | isFalse _ => rw [hdec] at hinv; cases hinv
  · intro h
    have hinv := treeRel_false_hasPosZero S h (Nat.le_refl 1)
    change hasPosZeroTree S (.node [.leaf, .edge S.one []]) = false at hinv
    simp only [hasPosZeroTree, hasPosZeroList, hasPosZeroChild, leavesList, decide_true, Bool.or_false, Bool.false_or] at hinv
    cases hdec : S.decEq S.one S.zero with
    | isTrue heq => exact S.zero_ne_one heq.symm
    | isFalse _ => rw [hdec] at hinv; cases hinv

/-! ## Section 4: Part 4 (Associahedra `K_1, K_2, K_3, K_4` and max-degeneracy) -/

private theorem leaves_one_rel_leaf {L : Type} (S : EdgeScale L) (T : PTree L)
    (h : T.leaves = 1) : TreeRel S true T .leaf := by
  rw [treeRel_iff_normalize]
  have hred := normalize_reduced S T
  have hl : (normalize S T).leaves = 1 := by rw [normalize_leaves, h]
  cases hn : normalize S T with
  | leaf => rfl
  | node cs =>
    cases cs with
    | nil => rw [hn] at hl; simp [PTree.leaves, leavesList] at hl
    | cons c cs' =>
      rw [hn] at hred hl
      have hge := reducedList_leaves_ge_len S (c :: cs') hred.2
      have hlen := hred.1
      simp only [PTree.leaves] at hl
      omega

private theorem reducedChild_leaves_one {L : Type} (S : EdgeScale L) (c : Child L)
    (hred : IsReducedChild S c) (hl : c.leaves = 1) : c = .leaf := by
  cases c with
  | leaf => rfl
  | edge t ds =>
    have hge := reducedList_leaves_ge_len S ds hred.2.2
    have hlen := hred.2.1
    simp only [Child.leaves] at hl
    omega

private theorem leaves_two_rel_corolla2 {L : Type} (S : EdgeScale L) (T : PTree L)
    (h : T.leaves = 2) : TreeRel S true T (corolla 2) := by
  rw [treeRel_iff_normalize]
  have hred := normalize_reduced S T
  have hl : (normalize S T).leaves = 2 := by rw [normalize_leaves, h]
  cases hn : normalize S T with
  | leaf => rw [hn] at hl; simp [PTree.leaves] at hl
  | node cs =>
    cases cs with
    | nil => rw [hn] at hl; simp [PTree.leaves, leavesList] at hl
    | cons c₁ cs₁ =>
      rw [hn] at hred hl
      have hlen := hred.1
      cases cs₁ with
      | nil => simp at hlen
      | cons c₂ cs₂ =>
        cases cs₂ with
        | nil =>
          have h1 := reducedChild_leaves_pos S c₁ hred.2.1
          have h2 := reducedChild_leaves_pos S c₂ hred.2.2.1
          simp only [PTree.leaves, leavesList] at hl
          have hc1 := reducedChild_leaves_one S c₁ hred.2.1 (by omega)
          have hc2 := reducedChild_leaves_one S c₂ hred.2.2.1 (by omega)
          subst hc1; subst hc2
          rfl
        | cons c₃ cs₃ =>
          have hge := reducedList_leaves_ge_len S (c₁ :: c₂ :: c₃ :: cs₃) hred.2
          simp only [PTree.leaves, List.length_cons] at hl hge
          omega

private theorem part4 {L : Type} (S : EdgeScale L) :
    (∀ T : PTree L, T.leaves = 1 → TreeRel S true T .leaf) ∧
    (∀ T : PTree L, T.leaves = 2 → TreeRel S true T (corolla 2)) ∧
    TreeRel S true (leftAssoc S.zero) (corolla 3) ∧
    TreeRel S true (rightAssoc S.zero) (corolla 3) ∧
    ¬ TreeRel S true (leftAssoc S.one) (rightAssoc S.one) ∧
    (∀ t : L, ∀ i < 3,
      TreeRel S true ((leftAssoc t).graft S i stump) (corolla 2) ∧
      TreeRel S true ((rightAssoc t).graft S i stump) (corolla 2)) ∧
    (∃ v : Fin 5 → PTree L,
      (∀ k, (v k).leaves = 4) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → ¬ TreeRel S true (v k₁) (v k₂))) ∧
    (∀ t₁ t₂ : L,
      TreeRel S true
        ((PTree.node [.edge t₁ [.leaf, .edge t₂ [.leaf, .leaf]], .leaf]).graft S 0 stump)
        (leftAssoc (S.max t₁ t₂))) := by
  have hdec10 : S.decEq S.one S.zero = isFalse S.zero_ne_one.symm := by
    cases h : S.decEq S.one S.zero with
    | isTrue heq => exact absurd heq.symm S.zero_ne_one
    | isFalse _ => rfl
  have hdec00 : S.decEq S.zero S.zero = isTrue rfl := by
    cases h : S.decEq S.zero S.zero with
    | isTrue _ => rfl
    | isFalse hne => exact absurd rfl hne
  refine ⟨leaves_one_rel_leaf S, leaves_two_rel_corolla2 S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [treeRel_iff_normalize]; simp [leftAssoc, corolla, normalize, normList, normChild, hdec00]
  · rw [treeRel_iff_normalize]; simp [rightAssoc, corolla, normalize, normList, normChild, hdec00]
  · rw [treeRel_iff_normalize]
    simp [leftAssoc, rightAssoc, normalize, normList, normChild, hdec10]
  · intro t i hi
    have hL : ((leftAssoc t).graft S i stump).leaves = 2 := by
      simp only [leftAssoc, stump, PTree.graft, PTree.leaves]
      rw [graftList_leaves S [] [.edge t [.leaf, .leaf], .leaf] i (by simp [leavesList, Child.leaves]; omega)]
      simp [leavesList, Child.leaves]
    have hR : ((rightAssoc t).graft S i stump).leaves = 2 := by
      simp only [rightAssoc, stump, PTree.graft, PTree.leaves]
      rw [graftList_leaves S [] [.leaf, .edge t [.leaf, .leaf]] i (by simp [leavesList, Child.leaves]; omega)]
      simp [leavesList, Child.leaves]
    exact ⟨leaves_two_rel_corolla2 S _ hL, leaves_two_rel_corolla2 S _ hR⟩
  · let v : Fin 5 → PTree L := fun k =>
      match k.val with
      | 0 => .node [.edge S.one [.edge S.one [.leaf, .leaf], .leaf], .leaf]
      | 1 => .node [.edge S.one [.leaf, .edge S.one [.leaf, .leaf]], .leaf]
      | 2 => .node [.edge S.one [.leaf, .leaf], .edge S.one [.leaf, .leaf]]
      | 3 => .node [.leaf, .edge S.one [.edge S.one [.leaf, .leaf], .leaf]]
      | _ => .node [.leaf, .edge S.one [.leaf, .edge S.one [.leaf, .leaf]]]
    refine ⟨v, ?_, ?_⟩
    · intro k
      match k with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl
      | ⟨m + 5, hm⟩ => omega
    · intro k₁ k₂ hne hrel
      rw [treeRel_iff_normalize] at hrel
      match k₁, k₂ with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ | ⟨4, _⟩, ⟨4, _⟩ =>
        exact hne rfl
      | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩ | ⟨0, _⟩, ⟨4, _⟩
      | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩ | ⟨1, _⟩, ⟨4, _⟩
      | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨3, _⟩ | ⟨2, _⟩, ⟨4, _⟩
      | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨4, _⟩
      | ⟨4, _⟩, ⟨0, _⟩ | ⟨4, _⟩, ⟨1, _⟩ | ⟨4, _⟩, ⟨2, _⟩ | ⟨4, _⟩, ⟨3, _⟩ =>
        dsimp only [v] at hrel
        simp [normalize, normList, normChild, hdec10] at hrel
      | ⟨m + 5, hm⟩, _ | _, ⟨m + 5, hm⟩ => omega
  · intro t₁ t₂
    rw [treeRel_iff_normalize]
    have hg : (PTree.node [.edge t₁ [.leaf, .edge t₂ [.leaf, .leaf]], .leaf]).graft S 0 stump =
        .node [.edge t₁ [.edge S.one [], .edge t₂ [.leaf, .leaf]], .leaf] := rfl
    rw [hg]
    simp only [leftAssoc, normalize, normList, normChild, List.append_nil, List.cons_append, List.nil_append]
    cases h2 : S.decEq t₂ S.zero with
    | isTrue ht₂ =>
      subst ht₂
      rw [S.max_zero_right]
    | isFalse ht₂ =>
      cases hmax : S.decEq (S.max t₁ t₂) S.zero with
      | isTrue hm => exact absurd (S.max_eq_zero t₁ t₂ hm).2 ht₂
      | isFalse _ => rfl

/-! ## Section 5: Part 5 (Augmentation `zeroScale` & 3-level `EdgeScale`) -/

private theorem replicate_add {α : Type} (x : α) (a b : Nat) :
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_add]

private theorem normList_replicate_leaf {L : Type} (S : EdgeScale L) (m : Nat) :
    normList S (List.replicate m .leaf) = List.replicate m .leaf := by
  induction m with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, normList, normChild, ih]

mutual
  private theorem normChild_zeroScale {L : Type} (S : EdgeScale L) :
      ∀ (c : Child L), normChild S (c.zeroScale S) = List.replicate c.leaves .leaf
    | .leaf => rfl
    | .edge _ ds => by
      have hds := normList_zeroScale S ds
      simp only [Child.zeroScale, normChild, Child.leaves, hds]
      cases leavesList ds with
      | zero => rfl
      | succ n =>
        cases n with
        | zero => rfl
        | succ m =>
          cases hdec : S.decEq S.zero S.zero with
          | isTrue _ => rfl
          | isFalse hne => exact absurd rfl hne

  private theorem normList_zeroScale {L : Type} (S : EdgeScale L) :
      ∀ (cs : List (Child L)), normList S (zeroScaleList S cs) = List.replicate (leavesList cs) .leaf
    | [] => rfl
    | c :: cs => by
      simp only [zeroScaleList, normList, leavesList, normChild_zeroScale S c, normList_zeroScale S cs,
        replicate_add]
end

private theorem zeroScale_rel_stdCorolla {L : Type} (S : EdgeScale L) (T : PTree L) :
    TreeRel S true (T.zeroScale S) (stdCorolla T.leaves) := by
  rw [treeRel_iff_normalize]
  cases T with
  | leaf => rfl
  | node cs =>
    simp only [PTree.zeroScale, normalize, normList_zeroScale S cs, PTree.leaves]
    cases n : leavesList cs with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ m =>
        simp [stdCorolla, corolla, normList, normChild, List.replicate_succ, normList_replicate_leaf]

private def fin3Scale : EdgeScale (Fin 3) where
  zero := ⟨0, by omega⟩
  one := ⟨2, by omega⟩
  max a b := if a.val ≤ b.val then b else a
  decEq := inferInstance
  zero_ne_one := by decide
  max_zero_left a := by simp
  max_zero_right a := by
    match a with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
    | ⟨k + 3, hk⟩ => omega
  max_one_left a := by
    match a with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
    | ⟨k + 3, hk⟩ => omega
  max_one_right a := by
    match a with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
    | ⟨k + 3, hk⟩ => omega
  max_assoc a b c := by
    match a, b, c with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩
    | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨0, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩ => rfl
    | ⟨k + 3, hk⟩, _, _ | _, ⟨k + 3, hk⟩, _ | _, _, ⟨k + 3, hk⟩ => omega
  max_eq_zero a b h := by
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ => exact ⟨rfl, rfl⟩
    | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩
    | ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => cases h
    | ⟨k + 3, hk⟩, _ | _, ⟨k + 3, hk⟩ => omega

end OMA.Mo265308

theorem OMA.solution : type_of% @OMA.S_mo_265308.main := by
  refine ⟨?_, ?_, OMA.Mo265308.part3, OMA.Mo265308.part4, ?_⟩
  · intro L S T₁ T₂
    exact ⟨OMA.Mo265308.normalize_rel S T₁, OMA.Mo265308.normalize_reduced S T₁,
      OMA.Mo265308.treeRel_iff_normalize S T₁ T₂, OMA.Mo265308.treeRel_leaves S⟩
  · intro L S
    refine ⟨OMA.Mo265308.graft_congr S, fun _ => rfl, fun T i => by cases T with | leaf => cases i <;> rfl | node _ => rfl,
      OMA.Mo265308.graft_assoc_seq S, OMA.Mo265308.graft_assoc_par S,
      OMA.Mo265308.leaves_zero_rel_stump S, ?_, ?_⟩
    · rw [OMA.Mo265308.treeRel_iff_normalize]; rfl
    · rw [OMA.Mo265308.treeRel_iff_normalize]; rfl
  · exact ⟨OMA.Mo265308.zeroScale_rel_stdCorolla,
      OMA.Mo265308.fin3Scale, ⟨1, by omega⟩, by decide, by decide, rfl, rfl⟩
