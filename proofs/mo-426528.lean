import OMAStatements.S_mo_426528

open OMA.S_mo_426528

namespace OMA_mo_426528

@[simp] private lemma liftLeft_val {m n : Nat} (i : Fin m) : (liftLeft (n := n) i).1 = i.1 := rfl
@[simp] private lemma liftRight_val {m n : Nat} (j : Fin n) : (liftRight (m := m) j).1 = m + j.1 := rfl

private lemma nodup_map_sub {k : Nat} {l : List Nat} (hnd : l.Nodup) (hge : ∀ i ∈ l, k ≤ i) :
    (l.map (· - k)).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun i hi => hge i (by simp [hi]))⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
    have ha := hge a (by simp)
    have hb' := hge b (by simp [hb])
    have : a = b := by omega
    subst this; exact hnd.1 hb

-- ============================================================================
-- Section 1: Basic EdgeWalk utilities & Part 1 (Switching Empires)
-- ============================================================================

private lemma edgeWalk_mono {N : Nat} {wires : List (Fin N × Fin N)}
    {a1 a2 : Nat → Bool} (hsub : ∀ i, a1 i = true → a2 i = true)
    {u v : Fin N} {tr : List Nat} (hw : EdgeWalk wires a1 u v tr) :
    EdgeWalk wires a2 u v tr := by
  induction hw with
  | nil u => exact EdgeWalk.nil u
  | step hallow hend _ ih => exact EdgeWalk.step (hsub _ hallow) hend ih

private lemma edgeWalk_append {N : Nat} {wires : List (Fin N × Fin N)} {allowed : Nat → Bool}
    {u v w : Fin N} {tr1 tr2 : List Nat}
    (h1 : EdgeWalk wires allowed u v tr1) (h2 : EdgeWalk wires allowed v w tr2) :
    EdgeWalk wires allowed u w (tr1 ++ tr2) := by
  induction h1 with
  | nil _ => exact h2
  | step hallow hend _ ih => exact EdgeWalk.step hallow hend (ih h2)

private lemma edgeWalk_reverse {N : Nat} {wires : List (Fin N × Fin N)} {allowed : Nat → Bool}
    {u v : Fin N} {tr : List Nat} (hw : EdgeWalk wires allowed u v tr) :
    EdgeWalk wires allowed v u tr.reverse := by
  induction hw with
  | nil u => exact EdgeWalk.nil u
  | step hallow hend _ ih =>
    rw [List.reverse_cons]
    exact edgeWalk_append ih (EdgeWalk.step hallow hend.symm (EdgeWalk.nil _))

private lemma reachable_refl {N : Nat} {wires : List (Fin N × Fin N)} {allowed : Nat → Bool}
    (u : Fin N) : Reachable wires allowed u u :=
  ⟨[], EdgeWalk.nil u⟩

private lemma reachable_symm {N : Nat} {wires : List (Fin N × Fin N)} {allowed : Nat → Bool}
    {u v : Fin N} (h : Reachable wires allowed u v) : Reachable wires allowed v u :=
  let ⟨tr, hw⟩ := h; ⟨tr.reverse, edgeWalk_reverse hw⟩

private lemma reachable_trans {N : Nat} {wires : List (Fin N × Fin N)} {allowed : Nat → Bool}
    {u v w : Fin N} (h1 : Reachable wires allowed u v) (h2 : Reachable wires allowed v w) :
    Reachable wires allowed u w :=
  let ⟨t1, hw1⟩ := h1; let ⟨t2, hw2⟩ := h2; ⟨t1 ++ t2, edgeWalk_append hw1 hw2⟩

private lemma part1 (P : ProofCircuit) (c : Fin P.numNodes) :
    SwitchingEmpire P c c ∧
    (∀ v : Fin P.numNodes, SwitchingEmpire P c v → UnswComp P c v) ∧
    (∀ Q : Fin P.numNodes → Prop,
      Q c →
      (∀ (s : Switching P) (v : Fin P.numNodes), Q v → SwComp P s c v) →
      ∀ v : Fin P.numNodes, Q v → SwitchingEmpire P c v) := by
  refine ⟨fun _ => reachable_refl c, ?_, fun _ _ hQ v hv s => hQ s v hv⟩
  intro v hv
  rcases hv (fun _ => false) with ⟨tr, hw⟩
  refine ⟨tr, edgeWalk_mono (fun i hi => ?_) hw⟩
  exact (Bool.and_eq_true _ _ |>.mp hi).2

-- ============================================================================
-- Section 2: Acyclicity via leaf / cut-edge elimination & Part 2 (empireWitness)
-- ============================================================================

/-- If `e` is a leaf edge with endpoint `x` and no other active edge touches `x`,
    no closed nodup trail can use `e`. -/
private lemma not_mem_of_leaf_edge {N : Nat} {wires : List (Fin N × Fin N)}
    {allowed : Nat → Bool} {x : Fin N} {e : Nat}
    (hinc : ∀ u v, wires[e]? = some (u, v) → (u = x ∨ v = x) ∧ u ≠ v)
    (hleaf : ∀ idx u v, allowed idx = true →
      (wires[idx]? = some (u, v) ∨ wires[idx]? = some (v, u)) →
      (u = x ∨ v = x) → idx = e)
    {u : Fin N} {tr : List Nat} (hnd : tr.Nodup)
    (hw : EdgeWalk wires allowed u u tr) :
    e ∉ tr := by
  have hfirst_x : ∀ {w : Fin N} {idx : Nat} {rest : List Nat},
      EdgeWalk wires allowed x w (idx :: rest) → idx = e := by
    intro w idx rest hw'
    cases hw' with
    | step hallow hend _ => exact hleaf idx x _ hallow hend (Or.inl rfl)
  have hlast_x : ∀ {w : Fin N} {tr' : List Nat} {idx : Nat},
      EdgeWalk wires allowed w x (tr' ++ [idx]) → idx = e := by
    intro w tr' idx hw'
    have hrev := edgeWalk_reverse hw'
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at hrev
    exact hfirst_x hrev
  have hsplit : ∀ {a c : Fin N} {l1 l2 : List Nat},
      EdgeWalk wires allowed a c (l1 ++ l2) →
      ∃ b, EdgeWalk wires allowed a b l1 ∧ EdgeWalk wires allowed b c l2 := by
    intro a c l1 l2 hw'
    induction l1 generalizing a with
    | nil => exact ⟨a, EdgeWalk.nil a, hw'⟩
    | cons idx rest ih =>
      cases hw' with
      | step hallow hend hw'' =>
        rcases ih hw'' with ⟨b, h1, h2⟩
        exact ⟨b, EdgeWalk.step hallow hend h1, h2⟩
  intro he
  rcases List.append_of_mem he with ⟨t1, t2, rfl⟩
  rcases hsplit hw with ⟨v1, hw1, hw2⟩
  cases hw2 with
  | step hallow hend hw3 =>
    rename_i v2
    have hv12 : (v1 = x ∨ v2 = x) ∧ v1 ≠ v2 := by
      rcases hend with h | h
      · exact hinc v1 v2 h
      · have ⟨h1, h2⟩ := hinc v2 v1 h
        exact ⟨h1.symm, h2.symm⟩
    rcases hv12.1 with hv1 | hv2
    · subst hv1
      have hrot : EdgeWalk wires allowed v1 v1 (e :: (t2 ++ t1)) :=
        EdgeWalk.step hallow hend (edgeWalk_append hw3 hw1)
      have hnd_rot : (e :: (t2 ++ t1)).Nodup := by
        rw [List.nodup_append] at hnd
        rw [List.nodup_cons] at hnd ⊢
        refine ⟨?_, ?_⟩
        · intro hm
          rcases List.mem_append.mp hm with hm2 | hm1
          · exact hnd.2.1.1 hm2
          · exact hnd.2.2 e hm1 e (by simp) rfl
        · rw [List.nodup_append]
          exact ⟨hnd.2.1.2, hnd.1, fun a ha b hb => Ne.symm (hnd.2.2 b hb a (by simp [ha]))⟩
      cases hrem : t2 ++ t1 with
      | nil =>
        have hwalk : EdgeWalk wires allowed v2 v1 (t2 ++ t1) := edgeWalk_append hw3 hw1
        rw [hrem] at hwalk
        cases hwalk
        exact hv12.2 rfl
      | cons j rest =>
        have hne_rem : (j :: rest).reverse ≠ [] := by simp
        cases hrev : (j :: rest).reverse with
        | nil => exact hne_rem hrev
        | cons last init =>
          have hrem_eq : j :: rest = init.reverse ++ [last] := by
            have := congrArg List.reverse hrev
            simpa using this
          rw [hrem, hrem_eq] at hrot hnd_rot
          cases hrot with
          | step _ _ hw_tail =>
            have hlast : last = e := hlast_x hw_tail
            subst hlast
            rw [List.nodup_cons] at hnd_rot
            exact hnd_rot.1 (by simp)
    · subst hv2
      have hwalk : EdgeWalk wires allowed v2 v1 (t2 ++ t1) := edgeWalk_append hw3 hw1
      have hnd_rot : (e :: (t2 ++ t1)).Nodup := by
        rw [List.nodup_append] at hnd
        rw [List.nodup_cons] at hnd ⊢
        refine ⟨?_, ?_⟩
        · intro hm
          rcases List.mem_append.mp hm with hm2 | hm1
          · exact hnd.2.1.1 hm2
          · exact hnd.2.2 e hm1 e (by simp) rfl
        · rw [List.nodup_append]
          exact ⟨hnd.2.1.2, hnd.1, fun a ha b hb => Ne.symm (hnd.2.2 b hb a (by simp [ha]))⟩
      cases hrem : t2 ++ t1 with
      | nil =>
        rw [hrem] at hwalk
        cases hwalk
        exact hv12.2 rfl
      | cons j rest =>
        rw [hrem] at hwalk hnd_rot
        have hj : j = e := hfirst_x hwalk
        subst hj
        rw [List.nodup_cons] at hnd_rot
        exact hnd_rot.1 (by simp)

/-- If we peel off a leaf edge `e` at vertex `x`, acyclicity reduces to the remaining edges. -/
private lemma acyclic_of_peel_leaf {N : Nat} {wires : List (Fin N × Fin N)}
    {allowed : Nat → Bool} (x : Fin N) (e : Nat)
    (hinc : ∀ u v, wires[e]? = some (u, v) → (u = x ∨ v = x) ∧ u ≠ v)
    (hleaf : ∀ idx u v, allowed idx = true →
      (wires[idx]? = some (u, v) ∨ wires[idx]? = some (v, u)) →
      (u = x ∨ v = x) → idx = e)
    (hrest : IsAcyclic N wires (fun idx => allowed idx && decide (idx ≠ e))) :
    IsAcyclic N wires allowed := by
  intro u tr hne hnd hw
  have hnotmem : e ∉ tr := not_mem_of_leaf_edge hinc hleaf hnd hw
  have hw' : EdgeWalk wires (fun idx => allowed idx && decide (idx ≠ e)) u u tr := by
    have haux : ∀ {a b : Fin N} {l : List Nat},
        e ∉ l → EdgeWalk wires allowed a b l →
        EdgeWalk wires (fun idx => allowed idx && decide (idx ≠ e)) a b l := by
      intro a b l hnm hwl
      induction hwl with
      | nil a => exact EdgeWalk.nil a
      | @step _ _ _ idx _ hallow hend _ ih =>
        have hne_e : idx ≠ e := fun heq => hnm (by simp [heq])
        exact EdgeWalk.step (by simp [hallow, hne_e]) hend (ih (fun hm => hnm (by simp [hm])))
    exact haux hnotmem hw
  exact hrest u tr hne hnd hw'

private lemma acyclic_of_no_active {N : Nat} {wires : List (Fin N × Fin N)}
    {allowed : Nat → Bool}
    (hempty : ∀ idx u v, allowed idx = true →
      (wires[idx]? = some (u, v) ∨ wires[idx]? = some (v, u)) → False) :
    IsAcyclic N wires allowed := by
  intro u tr hne _ hw
  cases hw with
  | nil => exact hne rfl
  | step hallow hend _ => exact hempty _ _ _ hallow hend

private lemma empireWitness_wireActive_eq (s : Switching empireWitness) (idx : Nat) :
    wireActive empireWitness s idx =
      ((if s ⟨1, by decide⟩ then decide (idx ≠ 0) else decide (idx ≠ 1)) &&
       (if s ⟨3, by decide⟩ then decide (idx ≠ 2) else decide (idx ≠ 3))) := by
  have hfin : List.finRange empireWitness.numNodes =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := rfl
  unfold wireActive
  rw [hfin]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  rfl

private lemma empireWitness_netCriterion : NetCriterion empireWitness := by
  intro s
  have hact : wireActive empireWitness s = fun idx =>
      ((if s ⟨1, by decide⟩ then decide (idx ≠ 0) else decide (idx ≠ 1)) &&
       (if s ⟨3, by decide⟩ then decide (idx ≠ 2) else decide (idx ≠ 3))) :=
    funext (empireWitness_wireActive_eq s)
  rw [IsTree, hact]
  cases h1 : s ⟨1, by decide⟩ <;> cases h3 : s ⟨3, by decide⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · -- s1 = false, s3 = false: active = {0:(0,1), 2:(1,3), 4:(0,2)} (path 2-0-1-3)
    have h01 : Reachable empireWitness.wires (fun idx => decide (idx ≠ 1) && decide (idx ≠ 3)) ⟨0, by decide⟩ ⟨1, by decide⟩ :=
      ⟨[0], EdgeWalk.step (by decide) (Or.inl rfl) (EdgeWalk.nil _)⟩
    have h13 : Reachable empireWitness.wires (fun idx => decide (idx ≠ 1) && decide (idx ≠ 3)) ⟨1, by decide⟩ ⟨3, by decide⟩ :=
      ⟨[2], EdgeWalk.step (by decide) (Or.inl rfl) (EdgeWalk.nil _)⟩
    have h02 : Reachable empireWitness.wires (fun idx => decide (idx ≠ 1) && decide (idx ≠ 3)) ⟨0, by decide⟩ ⟨2, by decide⟩ :=
      ⟨[4], EdgeWalk.step (by decide) (Or.inl rfl) (EdgeWalk.nil _)⟩
    constructor
    · have h0 : ∀ v : Fin 4, Reachable empireWitness.wires (fun idx => decide (idx ≠ 1) && decide (idx ≠ 3)) ⟨0, by decide⟩ v := by
        intro ⟨v, hv⟩
        match v, hv with
        | 0, _ => exact reachable_refl _
        | 1, _ => exact h01
        | 2, _ => exact h02
        | 3, _ => exact reachable_trans h01 h13
      exact fun u v => reachable_trans (reachable_symm (h0 u)) (h0 v)
    · apply acyclic_of_peel_leaf ⟨3, by decide⟩ 2 (by intro u v h; simp [empireWitness] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨by first | exact Or.inl (Fin.ext rfl) | exact Or.inr (Fin.ext rfl), fun h => absurd (congrArg Fin.val h) (by decide)⟩)
      · intro idx u v ha hend hxy
        match idx with
        | 0 => simp [empireWitness] at hend; rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hxy with hxy | hxy <;> exact absurd (congrArg Fin.val hxy) (by decide)
        | 1 => simp at ha
        | 2 => rfl
        | 3 => simp at ha
        | 4 => simp [empireWitness] at hend; rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hxy with hxy | hxy <;> exact absurd (congrArg Fin.val hxy) (by decide)
        | idx + 5 => exfalso; rcases hend with h | h <;> exact absurd (List.getElem?_eq_some_iff.mp h).1 (by simp [empireWitness])
      apply acyclic_of_peel_leaf ⟨1, by decide⟩ 0 (by intro u v h; simp [empireWitness] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨by first | exact Or.inl (Fin.ext rfl) | exact Or.inr (Fin.ext rfl), fun h => absurd (congrArg Fin.val h) (by decide)⟩)
      · intro idx u v ha hend hxy
        match idx with
        | 0 => rfl
        | 1 => simp at ha
        | 2 => simp at ha
        | 3 => simp at ha
        | 4 => simp [empireWitness] at hend; rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hxy with hxy | hxy <;> exact absurd (congrArg Fin.val hxy) (by decide)
        | idx + 5 => exfalso; rcases hend with h | h <;> exact absurd (List.getElem?_eq_some_iff.mp h).1 (by simp [empireWitness])
      apply acyclic_of_peel_leaf ⟨2, by decide⟩ 4 (by intro u v h; simp [empireWitness] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨by first | exact Or.inl (Fin.ext rfl) | exact Or.inr (Fin.ext rfl), fun h => absurd (congrArg Fin.val h) (by decide)⟩)
      · intro idx u v ha hend hxy
        match idx with
        | 0 => simp at ha
        | 1 => simp at ha
        | 2 => simp at ha
        | 3 => simp at ha
        | 4 => rfl
        | idx + 5 => exfalso; rcases hend with h | h <;> exact absurd (List.getElem?_eq_some_iff.mp h).1 (by simp [empireWitness])
      apply acyclic_of_no_active
      intro idx u v ha hend
      match idx with
      | 0 | 1 | 2 | 3 | 4 => simp at ha
      | idx + 5 => exfalso; rcases hend with h | h <;> exact absurd (List.getElem?_eq_some_iff.mp h).1 (by simp [empireWitness])
  · -- s1 = false, s3 = true: active = {0:(0,1), 3:(2,3), 4:(0,2)} (path 1-0-2-3)
    have h01 : Reachable empireWitness.wires (fun idx => decide (idx ≠ 1) && decide (idx ≠ 2)) ⟨0, by decide⟩ ⟨1, by decide⟩ :=
      ⟨[0], EdgeWalk.step (by decide) (Or.inl rfl) (EdgeWalk.nil _)⟩
    have h23 : Reachable empireWitness.wires (fun idx => decide (idx ≠ 1) && decide (idx ≠ 2)) ⟨2, by decide⟩ ⟨3, by decide⟩ :=
      ⟨[3], EdgeWalk.step (by decide) (Or.inl rfl) (EdgeWalk.nil _)⟩
    have h02 : Reachable empireWitness.wires (fun idx => decide (idx ≠ 1) && decide (idx ≠ 2)) ⟨0, by decide⟩ ⟨2, by decide⟩ :=
      ⟨[4], EdgeWalk.step (by decide) (Or.inl rfl) (EdgeWalk.nil _)⟩
    constructor
    · have h0 : ∀ v : Fin 4, Reachable empireWitness.wires (fun idx => decide (idx ≠ 1) && decide (idx ≠ 2)) ⟨0, by decide⟩ v := by
        intro ⟨v, hv⟩
        match v, hv with
        | 0, _ => exact reachable_refl _
        | 1, _ => exact h01
        | 2, _ => exact h02
        | 3, _ => exact reachable_trans h02 h23
      exact fun u v => reachable_trans (reachable_symm (h0 u)) (h0 v)
    · apply acyclic_of_peel_leaf ⟨1, by decide⟩ 0 (by intro u v h; simp [empireWitness] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨by first | exact Or.inl (Fin.ext rfl) | exact Or.inr (Fin.ext rfl), fun h => absurd (congrArg Fin.val h) (by decide)⟩)
      · intro idx u v ha hend hxy
        match idx with
        | 0 => rfl
        | 1 => simp at ha
        | 2 => simp at ha
        | 3 => simp [empireWitness] at hend; rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hxy with hxy | hxy <;> exact absurd (congrArg Fin.val hxy) (by decide)
        | 4 => simp [empireWitness] at hend; rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hxy with hxy | hxy <;> exact absurd (congrArg Fin.val hxy) (by decide)
        | idx + 5 => exfalso; rcases hend with h | h <;> exact absurd (List.getElem?_eq_some_iff.mp h).1 (by simp [empireWitness])
      apply acyclic_of_peel_leaf ⟨0, by decide⟩ 4 (by intro u v h; simp [empireWitness] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨by first | exact Or.inl (Fin.ext rfl) | exact Or.inr (Fin.ext rfl), fun h => absurd (congrArg Fin.val h) (by decide)⟩)
      · intro idx u v ha hend hxy
        match idx with
        | 0 | 1 | 2 => simp at ha
        | 3 => simp [empireWitness] at hend; rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hxy with hxy | hxy <;> exact absurd (congrArg Fin.val hxy) (by decide)
        | 4 => rfl
        | idx + 5 => exfalso; rcases hend with h | h <;> exact absurd (List.getElem?_eq_some_iff.mp h).1 (by simp [empireWitness])
      apply acyclic_of_peel_leaf ⟨3, by decide⟩ 3 (by intro u v h; simp [empireWitness] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨by first | exact Or.inl (Fin.ext rfl) | exact Or.inr (Fin.ext rfl), fun h => absurd (congrArg Fin.val h) (by decide)⟩)
      · intro idx u v ha hend hxy
        match idx with
        | 0 | 1 | 2 | 4 => simp at ha
        | 3 => rfl
        | idx + 5 => exfalso; rcases hend with h | h <;> exact absurd (List.getElem?_eq_some_iff.mp h).1 (by simp [empireWitness])
      apply acyclic_of_no_active
      intro idx u v ha hend
      match idx with
      | 0 | 1 | 2 | 3 | 4 => simp at ha
      | idx + 5 => exfalso; rcases hend with h | h <;> exact absurd (List.getElem?_eq_some_iff.mp h).1 (by simp [empireWitness])
  · -- s1 = true, s3 = false: active = {1:(2,1), 2:(1,3), 4:(0,2)} (path 0-2-1-3)
    have h21 : Reachable empireWitness.wires (fun idx => decide (idx ≠ 0) && decide (idx ≠ 3)) ⟨2, by decide⟩ ⟨1, by decide⟩ :=
      ⟨[1], EdgeWalk.step (by decide) (Or.inl rfl) (EdgeWalk.nil _)⟩
    have h13 : Reachable empireWitness.wires (fun idx => decide (idx ≠ 0) && decide (idx ≠ 3)) ⟨1, by decide⟩ ⟨3, by decide⟩ :=
      ⟨[2], EdgeWalk.step (by decide) (Or.inl rfl) (EdgeWalk.nil _)⟩
    have h02 : Reachable empireWitness.wires (fun idx => decide (idx ≠ 0) && decide (idx ≠ 3)) ⟨0, by decide⟩ ⟨2, by decide⟩ :=
      ⟨[4], EdgeWalk.step (by decide) (Or.inl rfl) (EdgeWalk.nil _)⟩
    constructor
    · have h0 : ∀ v : Fin 4, Reachable empireWitness.wires (fun idx => decide (idx ≠ 0) && decide (idx ≠ 3)) ⟨0, by decide⟩ v := by
        intro ⟨v, hv⟩
        match v, hv with
        | 0, _ => exact reachable_refl _
        | 1, _ => exact reachable_trans h02 h21
        | 2, _ => exact h02
        | 3, _ => exact reachable_trans (reachable_trans h02 h21) h13
      exact fun u v => reachable_trans (reachable_symm (h0 u)) (h0 v)
    · apply acyclic_of_peel_leaf ⟨0, by decide⟩ 4 (by intro u v h; simp [empireWitness] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨by first | exact Or.inl (Fin.ext rfl) | exact Or.inr (Fin.ext rfl), fun h => absurd (congrArg Fin.val h) (by decide)⟩)
      · intro idx u v ha hend hxy
        match idx with
        | 0 | 3 => simp at ha
        | 1 => simp [empireWitness] at hend; rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hxy with hxy | hxy <;> exact absurd (congrArg Fin.val hxy) (by decide)
        | 2 => simp [empireWitness] at hend; rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hxy with hxy | hxy <;> exact absurd (congrArg Fin.val hxy) (by decide)
        | 4 => rfl
        | idx + 5 => exfalso; rcases hend with h | h <;> exact absurd (List.getElem?_eq_some_iff.mp h).1 (by simp [empireWitness])
      apply acyclic_of_peel_leaf ⟨2, by decide⟩ 1 (by intro u v h; simp [empireWitness] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨by first | exact Or.inl (Fin.ext rfl) | exact Or.inr (Fin.ext rfl), fun h => absurd (congrArg Fin.val h) (by decide)⟩)
      · intro idx u v ha hend hxy
        match idx with
        | 0 | 3 | 4 => simp at ha
        | 1 => rfl
        | 2 => simp [empireWitness] at hend; rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hxy with hxy | hxy <;> exact absurd (congrArg Fin.val hxy) (by decide)
        | idx + 5 => exfalso; rcases hend with h | h <;> exact absurd (List.getElem?_eq_some_iff.mp h).1 (by simp [empireWitness])
      apply acyclic_of_peel_leaf ⟨3, by decide⟩ 2 (by intro u v h; simp [empireWitness] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨by first | exact Or.inl (Fin.ext rfl) | exact Or.inr (Fin.ext rfl), fun h => absurd (congrArg Fin.val h) (by decide)⟩)
      · intro idx u v ha hend hxy
        match idx with
        | 0 | 1 | 3 | 4 => simp at ha
        | 2 => rfl
        | idx + 5 => exfalso; rcases hend with h | h <;> exact absurd (List.getElem?_eq_some_iff.mp h).1 (by simp [empireWitness])
      apply acyclic_of_no_active
      intro idx u v ha hend
      match idx with
      | 0 | 1 | 2 | 3 | 4 => simp at ha
      | idx + 5 => exfalso; rcases hend with h | h <;> exact absurd (List.getElem?_eq_some_iff.mp h).1 (by simp [empireWitness])
  · -- s1 = true, s3 = true: active = {1:(2,1), 3:(2,3), 4:(0,2)} (star at 2)
    have h21 : Reachable empireWitness.wires (fun idx => decide (idx ≠ 0) && decide (idx ≠ 2)) ⟨2, by decide⟩ ⟨1, by decide⟩ :=
      ⟨[1], EdgeWalk.step (by decide) (Or.inl rfl) (EdgeWalk.nil _)⟩
    have h23 : Reachable empireWitness.wires (fun idx => decide (idx ≠ 0) && decide (idx ≠ 2)) ⟨2, by decide⟩ ⟨3, by decide⟩ :=
      ⟨[3], EdgeWalk.step (by decide) (Or.inl rfl) (EdgeWalk.nil _)⟩
    have h20 : Reachable empireWitness.wires (fun idx => decide (idx ≠ 0) && decide (idx ≠ 2)) ⟨2, by decide⟩ ⟨0, by decide⟩ :=
      ⟨[4], EdgeWalk.step (by decide) (Or.inr rfl) (EdgeWalk.nil _)⟩
    constructor
    · have h2 : ∀ v : Fin 4, Reachable empireWitness.wires (fun idx => decide (idx ≠ 0) && decide (idx ≠ 2)) ⟨2, by decide⟩ v := by
        intro ⟨v, hv⟩
        match v, hv with
        | 0, _ => exact h20
        | 1, _ => exact h21
        | 2, _ => exact reachable_refl _
        | 3, _ => exact h23
      exact fun u v => reachable_trans (reachable_symm (h2 u)) (h2 v)
    · apply acyclic_of_peel_leaf ⟨0, by decide⟩ 4 (by intro u v h; simp [empireWitness] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨by first | exact Or.inl (Fin.ext rfl) | exact Or.inr (Fin.ext rfl), fun h => absurd (congrArg Fin.val h) (by decide)⟩)
      · intro idx u v ha hend hxy
        match idx with
        | 0 | 2 => simp at ha
        | 1 => simp [empireWitness] at hend; rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hxy with hxy | hxy <;> exact absurd (congrArg Fin.val hxy) (by decide)
        | 3 => simp [empireWitness] at hend; rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hxy with hxy | hxy <;> exact absurd (congrArg Fin.val hxy) (by decide)
        | 4 => rfl
        | idx + 5 => exfalso; rcases hend with h | h <;> exact absurd (List.getElem?_eq_some_iff.mp h).1 (by simp [empireWitness])
      apply acyclic_of_peel_leaf ⟨1, by decide⟩ 1 (by intro u v h; simp [empireWitness] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨by first | exact Or.inl (Fin.ext rfl) | exact Or.inr (Fin.ext rfl), fun h => absurd (congrArg Fin.val h) (by decide)⟩)
      · intro idx u v ha hend hxy
        match idx with
        | 0 | 2 | 4 => simp at ha
        | 1 => rfl
        | 3 => simp [empireWitness] at hend; rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hxy with hxy | hxy <;> exact absurd (congrArg Fin.val hxy) (by decide)
        | idx + 5 => exfalso; rcases hend with h | h <;> exact absurd (List.getElem?_eq_some_iff.mp h).1 (by simp [empireWitness])
      apply acyclic_of_peel_leaf ⟨3, by decide⟩ 3 (by intro u v h; simp [empireWitness] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨by first | exact Or.inl (Fin.ext rfl) | exact Or.inr (Fin.ext rfl), fun h => absurd (congrArg Fin.val h) (by decide)⟩)
      · intro idx u v ha hend hxy
        match idx with
        | 0 | 1 | 2 | 4 => simp at ha
        | 3 => rfl
        | idx + 5 => exfalso; rcases hend with h | h <;> exact absurd (List.getElem?_eq_some_iff.mp h).1 (by simp [empireWitness])
      apply acyclic_of_no_active
      intro idx u v ha hend
      match idx with
      | 0 | 1 | 2 | 3 | 4 => simp at ha
      | idx + 5 => exfalso; rcases hend with h | h <;> exact absurd (List.getElem?_eq_some_iff.mp h).1 (by simp [empireWitness])

private lemma part2 :
    NetCriterion empireWitness ∧
    empireWitness.kind ⟨1, by decide⟩ = .sw ∧
    UnswComp empireWitness ⟨1, by decide⟩ ⟨3, by decide⟩ ∧
    ¬ SwitchingEmpire empireWitness ⟨1, by decide⟩ ⟨3, by decide⟩ := by
  refine ⟨empireWitness_netCriterion, rfl, ?_, ?_⟩
  · -- UnswComp: 1 --0--> 0 --4--> 2 --3--> 3
    exact ⟨[0, 4, 3],
      EdgeWalk.step (by decide) (Or.inr rfl)
        (EdgeWalk.step (by decide) (Or.inl rfl)
          (EdgeWalk.step (by decide) (Or.inl rfl) (EdgeWalk.nil _)))⟩
  · -- ¬ SwitchingEmpire: take s = fun _ => false
    intro hEmp
    rcases hEmp (fun _ => false) with ⟨tr, hw⟩
    have hinv : ∀ {u v : Fin 4} {l : List Nat},
        EdgeWalk empireWitness.wires
          (fun idx => wireActive empireWitness (fun _ => false) idx && decide (idx ≠ empireWitness.swMain ⟨1, by decide⟩))
          u v l → u.1 ≠ 3 → v.1 ≠ 3 := by
      intro u v l hwl hu
      induction hwl with
      | nil _ => exact hu
      | @step a b c idx rest hallow hend _ ih =>
        apply ih
        have hact : wireActive empireWitness (fun _ => false) idx = true := (Bool.and_eq_true _ _ |>.mp hallow).1
        have hne2 : idx ≠ 2 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hallow).2
        rw [empireWitness_wireActive_eq] at hact
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hact
        match idx with
        | 0 => simp [empireWitness] at hend; rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        | 1 => exact absurd rfl hact.1
        | 2 => exact absurd rfl hne2
        | 3 => exact absurd rfl hact.2
        | 4 => simp [empireWitness] at hend; rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        | idx + 5 => exfalso; rcases hend with h | h <;> exact absurd (List.getElem?_eq_some_iff.mp h).1 (by simp [empireWitness])
    exact hinv hw (by decide) rfl

-- ============================================================================
-- Section 3: Part 3 (PlanarDeriv → NonPlanarDeriv)
-- ============================================================================

private def planarToNonPlanar {P : TwoSidedCircuit} (d : PlanarDeriv P) : NonPlanarDeriv P :=
  match d with
  | .comp ins outs => .comp ins outs
  | .tensorI d1 d2 Δ1L a b Δ2R h1 h2 newLabel => by
    have d' := NonPlanarDeriv.tensorI (planarToNonPlanar d1) (planarToNonPlanar d2)
      Δ1L [] a [] Δ2R b h1 h2 newLabel
    simp only [List.map_nil, List.append_nil] at d'; exact d'
  | .parE d1 d2 Γ1L a b Γ2R h1 h2 newLabel => by
    have d' := NonPlanarDeriv.parE (planarToNonPlanar d1) (planarToNonPlanar d2)
      Γ1L [] a [] Γ2R b h1 h2 newLabel
    simp only [List.map_nil, List.append_nil] at d'; exact d'
  | .parI d ΔL ΔR a b h newLabel => by
    have d' := NonPlanarDeriv.parI (planarToNonPlanar d) ΔL [] ΔR a b (by simpa using h) newLabel
    simp only [List.map_nil, List.append_nil] at d'; exact d'
  | .tensorE d ΓL ΓR a b h newLabel => by
    have d' := NonPlanarDeriv.tensorE (planarToNonPlanar d) ΓL [] ΓR a b (by simpa using h) newLabel
    simp only [List.map_nil, List.append_nil] at d'; exact d'
  | .cutLR d1 d2 Δ1L a b Γ2R h1 h2 hlab => by
    have d' := NonPlanarDeriv.cut (planarToNonPlanar d1) (planarToNonPlanar d2)
      Δ1L [] a [] Γ2R b h1 h2 hlab
    exact Eq.ndrec (motive := NonPlanarDeriv) d' (by congr 1 <;> (simp only [List.map_nil, List.nil_append]; try exact List.append_nil _))
  | .cutRL d1 d2 a Δ1R Γ2L b h1 h2 hlab => by
    have d' := NonPlanarDeriv.cut (planarToNonPlanar d1) (planarToNonPlanar d2)
      [] Δ1R a Γ2L [] b h1 h2 hlab
    exact Eq.ndrec (motive := NonPlanarDeriv) d' (by congr 1 <;> (simp only [List.map_nil, List.nil_append]; try exact List.append_nil _))
  | .cutTop d1 d2 a Γ2L Γ2R b h1 h2 hlab => by
    have d' := NonPlanarDeriv.cut (planarToNonPlanar d1) (planarToNonPlanar d2)
      [] [] a Γ2L Γ2R b h1 h2 hlab
    exact Eq.ndrec (motive := NonPlanarDeriv) d' (by congr 1 <;> (simp only [List.map_nil, List.nil_append]; try exact List.append_nil _))
  | .cutBot d1 d2 Δ1L Δ1R a b h1 h2 hlab => by
    have d' := NonPlanarDeriv.cut (planarToNonPlanar d1) (planarToNonPlanar d2)
      Δ1L Δ1R a [] [] b h1 h2 hlab
    exact Eq.ndrec (motive := NonPlanarDeriv) d' (by congr 1 <;> (simp only [List.map_nil, List.nil_append]; try exact List.append_nil _))

-- ============================================================================
-- Section 4: Part 4 (NonPlanarDeriv → NetCriterion)
-- ============================================================================

private def WfCircuit (P : ProofCircuit) : Prop :=
  ∀ c : Fin P.numNodes, P.kind c = .sw → P.swLeft c < P.wires.length ∧ P.swRight c < P.wires.length

private lemma wireActive_iff (P : ProofCircuit) (s : Switching P) (idx : Nat) :
    wireActive P s idx = true ↔
      ∀ c : Fin P.numNodes, P.kind c = .sw →
        (s c = true → idx ≠ P.swLeft c) ∧ (s c = false → idx ≠ P.swRight c) := by
  simp only [wireActive, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h c hc
    specialize h c
    rw [hc] at h
    cases hs : s c <;> simp [hs] at h ⊢ <;> exact h
  · intro h c
    cases hc : P.kind c <;> simp
    have h' := h c hc
    cases hs : s c <;> simp
    · exact h'.2 hs
    · exact h'.1 hs

private lemma list_getElem?_append_left {α : Type*} {l1 l2 : List α} {i : Nat} (h : i < l1.length) :
    (l1 ++ l2)[i]? = l1[i]? := by
  rw [List.getElem?_append_left h]

private lemma list_getElem?_append_right {α : Type*} {l1 l2 : List α} {i : Nat} (h : l1.length ≤ i) :
    (l1 ++ l2)[i]? = l2[i - l1.length]? := by
  rw [List.getElem?_append_right h]

/-- Bridge elimination: if `e` is the ONLY active edge between `S` and `¬ S`, then no
    closed nodup trail can use `e`. -/
private lemma not_mem_of_bridge_edge {N : Nat} {wires : List (Fin N × Fin N)}
    {allowed : Nat → Bool} (side : Fin N → Bool) (e : Nat)
    (hcross : ∀ u v, wires[e]? = some (u, v) → side u ≠ side v)
    (honly : ∀ idx u v, allowed idx = true →
      (wires[idx]? = some (u, v) ∨ wires[idx]? = some (v, u)) →
      side u ≠ side v → idx = e)
    {u : Fin N} {tr : List Nat} (hnd : tr.Nodup)
    (hw : EdgeWalk wires allowed u u tr) :
    e ∉ tr := by
  have hstay : ∀ {a b : Fin N} {l : List Nat},
      e ∉ l → EdgeWalk wires allowed a b l → side a = side b := by
    intro a b l hnm hwl
    induction hwl with
    | nil _ => rfl
    | @step x y z idx rest hallow hend _ ih =>
      have hxy : side x = side y := by
        by_cases h : side x = side y
        · exact h
        · exact absurd (honly idx x y hallow hend h) (fun heq => hnm (by simp [heq]))
      exact hxy.trans (ih (fun hm => hnm (by simp [hm])))
  have hsplit : ∀ {a c : Fin N} {l1 l2 : List Nat},
      EdgeWalk wires allowed a c (l1 ++ l2) →
      ∃ b, EdgeWalk wires allowed a b l1 ∧ EdgeWalk wires allowed b c l2 := by
    intro a c l1 l2 hw'
    induction l1 generalizing a with
    | nil => exact ⟨a, EdgeWalk.nil a, hw'⟩
    | cons idx rest ih =>
      cases hw' with
      | step hallow hend hw'' =>
        rcases ih hw'' with ⟨b, h1, h2⟩
        exact ⟨b, EdgeWalk.step hallow hend h1, h2⟩
  intro he
  rcases List.append_of_mem he with ⟨t1, t2, rfl⟩
  rcases hsplit hw with ⟨v1, hw1, hw2⟩
  cases hw2 with
  | step hallow hend hw3 =>
    rename_i v2
    have hne_side : side v1 ≠ side v2 := by
      rcases hend with h | h
      · exact hcross v1 v2 h
      · exact (hcross v2 v1 h).symm
    have hnm : e ∉ t2 ++ t1 := by
      rw [List.nodup_append] at hnd
      rw [List.nodup_cons] at hnd
      intro hm
      rcases List.mem_append.mp hm with hm2 | hm1
      · exact hnd.2.1.1 hm2
      · exact hnd.2.2 e hm1 e (by simp) rfl
    have heq_side : side v2 = side v1 := hstay hnm (edgeWalk_append hw3 hw1)
    exact hne_side heq_side.symm

-- 4.1: cutCircuit preserves WfCircuit and NetCriterion
private lemma wf_cutCircuit {P1 P2 : ProofCircuit} (h1 : WfCircuit P1) (h2 : WfCircuit P2)
    (u : Fin P1.numNodes) (v : Fin P2.numNodes) :
    WfCircuit (cutCircuit P1 P2 u v) := by
  intro ⟨x, hx⟩ hkind
  have hC : (cutCircuit P1 P2 u v).numNodes = P1.numNodes + P2.numNodes := rfl
  simp only [cutCircuit, List.length_append, List.length_map, List.length_singleton] at hkind ⊢
  split at hkind
  · rename_i hlt
    simp only [hlt, ↓reduceDIte]
    have ⟨hl, hr⟩ := h1 ⟨x, hlt⟩ hkind
    omega
  · rename_i hge
    simp only [hge, ↓reduceDIte]
    have ⟨hl, hr⟩ := h2 ⟨x - P1.numNodes, by omega⟩ hkind
    omega

private lemma netCriterion_cutCircuit {P1 P2 : ProofCircuit}
    (hwf1 : WfCircuit P1) (hwf2 : WfCircuit P2)
    (ht1 : NetCriterion P1) (ht2 : NetCriterion P2)
    (u : Fin P1.numNodes) (v : Fin P2.numNodes) :
    NetCriterion (cutCircuit P1 P2 u v) := by
  intro s
  have hC : (cutCircuit P1 P2 u v).numNodes = P1.numNodes + P2.numNodes := rfl
  let s1 : Switching P1 := fun i => s (liftLeft i)
  let s2 : Switching P2 := fun j => s (liftRight j)
  have hact_L : ∀ idx < P1.wires.length,
      wireActive (cutCircuit P1 P2 u v) s idx = wireActive P1 s1 idx := by
    intro idx hlt
    apply Bool.eq_iff_iff.mpr
    rw [wireActive_iff, wireActive_iff]
    constructor
    · intro h c hc
      have hc' : (cutCircuit P1 P2 u v).kind (liftLeft c) = .sw := by
        simp [cutCircuit, liftLeft, c.2, hc]
      have h' := h (liftLeft c) hc'
      simpa [cutCircuit, liftLeft, s1, c.2] using h'
    · intro h ⟨x, hx⟩ hc
      simp only [cutCircuit] at hc ⊢
      split at hc
      · rename_i hxl
        simpa [hxl, liftLeft, s1] using h ⟨x, hxl⟩ hc
      · rename_i hxr
        have ⟨hl, hr⟩ := hwf2 ⟨x - P1.numNodes, by omega⟩ hc
        simp only [hxr, ↓reduceDIte]
        exact ⟨fun _ => by omega, fun _ => by omega⟩
  have hact_R : ∀ idx < P2.wires.length,
      wireActive (cutCircuit P1 P2 u v) s (P1.wires.length + idx) = wireActive P2 s2 idx := by
    intro idx hlt
    apply Bool.eq_iff_iff.mpr
    rw [wireActive_iff, wireActive_iff]
    constructor
    · intro h c hc
      have hc' : (cutCircuit P1 P2 u v).kind (liftRight c) = .sw := by
        simp [cutCircuit, liftRight, Nat.not_lt.mpr (Nat.le_add_right P1.numNodes c.1), hc]
      have h' := h (liftRight c) hc'
      simp only [cutCircuit, liftRight, Nat.not_lt.mpr (Nat.le_add_right P1.numNodes c.1),
        ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta] at h'
      constructor
      · intro hs heq; exact h'.1 hs (by omega)
      · intro hs heq; exact h'.2 hs (by omega)
    · intro h ⟨x, hx⟩ hc
      simp only [cutCircuit] at hc ⊢
      split at hc
      · rename_i hxl
        have ⟨hl, hr⟩ := hwf1 ⟨x, hxl⟩ hc
        simp only [hxl, ↓reduceDIte]
        exact ⟨fun _ => by omega, fun _ => by omega⟩
      · rename_i hxr
        have h' := h ⟨x - P1.numNodes, by omega⟩ hc
        simp only [hxr, ↓reduceDIte]
        have hs_eq : s ⟨x, hx⟩ = s2 ⟨x - P1.numNodes, by omega⟩ := by
          simp only [s2, liftRight]; congr 1; apply Fin.ext; dsimp; omega
        exact ⟨fun hs heq => h'.1 (hs_eq.symm.trans hs) (by omega),
               fun hs heq => h'.2 (hs_eq.symm.trans hs) (by omega)⟩
  have hact_bridge : wireActive (cutCircuit P1 P2 u v) s (P1.wires.length + P2.wires.length) = true := by
    rw [wireActive_iff]
    intro ⟨x, hx⟩ hc
    simp only [cutCircuit] at hc ⊢
    split at hc
    · rename_i hxl
      have ⟨hl, hr⟩ := hwf1 ⟨x, hxl⟩ hc
      simp only [hxl, ↓reduceDIte]
      exact ⟨fun _ => by omega, fun _ => by omega⟩
    · rename_i hxr
      have ⟨hl, hr⟩ := hwf2 ⟨x - P1.numNodes, by omega⟩ hc
      simp only [hxr, ↓reduceDIte]
      exact ⟨fun _ => by omega, fun _ => by omega⟩
  have hwire_bridge : (cutCircuit P1 P2 u v).wires[P1.wires.length + P2.wires.length]? =
      some (liftLeft u, liftRight v) := by
    have h1 : (P1.wires.map (fun e => (liftLeft e.1, liftLeft e.2)) ++
      P2.wires.map (fun e => (liftRight e.1, liftRight e.2)) ++
      [(liftLeft u, liftRight v)])[P1.wires.length + P2.wires.length]? = some (liftLeft u, liftRight v) := by
      rw [List.getElem?_append_right (by simp)]
      simp
    exact h1
  -- Lift walks from P1 and P2
  have hliftL : ∀ {a b : Fin P1.numNodes} {tr : List Nat},
      EdgeWalk P1.wires (wireActive P1 s1) a b tr →
      EdgeWalk (cutCircuit P1 P2 u v).wires (wireActive (cutCircuit P1 P2 u v) s) (liftLeft a) (liftLeft b) tr := by
    intro a b tr hw
    induction hw with
    | nil a => exact EdgeWalk.nil (liftLeft a)
    | @step x y z idx rest hallow hend _ ih =>
      have hlt : idx < P1.wires.length := by
        rcases hend with h | h <;> exact (List.getElem?_eq_some_iff.mp h).1
      have hallow' : wireActive (cutCircuit P1 P2 u v) s idx = true := by
        rw [hact_L idx hlt]; exact hallow
      have hend' : (cutCircuit P1 P2 u v).wires[idx]? = some (liftLeft x, liftLeft y) ∨
          (cutCircuit P1 P2 u v).wires[idx]? = some (liftLeft y, liftLeft x) := by
        have hget : (cutCircuit P1 P2 u v).wires[idx]? =
            P1.wires[idx]?.map (fun e => (liftLeft e.1, liftLeft e.2)) := by
          have h1 : (P1.wires.map (fun e => (liftLeft e.1, liftLeft e.2)) ++
            P2.wires.map (fun e => (liftRight e.1, liftRight e.2)) ++
            [(liftLeft u, liftRight v)])[idx]? =
            P1.wires[idx]?.map (fun e => (liftLeft e.1, liftLeft e.2)) := by
            rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega), List.getElem?_map]
          exact h1
        rw [hget]
        rcases hend with h | h
        · left; rw [h]; rfl
        · right; rw [h]; rfl
      exact EdgeWalk.step hallow' hend' ih
  have hliftR : ∀ {a b : Fin P2.numNodes} {tr : List Nat},
      EdgeWalk P2.wires (wireActive P2 s2) a b tr →
      EdgeWalk (cutCircuit P1 P2 u v).wires (wireActive (cutCircuit P1 P2 u v) s)
        (liftRight a) (liftRight b) (tr.map (P1.wires.length + ·)) := by
    intro a b tr hw
    induction hw with
    | nil a => exact EdgeWalk.nil (liftRight a)
    | @step x y z idx rest hallow hend _ ih =>
      have hlt : idx < P2.wires.length := by
        rcases hend with h | h <;> exact (List.getElem?_eq_some_iff.mp h).1
      have hallow' : wireActive (cutCircuit P1 P2 u v) s (P1.wires.length + idx) = true := by
        rw [hact_R idx hlt]; exact hallow
      have hend' : (cutCircuit P1 P2 u v).wires[P1.wires.length + idx]? = some (liftRight x, liftRight y) ∨
          (cutCircuit P1 P2 u v).wires[P1.wires.length + idx]? = some (liftRight y, liftRight x) := by
        have hget : (cutCircuit P1 P2 u v).wires[P1.wires.length + idx]? =
            P2.wires[idx]?.map (fun e => (liftRight e.1, liftRight e.2)) := by
          have h1 : (P1.wires.map (fun e => (liftLeft e.1, liftLeft e.2)) ++
            P2.wires.map (fun e => (liftRight e.1, liftRight e.2)) ++
            [(liftLeft u, liftRight v)])[P1.wires.length + idx]? =
            P2.wires[idx]?.map (fun e => (liftRight e.1, liftRight e.2)) := by
            rw [List.getElem?_append_left (by simp; omega),
              List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left, List.getElem?_map]
          exact h1
        rw [hget]
        rcases hend with h | h
        · left; rw [h]; rfl
        · right; rw [h]; rfl
      exact EdgeWalk.step hallow' hend' ih
  constructor
  · -- Connected
    intro a b
    have hbridge : Reachable (cutCircuit P1 P2 u v).wires (wireActive (cutCircuit P1 P2 u v) s)
        (liftLeft u) (liftRight v) :=
      ⟨[P1.wires.length + P2.wires.length], EdgeWalk.step hact_bridge (Or.inl hwire_bridge) (EdgeWalk.nil _)⟩
    have hreach : ∀ x : Fin (P1.numNodes + P2.numNodes),
        Reachable (cutCircuit P1 P2 u v).wires (wireActive (cutCircuit P1 P2 u v) s) (liftLeft u) x := by
      intro ⟨x, hx⟩
      by_cases hlt : x < P1.numNodes
      · rcases (ht1 s1).1 u ⟨x, hlt⟩ with ⟨tr, hw⟩
        exact ⟨tr, hliftL hw⟩
      · rcases (ht2 s2).1 v ⟨x - P1.numNodes, by omega⟩ with ⟨tr, hw⟩
        have hx_eq : liftRight (m := P1.numNodes) ⟨x - P1.numNodes, by omega⟩ = ⟨x, hx⟩ := by
          apply Fin.ext; dsimp [liftRight]; omega
        rw [← hx_eq]
        exact reachable_trans hbridge ⟨tr.map (P1.wires.length + ·), hliftR hw⟩
    exact reachable_trans (reachable_symm (hreach a)) (hreach b)
  · -- Acyclic
    intro a tr hne hnd hw
    let side : Fin (P1.numNodes + P2.numNodes) → Bool := fun x => decide (x.1 < P1.numNodes)
    let eBridge := P1.wires.length + P2.wires.length
    have hnot_bridge : eBridge ∉ tr := by
      apply not_mem_of_bridge_edge side eBridge _ _ hnd hw
      · intro x y hxy
        have hxy' : some (liftLeft u, liftRight v) = some (x, y) := hwire_bridge.symm.trans hxy
        injection hxy' with hxy''
        injection hxy'' with hx hy
        subst hx; subst hy
        simp [side, liftLeft, liftRight, u.2]
      · intro idx x y _ hend hdiff
        by_cases hlt1 : idx < P1.wires.length
        · simp only [cutCircuit] at hend
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
            List.getElem?_map] at hend
          rcases hend with h | h <;>
          · rcases Option.map_eq_some_iff.mp h with ⟨⟨p, q⟩, _, hpq⟩
            injection hpq with hx hy
            subst hx; subst hy
            simp [side, liftLeft, p.2, q.2] at hdiff
        · by_cases hlt2 : idx < P1.wires.length + P2.wires.length
          · simp only [cutCircuit] at hend
            rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega),
              List.getElem?_map] at hend
            rcases hend with h | h <;>
            · rcases Option.map_eq_some_iff.mp h with ⟨⟨p, q⟩, _, hpq⟩
              injection hpq with hx hy
              subst hx; subst hy
              simp [side, liftRight] at hdiff; omega
          · by_cases heq : idx = eBridge
            · exact heq
            · simp only [cutCircuit] at hend
              rw [List.getElem?_append_right (by simp; omega)] at hend
              have hlen : idx - (P1.wires.length + P2.wires.length) ≥ 1 := by omega
              rw [List.getElem?_eq_none (by simp; omega)] at hend; simp at hend
    -- Now `eBridge ∉ tr`, so `tr` stays entirely in `P1` or entirely in `P2`!
    by_cases ha : a.1 < P1.numNodes
    · -- Project to P1
      have hproj : ∀ {x y : Fin (P1.numNodes + P2.numNodes)} {l : List Nat}
          (hx : x.1 < P1.numNodes) (hy : y.1 < P1.numNodes),
          eBridge ∉ l →
          EdgeWalk (cutCircuit P1 P2 u v).wires (wireActive (cutCircuit P1 P2 u v) s) x y l →
          EdgeWalk P1.wires (wireActive P1 s1) ⟨x.1, hx⟩ ⟨y.1, hy⟩ l := by
        intro x y l hx hy hnm hwl
        induction hwl with
        | nil _ => exact EdgeWalk.nil _
        | @step p q r idx rest hallow hend _ ih =>
          have hne_b : idx ≠ eBridge := fun h => hnm (by simp [h])
          by_cases hlt1 : idx < P1.wires.length
          · simp only [cutCircuit] at hend
            rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
              List.getElem?_map] at hend
            have hq : q.1 < P1.numNodes := by
              rcases hend with h | h
              · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, _, hpq⟩
                injection hpq with hp1 hq1; subst hq1; exact q'.2
              · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, _, hpq⟩
                injection hpq with hp1 hq1; subst hp1; exact p'.2
            have hend1 : P1.wires[idx]? = some (⟨p.1, hx⟩, ⟨q.1, hq⟩) ∨
                P1.wires[idx]? = some (⟨q.1, hq⟩, ⟨p.1, hx⟩) := by
              rcases hend with h | h
              · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, hget, hpq⟩
                injection hpq with hp1 hq1
                left; rw [hget]; congr 1; apply Prod.ext <;> apply Fin.ext <;> simp [← hp1, ← hq1, liftLeft]
              · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, hget, hpq⟩
                injection hpq with hp1 hq1
                right; rw [hget]; congr 1; apply Prod.ext <;> apply Fin.ext <;> simp [← hp1, ← hq1, liftLeft]
            rw [hact_L idx hlt1] at hallow
            exact EdgeWalk.step hallow hend1 (ih hq hy (fun hm => hnm (by simp [hm])))
          · exfalso
            by_cases hlt2 : idx < P1.wires.length + P2.wires.length
            · simp only [cutCircuit] at hend
              rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega),
                List.getElem?_map] at hend
              rcases hend with h | h
              · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, _, hpq⟩
                injection hpq with hp1 hq1
                have := congrArg Fin.val hp1
                simp [liftRight] at this; omega
              · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, _, hpq⟩
                injection hpq with hp1 hq1
                have := congrArg Fin.val hq1
                simp [liftRight] at this; omega
            · simp only [cutCircuit] at hend
              rw [List.getElem?_append_right (by simp; omega)] at hend
              rw [List.getElem?_eq_none (by simp; omega)] at hend; simp at hend
      exact (ht1 s1).2 ⟨a.1, ha⟩ tr hne hnd (hproj ha ha hnot_bridge hw)
    · -- Project to P2
      have hproj : ∀ {x y : Fin (P1.numNodes + P2.numNodes)} {l : List Nat}
          (hx : ¬ x.1 < P1.numNodes) (hy : ¬ y.1 < P1.numNodes),
          eBridge ∉ l →
          EdgeWalk (cutCircuit P1 P2 u v).wires (wireActive (cutCircuit P1 P2 u v) s) x y l →
          EdgeWalk P2.wires (wireActive P2 s2) ⟨x.1 - P1.numNodes, by omega⟩ ⟨y.1 - P1.numNodes, by omega⟩
            (l.map (· - P1.wires.length)) ∧ (∀ i ∈ l, P1.wires.length ≤ i) := by
        intro x y l hx hy hnm hwl
        induction hwl with
        | nil _ => exact ⟨EdgeWalk.nil _, by simp⟩
        | @step p q r idx rest hallow hend _ ih =>
          have hne_b : idx ≠ eBridge := fun h => hnm (by simp [h])
          by_cases hlt1 : idx < P1.wires.length
          · exfalso
            simp only [cutCircuit] at hend
            rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
              List.getElem?_map] at hend
            rcases hend with h | h
            · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, _, hpq⟩
              injection hpq with hp1 hq1
              have := congrArg Fin.val hp1
              simp [liftLeft] at this; omega
            · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, _, hpq⟩
              injection hpq with hp1 hq1
              have := congrArg Fin.val hq1
              simp [liftLeft] at this; omega
          · by_cases hlt2 : idx < P1.wires.length + P2.wires.length
            · simp only [cutCircuit] at hend
              rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega),
                List.length_map, List.getElem?_map] at hend
              have hq : ¬ q.1 < P1.numNodes := by
                rcases hend with h | h
                · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, _, hpq⟩
                  injection hpq with hp1 hq1
                  have := congrArg Fin.val hq1
                  simp [liftRight] at this; omega
                · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, _, hpq⟩
                  injection hpq with hp1 hq1
                  have := congrArg Fin.val hp1
                  simp [liftRight] at this; omega
              have hend2 : P2.wires[idx - P1.wires.length]? =
                    some (⟨p.1 - P1.numNodes, by omega⟩, ⟨q.1 - P1.numNodes, by omega⟩) ∨
                  P2.wires[idx - P1.wires.length]? =
                    some (⟨q.1 - P1.numNodes, by omega⟩, ⟨p.1 - P1.numNodes, by omega⟩) := by
                rcases hend with h | h
                · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, hget, hpq⟩
                  injection hpq with hp1 hq1
                  left; rw [hget]; congr 1; apply Prod.ext <;> apply Fin.ext
                  · have := congrArg Fin.val hp1; simp at this; dsimp; omega
                  · have := congrArg Fin.val hq1; simp at this; dsimp; omega
                · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, hget, hpq⟩
                  injection hpq with hp1 hq1
                  right; rw [hget]; congr 1; apply Prod.ext <;> apply Fin.ext
                  · have := congrArg Fin.val hp1; simp at this; dsimp; omega
                  · have := congrArg Fin.val hq1; simp at this; dsimp; omega
              have hidx_eq : P1.wires.length + (idx - P1.wires.length) = idx := by omega
              rw [← hidx_eq, hact_R (idx - P1.wires.length) (by omega)] at hallow
              have ⟨hw_ih, hge_ih⟩ := ih hq hy (fun hm => hnm (by simp [hm]))
              refine ⟨EdgeWalk.step hallow hend2 hw_ih, fun i hi => ?_⟩
              rcases List.mem_cons.mp hi with rfl | hmem
              · omega
              · exact hge_ih i hmem
            · exfalso
              simp only [cutCircuit] at hend
              rw [List.getElem?_append_right (by simp; omega)] at hend
              rw [List.getElem?_eq_none (by simp; omega)] at hend; simp at hend
      have ⟨hw2, hge⟩ := hproj ha ha hnot_bridge hw
      have hnd2 : (tr.map (· - P1.wires.length)).Nodup := nodup_map_sub hnd hge
      exact (ht2 s2).2 ⟨a.1 - P1.numNodes, by have := a.2; dsimp [cutCircuit] at this; omega⟩ (tr.map (· - P1.wires.length)) (by simp [hne]) hnd2 hw2

-- 4.2: joinNonSwCircuit preserves WfCircuit and NetCriterion
private lemma wf_joinNonSwCircuit {P1 P2 : ProofCircuit} (h1 : WfCircuit P1) (h2 : WfCircuit P2)
    (u : Fin P1.numNodes) (v : Fin P2.numNodes) :
    WfCircuit (joinNonSwCircuit P1 P2 u v) := by
  intro ⟨x, hx⟩ hkind
  simp only [joinNonSwCircuit, List.length_append, List.length_map, List.length_cons, List.length_nil] at hkind ⊢
  split at hkind
  · rename_i hlt1
    simp only [hlt1, ↓reduceDIte]
    have ⟨hl, hr⟩ := h1 ⟨x, hlt1⟩ hkind
    omega
  · split at hkind
    · rename_i hge1 hlt2
      simp only [hge1, hlt2, ↓reduceDIte]
      have ⟨hl, hr⟩ := h2 ⟨x - P1.numNodes, by omega⟩ hkind
      omega
    · cases hkind

private lemma netCriterion_joinNonSwCircuit {P1 P2 : ProofCircuit}
    (hwf1 : WfCircuit P1) (hwf2 : WfCircuit P2)
    (ht1 : NetCriterion P1) (ht2 : NetCriterion P2)
    (u : Fin P1.numNodes) (v : Fin P2.numNodes) :
    NetCriterion (joinNonSwCircuit P1 P2 u v) := by
  intro s
  let J := joinNonSwCircuit P1 P2 u v
  have hJ : (joinNonSwCircuit P1 P2 u v).numNodes = P1.numNodes + P2.numNodes + 1 := rfl
  have hJ' : J.numNodes = P1.numNodes + P2.numNodes + 1 := rfl
  let s1 : Switching P1 := fun i => s ⟨i.1, by omega⟩
  let s2 : Switching P2 := fun j => s ⟨P1.numNodes + j.1, by omega⟩
  have hact_L : ∀ idx < P1.wires.length, wireActive J s idx = wireActive P1 s1 idx := by
    intro idx hlt
    apply Bool.eq_iff_iff.mpr
    rw [wireActive_iff, wireActive_iff]
    constructor
    · intro h c hc
      have hc' : J.kind ⟨c.1, by omega⟩ = .sw := by simp [J, joinNonSwCircuit, c.2, hc]
      simpa [J, joinNonSwCircuit, s1, c.2] using h ⟨c.1, by omega⟩ hc'
    · intro h ⟨x, hx⟩ hc
      simp only [J, joinNonSwCircuit] at hc ⊢
      split at hc
      · rename_i hxl
        have h' := h ⟨x, hxl⟩ hc
        simp only [hxl, ↓reduceDIte]
        exact h'
      · split at hc
        · rename_i hge hxr
          have ⟨hl, hr⟩ := hwf2 ⟨x - P1.numNodes, by omega⟩ hc
          simp only [hge, hxr, ↓reduceDIte]; exact ⟨fun _ => by omega, fun _ => by omega⟩
        · cases hc
  have hact_R : ∀ idx < P2.wires.length, wireActive J s (P1.wires.length + idx) = wireActive P2 s2 idx := by
    intro idx hlt
    apply Bool.eq_iff_iff.mpr
    rw [wireActive_iff, wireActive_iff]
    constructor
    · intro h c hc
      have hc' : J.kind ⟨P1.numNodes + c.1, by omega⟩ = .sw := by
        simp [J, joinNonSwCircuit, Nat.not_lt.mpr (Nat.le_add_right P1.numNodes c.1),
          Nat.add_lt_add_left c.2 P1.numNodes, hc]
      have h' := h ⟨P1.numNodes + c.1, by omega⟩ hc'
      simp only [J, joinNonSwCircuit, Nat.not_lt.mpr (Nat.le_add_right P1.numNodes c.1),
        Nat.add_lt_add_left c.2 P1.numNodes, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta] at h'
      exact ⟨fun hs heq => h'.1 hs (by omega), fun hs heq => h'.2 hs (by omega)⟩
    · intro h ⟨x, hx⟩ hc
      simp only [J, joinNonSwCircuit] at hc ⊢
      split at hc
      · rename_i hxl
        have ⟨hl, hr⟩ := hwf1 ⟨x, hxl⟩ hc
        simp only [hxl, ↓reduceDIte]; exact ⟨fun _ => by omega, fun _ => by omega⟩
      · split at hc
        · rename_i hge hxr
          have h' := h ⟨x - P1.numNodes, by omega⟩ hc
          simp only [hge, hxr, ↓reduceDIte]
          have hs_eq : s ⟨x, hx⟩ = s2 ⟨x - P1.numNodes, by omega⟩ := by
            simp only [s2]; congr 1; apply Fin.ext; dsimp; omega
          exact ⟨fun hs heq => h'.1 (hs_eq.symm.trans hs) (by omega),
                 fun hs heq => h'.2 (hs_eq.symm.trans hs) (by omega)⟩
        · cases hc
  have hact_new : ∀ idx, P1.wires.length + P2.wires.length ≤ idx → wireActive J s idx = true := by
    intro idx hge
    rw [wireActive_iff]
    intro ⟨x, hx⟩ hc
    simp only [J, joinNonSwCircuit] at hc ⊢
    split at hc
    · rename_i hxl
      have ⟨hl, hr⟩ := hwf1 ⟨x, hxl⟩ hc
      simp only [hxl, ↓reduceDIte]; exact ⟨fun _ => by omega, fun _ => by omega⟩
    · split at hc
      · rename_i hge1 hxr
        have ⟨hl, hr⟩ := hwf2 ⟨x - P1.numNodes, by omega⟩ hc
        simp only [hge1, hxr, ↓reduceDIte]; exact ⟨fun _ => by omega, fun _ => by omega⟩
      · cases hc
  let eL := P1.wires.length + P2.wires.length
  let eR := P1.wires.length + P2.wires.length + 1
  let wNode : Fin J.numNodes := ⟨P1.numNodes + P2.numNodes, by omega⟩
  let fL : Fin P1.numNodes × Fin P1.numNodes → Fin J.numNodes × Fin J.numNodes :=
    fun e => (⟨e.1.1, by omega⟩, ⟨e.2.1, by omega⟩)
  let fR : Fin P2.numNodes × Fin P2.numNodes → Fin J.numNodes × Fin J.numNodes :=
    fun e => (⟨P1.numNodes + e.1.1, by omega⟩, ⟨P1.numNodes + e.2.1, by omega⟩)
  let wTail : List (Fin J.numNodes × Fin J.numNodes) :=
    [(⟨u.1, by omega⟩, wNode), (⟨P1.numNodes + v.1, by omega⟩, wNode)]
  have hJ_wires : J.wires = P1.wires.map fL ++ P2.wires.map fR ++ wTail := rfl
  have hwire_L : ∀ idx < P1.wires.length, J.wires[idx]? = P1.wires[idx]?.map fL := by
    intro idx hlt
    rw [hJ_wires, List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega), List.getElem?_map]
  have hwire_R : ∀ idx, P1.wires.length ≤ idx → idx < P1.wires.length + P2.wires.length →
      J.wires[idx]? = P2.wires[idx - P1.wires.length]?.map fR := by
    intro idx hge hlt
    rw [hJ_wires, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega),
      List.length_map, List.getElem?_map]
  have hwire_eL : J.wires[eL]? = some (⟨u.1, by omega⟩, wNode) := by
    rw [hJ_wires, List.getElem?_append_right (by simp [eL])]
    simp [eL, wTail]
  have hwire_eR : J.wires[eR]? = some (⟨P1.numNodes + v.1, by omega⟩, wNode) := by
    rw [hJ_wires, List.getElem?_append_right (by simp [eR])]
    have hsub : eR - (P1.wires.length + P2.wires.length) = 1 := by omega
    simp [hsub, wTail]
  have hwire_none : ∀ idx, P1.wires.length + P2.wires.length + 2 ≤ idx → J.wires[idx]? = none := by
    intro idx hge
    rw [hJ_wires]
    exact List.getElem?_eq_none (by simp [wTail]; omega)
  have hliftL : ∀ {a b : Fin P1.numNodes} {tr : List Nat},
      EdgeWalk P1.wires (wireActive P1 s1) a b tr →
      EdgeWalk J.wires (wireActive J s) ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ tr := by
    intro a b tr hw
    induction hw with
    | nil a => exact EdgeWalk.nil _
    | @step x y z idx rest hallow hend _ ih =>
      have hlt : idx < P1.wires.length := by
        rcases hend with h | h <;> exact (List.getElem?_eq_some_iff.mp h).1
      have hallow' : wireActive J s idx = true := by rw [hact_L idx hlt]; exact hallow
      have hend' : J.wires[idx]? = some (⟨x.1, by omega⟩, ⟨y.1, by omega⟩) ∨
          J.wires[idx]? = some (⟨y.1, by omega⟩, ⟨x.1, by omega⟩) := by
        rw [hwire_L idx hlt]; rcases hend with h | h <;> simp [h, fL]
      exact EdgeWalk.step hallow' hend' ih
  have hliftR : ∀ {a b : Fin P2.numNodes} {tr : List Nat},
      EdgeWalk P2.wires (wireActive P2 s2) a b tr →
      EdgeWalk J.wires (wireActive J s) ⟨P1.numNodes + a.1, by omega⟩ ⟨P1.numNodes + b.1, by omega⟩
        (tr.map (P1.wires.length + ·)) := by
    intro a b tr hw
    induction hw with
    | nil a => exact EdgeWalk.nil _
    | @step x y z idx rest hallow hend _ ih =>
      have hlt : idx < P2.wires.length := by
        rcases hend with h | h <;> exact (List.getElem?_eq_some_iff.mp h).1
      have hallow' : wireActive J s (P1.wires.length + idx) = true := by rw [hact_R idx hlt]; exact hallow
      have hend' : J.wires[P1.wires.length + idx]? =
            some (⟨P1.numNodes + x.1, by omega⟩, ⟨P1.numNodes + y.1, by omega⟩) ∨
          J.wires[P1.wires.length + idx]? =
            some (⟨P1.numNodes + y.1, by omega⟩, ⟨P1.numNodes + x.1, by omega⟩) := by
        rw [hwire_R (P1.wires.length + idx) (by omega) (by omega), Nat.add_sub_cancel_left]
        rcases hend with h | h <;> simp [h, fR]
      exact EdgeWalk.step hallow' hend' ih
  constructor
  · -- Connected: every node reaches wNode
    have hreach : ∀ x : Fin J.numNodes, Reachable J.wires (wireActive J s) wNode x := by
      intro ⟨x, hx⟩
      have hw_u : Reachable J.wires (wireActive J s) wNode ⟨u.1, by omega⟩ :=
        ⟨[eL], EdgeWalk.step (hact_new eL (by omega)) (Or.inr hwire_eL) (EdgeWalk.nil _)⟩
      have hw_v : Reachable J.wires (wireActive J s) wNode ⟨P1.numNodes + v.1, by omega⟩ :=
        ⟨[eR], EdgeWalk.step (hact_new eR (by omega)) (Or.inr hwire_eR) (EdgeWalk.nil _)⟩
      by_cases hlt1 : x < P1.numNodes
      · rcases (ht1 s1).1 u ⟨x, hlt1⟩ with ⟨tr, hw⟩
        exact reachable_trans hw_u ⟨tr, hliftL hw⟩
      · by_cases hlt2 : x < P1.numNodes + P2.numNodes
        · rcases (ht2 s2).1 v ⟨x - P1.numNodes, by omega⟩ with ⟨tr, hw⟩
          have hx_eq : (⟨P1.numNodes + (x - P1.numNodes), by omega⟩ : Fin J.numNodes) = ⟨x, hx⟩ := by
            apply Fin.ext; dsimp; omega
          rw [← hx_eq]
          exact reachable_trans hw_v ⟨tr.map (P1.wires.length + ·), hliftR hw⟩
        · have hx_eq : wNode = ⟨x, hx⟩ := by apply Fin.ext; dsimp [wNode]; omega
          rw [← hx_eq]; exact reachable_refl _
    exact fun a b => reachable_trans (reachable_symm (hreach a)) (hreach b)
  · -- Acyclic: both eL and eR are bridges!
    intro a tr hne hnd hw
    have hnot_eL : eL ∉ tr := by
      apply not_mem_of_bridge_edge (fun x : Fin J.numNodes => decide (x.1 < P1.numNodes)) eL _ _ hnd hw
      · intro x y hxy
        rw [hwire_eL] at hxy
        injection hxy with hxy'; injection hxy' with hx hy; subst hx; subst hy
        simp [wNode, u.2]
      · intro idx x y _ hend hdiff
        by_cases hlt1 : idx < P1.wires.length
        · rw [hwire_L idx hlt1] at hend
          rcases hend with h | h <;>
          · rcases Option.map_eq_some_iff.mp h with ⟨⟨p, q⟩, _, hpq⟩
            injection hpq with hx hy; subst hx; subst hy; simp [p.2, q.2] at hdiff
        · by_cases hlt2 : idx < P1.wires.length + P2.wires.length
          · rw [hwire_R idx (by omega) hlt2] at hend
            rcases hend with h | h <;>
            · rcases Option.map_eq_some_iff.mp h with ⟨⟨p, q⟩, _, hpq⟩
              injection hpq with hx hy; subst hx; subst hy; simp at hdiff; omega
          · by_cases heq1 : idx = eL
            · exact heq1
            · by_cases heq2 : idx = eR
              · rw [heq2, hwire_eR] at hend
                rcases hend with h | h <;>
                · injection h with hxy; injection hxy with hx hy; subst hx; subst hy; simp [wNode] at hdiff; omega
              · rw [hwire_none idx (by omega)] at hend; simp at hend
    have hnot_eR : eR ∉ tr := by
      apply not_mem_of_bridge_edge (fun x : Fin J.numNodes => decide (x.1 = P1.numNodes + P2.numNodes ∨ x.1 < P1.numNodes)) eR _ _ hnd hw
      · intro x y hxy
        rw [hwire_eR] at hxy
        injection hxy with hxy'; injection hxy' with hx hy; subst hx; subst hy
        simp [wNode]
        omega
      · intro idx x y _ hend hdiff
        by_cases hlt1 : idx < P1.wires.length
        · rw [hwire_L idx hlt1] at hend
          rcases hend with h | h <;>
          · rcases Option.map_eq_some_iff.mp h with ⟨⟨p, q⟩, _, hpq⟩
            injection hpq with hx hy; subst hx; subst hy; simp [p.2, q.2] at hdiff
        · by_cases hlt2 : idx < P1.wires.length + P2.wires.length
          · rw [hwire_R idx (by omega) hlt2] at hend
            rcases hend with h | h <;>
            · rcases Option.map_eq_some_iff.mp h with ⟨⟨p, q⟩, _, hpq⟩
              injection hpq with hx hy; subst hx; subst hy
              have hp2 : p.1 ≠ P2.numNodes := by omega
              have hq2 : q.1 ≠ P2.numNodes := by omega
              simp [hp2, hq2, Nat.not_lt.mpr (Nat.le_add_right P1.numNodes _)] at hdiff
          · by_cases heq1 : idx = eL
            · rw [heq1, hwire_eL] at hend
              rcases hend with h | h <;>
              · injection h with hxy; injection hxy with hx hy; subst hx; subst hy; simp [wNode, u.2] at hdiff
            · by_cases heq2 : idx = eR
              · exact heq2
              · rw [hwire_none idx (by omega)] at hend; simp at hend
    -- Now neither eL nor eR is in tr, so tr cannot start at wNode and stays in P1 or P2!
    by_cases ha1 : a.1 < P1.numNodes
    · have hproj : ∀ {x y : Fin J.numNodes} {l : List Nat}
          (hx : x.1 < P1.numNodes) (hy : y.1 < P1.numNodes),
          eL ∉ l → eR ∉ l → EdgeWalk J.wires (wireActive J s) x y l →
          EdgeWalk P1.wires (wireActive P1 s1) ⟨x.1, hx⟩ ⟨y.1, hy⟩ l := by
        intro x y l hx hy hnmL hnmR hwl
        induction hwl with
        | nil _ => exact EdgeWalk.nil _
        | @step p q r idx rest hallow hend _ ih =>
          have hneL : idx ≠ eL := fun h => hnmL (by simp [h])
          have hneR : idx ≠ eR := fun h => hnmR (by simp [h])
          by_cases hlt1 : idx < P1.wires.length
          · rw [hwire_L idx hlt1] at hend
            have hq : q.1 < P1.numNodes := by
              rcases hend with h | h
              · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, _, hpq⟩
                injection hpq with hp1 hq1; subst hq1; exact q'.2
              · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, _, hpq⟩
                injection hpq with hp1 hq1; subst hp1; exact p'.2
            have hend1 : P1.wires[idx]? = some (⟨p.1, hx⟩, ⟨q.1, hq⟩) ∨
                P1.wires[idx]? = some (⟨q.1, hq⟩, ⟨p.1, hx⟩) := by
              rcases hend with h | h
              · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, hget, hpq⟩
                injection hpq with hp1 hq1
                left; rw [hget]; congr 1; apply Prod.ext <;> apply Fin.ext <;> simp [← hp1, ← hq1]
              · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, hget, hpq⟩
                injection hpq with hp1 hq1
                right; rw [hget]; congr 1; apply Prod.ext <;> apply Fin.ext <;> simp [← hp1, ← hq1]
            rw [hact_L idx hlt1] at hallow
            exact EdgeWalk.step hallow hend1 (ih hq hy (fun hm => hnmL (by simp [hm])) (fun hm => hnmR (by simp [hm])))
          · exfalso
            by_cases hlt2 : idx < P1.wires.length + P2.wires.length
            · rw [hwire_R idx (by omega) hlt2] at hend
              rcases hend with h | h
              · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, _, hpq⟩
                injection hpq with hp1 hq1; have := congrArg Fin.val hp1; simp at this; omega
              · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, _, hpq⟩
                injection hpq with hp1 hq1; have := congrArg Fin.val hq1; simp at this; omega
            · rw [hwire_none idx (by omega)] at hend; simp at hend
      exact (ht1 s1).2 ⟨a.1, ha1⟩ tr hne hnd (hproj ha1 ha1 hnot_eL hnot_eR hw)
    · by_cases ha2 : a.1 < P1.numNodes + P2.numNodes
      · have hproj : ∀ {x y : Fin J.numNodes} {l : List Nat}
            (hx : ¬ x.1 < P1.numNodes ∧ x.1 < P1.numNodes + P2.numNodes)
            (hy : ¬ y.1 < P1.numNodes ∧ y.1 < P1.numNodes + P2.numNodes),
            eL ∉ l → eR ∉ l → EdgeWalk J.wires (wireActive J s) x y l →
            EdgeWalk P2.wires (wireActive P2 s2) ⟨x.1 - P1.numNodes, by omega⟩ ⟨y.1 - P1.numNodes, by omega⟩
              (l.map (· - P1.wires.length)) ∧ (∀ i ∈ l, P1.wires.length ≤ i) := by
          intro x y l hx hy hnmL hnmR hwl
          induction hwl with
          | nil _ => exact ⟨EdgeWalk.nil _, by simp⟩
          | @step p q r idx rest hallow hend _ ih =>
            have hneL : idx ≠ eL := fun h => hnmL (by simp [h])
            have hneR : idx ≠ eR := fun h => hnmR (by simp [h])
            by_cases hlt1 : idx < P1.wires.length
            · exfalso
              rw [hwire_L idx hlt1] at hend
              rcases hend with h | h
              · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, _, hpq⟩
                injection hpq with hp1 hq1; have := congrArg Fin.val hp1; simp at this; omega
              · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, _, hpq⟩
                injection hpq with hp1 hq1; have := congrArg Fin.val hq1; simp at this; omega
            · by_cases hlt2 : idx < P1.wires.length + P2.wires.length
              · rw [hwire_R idx (by omega) hlt2] at hend
                have hq : ¬ q.1 < P1.numNodes ∧ q.1 < P1.numNodes + P2.numNodes := by
                  rcases hend with h | h
                  · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, _, hpq⟩
                    injection hpq with hp1 hq1; have := congrArg Fin.val hq1; simp at this; omega
                  · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, _, hpq⟩
                    injection hpq with hp1 hq1; have := congrArg Fin.val hp1; simp at this; omega
                have hend2 : P2.wires[idx - P1.wires.length]? =
                      some (⟨p.1 - P1.numNodes, by omega⟩, ⟨q.1 - P1.numNodes, by omega⟩) ∨
                    P2.wires[idx - P1.wires.length]? =
                      some (⟨q.1 - P1.numNodes, by omega⟩, ⟨p.1 - P1.numNodes, by omega⟩) := by
                  rcases hend with h | h
                  · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, hget, hpq⟩
                    injection hpq with hp1 hq1
                    left; rw [hget]; congr 1; apply Prod.ext <;> apply Fin.ext
                    · have := congrArg Fin.val hp1; simp at this; dsimp; omega
                    · have := congrArg Fin.val hq1; simp at this; dsimp; omega
                  · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, hget, hpq⟩
                    injection hpq with hp1 hq1
                    right; rw [hget]; congr 1; apply Prod.ext <;> apply Fin.ext
                    · have := congrArg Fin.val hp1; simp at this; dsimp; omega
                    · have := congrArg Fin.val hq1; simp at this; dsimp; omega
                have hidx_eq : P1.wires.length + (idx - P1.wires.length) = idx := by omega
                rw [← hidx_eq, hact_R (idx - P1.wires.length) (by omega)] at hallow
                have ⟨hw_ih, hge_ih⟩ := ih hq hy (fun hm => hnmL (by simp [hm])) (fun hm => hnmR (by simp [hm]))
                refine ⟨EdgeWalk.step hallow hend2 hw_ih, fun i hi => ?_⟩
                rcases List.mem_cons.mp hi with rfl | hmem
                · omega
                · exact hge_ih i hmem
              · exfalso
                rw [hwire_none idx (by omega)] at hend; simp at hend
        have ⟨hw2, hge⟩ := hproj ⟨ha1, ha2⟩ ⟨ha1, ha2⟩ hnot_eL hnot_eR hw
        have hnd2 : (tr.map (· - P1.wires.length)).Nodup := nodup_map_sub hnd hge
        exact (ht2 s2).2 ⟨a.1 - P1.numNodes, by omega⟩ (tr.map (· - P1.wires.length)) (by simp [hne]) hnd2 hw2
      · -- a = wNode: first edge must be eL or eR, contradiction!
        cases hw with
        | nil => exact hne rfl
        | @step _ q _ idx rest _ hend _ =>
          have hneL : idx ≠ eL := fun h => hnot_eL (by simp [h])
          have hneR : idx ≠ eR := fun h => hnot_eR (by simp [h])
          by_cases hlt1 : idx < P1.wires.length
          · rw [hwire_L idx hlt1] at hend
            rcases hend with h | h
            · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, _, hpq⟩
              injection hpq with hp1 hq1; have := congrArg Fin.val hp1; simp at this; omega
            · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, _, hpq⟩
              injection hpq with hp1 hq1; have := congrArg Fin.val hq1; simp at this; omega
          · by_cases hlt2 : idx < P1.wires.length + P2.wires.length
            · rw [hwire_R idx (by omega) hlt2] at hend
              rcases hend with h | h
              · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, _, hpq⟩
                injection hpq with hp1 hq1; have := congrArg Fin.val hp1; simp at this; omega
              · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, _, hpq⟩
                injection hpq with hp1 hq1; have := congrArg Fin.val hq1; simp at this; omega
            · rw [hwire_none idx (by omega)] at hend; simp at hend

-- 4.3: addSwCircuit preserves WfCircuit and NetCriterion
private lemma wf_addSwCircuit {P : ProofCircuit} (h : WfCircuit P)
    (u v : Fin P.numNodes) : WfCircuit (addSwCircuit P u v) := by
  intro ⟨x, hx⟩ hkind
  simp only [addSwCircuit, List.length_append, List.length_map, List.length_cons, List.length_nil] at hkind ⊢
  split at hkind
  · rename_i hlt
    simp only [hlt, ↓reduceDIte]
    have ⟨hl, hr⟩ := h ⟨x, hlt⟩ hkind
    omega
  · rename_i hge
    simp only [hge, ↓reduceDIte]
    omega

private lemma netCriterion_addSwCircuit {P : ProofCircuit}
    (hwf : WfCircuit P) (ht : NetCriterion P) (u v : Fin P.numNodes) :
    NetCriterion (addSwCircuit P u v) := by
  intro s
  let A := addSwCircuit P u v
  have hA : (addSwCircuit P u v).numNodes = P.numNodes + 1 := rfl
  have hA' : A.numNodes = P.numNodes + 1 := rfl
  let s0 : Switching P := fun i => s ⟨i.1, by omega⟩
  let wNode : Fin A.numNodes := ⟨P.numNodes, by omega⟩
  let eL := P.wires.length
  let eR := P.wires.length + 1
  have hact_old : ∀ idx < P.wires.length, wireActive A s idx = wireActive P s0 idx := by
    intro idx hlt
    apply Bool.eq_iff_iff.mpr
    rw [wireActive_iff, wireActive_iff]
    constructor
    · intro h c hc
      have hc' : A.kind ⟨c.1, by omega⟩ = .sw := by simp [A, addSwCircuit, c.2, hc]
      simpa [A, addSwCircuit, s0, c.2] using h ⟨c.1, by omega⟩ hc'
    · intro h ⟨x, hx⟩ hc
      simp only [A, addSwCircuit] at hc ⊢
      split at hc
      · rename_i hxl
        have h' := h ⟨x, hxl⟩ hc
        simp only [hxl, ↓reduceDIte]
        exact h'
      · rename_i hge; simp only [hge, ↓reduceDIte]; exact ⟨fun _ => by omega, fun _ => by omega⟩
  have hact_eL : wireActive A s eL = !s wNode := by
    apply Bool.eq_iff_iff.mpr
    rw [wireActive_iff]
    constructor
    · intro h
      have hc : A.kind wNode = .sw := by simp [A, addSwCircuit, wNode]
      have h' := h wNode hc
      simp only [A, addSwCircuit, wNode, Nat.lt_irrefl, ↓reduceDIte] at h'
      cases hs : s wNode
      · rfl
      · exact absurd rfl (h'.1 hs)
    · intro hs ⟨x, hx⟩ hc
      simp only [A, addSwCircuit] at hc ⊢
      split at hc
      · rename_i hxl
        have ⟨hl, hr⟩ := hwf ⟨x, hxl⟩ hc
        simp only [hxl, ↓reduceDIte]; exact ⟨fun _ => by omega, fun _ => by omega⟩
      · rename_i hge
        have hx_eq : (⟨x, hx⟩ : Fin A.numNodes) = wNode := by apply Fin.ext; dsimp [wNode]; omega
        have hs_eq : s ⟨x, hx⟩ = s wNode := congrArg s hx_eq
        simp only [hge, ↓reduceDIte]
        cases hsw : s wNode
        · exact ⟨fun h1 => (by have := hsw.symm.trans (hs_eq.symm.trans h1); cases this), fun _ => by omega⟩
        · simp [hsw] at hs
  have hact_eR : wireActive A s eR = s wNode := by
    apply Bool.eq_iff_iff.mpr
    rw [wireActive_iff]
    constructor
    · intro h
      have hc : A.kind wNode = .sw := by simp [A, addSwCircuit, wNode]
      have h' := h wNode hc
      simp only [A, addSwCircuit, wNode, Nat.lt_irrefl, ↓reduceDIte] at h'
      cases hs : s wNode
      · exact absurd rfl (h'.2 hs)
      · rfl
    · intro hs ⟨x, hx⟩ hc
      simp only [A, addSwCircuit] at hc ⊢
      split at hc
      · rename_i hxl
        have ⟨hl, hr⟩ := hwf ⟨x, hxl⟩ hc
        simp only [hxl, ↓reduceDIte]; exact ⟨fun _ => by omega, fun _ => by omega⟩
      · rename_i hge
        have hx_eq : (⟨x, hx⟩ : Fin A.numNodes) = wNode := by apply Fin.ext; dsimp [wNode]; omega
        have hs_eq : s ⟨x, hx⟩ = s wNode := congrArg s hx_eq
        simp only [hge, ↓reduceDIte]
        exact ⟨fun _ => by omega, fun h1 => (by have := hs.symm.trans (hs_eq.symm.trans h1); cases this)⟩
  let fOld : Fin P.numNodes × Fin P.numNodes → Fin A.numNodes × Fin A.numNodes :=
    fun e => (⟨e.1.1, by omega⟩, ⟨e.2.1, by omega⟩)
  let aTail : List (Fin A.numNodes × Fin A.numNodes) :=
    [(⟨u.1, by omega⟩, wNode), (⟨v.1, by omega⟩, wNode)]
  have hA_wires : A.wires = P.wires.map fOld ++ aTail := rfl
  have hwire_old : ∀ idx < P.wires.length, A.wires[idx]? = P.wires[idx]?.map fOld := by
    intro idx hlt
    rw [hA_wires, List.getElem?_append_left (by simp; omega), List.getElem?_map]
  have hwire_eL : A.wires[eL]? = some (⟨u.1, by omega⟩, wNode) := by
    rw [hA_wires, List.getElem?_append_right (by simp [eL])]
    simp [eL, aTail]
  have hwire_eR : A.wires[eR]? = some (⟨v.1, by omega⟩, wNode) := by
    rw [hA_wires, List.getElem?_append_right (by simp [eR])]
    have hsub : eR - P.wires.length = 1 := by omega
    simp [hsub, aTail]
  have hwire_none : ∀ idx, P.wires.length + 2 ≤ idx → A.wires[idx]? = none := by
    intro idx hge
    rw [hA_wires]
    exact List.getElem?_eq_none (by simp [aTail]; omega)
  have hlift : ∀ {a b : Fin P.numNodes} {tr : List Nat},
      EdgeWalk P.wires (wireActive P s0) a b tr →
      EdgeWalk A.wires (wireActive A s) ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ tr := by
    intro a b tr hw
    induction hw with
    | nil a => exact EdgeWalk.nil _
    | @step x y z idx rest hallow hend _ ih =>
      have hlt : idx < P.wires.length := by
        rcases hend with h | h <;> exact (List.getElem?_eq_some_iff.mp h).1
      have hallow' : wireActive A s idx = true := by rw [hact_old idx hlt]; exact hallow
      have hend' : A.wires[idx]? = some (⟨x.1, by omega⟩, ⟨y.1, by omega⟩) ∨
          A.wires[idx]? = some (⟨y.1, by omega⟩, ⟨x.1, by omega⟩) := by
        rw [hwire_old idx hlt]; rcases hend with h | h <;> simp [h, fOld]
      exact EdgeWalk.step hallow' hend' ih
  -- Pick the unique active edge incident to wNode
  let eAct := if s wNode then eR else eL
  have hact_eAct : wireActive A s eAct = true := by
    dsimp only [eAct]; cases hs : s wNode <;> simp [hs, hact_eL, hact_eR]
  constructor
  · -- Connected
    have hw_to_old : ∃ t : Fin P.numNodes, Reachable A.wires (wireActive A s) wNode ⟨t.1, by omega⟩ := by
      cases hs : s wNode
      · exact ⟨u, [eL], EdgeWalk.step (by simp [hact_eL, hs]) (Or.inr hwire_eL) (EdgeWalk.nil _)⟩
      · exact ⟨v, [eR], EdgeWalk.step (by simp [hact_eR, hs]) (Or.inr hwire_eR) (EdgeWalk.nil _)⟩
    rcases hw_to_old with ⟨t, hwt⟩
    have hreach : ∀ x : Fin A.numNodes, Reachable A.wires (wireActive A s) wNode x := by
      intro ⟨x, hx⟩
      by_cases hlt : x < P.numNodes
      · rcases (ht s0).1 t ⟨x, hlt⟩ with ⟨tr, hw⟩
        exact reachable_trans hwt ⟨tr, hlift hw⟩
      · have hx_eq : wNode = ⟨x, hx⟩ := by apply Fin.ext; dsimp [wNode]; omega
        rw [← hx_eq]; exact reachable_refl _
    exact fun a b => reachable_trans (reachable_symm (hreach a)) (hreach b)
  · -- Acyclic: wNode is a leaf with unique active incident edge eAct!
    intro a tr hne hnd hw
    have hnot_eAct : eAct ∉ tr := by
      apply not_mem_of_leaf_edge (x := wNode) (e := eAct) _ _ hnd hw
      · intro x y hxy
        dsimp only [eAct] at hxy
        cases hs : s wNode <;> simp [hs] at hxy
        · rw [hwire_eL] at hxy; injection hxy with hxy'; injection hxy' with hx hy; subst hx; subst hy
          exact ⟨Or.inr rfl, fun h => by have := congrArg Fin.val h; dsimp [wNode] at this; omega⟩
        · rw [hwire_eR] at hxy; injection hxy with hxy'; injection hxy' with hx hy; subst hx; subst hy
          exact ⟨Or.inr rfl, fun h => by have := congrArg Fin.val h; dsimp [wNode] at this; omega⟩
      · intro idx x y hallow hend hinc
        by_cases hlt : idx < P.wires.length
        · exfalso
          rw [hwire_old idx hlt] at hend
          rcases hend with h | h <;>
          · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, _, hpq⟩
            injection hpq with hx hy; subst hx; subst hy
            rcases hinc with h1 | h2 <;>
            · have := congrArg Fin.val (by assumption : _ = wNode); dsimp [wNode] at this; omega
        · by_cases heqL : idx = eL
          · subst heqL; dsimp only [eAct]
            cases hs : s wNode
            · rfl
            · rw [show wireActive (addSwCircuit P u v) s eL = !s wNode from hact_eL, hs] at hallow; simp at hallow
          · by_cases heqR : idx = eR
            · subst heqR; dsimp only [eAct]
              cases hs : s wNode
              · rw [show wireActive (addSwCircuit P u v) s eR = s wNode from hact_eR, hs] at hallow; simp at hallow
              · rfl
            · exfalso
              rw [hwire_none idx (by omega)] at hend; simp at hend
    -- Also the inactive edge among {eL, eR} cannot appear in `hw`!
    have hnot_new : ∀ i ∈ tr, i < P.wires.length := by
      have haux : ∀ {x y : Fin A.numNodes} {l : List Nat},
          eAct ∉ l → EdgeWalk A.wires (wireActive A s) x y l → ∀ i ∈ l, i < P.wires.length := by
        intro x y l hnm hwl
        induction hwl with
        | nil _ => simp
        | @step p q r idx rest hallow hend _ ih =>
          intro i hi
          rcases List.mem_cons.mp hi with rfl | hmem
          · by_cases hlt : i < P.wires.length
            · exact hlt
            · exfalso
              by_cases heqL : i = eL
              · subst heqL
                cases hs : s wNode
                · exact hnm (by simp [eAct, hs])
                · rw [show wireActive A s eL = !s wNode from hact_eL, hs] at hallow; simp at hallow
              · by_cases heqR : i = eR
                · subst heqR
                  cases hs : s wNode
                  · rw [show wireActive A s eR = s wNode from hact_eR, hs] at hallow; simp at hallow
                  · exact hnm (by simp [eAct, hs])
                · rw [hwire_none i (by omega)] at hend; simp at hend
          · exact ih (fun hm => hnm (by simp [hm])) i hmem
      exact haux hnot_eAct hw
    -- Since all edges in tr have idx < P.wires.length, `a` cannot be `wNode` and tr projects to P!
    by_cases ha : a.1 < P.numNodes
    · have hproj : ∀ {x y : Fin A.numNodes} {l : List Nat}
          (hx : x.1 < P.numNodes) (hy : y.1 < P.numNodes),
          (∀ i ∈ l, i < P.wires.length) →
          EdgeWalk A.wires (wireActive A s) x y l →
          EdgeWalk P.wires (wireActive P s0) ⟨x.1, hx⟩ ⟨y.1, hy⟩ l := by
        intro x y l hx hy hlt_all hwl
        induction hwl with
        | nil _ => exact EdgeWalk.nil _
        | @step p q r idx rest hallow hend _ ih =>
          have hlt : idx < P.wires.length := hlt_all idx (by simp)
          rw [hwire_old idx hlt] at hend
          have hq : q.1 < P.numNodes := by
            rcases hend with h | h
            · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, _, hpq⟩
              injection hpq with hp1 hq1; subst hq1; exact q'.2
            · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, _, hpq⟩
              injection hpq with hp1 hq1; subst hp1; exact p'.2
          have hend0 : P.wires[idx]? = some (⟨p.1, hx⟩, ⟨q.1, hq⟩) ∨
              P.wires[idx]? = some (⟨q.1, hq⟩, ⟨p.1, hx⟩) := by
            rcases hend with h | h
            · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, hget, hpq⟩
              injection hpq with hp1 hq1
              left; rw [hget]; congr 1; apply Prod.ext <;> apply Fin.ext <;> simp [← hp1, ← hq1]
            · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, hget, hpq⟩
              injection hpq with hp1 hq1
              right; rw [hget]; congr 1; apply Prod.ext <;> apply Fin.ext <;> simp [← hp1, ← hq1]
          rw [hact_old idx hlt] at hallow
          exact EdgeWalk.step hallow hend0 (ih hq hy (fun i hi => hlt_all i (by simp [hi])))
      exact (ht s0).2 ⟨a.1, ha⟩ tr hne hnd (hproj ha ha hnot_new hw)
    · cases hw with
      | nil => exact hne rfl
      | @step _ q _ idx rest _ hend _ =>
        have hlt : idx < P.wires.length := hnot_new idx (by simp)
        rw [hwire_old idx hlt] at hend
        rcases hend with h | h
        · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, _, hpq⟩
          injection hpq with hp1 hq1; have := congrArg Fin.val hp1; simp at this; omega
        · rcases Option.map_eq_some_iff.mp h with ⟨⟨p', q'⟩, _, hpq⟩
          injection hpq with hp1 hq1; have := congrArg Fin.val hq1; simp at this; omega

private lemma nonPlanar_sound {P : TwoSidedCircuit} (d : NonPlanarDeriv P) :
    WfCircuit P.circuit ∧ NetCriterion P.circuit := by
  induction d with
  | comp ins outs =>
    refine ⟨fun c hc => (by cases hc), fun s => ⟨?_, ?_⟩⟩
    · intro ⟨u, hu⟩ ⟨v, hv⟩
      have : (⟨u, hu⟩ : Fin (compTwoSided ins outs).circuit.numNodes) = ⟨v, hv⟩ := by
        apply Fin.ext; dsimp [compTwoSided] at hu hv ⊢; omega
      rw [this]; exact reachable_refl _
    · intro u tr hne _ hw
      cases hw with
      | nil => exact hne rfl
      | step _ hend _ =>
        have hw0 : (compTwoSided ins outs).circuit.wires = [] := rfl
        rw [hw0] at hend; simp at hend
  | tensorI _ _ _ _ a _ _ b _ _ _ ih1 ih2 =>
    exact ⟨wf_joinNonSwCircuit ih1.1 ih2.1 a.node b.node,
      netCriterion_joinNonSwCircuit ih1.1 ih2.1 ih1.2 ih2.2 a.node b.node⟩
  | parE _ _ _ _ a _ _ b _ _ _ ih1 ih2 =>
    exact ⟨wf_joinNonSwCircuit ih1.1 ih2.1 a.node b.node,
      netCriterion_joinNonSwCircuit ih1.1 ih2.1 ih1.2 ih2.2 a.node b.node⟩
  | parI _ _ _ _ a b _ _ ih =>
    exact ⟨wf_addSwCircuit ih.1 a.node b.node,
      netCriterion_addSwCircuit ih.1 ih.2 a.node b.node⟩
  | tensorE _ _ _ _ a b _ _ ih =>
    exact ⟨wf_addSwCircuit ih.1 a.node b.node,
      netCriterion_addSwCircuit ih.1 ih.2 a.node b.node⟩
  | cut _ _ _ _ a _ _ b _ _ _ ih1 ih2 =>
    exact ⟨wf_cutCircuit ih1.1 ih2.1 a.node b.node,
      netCriterion_cutCircuit ih1.1 ih2.1 ih1.2 ih2.2 a.node b.node⟩

-- ============================================================================
-- Section 5: Part 5 (BCST Planar Counterexample)
-- ============================================================================

private lemma planarCounterex_nonPlanar : Nonempty (NonPlanarDeriv planarCounterex) :=
  ⟨NonPlanarDeriv.cut
    (NonPlanarDeriv.comp [0] [1, 2, 3])
    (NonPlanarDeriv.comp [4, 2, 5] [6])
    [⟨1, ⟨0, by decide⟩⟩] [⟨3, ⟨0, by decide⟩⟩] ⟨2, ⟨0, by decide⟩⟩
    [⟨4, ⟨0, by decide⟩⟩] [⟨5, ⟨0, by decide⟩⟩] ⟨2, ⟨0, by decide⟩⟩
    rfl rfl rfl⟩

private lemma planarCounterex_realizes : RealizesTarget planarCounterex := by
  refine ⟨rfl, ?_, rfl, ⟨0, by decide⟩, ⟨1, by decide⟩, by decide, rfl, rfl, rfl, rfl⟩
  intro ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl

private lemma planarDeriv_numNodes_pos {P : TwoSidedCircuit} (d : PlanarDeriv P) :
    1 ≤ P.circuit.numNodes := by
  induction d with
  | comp => dsimp [compTwoSided]; decide
  | tensorI _ _ _ _ _ _ _ _ _ ih1 ih2 => dsimp [joinNonSwCircuit]; omega
  | parE _ _ _ _ _ _ _ _ _ ih1 ih2 => dsimp [joinNonSwCircuit]; omega
  | parI _ _ _ _ _ _ _ ih => dsimp [addSwCircuit]; omega
  | tensorE _ _ _ _ _ _ _ ih => dsimp [addSwCircuit]; omega
  | cutLR _ _ _ _ _ _ _ _ _ ih1 ih2 => dsimp [cutCircuit]; omega
  | cutRL _ _ _ _ _ _ _ _ _ ih1 ih2 => dsimp [cutCircuit]; omega
  | cutTop _ _ _ _ _ _ _ _ _ ih1 ih2 => dsimp [cutCircuit]; omega
  | cutBot _ _ _ _ _ _ _ _ _ ih1 ih2 => dsimp [cutCircuit]; omega

private lemma planarDeriv_one_node {P : TwoSidedCircuit} (d : PlanarDeriv P)
    (h1 : P.circuit.numNodes = 1) :
    P.inputs = (P.compIn ⟨0, by omega⟩).map (fun l => ⟨l, ⟨0, by omega⟩⟩) ∧
    P.outputs = (P.compOut ⟨0, by omega⟩).map (fun l => ⟨l, ⟨0, by omega⟩⟩) := by
  cases d with
  | comp ins outs => exact ⟨rfl, rfl⟩
  | tensorI d1 d2 =>
    have := planarDeriv_numNodes_pos d1; have := planarDeriv_numNodes_pos d2
    dsimp [joinNonSwCircuit] at h1; omega
  | parE d1 d2 =>
    have := planarDeriv_numNodes_pos d1; have := planarDeriv_numNodes_pos d2
    dsimp [joinNonSwCircuit] at h1; omega
  | parI d1 =>
    have := planarDeriv_numNodes_pos d1; dsimp [addSwCircuit] at h1; omega
  | tensorE d1 =>
    have := planarDeriv_numNodes_pos d1; dsimp [addSwCircuit] at h1; omega
  | cutLR d1 d2 =>
    have := planarDeriv_numNodes_pos d1; have := planarDeriv_numNodes_pos d2
    dsimp [cutCircuit] at h1; omega
  | cutRL d1 d2 =>
    have := planarDeriv_numNodes_pos d1; have := planarDeriv_numNodes_pos d2
    dsimp [cutCircuit] at h1; omega
  | cutTop d1 d2 =>
    have := planarDeriv_numNodes_pos d1; have := planarDeriv_numNodes_pos d2
    dsimp [cutCircuit] at h1; omega
  | cutBot d1 d2 =>
    have := planarDeriv_numNodes_pos d1; have := planarDeriv_numNodes_pos d2
    dsimp [cutCircuit] at h1; omega

private lemma no_planar_target (P : TwoSidedCircuit) (hT : RealizesTarget P) :
    ¬ Nonempty (PlanarDeriv P) := by
  rintro ⟨d⟩
  rcases hT with ⟨hN, hKind, _, i, j, hij, hiIn, hiOut, hjIn, hjOut⟩
  cases d with
  | comp => simp [compTwoSided] at hN
  | @tensorI P1 P2 d1 d2 _ _ _ _ _ _ _ =>
    have hk := hKind ⟨P1.circuit.numNodes + P2.circuit.numNodes, by dsimp [joinNonSwCircuit]; omega⟩
    simp [joinNonSwCircuit, Nat.not_lt.mpr (Nat.le_add_right _ _)] at hk
  | @parE P1 P2 d1 d2 _ _ _ _ _ _ _ =>
    have hk := hKind ⟨P1.circuit.numNodes + P2.circuit.numNodes, by dsimp [joinNonSwCircuit]; omega⟩
    simp [joinNonSwCircuit, Nat.not_lt.mpr (Nat.le_add_right _ _)] at hk
  | @parI P1 d1 _ _ _ _ _ _ =>
    have hk := hKind ⟨P1.circuit.numNodes, by dsimp [addSwCircuit]; omega⟩
    simp [addSwCircuit] at hk
  | @tensorE P1 d1 _ _ _ _ _ _ =>
    have hk := hKind ⟨P1.circuit.numNodes, by dsimp [addSwCircuit]; omega⟩
    simp [addSwCircuit] at hk
  | @cutLR P1 P2 d1 d2 Δ1L a b Γ2R h1 h2 hlab =>
    have hp1 := planarDeriv_numNodes_pos d1; have hp2 := planarDeriv_numNodes_pos d2
    dsimp [cutCircuit] at hN
    have hn1 : P1.circuit.numNodes = 1 := by omega
    have hn2 : P2.circuit.numNodes = 1 := by omega
    have ⟨_, h1Out⟩ := planarDeriv_one_node d1 hn1
    have ⟨h2In, _⟩ := planarDeriv_one_node d2 hn2
    have hlab1 := congrArg (List.map PortRef.label) h1
    have hlab2 := congrArg (List.map PortRef.label) h2
    rw [h1Out, List.map_map] at hlab1
    rw [h2In, List.map_map] at hlab2
    simp only [Function.comp_def, List.map_id', List.map_append, List.map_cons, List.map_nil] at hlab1 hlab2
    have hij_cases : (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) := by
      have hi2 : i.1 < 2 := by have := i.2; dsimp [cutCircuit] at this; omega
      have hj2 : j.1 < 2 := by have := j.2; dsimp [cutCircuit] at this; omega
      have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      omega
    rcases hij_cases with ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
    · have hOut1 : P1.compOut ⟨0, by omega⟩ = [1, 2, 3] := by
        simpa [cutCompSig, hi0, hn1] using hiOut
      have hIn2 : P2.compIn ⟨0, by omega⟩ = [4, 2, 5] := by
        simpa [cutCompSig, hj1, hn1] using hjIn
      rw [hOut1] at hlab1; rw [hIn2] at hlab2
      have ha3 : a.label = 3 := by
        have := congrArg List.getLast? hlab1
        simpa using this.symm
      have hb4 : b.label = 4 := by
        injection hlab2 with hb _; exact hb.symm
      omega
    · have hOut1 : P1.compOut ⟨0, by omega⟩ = [6] := by
        simpa [cutCompSig, hj0, hn1] using hjOut
      have hIn2 : P2.compIn ⟨0, by omega⟩ = [0] := by
        simpa [cutCompSig, hi1, hn1] using hiIn
      rw [hOut1] at hlab1; rw [hIn2] at hlab2
      have ha6 : a.label = 6 := by
        have := congrArg List.getLast? hlab1
        simpa using this.symm
      have hb0 : b.label = 0 := by
        injection hlab2 with hb _; exact hb.symm
      omega
  | @cutRL P1 P2 d1 d2 a Δ1R Γ2L b h1 h2 hlab =>
    have hp1 := planarDeriv_numNodes_pos d1; have hp2 := planarDeriv_numNodes_pos d2
    dsimp [cutCircuit] at hN
    have hn1 : P1.circuit.numNodes = 1 := by omega
    have hn2 : P2.circuit.numNodes = 1 := by omega
    have ⟨_, h1Out⟩ := planarDeriv_one_node d1 hn1
    have ⟨h2In, _⟩ := planarDeriv_one_node d2 hn2
    have hlab1 := congrArg (List.map PortRef.label) h1
    have hlab2 := congrArg (List.map PortRef.label) h2
    rw [h1Out, List.map_map] at hlab1
    rw [h2In, List.map_map] at hlab2
    simp only [Function.comp_def, List.map_id', List.map_append, List.map_cons, List.map_nil] at hlab1 hlab2
    have hij_cases : (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) := by
      have hi2 : i.1 < 2 := by have := i.2; dsimp [cutCircuit] at this; omega
      have hj2 : j.1 < 2 := by have := j.2; dsimp [cutCircuit] at this; omega
      have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      omega
    rcases hij_cases with ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
    · have hOut1 : P1.compOut ⟨0, by omega⟩ = [1, 2, 3] := by
        simpa [cutCompSig, hi0, hn1] using hiOut
      have hIn2 : P2.compIn ⟨0, by omega⟩ = [4, 2, 5] := by
        simpa [cutCompSig, hj1, hn1] using hjIn
      rw [hOut1] at hlab1; rw [hIn2] at hlab2
      have ha1 : a.label = 1 := by
        injection hlab1 with ha _; exact ha.symm
      have hb5 : b.label = 5 := by
        have := congrArg List.getLast? hlab2
        simpa using this.symm
      omega
    · have hOut1 : P1.compOut ⟨0, by omega⟩ = [6] := by
        simpa [cutCompSig, hj0, hn1] using hjOut
      have hIn2 : P2.compIn ⟨0, by omega⟩ = [0] := by
        simpa [cutCompSig, hi1, hn1] using hiIn
      rw [hOut1] at hlab1; rw [hIn2] at hlab2
      have ha6 : a.label = 6 := by
        injection hlab1 with ha _; exact ha.symm
      have hb0 : b.label = 0 := by
        have := congrArg List.getLast? hlab2
        simpa using this.symm
      omega
  | @cutTop P1 P2 d1 d2 a Γ2L Γ2R b h1 h2 hlab =>
    have hp1 := planarDeriv_numNodes_pos d1; have hp2 := planarDeriv_numNodes_pos d2
    dsimp [cutCircuit] at hN
    have hn1 : P1.circuit.numNodes = 1 := by omega
    have hn2 : P2.circuit.numNodes = 1 := by omega
    have ⟨_, h1Out⟩ := planarDeriv_one_node d1 hn1
    have ⟨h2In, _⟩ := planarDeriv_one_node d2 hn2
    have hlab1 := congrArg (List.map PortRef.label) h1
    have hlab2 := congrArg (List.map PortRef.label) h2
    rw [h1Out, List.map_map] at hlab1
    rw [h2In, List.map_map] at hlab2
    simp only [Function.comp_def, List.map_id', List.map_append, List.map_cons, List.map_nil] at hlab1 hlab2
    have hij_cases : (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) := by
      have hi2 : i.1 < 2 := by have := i.2; dsimp [cutCircuit] at this; omega
      have hj2 : j.1 < 2 := by have := j.2; dsimp [cutCircuit] at this; omega
      have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      omega
    rcases hij_cases with ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
    · have hOut1 : P1.compOut ⟨0, by omega⟩ = [1, 2, 3] := by
        simpa [cutCompSig, hi0, hn1] using hiOut
      rw [hOut1] at hlab1
      have := congrArg List.length hlab1; simp at this
    · have hOut1 : P1.compOut ⟨0, by omega⟩ = [6] := by
        simpa [cutCompSig, hj0, hn1] using hjOut
      have hIn2 : P2.compIn ⟨0, by omega⟩ = [0] := by
        simpa [cutCompSig, hi1, hn1] using hiIn
      rw [hOut1] at hlab1; rw [hIn2] at hlab2
      have ha6 : a.label = 6 := by
        injection hlab1 with ha _; exact ha.symm
      have hb0 : b.label ∈ ([0] : List Nat) := by
        rw [hlab2]; simp
      simp at hb0
      omega
  | @cutBot P1 P2 d1 d2 Δ1L Δ1R a b h1 h2 hlab =>
    have hp1 := planarDeriv_numNodes_pos d1; have hp2 := planarDeriv_numNodes_pos d2
    dsimp [cutCircuit] at hN
    have hn1 : P1.circuit.numNodes = 1 := by omega
    have hn2 : P2.circuit.numNodes = 1 := by omega
    have ⟨_, h1Out⟩ := planarDeriv_one_node d1 hn1
    have ⟨h2In, _⟩ := planarDeriv_one_node d2 hn2
    have hlab1 := congrArg (List.map PortRef.label) h1
    have hlab2 := congrArg (List.map PortRef.label) h2
    rw [h1Out, List.map_map] at hlab1
    rw [h2In, List.map_map] at hlab2
    simp only [Function.comp_def, List.map_id', List.map_append, List.map_cons, List.map_nil] at hlab1 hlab2
    have hij_cases : (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) := by
      have hi2 : i.1 < 2 := by have := i.2; dsimp [cutCircuit] at this; omega
      have hj2 : j.1 < 2 := by have := j.2; dsimp [cutCircuit] at this; omega
      have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      omega
    rcases hij_cases with ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
    · have hIn2 : P2.compIn ⟨0, by omega⟩ = [4, 2, 5] := by
        simpa [cutCompSig, hj1, hn1] using hjIn
      rw [hIn2] at hlab2
      have := congrArg List.length hlab2; simp at this
    · have hOut1 : P1.compOut ⟨0, by omega⟩ = [6] := by
        simpa [cutCompSig, hj0, hn1] using hjOut
      have hIn2 : P2.compIn ⟨0, by omega⟩ = [0] := by
        simpa [cutCompSig, hi1, hn1] using hiIn
      rw [hOut1] at hlab1; rw [hIn2] at hlab2
      have hb0 : b.label = 0 := by
        injection hlab2 with hb _; exact hb.symm
      have ha6 : a.label ∈ ([6] : List Nat) := by
        rw [hlab1]; simp
      simp at ha6
      omega

end OMA_mo_426528

theorem OMA.solution : type_of% @OMA.S_mo_426528.main :=
  ⟨OMA_mo_426528.part1,
   OMA_mo_426528.part2,
   fun _ ⟨d⟩ => ⟨OMA_mo_426528.planarToNonPlanar d⟩,
   fun _ ⟨d⟩ => (OMA_mo_426528.nonPlanar_sound d).2,
   (let ⟨d⟩ := OMA_mo_426528.planarCounterex_nonPlanar; (OMA_mo_426528.nonPlanar_sound d).2),
   OMA_mo_426528.planarCounterex_realizes,
   OMA_mo_426528.planarCounterex_nonPlanar,
   OMA_mo_426528.no_planar_target⟩
