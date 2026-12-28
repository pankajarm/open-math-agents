import OMAStatements.S_mo_458401_c2
import Mathlib

open OMA.S_mo_458401_c2

namespace Sol458401

variable {V : Type}

theorem mem_links [Fintype V] {L : List (List V)} {a : V × V} :
    a ∈ links L ↔ ∃ i < L.length, ∃ P ∈ L[i]?, ∃ Q ∈ L[(i + 1) % L.length]?,
      a.1 ∈ P.getLast? ∧ a.2 ∈ Q.head? := by
  simp only [links, Finset.mem_filter, Finset.mem_univ, true_and]

theorem last_or_succ {P : List V} {v : V} (h : v ∈ P) :
    P.getLast? = some v ∨ ∃ w, [v, w] <:+: P := by
  obtain ⟨X, Y, rfl⟩ := List.append_of_mem h
  rcases Y with _ | ⟨w, Y⟩
  · left; simp
  · right; exact ⟨w, X, Y, by simp⟩

theorem not_both {P : List V} {v w : V} (hP : P.Nodup) (hl : P.getLast? = some v) :
    ¬ [v, w] <:+: P := by
  rintro ⟨X, Y, rfl⟩
  have h : X ++ [v, w] ++ Y = (X ++ [v]) ++ (w :: Y) := by simp
  rw [h] at hP hl
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hl
  exact List.disjoint_of_nodup_append hP (by simp) (List.mem_of_getLast? hl)

/-- The arcs of an acyclic matching split any successor-closed vertex set into paths
(peel off a vertex of `S` without predecessor in `S`, put it in front of its successor's path). -/
theorem exists_pathList (M : Finset (V × V))
    (hmin : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, ∀ x ∈ S, (x, v) ∉ M)
    (h1 : ∀ a ∈ M, ∀ b ∈ M, a.1 = b.1 → a = b) (h2 : ∀ a ∈ M, ∀ b ∈ M, a.2 = b.2 → a = b) :
    ∀ S : Finset V, (∀ a b, (a, b) ∈ M → a ∈ S → b ∈ S) →
      ∃ L : List (List V), (∀ P ∈ L, P ≠ []) ∧ L.flatten.Nodup ∧ (∀ x, x ∈ L.flatten ↔ x ∈ S) ∧
        ∀ a b, ((a, b) ∈ M ∧ a ∈ S) ↔ ∃ P ∈ L, [a, b] <:+: P := by
  classical
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨[], by simp⟩
    obtain ⟨v, hvS, hv⟩ := hmin S hne
    have hS' : ∀ a b, (a, b) ∈ M → a ∈ S.erase v → b ∈ S.erase v := by
      intro a b hab ha
      rw [Finset.mem_erase] at ha ⊢
      exact ⟨fun hb => hv a ha.2 (hb ▸ hab), hS a b hab ha.2⟩
    obtain ⟨L, hne', hnd, hmem, hinf⟩ := ih (S.erase v) (Finset.erase_ssubset hvS) hS'
    have hvL : v ∉ L.flatten := fun h => (Finset.mem_erase.1 ((hmem v).1 h)).1 rfl
    have hmem' : ∀ x, x ∈ S ↔ x = v ∨ x ∈ L.flatten := by
      intro x
      rw [hmem, Finset.mem_erase]
      by_cases hx : x = v <;> simp [hx, hvS]
    by_cases hsucc : ∃ w, (v, w) ∈ M
    · obtain ⟨w, hvw⟩ := hsucc
      have hwS : w ∈ S.erase v :=
        Finset.mem_erase.2 ⟨fun h => hv v hvS (h ▸ hvw), hS v w hvw hvS⟩
      obtain ⟨Q, hQL, hwQ⟩ := List.mem_flatten.1 ((hmem w).2 hwS)
      obtain ⟨Q₂, rfl⟩ : ∃ Q₂, Q = w :: Q₂ := by
        obtain ⟨Q₁, Q₂, rfl⟩ := List.append_of_mem hwQ
        rcases List.eq_nil_or_concat Q₁ with rfl | ⟨Q₁', a, rfl⟩
        · exact ⟨Q₂, rfl⟩
        · exfalso
          have h3 : (a, w) ∈ M ∧ a ∈ S.erase v := (hinf a w).2 ⟨_, hQL, Q₁', Q₂, by simp⟩
          have h4 := h2 _ h3.1 _ hvw rfl
          simp only [Prod.mk.injEq, and_true] at h4
          exact (Finset.mem_erase.1 h3.2).1 h4
      obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hQL
      have hperm : (L₁ ++ (v :: w :: Q₂) :: L₂).flatten.Perm
          (v :: (L₁ ++ (w :: Q₂) :: L₂).flatten) := by
        simp
      refine ⟨L₁ ++ (v :: w :: Q₂) :: L₂, ?_, ?_, ?_, ?_⟩
      · intro P hP
        rcases List.mem_append.1 hP with h | h
        · exact hne' P (List.mem_append_left _ h)
        · rcases List.mem_cons.1 h with rfl | h
          · simp
          · exact hne' P (List.mem_append_right _ (List.mem_cons_of_mem _ h))
      · rw [hperm.nodup_iff, List.nodup_cons]
        exact ⟨hvL, hnd⟩
      · intro x
        rw [hperm.mem_iff, List.mem_cons, hmem']
      · intro a b
        have key : (∃ P ∈ L₁ ++ (v :: w :: Q₂) :: L₂, [a, b] <:+: P) ↔
            (a = v ∧ b = w) ∨ ∃ P ∈ L₁ ++ (w :: Q₂) :: L₂, [a, b] <:+: P := by
          simp only [List.mem_append, List.mem_cons, or_and_right, exists_or, exists_eq_left]
          rw [List.infix_cons_iff (a := v)]
          simp only [List.cons_prefix_cons, List.nil_prefix, and_true]
          rw [or_assoc]
          exact or_left_comm
        rw [key, ← hinf a b]
        constructor
        · rintro ⟨hab, haS⟩
          by_cases hav : a = v
          · subst hav
            have h5 := h1 _ hab _ hvw rfl
            simp only [Prod.mk.injEq, true_and] at h5
            exact Or.inl ⟨rfl, h5⟩
          · exact Or.inr ⟨hab, Finset.mem_erase.2 ⟨hav, haS⟩⟩
        · rintro (⟨rfl, rfl⟩ | ⟨hab, ha⟩)
          · exact ⟨hvw, hvS⟩
          · exact ⟨hab, (Finset.mem_erase.1 ha).2⟩
    · refine ⟨[v] :: L, ?_, ?_, ?_, ?_⟩
      · intro P hP
        rcases List.mem_cons.1 hP with rfl | h
        · simp
        · exact hne' P h
      · rw [List.flatten_cons, List.singleton_append, List.nodup_cons]
        exact ⟨hvL, hnd⟩
      · intro x
        rw [List.flatten_cons, List.singleton_append, List.mem_cons, hmem']
      · intro a b
        have key : (∃ P ∈ [v] :: L, [a, b] <:+: P) ↔ ∃ P ∈ L, [a, b] <:+: P := by
          simp [List.infix_cons_iff]
        rw [key, ← hinf a b]
        constructor
        · rintro ⟨hab, haS⟩
          refine ⟨hab, Finset.mem_erase.2 ⟨?_, haS⟩⟩
          rintro rfl
          exact hsucc ⟨b, hab⟩
        · rintro ⟨hab, ha⟩
          exact ⟨hab, (Finset.mem_erase.1 ha).2⟩

theorem formPerm_mid [DecidableEq V] (A B : List V) (v w : V) (h : (A ++ v :: w :: B).Nodup) :
    (A ++ v :: w :: B).formPerm v = w := by
  have := List.formPerm_apply_lt_getElem _ h A.length (by simp)
  simpa using this

/-- Step 3 gives a Hamiltonian circuit: the successor map of the concatenated paths. -/
theorem ham [Fintype V] (G : Digraph V) (M : Finset (V × V)) (hM : ∀ a ∈ M, G.Adj a.1 a.2)
    (L : List (List V)) (hL : IsPathList M L) : HasHamiltonianCircuit (addArcs G (links L)) := by
  classical
  obtain ⟨hne, hnd, hall, hinf⟩ := hL
  refine ⟨L.flatten.formPerm, ?_, ?_⟩
  · have h := hnd.isCycleOn_formPerm
    have e : {a | a ∈ L.flatten} = Set.univ := by ext x; simp [hall]
    rwa [e] at h
  · intro v
    obtain ⟨P, hPL, hvP⟩ := List.mem_flatten.1 (hall v)
    obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hPL
    obtain ⟨X, Y, rfl⟩ := List.append_of_mem hvP
    rcases Y with _ | ⟨w, Y⟩
    · rcases L₂ with _ | ⟨Q, L₂⟩
      · rcases L₁ with _ | ⟨Q, L₁⟩
        · rcases X with _ | ⟨x, X⟩
          · have hf : ([] ++ [[] ++ [v]] : List (List V)).flatten.formPerm v = v := by simp
            rw [hf]
            exact Or.inr (mem_links.2 ⟨0, by simp, [v], by simp, [v], by simp, by simp, by simp⟩)
          · have hf : ([] ++ [(x :: X) ++ [v]] : List (List V)).flatten.formPerm v = x := by simp
            rw [hf]
            exact Or.inr (mem_links.2 ⟨0, by simp, (x :: X) ++ [v], by simp, (x :: X) ++ [v],
              by simp, List.getLast?_concat, by simp⟩)
        · obtain ⟨x, Q', rfl⟩ := List.exists_cons_of_ne_nil (hne Q (by simp))
          have hf : ((x :: Q') :: L₁ ++ [X ++ [v]]).flatten.formPerm v = x := by
            have e : ((x :: Q') :: L₁ ++ [X ++ [v]]).flatten
                = x :: ((Q' ++ L₁.flatten ++ X) ++ [v]) := by simp
            rw [e]
            exact List.formPerm_cons_concat_apply_last x v _
          rw [hf]
          exact Or.inr (mem_links.2 ⟨L₁.length + 1, by simp, X ++ [v], by simp, x :: Q',
            by simp, by simp, by simp⟩)
      · obtain ⟨q, Q', rfl⟩ := List.exists_cons_of_ne_nil (hne Q (by simp))
        have hf : (L₁ ++ (X ++ [v]) :: (q :: Q') :: L₂).flatten.formPerm v = q := by
          have e : (L₁ ++ (X ++ [v]) :: (q :: Q') :: L₂).flatten
              = (L₁.flatten ++ X) ++ v :: q :: (Q' ++ L₂.flatten) := by simp
          rw [e] at hnd ⊢
          exact formPerm_mid _ _ _ _ hnd
        rw [hf]
        refine Or.inr (mem_links.2 ⟨L₁.length, by simp, X ++ [v], by simp, q :: Q', ?_,
          by simp, by simp⟩)
        have h3 : (L₁.length + 1) % (L₁ ++ (X ++ [v]) :: (q :: Q') :: L₂).length
            = L₁.length + 1 := Nat.mod_eq_of_lt (by simp)
        rw [h3]
        simp
    · have hf : (L₁ ++ (X ++ v :: w :: Y) :: L₂).flatten.formPerm v = w := by
        have e : (L₁ ++ (X ++ v :: w :: Y) :: L₂).flatten
            = (L₁.flatten ++ X) ++ v :: w :: (Y ++ L₂.flatten) := by simp
        rw [e] at hnd ⊢
        exact formPerm_mid _ _ _ _ hnd
      rw [hf]
      exact Or.inl (hM _ ((hinf v w).2 ⟨_, hPL, X, Y, by simp⟩))

/-- The links are in bijection (by their tail) with the vertices that are no tail of an arc of `M`. -/
theorem links_card [Fintype V] (M : Finset (V × V))
    (h1 : ∀ a ∈ M, ∀ b ∈ M, a.1 = b.1 → a = b) (L : List (List V)) (hL : IsPathList M L) :
    (links L).card + M.card = Fintype.card V := by
  classical
  obtain ⟨hne, hnd, hall, hinf⟩ := hL
  obtain ⟨hnd', hpw⟩ := List.nodup_flatten.1 hnd
  have hP4 : ∀ {i j : ℕ} {P P' : List V} {x : V}, L[i]? = some P → L[j]? = some P' →
      x ∈ P → x ∈ P' → i = j := by
    intro i j P P' x hP hP' hx hx'
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hP
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hP'
    by_contra hij
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact List.pairwise_iff_getElem.1 hpw i j hi hj h hx hx'
    · exact List.pairwise_iff_getElem.1 hpw j i hj hi h hx' hx
  have inj1 : Set.InjOn Prod.fst (links L : Set (V × V)) := by
    rintro ⟨u, q⟩ ha ⟨u', q'⟩ hb (rfl : u = u')
    obtain ⟨i, hi, P, hP, Q, hQ, hu, hq⟩ := mem_links.1 (Finset.mem_coe.1 ha)
    obtain ⟨j, hj, P', hP', Q', hQ', hu', hq'⟩ := mem_links.1 (Finset.mem_coe.1 hb)
    obtain rfl := hP4 hP hP' (List.mem_of_mem_getLast? hu) (List.mem_of_mem_getLast? hu')
    obtain rfl : Q = Q' := Option.some.inj ((Option.mem_def.1 hQ).symm.trans hQ')
    obtain rfl : q = q' := Option.some.inj ((Option.mem_def.1 hq).symm.trans hq')
    rfl
  have inj2 : Set.InjOn Prod.fst (M : Set (V × V)) := fun a ha b hb h => h1 a ha b hb h
  have e1 : (links L).image Prod.fst = (M.image Prod.fst)ᶜ := by
    ext z
    rw [Finset.mem_compl, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨⟨u, q⟩, ha, rfl⟩ ⟨⟨u', w⟩, hb, hu'⟩
      obtain rfl : u' = u := hu'
      obtain ⟨i, hi, P, hP, Q, hQ, hu, hq⟩ := mem_links.1 ha
      obtain ⟨P', hP'L, hinfx⟩ := (hinf u' w).1 hb
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hP'L
      obtain rfl := hP4 hP hj (List.mem_of_mem_getLast? hu) (hinfx.subset (by simp))
      obtain rfl : P = P' := Option.some.inj ((Option.mem_def.1 hP).symm.trans hj)
      exact not_both (hnd' P hP'L) hu hinfx
    · intro hu
      obtain ⟨P, hPL, huP⟩ := List.mem_flatten.1 (hall z)
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hPL
      have hi' : i < L.length := (List.getElem?_eq_some_iff.1 hi).1
      rcases last_or_succ huP with hl | ⟨w, hw⟩
      · have hj : (i + 1) % L.length < L.length := Nat.mod_lt _ (by omega)
        obtain ⟨q, Q', hQ⟩ := List.exists_cons_of_ne_nil (hne _ (List.getElem_mem hj))
        exact ⟨(z, q), mem_links.2 ⟨i, hi', P, hi, _, List.getElem?_eq_getElem hj, hl,
          by simp [hQ]⟩, rfl⟩
      · exact absurd ⟨(z, w), (hinf z w).2 ⟨P, hPL, hw⟩, rfl⟩ hu
  have e2 := Finset.card_image_of_injOn inj1
  have e3 := Finset.card_image_of_injOn inj2
  have e4 := Finset.card_compl (M.image Prod.fst)
  have e5 := Finset.card_le_univ (M.image Prod.fst)
  rw [e1] at e2
  omega

/-- A Hamiltonian circuit of `G` with the arcs `H` added uses at least `|V| - |M|` arcs of `H`:
its arcs outside `H` form a matching of `G`. -/
theorem lower [Fintype V] (G : Digraph V) (M : Finset (V × V)) (hM : IsMaximumMatching G M)
    (H : Finset (V × V)) (hH : HasHamiltonianCircuit (addArcs G H)) :
    Fintype.card V ≤ M.card + H.card := by
  classical
  obtain ⟨σ, -, hσ⟩ := hH
  have hC : (Finset.univ.image (fun v => (v, σ v))).card = Fintype.card V :=
    Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.1 h).1)
  have hN : IsMatching G (Finset.univ.image (fun v => (v, σ v)) \ H) := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨ha1, ha2⟩ := Finset.mem_sdiff.1 ha
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 ha1
      exact (hσ v).resolve_right ha2
    · intro a ha b hb hab
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 ha).1
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 hb).1
      obtain rfl : v = w := hab
      rfl
    · intro a ha b hb hab
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 ha).1
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 hb).1
      obtain rfl : v = w := σ.injective hab
      rfl
  have h3 := hM.2 _ hN
  have h4 := Finset.card_le_card_sdiff_add_card (s := Finset.univ.image (fun v => (v, σ v))) (t := H)
  omega

end Sol458401

theorem OMA.solution : type_of% @OMA.S_mo_458401_c2.main := by
  intro V _ G hV hG
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨M, hM, hmax⟩ := Set.exists_max_image {M | IsMatching G M} Finset.card
      (Set.toFinite _) ⟨∅, by simp [IsMatching]⟩
    exact ⟨M, hM, fun N hN => hmax N hN⟩
  · intro M hM
    refine ⟨?_, ?_⟩
    · have : Std.Irrefl (Relation.TransGen G.Adj) := ⟨hG⟩
      have wf : WellFounded (Relation.TransGen G.Adj) := Finite.wellFounded_of_trans_of_irrefl _
      obtain ⟨L, h1, h2, h3, h4⟩ := Sol458401.exists_pathList M (fun S hS => by
        obtain ⟨v, hv, hmin⟩ := wf.has_min (↑S) (Finset.coe_nonempty.2 hS)
        exact ⟨v, Finset.mem_coe.1 hv, fun x hx hxv =>
          hmin x (Finset.mem_coe.2 hx) (Relation.TransGen.single (hM.1.1 _ hxv))⟩)
        hM.1.2.1 hM.1.2.2 Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
      exact ⟨L, h1, h2, fun v => (h3 v).2 (Finset.mem_univ _), fun u v => by rw [← h4 u v]; simp⟩
    · intro L hL
      have hc := Sol458401.links_card M hM.1.2.1 L hL
      refine ⟨Sol458401.ham G M hM.1.1 L hL, hc, fun H hH => ?_⟩
      have h5 := Sol458401.lower G M hM H hH
      omega
