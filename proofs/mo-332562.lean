import OMAStatements.S_mo_332562

open OMA.S_mo_332562

-- ============================================================================
-- Helper lemmas for Part 1: pure Finset.card double counting
-- ============================================================================

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hp : p x <;> simp [hp]
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2

private lemma redCount_add_nonRedCount {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → TileColor) :
    redCount c + nonRedCount c = Fintype.card V := by
  unfold redCount nonRedCount
  simpa using card_filter_add_not (Finset.univ : Finset V) (fun v => c v = TileColor.red)

private lemma card_fiber_eq {α β : Type*} [DecidableEq α] [Fintype β] [DecidableEq β]
    (S : Finset α) (P : α → β → Prop) [DecidableRel P] (k : ℕ)
    (hk : ∀ a ∈ S, (Finset.univ.filter (fun b => P a b)).card = k) :
    ((S ×ˢ (Finset.univ : Finset β)).filter (fun p => P p.1 p.2)).card = k * S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsplit : ((insert a s ×ˢ (Finset.univ : Finset β)).filter (fun p => P p.1 p.2)) =
        (({a} ×ˢ (Finset.univ.filter (fun b => P a b))) ∪
         ((s ×ˢ (Finset.univ : Finset β)).filter (fun p => P p.1 p.2))) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_univ,
        and_true, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hx, hP⟩
        · exact Or.inl ⟨rfl, trivial, hP⟩
        · exact Or.inr ⟨hx, hP⟩
      · rintro (⟨rfl, _, hP⟩ | ⟨hx, hP⟩)
        · exact ⟨Or.inl rfl, hP⟩
        · exact ⟨Or.inr hx, hP⟩
    rw [hsplit, Finset.card_union_of_disjoint]
    · rw [Finset.card_product, Finset.card_singleton, one_mul,
          hk a (Finset.mem_insert_self a s),
          ih (fun x hx => hk x (Finset.mem_insert_of_mem hx)),
          Finset.card_insert_of_notMem ha, Nat.mul_add, Nat.mul_one]
      omega
    · rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_filter] at h1 h2
      exact ha (h1.1 ▸ h2.1.1)

private lemma card_fiber_ge {α β : Type*} [DecidableEq α] [Fintype β] [DecidableEq β]
    (S : Finset α) (P : α → β → Prop) [DecidableRel P] (k : ℕ)
    (hk : ∀ a ∈ S, k ≤ (Finset.univ.filter (fun b => P a b)).card) :
    k * S.card ≤ ((S ×ˢ (Finset.univ : Finset β)).filter (fun p => P p.1 p.2)).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsplit : ((insert a s ×ˢ (Finset.univ : Finset β)).filter (fun p => P p.1 p.2)) =
        (({a} ×ˢ (Finset.univ.filter (fun b => P a b))) ∪
         ((s ×ˢ (Finset.univ : Finset β)).filter (fun p => P p.1 p.2))) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_univ,
        and_true, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hx, hP⟩
        · exact Or.inl ⟨rfl, trivial, hP⟩
        · exact Or.inr ⟨hx, hP⟩
      · rintro (⟨rfl, _, hP⟩ | ⟨hx, hP⟩)
        · exact ⟨Or.inl rfl, hP⟩
        · exact ⟨Or.inr hx, hP⟩
    rw [hsplit, Finset.card_union_of_disjoint]
    · rw [Finset.card_product, Finset.card_singleton, one_mul, Finset.card_insert_of_notMem ha,
          Nat.mul_add, Nat.mul_one]
      have h1 := hk a (Finset.mem_insert_self a s)
      have h2 := ih (fun x hx => hk x (Finset.mem_insert_of_mem hx))
      omega
    · rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_filter] at h1 h2
      exact ha (h1.1 ▸ h2.1.1)

private lemma card_fiber_le {α β : Type*} [DecidableEq α] [Fintype β] [DecidableEq β]
    (S : Finset α) (P : α → β → Prop) [DecidableRel P] (k : ℕ)
    (hk : ∀ a ∈ S, (Finset.univ.filter (fun b => P a b)).card ≤ k) :
    ((S ×ˢ (Finset.univ : Finset β)).filter (fun p => P p.1 p.2)).card ≤ k * S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsplit : ((insert a s ×ˢ (Finset.univ : Finset β)).filter (fun p => P p.1 p.2)) =
        (({a} ×ˢ (Finset.univ.filter (fun b => P a b))) ∪
         ((s ×ˢ (Finset.univ : Finset β)).filter (fun p => P p.1 p.2))) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_univ,
        and_true, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hx, hP⟩
        · exact Or.inl ⟨rfl, trivial, hP⟩
        · exact Or.inr ⟨hx, hP⟩
      · rintro (⟨rfl, _, hP⟩ | ⟨hx, hP⟩)
        · exact ⟨Or.inl rfl, hP⟩
        · exact ⟨Or.inr hx, hP⟩
    rw [hsplit, Finset.card_union_of_disjoint]
    · rw [Finset.card_product, Finset.card_singleton, one_mul, Finset.card_insert_of_notMem ha,
          Nat.mul_add, Nat.mul_one]
      have h1 := hk a (Finset.mem_insert_self a s)
      have h2 := ih (fun x hx => hk x (Finset.mem_insert_of_mem hx))
      omega
    · rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_filter] at h1 h2
      exact ha (h1.1 ▸ h2.1.1)

private lemma four_reg_edge_balance {V : Type} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (h4 : Is4Regular adj)
    (c : V → TileColor) (hc : IsProper3Coloring adj c) :
    4 * redCount c +
      (Finset.univ.filter (fun p : V × V =>
        adj p.1 p.2 ∧ c p.1 ≠ TileColor.red ∧ c p.2 ≠ TileColor.red)).card =
    4 * nonRedCount c := by
  rcases h4 with ⟨_, hsym, hdeg⟩
  let R := Finset.univ.filter (fun v : V => c v = TileColor.red)
  let N := Finset.univ.filter (fun v : V => c v ≠ TileColor.red)
  let E_RN := Finset.univ.filter (fun p : V × V =>
    adj p.1 p.2 ∧ c p.1 = TileColor.red ∧ c p.2 ≠ TileColor.red)
  let E_NR := Finset.univ.filter (fun p : V × V =>
    adj p.1 p.2 ∧ c p.1 ≠ TileColor.red ∧ c p.2 = TileColor.red)
  let E_NN := Finset.univ.filter (fun p : V × V =>
    adj p.1 p.2 ∧ c p.1 ≠ TileColor.red ∧ c p.2 ≠ TileColor.red)
  have hRN_eq : E_RN = (R ×ˢ (Finset.univ : Finset V)).filter (fun p => adj p.1 p.2) := by
    ext ⟨u, v⟩
    simp only [E_RN, R, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_true]
    constructor
    · rintro ⟨huv, hu, _⟩; exact ⟨hu, huv⟩
    · rintro ⟨hu, huv⟩; exact ⟨huv, hu, fun hv => hc u v huv (hu.trans hv.symm)⟩
  have hRN_card : E_RN.card = 4 * redCount c := by
    rw [hRN_eq]
    exact card_fiber_eq R adj 4 (fun u _ => hdeg u)
  have hRN_NR : E_RN.card = E_NR.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      simp only [E_RN, E_NR, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hsym u v hp.1, hp.2.2, hp.2.1⟩
    · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro ⟨u, v⟩ hp
      refine ⟨(v, u), ?_, rfl⟩
      simp only [E_RN, E_NR, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hsym u v hp.1, hp.2.2, hp.2.1⟩
  have hN_union : E_NR ∪ E_NN = (N ×ˢ (Finset.univ : Finset V)).filter (fun p => adj p.1 p.2) := by
    ext ⟨u, v⟩
    simp only [E_NR, E_NN, N, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, and_true]
    by_cases hv : c v = TileColor.red <;> simp [hv] <;> tauto
  have hdisj : Disjoint E_NR E_NN := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h1 h2
    simp only [E_NR, E_NN, Finset.mem_filter] at h1 h2
    exact h2.2.2.2 h1.2.2.2
  have hN_card : E_NR.card + E_NN.card = 4 * nonRedCount c := by
    rw [← Finset.card_union_of_disjoint hdisj, hN_union]
    exact card_fiber_eq N adj 4 (fun u _ => hdeg u)
  change 4 * redCount c + E_NN.card = 4 * nonRedCount c
  omega

private lemma part1a {V : Type} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (h4 : Is4Regular adj)
    (c : V → TileColor) (hc : IsProper3Coloring adj c) :
    redCount c ≤ nonRedCount c ∧
    (redCount c = nonRedCount c ↔
      ∃ c₂ : V → Bool, IsProper2Coloring adj c₂ ∧
        ∀ v, c₂ v = true ↔ c v = TileColor.red) := by
  have hbal := four_reg_edge_balance adj h4 c hc
  refine ⟨by omega, ⟨?_, ?_⟩⟩
  · intro heq
    have hzero : (Finset.univ.filter (fun p : V × V =>
        adj p.1 p.2 ∧ c p.1 ≠ TileColor.red ∧ c p.2 ≠ TileColor.red)).card = 0 := by omega
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hzero
    refine ⟨fun v => decide (c v = TileColor.red), ?_, fun v => by simp⟩
    intro u v huv hcol
    by_cases hu : c u = TileColor.red
    · have hv : c v = TileColor.red := by simpa [hu] using hcol.symm
      exact hc u v huv (hu.trans hv.symm)
    · have hv : c v ≠ TileColor.red := by simpa [hu] using hcol.symm
      exact hzero (Finset.mem_univ (u, v)) ⟨huv, hu, hv⟩
  · rintro ⟨c₂, hc₂, hiff⟩
    have hzero : (Finset.univ.filter (fun p : V × V =>
        adj p.1 p.2 ∧ c p.1 ≠ TileColor.red ∧ c p.2 ≠ TileColor.red)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨u, v⟩ _ ⟨huv, hu, hv⟩
      have h1 : c₂ u = false := Bool.eq_false_iff.mpr (fun h => hu ((hiff u).mp h))
      have h2 : c₂ v = false := Bool.eq_false_iff.mpr (fun h => hv ((hiff v).mp h))
      exact hc₂ u v huv (h1.trans h2.symm)
    omega

private lemma tri_indRed_sum {V : Type*} (adj : V → V → Prop) (c : V → TileColor)
    (hc : IsProper3Coloring adj c) {a b d : V} (ht : IsTriangle adj a b d) :
    indRed c a + indRed c b + indRed c d = 1 := by
  have h1 := hc a b ht.1
  have h2 := hc b d ht.2.1
  have h3 := hc d a ht.2.2
  unfold indRed
  cases hca : c a <;> cases hcb : c b <;> cases hcd : c d <;> simp_all

private lemma c5_indRed_bounds {V : Type*} (adj : V → V → Prop) (c : V → TileColor)
    (hc : IsProper3Coloring adj c) {v₀ v₁ v₂ v₃ v₄ : V} (h5 : IsFiveCycle adj v₀ v₁ v₂ v₃ v₄) :
    1 ≤ indRed c v₀ + indRed c v₁ + indRed c v₂ + indRed c v₃ + indRed c v₄ ∧
    indRed c v₀ + indRed c v₁ + indRed c v₂ + indRed c v₃ + indRed c v₄ ≤ 2 := by
  have h01 := hc v₀ v₁ h5.1
  have h12 := hc v₁ v₂ h5.2.1
  have h23 := hc v₂ v₃ h5.2.2.1
  have h34 := hc v₃ v₄ h5.2.2.2.1
  have h40 := hc v₄ v₀ h5.2.2.2.2
  have hedge : ∀ u v, c u ≠ c v → indRed c u + indRed c v ≤ 1 := by
    intro u v hne; unfold indRed; split_ifs <;> simp_all
  have e01 := hedge v₀ v₁ h01
  have e12 := hedge v₁ v₂ h12
  have e23 := hedge v₂ v₃ h23
  have e34 := hedge v₃ v₄ h34
  have e40 := hedge v₄ v₀ h40
  refine ⟨?_, by omega⟩
  by_contra hlt
  have h0 : indRed c v₀ = 0 := by omega
  have h1 : indRed c v₁ = 0 := by omega
  have h2 : indRed c v₂ = 0 := by omega
  have h3 : indRed c v₃ = 0 := by omega
  have h4 : indRed c v₄ = 0 := by omega
  have hne : ∀ v, indRed c v = 0 → c v ≠ TileColor.red := by
    intro v hv hred; simp [indRed, hred] at hv
  have r0 := hne v₀ h0; have r1 := hne v₁ h1; have r2 := hne v₂ h2
  have r3 := hne v₃ h3; have r4 := hne v₄ h4
  cases hcv0 : c v₀ <;> cases hcv1 : c v₁ <;> cases hcv2 : c v₂ <;>
    cases hcv3 : c v₃ <;> cases hcv4 : c v₄ <;> simp_all

private lemma card_fin_filter_eq_list_filter {α : Type*} (l : List α) (p : α → Bool) :
    (Finset.univ.filter (fun i : Fin l.length => p (l.get i) = true)).card =
      (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.filter_cons]
    have hsplit : (Finset.univ.filter (fun i : Fin (t.length + 1) => p ((a :: t).get i) = true)).card =
        (if p a = true then 1 else 0) +
        (Finset.univ.filter (fun i : Fin t.length => p (t.get i) = true)).card := by
      let s0 := Finset.univ.filter (fun i : Fin (t.length + 1) => i = 0 ∧ p ((a :: t).get i) = true)
      let s1 := Finset.univ.filter (fun i : Fin (t.length + 1) => i ≠ 0 ∧ p ((a :: t).get i) = true)
      have hunion : Finset.univ.filter (fun i : Fin (t.length + 1) => p ((a :: t).get i) = true) = s0 ∪ s1 := by
        ext i; simp only [s0, s1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i = 0 <;> simp [hi]
      have hdisj : Disjoint s0 s1 := by
        rw [Finset.disjoint_left]
        intro i h1 h2; exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hs0 : s0.card = if p a = true then 1 else 0 := by
        by_cases hpa : p a = true
        · have : s0 = {0} := by
            ext i; simp only [s0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · exact fun h => h.1
            · rintro rfl; exact ⟨rfl, hpa⟩
          rw [this, Finset.card_singleton, if_pos hpa]
        · have : s0 = ∅ := by
            ext i; simp only [s0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and]
            rintro rfl; exact hpa
          rw [this, Finset.card_empty, if_neg hpa]
      have hs1 : s1.card = (Finset.univ.filter (fun i : Fin t.length => p (t.get i) = true)).card := by
        refine Finset.card_bij (fun i hi => i.pred (Finset.mem_filter.mp hi).2.1) ?_ ?_ ?_
        · intro i hi
          simp only [s1, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          rcases Fin.eq_succ_of_ne_zero hi.1 with ⟨j, rfl⟩
          simpa using hi.2
        · intro i1 hi1 i2 hi2 h
          have h1 := (Finset.mem_filter.mp hi1).2.1
          have h2 := (Finset.mem_filter.mp hi2).2.1
          rw [← Fin.succ_pred i1 h1, ← Fin.succ_pred i2 h2, h]
        · intro j hj
          refine ⟨j.succ, ?_, Fin.pred_succ j⟩
          simp only [s1, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ⟨Fin.succ_ne_zero j, hj⟩
      rw [hs0, hs1]
    rw [hsplit, ih]
    cases hpa : p a
    · simp
    · simp; omega

private lemma part1c {V : Type} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (h4 : Is4Regular adj)
    (tris : List (V × V × V))
    (htris : ∀ t ∈ tris, IsTriangle adj t.1 t.2.1 t.2.2)
    (hmult : ∀ u v, adj u v → (tris.filter (fun t => triHasEdge t u v)).length ≤ 2)
    (c : V → TileColor) (hc : IsProper3Coloring adj c) :
    8 * redCount c + tris.length ≤ 4 * Fintype.card V := by
  have hbal := four_reg_edge_balance adj h4 c hc
  have htot := redCount_add_nonRedCount c
  let E_NN := Finset.univ.filter (fun p : V × V =>
    adj p.1 p.2 ∧ c p.1 ≠ TileColor.red ∧ c p.2 ≠ TileColor.red)
  suffices hle : tris.length ≤ E_NN.card by
    change 4 * redCount c + E_NN.card = 4 * nonRedCount c at hbal
    have : 4 * redCount c + tris.length ≤ 4 * nonRedCount c := by omega
    omega
  let P : Fin tris.length → (V × V) → Prop :=
    fun i p => p ∈ E_NN ∧ triHasEdge (tris.get i) p.1 p.2 = true
  have hlower : 2 * tris.length ≤
      (((Finset.univ : Finset (Fin tris.length)) ×ˢ (Finset.univ : Finset (V × V))).filter
        (fun q => P q.1 q.2)).card := by
    have h := card_fiber_ge (Finset.univ : Finset (Fin tris.length)) P 2 (by
      intro i _
      have ht : tris.get i ∈ tris := List.get_mem tris i
      have hget : tris.get i = ((tris.get i).1, (tris.get i).2.1, (tris.get i).2.2) := rfl
      set a := (tris.get i).1
      set b := (tris.get i).2.1
      set d := (tris.get i).2.2
      rw [hget] at ht
      have htri := htris (a, b, d) ht
      have hsum := tri_indRed_sum adj c hc htri
      have hpair : ∃ x y : V, adj x y ∧ c x ≠ TileColor.red ∧ c y ≠ TileColor.red ∧
          triHasEdge (a, b, d) x y = true ∧ triHasEdge (a, b, d) y x = true := by
        unfold indRed at hsum
        by_cases ha : c a = TileColor.red
        · have hb : c b ≠ TileColor.red := fun h => by simp [ha, h] at hsum; omega
          have hd : c d ≠ TileColor.red := fun h => by simp [ha, h] at hsum
          exact ⟨b, d, htri.2.1, hb, hd, by simp [triHasEdge], by simp [triHasEdge]⟩
        · by_cases hb : c b = TileColor.red
          · have hd : c d ≠ TileColor.red := fun h => by simp [ha, hb, h] at hsum
            exact ⟨d, a, htri.2.2, hd, ha, by simp [triHasEdge], by simp [triHasEdge]⟩
          · exact ⟨a, b, htri.1, ha, hb, by simp [triHasEdge], by simp [triHasEdge]⟩
      rcases hpair with ⟨x, y, hxy, hx, hy, hte1, hte2⟩
      have hne : (x, y) ≠ (y, x) := by
        intro heq
        have hxy_eq : x = y := congrArg Prod.fst heq
        rw [hxy_eq] at hxy
        exact h4.1 y hxy
      have hsub : ({(x, y), (y, x)} : Finset (V × V)) ⊆ Finset.univ.filter (fun p => P i p) := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, hget, E_NN]
        rcases hp with rfl | rfl
        · exact ⟨⟨hxy, hx, hy⟩, hte1⟩
        · exact ⟨⟨h4.2.1 x y hxy, hy, hx⟩, hte2⟩
      calc 2 = ({(x, y), (y, x)} : Finset (V × V)).card := (Finset.card_pair hne).symm
        _ ≤ (Finset.univ.filter (fun p => P i p)).card := Finset.card_le_card hsub)
    simpa using h
  have hswap :
      (((Finset.univ : Finset (Fin tris.length)) ×ˢ (Finset.univ : Finset (V × V))).filter
        (fun q => P q.1 q.2)).card =
      ((E_NN ×ˢ (Finset.univ : Finset (Fin tris.length))).filter
        (fun q => triHasEdge (tris.get q.2) q.1.1 q.1.2 = true)).card := by
    refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
    · intro ⟨i, p⟩ hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_true, P] at hq ⊢
      exact ⟨hq.1, hq.2⟩
    · intro ⟨i1, p1⟩ _ ⟨i2, p2⟩ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro ⟨p, i⟩ hq
      refine ⟨(i, p), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_true, P] at hq ⊢
      exact ⟨hq.1, hq.2⟩
  have hupper :
      ((E_NN ×ˢ (Finset.univ : Finset (Fin tris.length))).filter
        (fun q => triHasEdge (tris.get q.2) q.1.1 q.1.2 = true)).card ≤ 2 * E_NN.card := by
    exact card_fiber_le E_NN (fun p i => triHasEdge (tris.get i) p.1 p.2 = true) 2 (by
      intro p hp
      rw [card_fin_filter_eq_list_filter tris (fun t => triHasEdge t p.1 p.2)]
      exact hmult p.1 p.2 (Finset.mem_filter.mp hp).2.1)
  omega

-- ============================================================================
-- Part 2: Penrose substitution / deflation Cassini law
-- ============================================================================

private lemma part2 (n : ℕ) :
    let p := penroseCounts n
    ((p.1 : ℤ) ^ 2 - (p.1 : ℤ) * (p.2 : ℤ) - (p.2 : ℤ) ^ 2 = 1) ∧
    0 < p.1 ∧ p.2 ≤ p.1 := by
  induction n with
  | zero => simp [penroseCounts]
  | succ k ih =>
    rcases ih with ⟨hcas, hpos, hle⟩
    dsimp only [penroseCounts]
    refine ⟨?_, by omega, by omega⟩
    push_cast
    grind

-- ============================================================================
-- Common helpers for Parts 3, 4, 5
-- ============================================================================

private lemma not_2colorable_of_triangle {V : Type*} (adj : V → V → Prop)
    {a b d : V} (ht : IsTriangle adj a b d) :
    ¬ ∃ c₂ : V → Bool, IsProper2Coloring adj c₂ := by
  rintro ⟨c₂, hc₂⟩
  have h1 := hc₂ a b ht.1
  have h2 := hc₂ b d ht.2.1
  have h3 := hc₂ d a ht.2.2
  cases hc1 : c₂ a <;> cases hc2 : c₂ b <;> cases hc3 : c₂ d <;> simp_all

private lemma edge_indRed_le {V : Type*} (adj : V → V → Prop) (c : V → TileColor)
    (hc : IsProper3Coloring adj c) {u v : V} (h : adj u v) :
    indRed c u + indRed c v ≤ 1 := by
  have hne := hc u v h
  unfold indRed
  split_ifs <;> simp_all

private lemma card_filter_list {α : Type*} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (p : α → Prop) [DecidablePred p] :
    (l.toFinset.filter p).card = (l.map (fun x => if p x then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∉ t.toFinset := by simpa using hnd.1
    rw [List.toFinset_cons, Finset.filter_insert]
    simp only [List.map_cons, List.sum_cons]
    by_cases hpa : p a
    · rw [if_pos hpa, if_pos hpa, Finset.card_insert_of_notMem (by simp [ha]), ih hnd.2]
      omega
    · rw [if_neg hpa, if_neg hpa, ih hnd.2]
      omega

private lemma redCount_fin5_prod {k : ℕ} (c : (Fin 5 × Fin k) → TileColor) :
    redCount c = ((List.finRange k).map (fun i =>
      indRed c (0, i) + indRed c (1, i) + indRed c (2, i) +
      indRed c (3, i) + indRed c (4, i))).sum := by
  let l : List (Fin 5 × Fin k) :=
    (List.finRange k).flatMap (fun i => [(0, i), (1, i), (2, i), (3, i), (4, i)])
  have hnd : l.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro i _; simp [List.nodup_cons]
    · exact (List.nodup_finRange k).imp (by
        intro i j hij p hp1 hp2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
        rcases hp1 with rfl | rfl | rfl | rfl | rfl <;>
          rcases hp2 with h | h | h | h | h <;> exact hij (congrArg Prod.snd h))
  have huniv : l.toFinset = (Finset.univ : Finset (Fin 5 × Fin k)) := by
    ext ⟨s, i⟩
    simp only [l, List.mem_toFinset, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false, Finset.mem_univ, iff_true]
    refine ⟨i, ?_⟩
    rcases s with ⟨v, hv⟩
    have hv5 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
    rcases hv5 with rfl | rfl | rfl | rfl | rfl <;> simp
  unfold redCount
  rw [← huniv, card_filter_list l hnd]
  have hsum : ∀ ls : List (Fin k),
      ((ls.flatMap (fun i => [(0, i), (1, i), (2, i), (3, i), (4, i)])).map
        (fun x => if c x = TileColor.red then 1 else 0)).sum =
      (ls.map (fun i => indRed c (0, i) + indRed c (1, i) + indRed c (2, i) +
        indRed c (3, i) + indRed c (4, i))).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons i rest ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, ih, indRed]
      omega
  exact hsum (List.finRange k)

-- ============================================================================
-- Part 3: Exact P3 Level-2 20-tile rhombic patch (max 8 red, ratio 2 : 3)
-- ============================================================================

private def p3L2Color : (Fin 5 × Fin 4) → TileColor
  | (0, 0) => .red   | (0, 1) => .green | (0, 2) => .blue  | (0, 3) => .green
  | (1, 0) => .green | (1, 1) => .red   | (1, 2) => .blue  | (1, 3) => .red
  | (2, 0) => .red   | (2, 1) => .green | (2, 2) => .blue  | (2, 3) => .red
  | (3, 0) => .green | (3, 1) => .blue  | (3, 2) => .red   | (3, 3) => .green
  | (4, 0) => .blue  | (4, 1) => .red   | (4, 2) => .green | (4, 3) => .red

private lemma part3 :
    (¬ ∃ c₂ : (Fin 5 × Fin 4) → Bool, IsProper2Coloring p3Level2Adj c₂) ∧
    (∃ c : (Fin 5 × Fin 4) → TileColor,
      IsProper3Coloring p3Level2Adj c ∧ redCount c = 8 ∧ nonRedCount c = 12) ∧
    (∀ c : (Fin 5 × Fin 4) → TileColor,
      IsProper3Coloring p3Level2Adj c →
        redCount c ≤ 8 ∧ 3 * redCount c ≤ 2 * nonRedCount c) := by
  refine ⟨?_, ?_, ?_⟩
  · exact not_2colorable_of_triangle p3Level2Adj (a := (0, 0)) (b := (0, 1)) (d := (0, 2))
      (by unfold IsTriangle p3Level2Adj rotAdj; decide)
  · refine ⟨p3L2Color, ?_, by decide, by decide⟩
    intro u v huv
    unfold p3Level2Adj rotAdj at huv
    revert u v huv
    decide
  · intro c hc
    have hK3 : ∀ s : Fin 5,
        indRed c (s, 0) + indRed c (s, 1) + indRed c (s, 2) = 1 := fun s =>
      tri_indRed_sum p3Level2Adj c hc (by revert s; unfold IsTriangle p3Level2Adj rotAdj; decide)
    have hC5 : ∀ s : Fin 5,
        indRed c (s, 0) + indRed c (s, 2) + indRed c (s, 3) +
        indRed c (s + 1, 1) + indRed c (s + 1, 0) ≤ 2 := fun s =>
      (c5_indRed_bounds p3Level2Adj c hc (by revert s; unfold IsFiveCycle p3Level2Adj rotAdj; decide)).2
    have hE23 : ∀ s : Fin 5, indRed c (s, 2) + indRed c (s, 3) ≤ 1 := fun s =>
      edge_indRed_le p3Level2Adj c hc (by revert s; unfold p3Level2Adj rotAdj; decide)
    have hE31 : ∀ s : Fin 5, indRed c (s, 3) + indRed c (s + 1, 1) ≤ 1 := fun s =>
      edge_indRed_le p3Level2Adj c hc (by revert s; unfold p3Level2Adj rotAdj; decide)
    have hrc : redCount c =
        (indRed c (0, 0) + indRed c (1, 0) + indRed c (2, 0) + indRed c (3, 0) + indRed c (4, 0)) +
        (indRed c (0, 1) + indRed c (1, 1) + indRed c (2, 1) + indRed c (3, 1) + indRed c (4, 1)) +
        (indRed c (0, 2) + indRed c (1, 2) + indRed c (2, 2) + indRed c (3, 2) + indRed c (4, 2)) +
        (indRed c (0, 3) + indRed c (1, 3) + indRed c (2, 3) + indRed c (3, 3) + indRed c (4, 3)) := by
      rw [redCount_fin5_prod]
      simp [List.finRange_succ]
      omega
    have htot : redCount c + nonRedCount c = 20 := by
      have := redCount_add_nonRedCount c
      simpa using this
    have k0 := hK3 0; have k1 := hK3 1; have k2 := hK3 2; have k3 := hK3 3; have k4 := hK3 4
    have c0 := hC5 0; have c1 := hC5 1; have c2 := hC5 2; have c3 := hC5 3; have c4 := hC5 4
    have a0 := hE23 0; have a1 := hE23 1; have a2 := hE23 2; have a3 := hE23 3; have a4 := hE23 4
    have b0 := hE31 0; have b1 := hE31 1; have b2 := hE31 2; have b3 := hE31 3; have b4 := hE31 4
    simp only [Fin.reduceAdd] at c0 c1 c2 c3 c4 b0 b1 b2 b3 b4
    omega

-- ============================================================================
-- Part 4: Exact P3 Level-3 60-tile rhombic patch (max 23 red, ratio 23 : 37)
-- ============================================================================

private def p3L3Row : Fin 5 → Fin 12 → TileColor
  | 0, 0 => .red   | 0, 1 => .green | 0, 2 => .red   | 0, 3 => .blue
  | 0, 4 => .red   | 0, 5 => .green | 0, 6 => .green | 0, 7 => .red
  | 0, 8 => .red   | 0, 9 => .green | 0, 10 => .blue | 0, 11 => .red
  | 1, 0 => .blue  | 1, 1 => .green | 1, 2 => .blue  | 1, 3 => .red
  | 1, 4 => .green | 1, 5 => .blue  | 1, 6 => .red   | 1, 7 => .blue
  | 1, 8 => .green | 1, 9 => .red   | 1, 10 => .red  | 1, 11 => .green
  | 2, 0 => .red   | 2, 1 => .green | 2, 2 => .blue  | 2, 3 => .red
  | 2, 4 => .green | 2, 5 => .blue  | 2, 6 => .blue  | 2, 7 => .blue
  | 2, 8 => .green | 2, 9 => .red   | 2, 10 => .red  | 2, 11 => .green
  | 3, 0 => .blue  | 3, 1 => .red   | 3, 2 => .red   | 3, 3 => .green
  | 3, 4 => .red   | 3, 5 => .blue  | 3, 6 => .green | 3, 7 => .red
  | 3, 8 => .red   | 3, 9 => .green | 3, 10 => .green | 3, 11 => .red
  | 4, 0 => .green | 4, 1 => .blue  | 4, 2 => .blue  | 4, 3 => .red
  | 4, 4 => .green | 4, 5 => .blue  | 4, 6 => .blue  | 4, 7 => .blue
  | 4, 8 => .green | 4, 9 => .red   | 4, 10 => .red  | 4, 11 => .green

private def p3L3Color : (Fin 5 × Fin 12) → TileColor := fun p => p3L3Row p.1 p.2

private lemma part4 :
    (¬ ∃ c₂ : (Fin 5 × Fin 12) → Bool, IsProper2Coloring p3Level3Adj c₂) ∧
    (∃ c : (Fin 5 × Fin 12) → TileColor,
      IsProper3Coloring p3Level3Adj c ∧ redCount c = 23 ∧ nonRedCount c = 37) ∧
    (∀ c : (Fin 5 × Fin 12) → TileColor,
      IsProper3Coloring p3Level3Adj c →
        redCount c ≤ 23 ∧ 37 * redCount c ≤ 23 * nonRedCount c) := by
  refine ⟨?_, ?_, ?_⟩
  · exact not_2colorable_of_triangle p3Level3Adj (a := (0, 0)) (b := (0, 1)) (d := (1, 0))
      (by unfold IsTriangle p3Level3Adj rotAdj; decide)
  · refine ⟨p3L3Color, ?_, by decide, by decide⟩
    intro u v huv
    have hcheck : ∀ e ∈
        ([ (0, 0, 1), (0, 1, 3), (0, 2, 3), (0, 3, 4), (0, 3, 5), (0, 4, 5), (0, 4, 6),
           (0, 5, 8), (0, 5, 10), (0, 6, 11), (0, 7, 9), (0, 8, 9), (0, 8, 10), (0, 10, 11),
           (1, 0, 0), (1, 1, 0), (1, 1, 2), (1, 4, 2), (1, 6, 2), (1, 6, 7), (1, 11, 7) ] :
          List (Fin 5 × Fin 12 × Fin 12)),
        ∀ s : Fin 5, p3L3Color (s, e.2.1) ≠ p3L3Color (s + e.1, e.2.2) := by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    unfold p3Level3Adj rotAdj at huv
    rw [List.any_eq_true] at huv
    rcases huv with ⟨e, he, hmatch⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨⟨hu2, hv1⟩, hv2⟩ | ⟨⟨hv2, hu1⟩, hu2⟩
    · have hu_eq : u = (u.1, e.2.1) := Prod.ext rfl hu2
      have hv_eq : v = (u.1 + e.1, e.2.2) := Prod.ext hv1 hv2
      rw [hu_eq, hv_eq]
      exact hcheck e he u.1
    · have hv_eq : v = (v.1, e.2.1) := Prod.ext rfl hv2
      have hu_eq : u = (v.1 + e.1, e.2.2) := Prod.ext hu1 hu2
      rw [hu_eq, hv_eq]
      exact Ne.symm (hcheck e he v.1)
  · intro c hc
    let S : Fin 12 → ℕ := fun i =>
      indRed c (0, i) + indRed c (1, i) + indRed c (2, i) + indRed c (3, i) + indRed c (4, i)
    have hC5 : ∀ s : Fin 5,
        indRed c (s, 1) + indRed c (s + 1, 0) + indRed c (s + 1, 1) +
        indRed c (s + 1, 3) + indRed c (s + 1, 2) ≤ 2 := fun s =>
      (c5_indRed_bounds p3Level3Adj c hc (by revert s; unfold IsFiveCycle p3Level3Adj rotAdj; decide)).2
    have hK3_0 : ∀ s : Fin 5,
        indRed c (s, 0) + indRed c (s, 1) + indRed c (s + 1, 0) = 1 := fun s =>
      tri_indRed_sum p3Level3Adj c hc (by revert s; unfold IsTriangle p3Level3Adj rotAdj; decide)
    have hK3_3 : ∀ s : Fin 5,
        indRed c (s, 3) + indRed c (s, 4) + indRed c (s, 5) = 1 := fun s =>
      tri_indRed_sum p3Level3Adj c hc (by revert s; unfold IsTriangle p3Level3Adj rotAdj; decide)
    have hK3_4 : ∀ s : Fin 5,
        indRed c (s, 4) + indRed c (s, 6) + indRed c (s + 1, 2) = 1 := fun s =>
      tri_indRed_sum p3Level3Adj c hc (by revert s; unfold IsTriangle p3Level3Adj rotAdj; decide)
    have hK3_5 : ∀ s : Fin 5,
        indRed c (s, 5) + indRed c (s, 8) + indRed c (s, 10) = 1 := fun s =>
      tri_indRed_sum p3Level3Adj c hc (by revert s; unfold IsTriangle p3Level3Adj rotAdj; decide)
    have hK3_6 : ∀ s : Fin 5,
        indRed c (s, 6) + indRed c (s, 11) + indRed c (s + 1, 7) = 1 := fun s =>
      tri_indRed_sum p3Level3Adj c hc (by revert s; unfold IsTriangle p3Level3Adj rotAdj; decide)
    have hE23 : ∀ s : Fin 5, indRed c (s, 2) + indRed c (s, 3) ≤ 1 := fun s =>
      edge_indRed_le p3Level3Adj c hc (by revert s; unfold p3Level3Adj rotAdj; decide)
    have hE79 : ∀ s : Fin 5, indRed c (s, 7) + indRed c (s, 9) ≤ 1 := fun s =>
      edge_indRed_le p3Level3Adj c hc (by revert s; unfold p3Level3Adj rotAdj; decide)
    have hE89 : ∀ s : Fin 5, indRed c (s, 8) + indRed c (s, 9) ≤ 1 := fun s =>
      edge_indRed_le p3Level3Adj c hc (by revert s; unfold p3Level3Adj rotAdj; decide)
    have hE1011 : ∀ s : Fin 5, indRed c (s, 10) + indRed c (s, 11) ≤ 1 := fun s =>
      edge_indRed_le p3Level3Adj c hc (by revert s; unfold p3Level3Adj rotAdj; decide)
    have hS_C5 : S 0 + 2 * S 1 + S 2 + S 3 ≤ 10 := by
      have h0 := hC5 0; have h1 := hC5 1; have h2 := hC5 2; have h3 := hC5 3; have h4 := hC5 4
      simp only [Fin.reduceAdd] at h0 h1 h2 h3 h4; dsimp only [S]; omega
    have hS_K3_0 : 2 * S 0 + S 1 = 5 := by
      have h0 := hK3_0 0; have h1 := hK3_0 1; have h2 := hK3_0 2; have h3 := hK3_0 3; have h4 := hK3_0 4
      simp only [Fin.reduceAdd] at h0 h1 h2 h3 h4; dsimp only [S]; omega
    have hS_K3_3 : S 3 + S 4 + S 5 = 5 := by
      have h0 := hK3_3 0; have h1 := hK3_3 1; have h2 := hK3_3 2; have h3 := hK3_3 3; have h4 := hK3_3 4
      dsimp only [S]; omega
    have hS_K3_4 : S 4 + S 6 + S 2 = 5 := by
      have h0 := hK3_4 0; have h1 := hK3_4 1; have h2 := hK3_4 2; have h3 := hK3_4 3; have h4 := hK3_4 4
      simp only [Fin.reduceAdd] at h0 h1 h2 h3 h4; dsimp only [S]; omega
    have hS_K3_5 : S 5 + S 8 + S 10 = 5 := by
      have h0 := hK3_5 0; have h1 := hK3_5 1; have h2 := hK3_5 2; have h3 := hK3_5 3; have h4 := hK3_5 4
      dsimp only [S]; omega
    have hS_K3_6 : S 6 + S 11 + S 7 = 5 := by
      have h0 := hK3_6 0; have h1 := hK3_6 1; have h2 := hK3_6 2; have h3 := hK3_6 3; have h4 := hK3_6 4
      simp only [Fin.reduceAdd] at h0 h1 h2 h3 h4; dsimp only [S]; omega
    have hS_E23 : S 2 + S 3 ≤ 5 := by
      have := hE23 0; have := hE23 1; have := hE23 2; have := hE23 3; have := hE23 4
      dsimp only [S]; omega
    have hS_E79 : S 7 + S 9 ≤ 5 := by
      have := hE79 0; have := hE79 1; have := hE79 2; have := hE79 3; have := hE79 4
      dsimp only [S]; omega
    have hS_E89 : S 8 + S 9 ≤ 5 := by
      have := hE89 0; have := hE89 1; have := hE89 2; have := hE89 3; have := hE89 4
      dsimp only [S]; omega
    have hS_E1011 : S 10 + S 11 ≤ 5 := by
      have := hE1011 0; have := hE1011 1; have := hE1011 2; have := hE1011 3; have := hE1011 4
      dsimp only [S]; omega
    have hrc : redCount c =
        S 0 + S 1 + S 2 + S 3 + S 4 + S 5 + S 6 + S 7 + S 8 + S 9 + S 10 + S 11 := by
      rw [redCount_fin5_prod]
      simp [S, List.finRange_succ]
      omega
    have htot : redCount c + nonRedCount c = 60 := by
      have := redCount_add_nonRedCount c
      simpa using this
    omega

-- ============================================================================
-- Part 5: Exact P2 Kite-and-Dart 10-tile Sun-Ace patch (max 4 red vs IS 5)
-- ============================================================================

private def p2Color : (Fin 5 × Fin 2) → TileColor
  | (0, 0) => .red   | (0, 1) => .blue
  | (1, 0) => .green | (1, 1) => .red
  | (2, 0) => .blue  | (2, 1) => .red
  | (3, 0) => .green | (3, 1) => .red
  | (4, 0) => .blue  | (4, 1) => .green

private lemma part5 :
    (¬ ∃ c₂ : (Fin 5 × Fin 2) → Bool, IsProper2Coloring p2SunAceAdj c₂) ∧
    (∃ S : Finset (Fin 5 × Fin 2), IsIndependentSet p2SunAceAdj S ∧ S.card = 5) ∧
    (∃ c : (Fin 5 × Fin 2) → TileColor,
      IsProper3Coloring p2SunAceAdj c ∧ redCount c = 4 ∧ nonRedCount c = 6) ∧
    (∀ c : (Fin 5 × Fin 2) → TileColor,
      IsProper3Coloring p2SunAceAdj c →
        redCount c ≤ 4 ∧ 3 * redCount c ≤ 2 * nonRedCount c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact not_2colorable_of_triangle p2SunAceAdj (a := (0, 0)) (b := (0, 1)) (d := (1, 0))
      (by unfold IsTriangle p2SunAceAdj rotAdj; decide)
  · refine ⟨Finset.univ.filter (fun p : Fin 5 × Fin 2 => p.2 = 1), ?_, by decide⟩
    intro u hu v hv
    unfold p2SunAceAdj rotAdj
    revert u hu v hv
    decide
  · refine ⟨p2Color, ?_, by decide, by decide⟩
    intro u v huv
    unfold p2SunAceAdj rotAdj at huv
    revert u v huv
    decide
  · intro c hc
    have hK3 : ∀ s : Fin 5,
        indRed c (s, 0) + indRed c (s + 1, 0) + indRed c (s, 1) = 1 := fun s =>
      tri_indRed_sum p2SunAceAdj c hc (by revert s; unfold IsTriangle p2SunAceAdj rotAdj; decide)
    have hC5 : 1 ≤ indRed c (0, 0) + indRed c (1, 0) + indRed c (2, 0) +
        indRed c (3, 0) + indRed c (4, 0) :=
      (c5_indRed_bounds p2SunAceAdj c hc (by unfold IsFiveCycle p2SunAceAdj rotAdj; decide)).1
    have hrc : redCount c =
        (indRed c (0, 0) + indRed c (1, 0) + indRed c (2, 0) + indRed c (3, 0) + indRed c (4, 0)) +
        (indRed c (0, 1) + indRed c (1, 1) + indRed c (2, 1) + indRed c (3, 1) + indRed c (4, 1)) := by
      rw [redCount_fin5_prod]
      simp [List.finRange_succ]
    have htot : redCount c + nonRedCount c = 10 := by
      have := redCount_add_nonRedCount c
      simpa using this
    have k0 := hK3 0; have k1 := hK3 1; have k2 := hK3 2; have k3 := hK3 3; have k4 := hK3 4
    simp only [Fin.reduceAdd] at k0 k1 k2 k3 k4
    omega

-- ============================================================================
-- Main theorem
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_332562.main := by
  refine ⟨⟨?_, ?_, ?_⟩, part2, part3, part4, part5⟩
  · intro V _ _ adj _ h4 c hc
    exact part1a adj h4 c hc
  · intro V adj c hc
    exact ⟨fun a b d ht => tri_indRed_sum adj c hc ht,
      fun v₀ v₁ v₂ v₃ v₄ h5 => c5_indRed_bounds adj c hc h5⟩
  · intro V _ _ adj _ h4 tris htris hmult c hc
    exact part1c adj h4 tris htris hmult c hc
