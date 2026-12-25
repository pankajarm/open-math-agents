import OMAStatements.S_e_dyn_mincut
import Mathlib
namespace OMA_H_O
open OMA.S_e_dyn_mincut Finset

variable {n : ℕ}

lemma csum (G : SimpleDynGraph n) (S : Finset (Fin n)) :
    cutSize G S = ∑ a, ∑ b, if a ∈ S ∧ b ∉ S ∧ G.adj a b = true then 1 else 0 := by
  classical
  unfold cutSize cutEdges
  rw [Finset.card_filter, Fintype.sum_prod_type]

lemma ccompl (G : SimpleDynGraph n) (S : Finset (Fin n)) :
    cutSize G (univ \ S) = cutSize G S := by
  classical
  rw [csum, csum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [G.symm b a]
  refine if_congr ?_ rfl rfl
  simp only [mem_sdiff, mem_univ, true_and, not_not]
  tauto

lemma csub (G : SimpleDynGraph n) (S T : Finset (Fin n)) :
    cutSize G (S ∪ T) + cutSize G (S ∩ T) ≤ cutSize G S + cutSize G T := by
  classical
  simp only [csum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  by_cases h1 : a ∈ S <;> by_cases h2 : a ∈ T <;> by_cases h3 : b ∈ S <;> by_cases h4 : b ∈ T <;>
    by_cases h5 : G.adj a b = true <;> simp [h1, h2, h3, h4, h5]

lemma cposi (G : SimpleDynGraph n) (S T : Finset (Fin n)) :
    cutSize G (S \ T) + cutSize G (T \ S) ≤ cutSize G S + cutSize G T := by
  classical
  have h := csub G S (univ \ T)
  have e1 : S ∩ (univ \ T) = S \ T := by ext; simp
  have e2 : S ∪ (univ \ T) = univ \ (T \ S) := by ext; simp; tauto
  rw [e1, e2, ccompl, ccompl] at h
  omega

lemma gle (G : SimpleDynGraph n) (S : Finset (Fin n)) (hS : IsProperCut S) :
    globalMinCut G ≤ cutSize G S := by
  have hm : S ∈ properCuts n := by
    simp only [properCuts, mem_filter, mem_univ, true_and]; exact hS
  unfold globalMinCut
  rw [dif_pos ⟨S, hm⟩]
  exact Finset.inf'_le _ hm

lemma sing (hn : 2 ≤ n) (v : Fin n) : IsProperCut ({v} : Finset (Fin n)) :=
  ⟨⟨v, by simp⟩, by simp; omega⟩

lemma gex (hn : 2 ≤ n) (G : SimpleDynGraph n) :
    ∃ S : Finset (Fin n), IsProperCut S ∧ cutSize G S = globalMinCut G := by
  have hne : (properCuts n).Nonempty :=
    ⟨{⟨0, by omega⟩}, by
      simp only [properCuts, mem_filter, mem_univ, true_and]; exact sing hn _⟩
  obtain ⟨S, hS, he⟩ := Finset.exists_mem_eq_inf' hne (cutSize G)
  refine ⟨S, by simp only [properCuts, mem_filter, mem_univ, true_and] at hS; exact hS, ?_⟩
  unfold globalMinCut
  rw [dif_pos hne]
  exact he.symm

lemma gdeg (hn : 2 ≤ n) (G : SimpleDynGraph n) (v : Fin n) : globalMinCut G ≤ deg G v := by
  classical
  refine (gle G {v} (sing hn v)).trans (le_of_eq ?_)
  rw [csum, deg, Finset.card_filter]
  rw [Finset.sum_eq_single v]
  · refine Finset.sum_congr rfl fun b _ => if_congr ?_ rfl rfl
    simp only [mem_singleton, true_and]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rintro rfl
    simp [G.irrefl] at h
  · intro b _ hb
    simp [hb]
  · simp

lemma hand (G : SimpleDynGraph n) : ∑ v, deg G v = 2 * edgeCount G := by
  classical
  have e : edgeCount G = ∑ a, ∑ b, if a < b ∧ G.adj a b = true then 1 else 0 := by
    unfold edgeCount
    rw [Finset.card_filter, Fintype.sum_prod_type]
  have e' : edgeCount G = ∑ a, ∑ b, if b < a ∧ G.adj b a = true then 1 else 0 := by
    rw [e, Finset.sum_comm]
  rw [two_mul]
  nth_rewrite 1 [e]
  rw [e']
  simp only [← Finset.sum_add_distrib, deg, Finset.card_filter]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [G.symm b a]
  rcases lt_trichotomy a b with h | h | h
  · simp [h, h.not_gt]
  · subst h; simp [G.irrefl]
  · simp [h, h.not_gt]

lemma karger (hn : 2 ≤ n) (G : SimpleDynGraph n) : n * globalMinCut G ≤ 2 * edgeCount G := by
  rw [← hand]
  have := Finset.card_nsmul_le_sum univ (deg G) (globalMinCut G) (fun v _ => gdeg hn G v)
  simpa using this

lemma gzero (hn : 2 ≤ n) (G : SimpleDynGraph n) : globalMinCut G = 0 ↔ ¬ GraphConnected G := by
  classical
  constructor
  · intro h hc
    obtain ⟨S, hS, he⟩ := gex hn G
    rw [h] at he
    obtain ⟨x, hx⟩ := hS.1
    have hy : ∃ y, y ∉ S := by
      by_contra hcon
      push_neg at hcon
      have h1 : S = univ := by ext z; simp [hcon z]
      have h2 := hS.2
      rw [h1] at h2
      simp at h2
    obtain ⟨y, hy⟩ := hy
    have he' : cutEdges G S = ∅ := Finset.card_eq_zero.mp he
    have key : ∀ z, Connected G x z → z ∈ S := by
      intro z hz
      induction hz with
      | refl => exact hx
      | @tail b c _ hbc ih =>
        by_contra hcs
        have : (b, c) ∈ cutEdges G S := by
          simp only [cutEdges, mem_filter, mem_univ, true_and]
          exact ⟨ih, hcs, hbc⟩
        rw [he'] at this
        simp at this
    exact hy (key y (hc x y))
  · intro h
    unfold GraphConnected at h
    push_neg at h
    obtain ⟨x, y, hxy⟩ := h
    have hS : IsProperCut (univ.filter fun z => Connected G x z) := by
      refine ⟨⟨x, by simp only [mem_filter, mem_univ, true_and]; exact Relation.ReflTransGen.refl⟩, ?_⟩
      have : (univ.filter fun z => Connected G x z).card < (univ : Finset (Fin n)).card := by
        refine Finset.card_lt_card ⟨Finset.subset_univ _, fun hc => hxy ?_⟩
        have := hc (mem_univ y)
        simpa only [mem_filter, mem_univ, true_and] using this
      simpa using this
    have h1 := gle G _ hS
    have h2 : cutSize G (univ.filter fun z => Connected G x z) = 0 := by
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
      rintro ⟨a, b⟩ _ ⟨ha, hb, hab⟩
      simp only [mem_filter, mem_univ, true_and] at ha hb
      exact hb (Relation.ReflTransGen.tail ha hab)
    omega

lemma insadj (G : SimpleDynGraph n) (u v a b : Fin n) : (G.insertEdge u v).adj a b = true ↔
    a ≠ b ∧ (G.adj a b = true ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
  by_cases h : a = b
  · simp [SimpleDynGraph.insertEdge, h]
  · simp [SimpleDynGraph.insertEdge, h, or_assoc]

lemma deladj (G : SimpleDynGraph n) (u v a b : Fin n) : (G.deleteEdge u v).adj a b = true ↔
    G.adj a b = true ∧ ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
  simp only [SimpleDynGraph.deleteEdge, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  tauto

lemma memc (G : SimpleDynGraph n) (S : Finset (Fin n)) (a b : Fin n) :
    (a, b) ∈ cutEdges G S ↔ a ∈ S ∧ b ∉ S ∧ G.adj a b = true := by
  simp [cutEdges]

/-- adding one pair -/
lemma one (G H : SimpleDynGraph n) (S : Finset (Fin n)) (u v : Fin n) (hu : u ∈ S) (hv : v ∉ S)
    (hG : G.adj u v = false)
    (h : ∀ a b, H.adj a b = true ↔ (G.adj a b = true ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u))) :
    cutSize H S = cutSize G S + 1 := by
  classical
  have : cutEdges H S = insert (u, v) (cutEdges G S) := by
    ext ⟨a, b⟩
    rw [Finset.mem_insert, memc, memc, h, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3 | h3 | ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨h1, h2, h3⟩
      · exact Or.inl h3
      · exact absurd h1 hv
    · rintro (⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨hu, hv, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨h1, h2, Or.inl h3⟩
  unfold cutSize
  rw [this, Finset.card_insert_of_notMem]
  rw [memc, hG]
  simp

lemma one' (G H : SimpleDynGraph n) (S : Finset (Fin n)) (u v : Fin n) (hc : Crosses S u v)
    (hG : G.adj u v = false)
    (h : ∀ a b, H.adj a b = true ↔ (G.adj a b = true ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u))) :
    cutSize H S = cutSize G S + 1 := by
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact one G H S u v h1 h2 hG h
  · refine one G H S v u h1 h2 (by rw [G.symm]; exact hG) fun a b => ?_
    rw [h]; tauto

lemma insC (G : SimpleDynGraph n) (S : Finset (Fin n)) (u v : Fin n) :
    (G.adj u v = false ∧ Crosses S u v ∧ cutSize (G.insertEdge u v) S = cutSize G S + 1) ∨
    (¬ (G.adj u v = false ∧ Crosses S u v) ∧ cutSize (G.insertEdge u v) S = cutSize G S) := by
  by_cases h : G.adj u v = false ∧ Crosses S u v
  · refine Or.inl ⟨h.1, h.2, one' G _ S u v h.2 h.1 fun a b => ?_⟩
    rw [insadj]
    refine ⟨fun h => h.2, fun h' => ⟨?_, h'⟩⟩
    rintro rfl
    have hc := h.2
    rcases h' with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [G.irrefl] at h'
    · unfold Crosses at hc; tauto
    · unfold Crosses at hc; tauto
  · refine Or.inr ⟨h, ?_⟩
    unfold cutSize
    congr 1
    ext ⟨a, b⟩
    rw [memc, memc, insadj]
    constructor
    · rintro ⟨h1, h2, _, h3 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨h1, h2, h3⟩
      · refine ⟨h1, h2, ?_⟩
        by_contra hx
        exact h ⟨by simpa using hx, Or.inl ⟨h1, h2⟩⟩
      · refine ⟨h1, h2, ?_⟩
        by_contra hx
        exact h ⟨by rw [G.symm]; simpa using hx, Or.inr ⟨h1, h2⟩⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun hab => h2 (hab ▸ h1), Or.inl h3⟩

lemma delC (G : SimpleDynGraph n) (S : Finset (Fin n)) (u v : Fin n) :
    (G.adj u v = true ∧ Crosses S u v ∧ cutSize G S = cutSize (G.deleteEdge u v) S + 1) ∨
    (¬ (G.adj u v = true ∧ Crosses S u v) ∧ cutSize G S = cutSize (G.deleteEdge u v) S) := by
  by_cases h : G.adj u v = true ∧ Crosses S u v
  · refine Or.inl ⟨h.1, h.2, one' _ G S u v h.2 ?_ fun a b => ?_⟩
    · rw [← Bool.not_eq_true, deladj]
      tauto
    · rw [deladj]
      constructor
      · intro h1
        by_cases h2 : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
        · exact Or.inr h2
        · exact Or.inl ⟨h1, h2⟩
      · rintro (h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact h1.1
        · exact h.1
        · rw [G.symm]; exact h.1
  · refine Or.inr ⟨h, ?_⟩
    unfold cutSize
    congr 1
    ext ⟨a, b⟩
    rw [memc, memc, deladj]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, h3, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h ⟨h3, Or.inl ⟨h1, h2⟩⟩
      · exact h ⟨by rw [G.symm]; exact h3, Or.inr ⟨h1, h2⟩⟩
    · rintro ⟨h1, h2, h3, _⟩
      exact ⟨h1, h2, h3⟩

structure Inv (D : DynMinCutDSU n) (G : SimpleDynGraph n) (r : Fin n → Fin n) (h : Fin n → ℕ) :
    Prop where
  p0 : ∀ x, h x = 0 → D.parent x = x
  p1 : ∀ x, h x ≠ 0 → D.parent x ≠ x ∧ r (D.parent x) = r x ∧ h x = h (D.parent x) + 1
  rr : ∀ x, r (r x) = r x
  h0 : ∀ x, h x = 0 ↔ r x = x
  pw : ∀ x, 2 ^ h x ≤ D.sz (r x)
  sz : ∀ y, r y = y → D.sz y = (univ.filter fun x => r x = y).card
  cm : D.comps = (univ.filter fun x => r x = x).card
  cn : ∀ x y, r x = r y ↔ Connected G x y

lemma csymm (G : SimpleDynGraph n) {x y : Fin n} (h : Connected G x y) : Connected G y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (by rw [G.symm]; exact hbc) ih

lemma cmono (G : SimpleDynGraph n) (u v : Fin n) {x y : Fin n} (h : Connected G x y) :
    Connected (G.insertEdge u v) x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b _ hab ih =>
  refine Relation.ReflTransGen.tail ih ?_
  show (G.insertEdge u v).adj a b = true
  rw [insadj]
  refine ⟨?_, Or.inl hab⟩
  rintro rfl
  simp [G.irrefl] at hab

lemma cuv (G : SimpleDynGraph n) (u v : Fin n) : Connected (G.insertEdge u v) u v := by
  by_cases h : u = v
  · subst h; exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ((insadj G u v u v).mpr ⟨h, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)

lemma cinv (G : SimpleDynGraph n) (u v : Fin n) (r : Fin n → Fin n)
    (h : ∀ a b, G.adj a b = true → r a = r b) (huv : r u = r v) {x y : Fin n}
    (hc : Connected (G.insertEdge u v) x y) : r x = r y := by
  induction hc with
  | refl => rfl
  | @tail b c _ hbc ih =>
    rw [insadj] at hbc
    rcases hbc.2 with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ih.trans (h _ _ h1)
    · exact ih.trans huv
    · exact ih.trans huv.symm

lemma findE {D : DynMinCutDSU n} {G r h} (I : Inv D G r h) : ∀ (k : ℕ) (x : Fin n), h x ≤ k →
    findRootFuel D.parent k x = (r x, h x) := by
  intro k
  induction k with
  | zero =>
    intro x hx
    have h0 : h x = 0 := by omega
    simp [findRootFuel, h0, (I.h0 x).mp h0]
  | succ k ih =>
    intro x hx
    by_cases h0 : h x = 0
    · simp [findRootFuel, I.p0 x h0, h0, (I.h0 x).mp h0]
    · obtain ⟨a, b, c⟩ := I.p1 x h0
      simp only [findRootFuel, a, if_false]
      rw [ih _ (by omega), b, ← c]

lemma hlog {D : DynMinCutDSU n} {G r h} (I : Inv D G r h) (x : Fin n) : 2 ^ h x ≤ n := by
  refine (I.pw x).trans ?_
  rw [I.sz _ (I.rr x)]
  simpa using Finset.card_filter_le (univ : Finset (Fin n)) (fun y => r y = r x)

lemma union {D : DynMinCutDSU n} {G : SimpleDynGraph n} {r h} (I : Inv D G r h) (u v a b : Fin n)
    (hab : (r u = a ∧ r v = b) ∨ (r u = b ∧ r v = a)) (hne : a ≠ b)
    (hs : D.sz a ≤ D.sz b) :
    Inv { parent := fun x => if x = a then b else D.parent x
          sz := fun x => if x = b then D.sz b + D.sz a else D.sz x
          comps := D.comps - 1 } (G.insertEdge u v)
      (fun x => if r x = a then b else r x) (fun x => if r x = a then h x + 1 else h x) := by
  classical
  have ra : r a = a := by rcases hab with ⟨h1, _⟩ | ⟨_, h1⟩ <;> rw [← h1, I.rr]
  have rb : r b = b := by rcases hab with ⟨_, h1⟩ | ⟨h1, _⟩ <;> rw [← h1, I.rr]
  have ha0 := (I.h0 a).mpr ra
  have hb0 := (I.h0 b).mpr rb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    try dsimp only at hx ⊢
    split_ifs at hx with h1
    have : x ≠ a := fun e => h1 (e ▸ ra)
    rw [if_neg this]
    exact I.p0 x hx
  · intro x hx
    try dsimp only at hx ⊢
    by_cases hxa : x = a
    · subst hxa
      simp [ra, rb, hne.symm, ha0, hb0]
    · by_cases h1 : r x = a
      · have h2 : h x ≠ 0 := fun e => hxa (((I.h0 x).mp e).symm.trans h1)
        obtain ⟨q1, q2, q3⟩ := I.p1 x h2
        simp only [hxa, if_false, q2, h1, if_true]
        exact ⟨q1, trivial, by omega⟩
      · simp only [h1, if_false] at hx
        obtain ⟨q1, q2, q3⟩ := I.p1 x hx
        simp only [hxa, if_false, q2, h1]
        exact ⟨q1, trivial, q3⟩
  · intro x
    try dsimp only
    by_cases h1 : r x = a
    · simp [h1, rb, hne.symm]
    · simp [h1, I.rr]
  · intro x
    try dsimp only
    by_cases h1 : r x = a
    · simp only [h1, if_true]
      refine ⟨fun e => by omega, fun e => ?_⟩
      subst e
      exact absurd (h1.symm.trans rb) hne
    · simp only [h1, if_false]
      exact I.h0 x
  · intro x
    try dsimp only
    have := I.pw x
    by_cases h1 : r x = a
    · rw [h1] at this
      simp only [h1, if_true, pow_succ]
      omega
    · simp only [h1, if_false]
      split_ifs with h2
      · rw [h2] at this; omega
      · exact this
  · intro y hy
    try dsimp only at hy ⊢
    by_cases hyb : y = b
    · subst hyb
      rw [if_pos rfl, I.sz _ rb, I.sz _ ra, ← Finset.card_union_of_disjoint]
      · congr 1
        ext x
        simp only [mem_union, mem_filter, mem_univ, true_and]
        by_cases h1 : r x = a <;> simp [h1]
      · rw [Finset.disjoint_filter]
        intro x _ h1 h2
        exact hne (h2.symm.trans h1)
    · have hya : r y ≠ a := by
        intro h1
        rw [if_pos h1] at hy
        exact hyb hy.symm
      rw [if_neg hya] at hy
      rw [if_neg hyb, I.sz y hy]
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and]
      by_cases h1 : r x = a
      · simp only [h1, if_true]
        exact ⟨fun e => absurd (by rw [← e, ra]) hya, fun e => absurd e.symm hyb⟩
      · simp only [h1, if_false]
  · show D.comps - 1 = _
    rw [I.cm, ← Finset.card_erase_of_mem (a := a) (by simp [ra])]
    congr 1
    ext x
    simp only [mem_erase, mem_filter, mem_univ, true_and]
    by_cases h1 : r x = a
    · simp only [h1, if_true]
      constructor
      · rintro ⟨e, e'⟩; exact absurd e'.symm e
      · rintro rfl; exact absurd (h1.symm.trans rb) hne
    · simp only [h1, if_false]
      exact ⟨fun e => e.2, fun e => ⟨fun e' => h1 (e' ▸ ra), e⟩⟩
  · intro x y
    have c1 : ∀ x y, r x = r y → Connected (G.insertEdge u v) x y :=
      fun x y e => cmono G u v ((I.cn x y).mp e)
    have c2 : ∀ x y, r x = a → r y = b → Connected (G.insertEdge u v) x y := by
      intro x y hx hy
      rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ((c1 x u (hx.trans h1.symm)).trans (cuv G u v)).trans (c1 v y (h2.trans hy.symm))
      · exact ((c1 x v (hx.trans h2.symm)).trans (csymm _ (cuv G u v))).trans
          (c1 u y (h1.trans hy.symm))
    constructor
    · try dsimp only
      intro e
      split_ifs at e with h1 h2 h2
      · exact c1 x y (h1.trans h2.symm)
      · exact c2 x y h1 e.symm
      · exact csymm _ (c2 y x h2 e)
      · exact c1 x y e
    · refine cinv G u v (fun x => if r x = a then b else r x) ?_ ?_
      · intro p q hpq
        have := (I.cn p q).mpr (Relation.ReflTransGen.single hpq)
        simp only [this]
      · rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hne.symm]

lemma step (hn : 2 ≤ n) {D : DynMinCutDSU n} {G : SimpleDynGraph n} (I : ∃ r h, Inv D G r h)
    (u v : Fin n) : (∃ r h, Inv (D.insertEdge u v).1 (G.insertEdge u v) r h) ∧
      (D.insertEdge u v).2 ≤ 2 * Nat.log 2 n + 1 := by
  obtain ⟨r, h, I⟩ := I
  have hl : ∀ x, h x ≤ Nat.log 2 n := fun x => Nat.le_log_of_pow_le (by norm_num) (hlog I x)
  have hf : ∀ x, D.find x = (r x, h x) := fun x =>
    findE I n x ((Nat.lt_two_pow_self).le.trans (hlog I x))
  have hu := hl u
  have hv := hl v
  unfold DynMinCutDSU.insertEdge
  simp only [hf]
  split_ifs with h1 h2
  · refine ⟨⟨r, h, I.p0, I.p1, I.rr, I.h0, I.pw, I.sz, I.cm, fun x y => ⟨fun e => cmono G u v ((I.cn x y).mp e), ?_⟩⟩, by dsimp only; omega⟩
    exact cinv G u v r (fun a b hab => (I.cn a b).mpr (Relation.ReflTransGen.single hab)) h1
  · exact ⟨⟨_, _, union I u v (r u) (r v) (Or.inl ⟨rfl, rfl⟩) h1 h2⟩, by dsimp only; omega⟩
  · exact ⟨⟨_, _, union I u v (r v) (r u) (Or.inr ⟨rfl, rfl⟩) (Ne.symm h1) (by omega)⟩,
      by dsimp only; omega⟩

lemma run (hn : 2 ≤ n) : ∀ (l : List (Fin n × Fin n)) (D : DynMinCutDSU n) (G : SimpleDynGraph n),
    (∃ r h, Inv D G r h) → (∃ r h, Inv (runInserts D l).1 (applyInserts G l) r h) ∧
      (runInserts D l).2 ≤ 2 * Nat.log 2 n + 1 := by
  intro l
  induction l with
  | nil => exact fun D G I => ⟨I, Nat.zero_le _⟩
  | cons e l ih =>
    obtain ⟨u, v⟩ := e
    intro D G I
    obtain ⟨h1, h2⟩ := step hn I u v
    obtain ⟨h3, h4⟩ := ih _ _ h1
    exact ⟨h3, max_le h2 h4⟩

lemma init : ∃ r h, Inv (DynMinCutDSU.init n) (SimpleDynGraph.empty n) r h := by
  refine ⟨id, fun _ => 0, by simp [DynMinCutDSU.init], by simp, by simp, by simp,
    by simp [DynMinCutDSU.init], ?_, by simp [DynMinCutDSU.init], ?_⟩
  · intro y _
    simp [DynMinCutDSU.init, Finset.filter_eq']
  · intro x y
    constructor
    · rintro h
      have h' : x = y := h
      subst h'
      exact Relation.ReflTransGen.refl
    · intro h
      induction h with
      | refl => rfl
      | tail _ hbc _ => simp [SimpleDynGraph.empty] at hbc

lemma comps1 (hn : 2 ≤ n) {D : DynMinCutDSU n} {G : SimpleDynGraph n} (I : ∃ r h, Inv D G r h) :
    D.comps = 1 ↔ GraphConnected G := by
  obtain ⟨r, h, I⟩ := I
  rw [I.cm, Finset.card_eq_one]
  constructor
  · rintro ⟨z, hz⟩ x y
    have : ∀ x, r x = z := by
      intro x
      have hm : r x ∈ univ.filter (fun x => r x = x) := by simp [I.rr]
      rw [hz] at hm
      simpa using hm
    exact (I.cn x y).mp ((this x).trans (this y).symm)
  · intro hc
    refine ⟨r ⟨0, by omega⟩, ?_⟩
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    have := (I.cn x ⟨0, by omega⟩).mpr (hc _ _)
    constructor
    · intro e; exact e.symm.trans this
    · rintro e; exact this.trans e.symm

end OMA_H_O
open OMA_H_O OMA.S_e_dyn_mincut in
theorem OMA.solution : type_of% @OMA.S_e_dyn_mincut.main := by
  refine ⟨fun n G S T => ⟨ccompl G S, csub G S T, cposi G S T⟩,
    fun n hn G => ⟨gdeg hn G, karger hn G, gzero hn G⟩, ?_, ?_⟩
  · intro n hn G u v
    obtain ⟨S, hS, hSe⟩ := gex hn G
    obtain ⟨T, hT, hTe⟩ := gex hn (G.insertEdge u v)
    obtain ⟨U, hU, hUe⟩ := gex hn (G.deleteEdge u v)
    have a1 := gle G T hT
    have a2 := gle (G.insertEdge u v) S hS
    have a3 := gle G U hU
    have a4 := gle (G.deleteEdge u v) S hS
    have b1 := insC G T u v
    have b2 := insC G S u v
    have b3 := delC G U u v
    have b4 := delC G S u v
    have i1 : globalMinCut G ≤ globalMinCut (G.insertEdge u v) := by omega
    have i2 : globalMinCut (G.insertEdge u v) ≤ globalMinCut G + 1 := by omega
    have i3 : globalMinCut (G.deleteEdge u v) ≤ globalMinCut G := by omega
    have i4 : globalMinCut G ≤ globalMinCut (G.deleteEdge u v) + 1 := by omega
    refine ⟨i1, i2, ⟨?_, ?_⟩, i3, i4, ⟨?_, ?_⟩⟩
    · intro e
      have key : ∀ S, IsProperCut S → cutSize G S = globalMinCut G →
          G.adj u v = false ∧ Crosses S u v := by
        intro S hS hSe
        have a2 := gle (G.insertEdge u v) S hS
        rcases insC G S u v with ⟨h1, h2, _⟩ | ⟨_, h2⟩
        · exact ⟨h1, h2⟩
        · omega
      exact ⟨(key S hS hSe).1, fun S hS hSe => (key S hS hSe).2⟩
    · rintro ⟨h1, h2⟩
      by_cases h3 : cutSize G T = globalMinCut G
      · have h4 := h2 T hT h3
        rcases b1 with ⟨_, _, h5⟩ | ⟨h5, _⟩
        · omega
        · exact absurd ⟨h1, h4⟩ h5
      · omega
    · intro e
      rcases b3 with ⟨h1, h2, h3⟩ | ⟨_, h3⟩
      · exact ⟨h1, U, hU, by omega, h2⟩
      · omega
    · rintro ⟨h1, W, hW, hWe, hWc⟩
      have a5 := gle (G.deleteEdge u v) W hW
      rcases delC G W u v with ⟨_, _, h5⟩ | ⟨h5, _⟩
      · omega
      · exact absurd ⟨h1, hWc⟩ h5
  · intro n hn l
    obtain ⟨I, hc⟩ := run hn l _ _ (init (n := n))
    have h1 := comps1 hn I
    have h2 := gzero hn (applyInserts (SimpleDynGraph.empty n) l)
    have h3 := karger hn (applyInserts (SimpleDynGraph.empty n) l)
    have h4 : (runInserts (DynMinCutDSU.init n) l).1.comps = 1 ↔
        1 ≤ globalMinCut (applyInserts (SimpleDynGraph.empty n) l) := by
      rw [h1, Nat.one_le_iff_ne_zero, Ne, h2, not_not]
    refine ⟨hc, rfl, ?_, ?_⟩
    · rw [← h4]
      simp [DynMinCutDSU.queryMinCut01]
    · intro he
      have h5 : globalMinCut (applyInserts (SimpleDynGraph.empty n) l) < 2 := by
        by_contra hcon
        push_neg at hcon
        have := Nat.mul_le_mul_left n hcon
        omega
      simp only [DynMinCutDSU.queryMinCut01]
      split_ifs with h6
      · have := h4.mp h6
        omega
      · have : ¬ _ := fun h => h6 (h4.mpr h)
        omega
