import OMAStatements.S_arxiv_2311_09685
import Mathlib

namespace OMA.W215c

open OMA.S_arxiv_2311_09685

section
variable {n : ℕ} (G : SimpleGraph (Fin n)) (D : Fin n → Fin n → Bool) (r : Equiv.Perm (Fin n))

def VW (s : Finset (Fin n)) (w : List (Fin n)) : Prop :=
  w.Nodup ∧ (∀ x, x ∈ w ↔ x ∈ s) ∧ Respects D w ∧ NoDescents G w

theorem memBW (s : Finset (Fin n)) (w : List (Fin n)) :
    w ∈ BlockWords G D s ↔ VW G D s w := by
  classical
  unfold BlockWords VW
  rw [Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
  constructor
  · rintro ⟨hp, h1, h2⟩
    refine ⟨hp.nodup_iff.mpr (Finset.sort_nodup ..), fun x => ?_, h1, h2⟩
    rw [hp.mem_iff, Finset.mem_sort]
  · rintro ⟨hn, hm, h1, h2⟩
    refine ⟨(List.perm_ext_iff_of_nodup hn (Finset.sort_nodup ..)).mpr fun x => ?_, h1, h2⟩
    rw [hm, Finset.mem_sort]

variable {G D r}

theorem adjDir (hr : ∀ x y, D x y = true ↔ G.Adj x y ∧ r x < r y) {u v : Fin n}
    (h : G.Adj u v) : D u v = true ∨ D v u = true := by
  rcases lt_trichotomy (r u) (r v) with h1 | h1 | h1
  · exact Or.inl ((hr u v).2 ⟨h, h1⟩)
  · exact absurd (r.injective h1 ▸ h) G.irrefl
  · exact Or.inr ((hr v u).2 ⟨h.symm, h1⟩)

theorem irr (hr : ∀ x y, D x y = true ↔ G.Adj x y ∧ r x < r y) (u : Fin n) :
    D u u = false := by
  cases h : D u u
  · rfl
  · exact absurd ((hr u u).1 h).2 (lt_irrefl _)

theorem chainL (hI : IsInterval G) (z : Fin n) : ∀ (a : Fin n) (p : List (Fin n)),
    (a :: p ++ [z]).IsChain (fun x y => x ≤ y ∨ G.Adj x y) → z < a →
    (∀ u ∈ a :: p, ¬ G.Adj u z) → False
  | a, [], hc, hza, hu => by
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at hc
    rcases hc.1 with h | h
    · exact absurd h (not_le.mpr hza)
    · exact hu a (by simp) h
  | a, b :: p, hc, hza, hu => by
    simp only [List.cons_append, List.isChain_cons_cons] at hc
    have hub : ¬ G.Adj b z := hu b (by simp)
    rcases lt_trichotomy z b with h | h | h
    · exact chainL hI z b p (by simpa using hc.2) h (fun u hu' => hu u (by simp_all))
    · subst h
      rcases hc.1 with h1 | h1
      · exact absurd h1 (not_le.mpr hza)
      · exact hu a (by simp) h1
    · rcases hc.1 with h1 | h1
      · exact absurd (lt_of_lt_of_le hza h1) (not_lt.mpr h.le)
      · exact hub (hI h hza h1.symm)

theorem headLe (hI : IsInterval G) (hr : ∀ x y, D x y = true ↔ G.Adj x y ∧ r x < r y)
    (y : Fin n) (l : List (Fin n)) (hR : Respects D (y :: l)) (hN : NoDescents G (y :: l))
    (hd : (y :: l).Nodup) (z : Fin n) (hz : z ∈ y :: l)
    (hs : ∀ u ∈ y :: l, D u z = false) : y ≤ z := by
  by_contra hlt
  push Not at hlt
  have hz' : z ∈ l := by
    rcases List.mem_cons.1 hz with h | h
    · exact absurd (h ▸ hlt) (lt_irrefl _)
    · exact h
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hz'
  have heq : y :: (p ++ z :: q) = (y :: p ++ [z]) ++ q := by simp
  have hc : (y :: p ++ [z]).IsChain (fun x y => x ≤ y ∨ G.Adj x y) := by
    unfold NoDescents at hN
    rw [heq, List.isChain_append] at hN
    exact hN.1
  apply chainL hI z y p hc hlt
  intro u hu hadj
  have heq2 : y :: (p ++ z :: q) = (y :: p) ++ (z :: q) := by simp
  have hne : u ≠ z := by
    rw [heq2, List.nodup_append] at hd
    exact hd.2.2 u hu z (by simp)
  rcases adjDir hr hadj with h | h
  · have := hs u (by rw [heq2]; exact List.mem_append_left _ hu)
    rw [this] at h; exact absurd h (by simp)
  · unfold Respects at hR
    rw [heq2, List.pairwise_append] at hR
    have := hR.2.2 u hu z (by simp)
    rw [this] at h; exact absurd h (by simp)

theorem headSource (hr : ∀ x y, D x y = true ↔ G.Adj x y ∧ r x < r y)
    {t : Finset (Fin n)} {y : Fin n} {l : List (Fin n)} (h : VW G D t (y :: l)) :
    ∀ u ∈ t, D u y = false := by
  intro u hu
  rw [← h.2.1] at hu
  rcases List.mem_cons.1 hu with h1 | h1
  · subst h1; exact irr hr u
  · exact (List.pairwise_cons.1 h.2.2.1).1 u h1

theorem vwTail {t : Finset (Fin n)} {y : Fin n} {l : List (Fin n)} (h : VW G D t (y :: l)) :
    VW G D (t.erase y) l := by
  obtain ⟨hn, hm, hR, hN⟩ := h
  refine ⟨(List.nodup_cons.1 hn).2, fun x => ?_, (List.pairwise_cons.1 hR).2, hN.tail⟩
  rw [Finset.mem_erase, ← hm]
  constructor
  · intro hx
    exact ⟨fun h => (List.nodup_cons.1 hn).1 (h ▸ hx), List.mem_cons_of_mem _ hx⟩
  · rintro ⟨h1, h2⟩
    rcases List.mem_cons.1 h2 with h | h
    · exact absurd h h1
    · exact h

theorem uniq (hI : IsInterval G) (hr : ∀ x y, D x y = true ↔ G.Adj x y ∧ r x < r y) :
    ∀ (w1 w2 : List (Fin n)) (s : Finset (Fin n)), VW G D s w1 → VW G D s w2 → w1 = w2
  | [], w2, s, h1, h2 => by
    cases w2 with
    | nil => rfl
    | cons y l =>
      have : y ∈ s := (h2.2.1 y).1 (by simp)
      rw [← h1.2.1] at this
      simp at this
  | y :: l, w2, s, h1, h2 => by
    cases w2 with
    | nil =>
      have : y ∈ s := (h1.2.1 y).1 (by simp)
      rw [← h2.2.1] at this
      simp at this
    | cons y' l' =>
      have hy : y ∈ s := (h1.2.1 y).1 (by simp)
      have hy' : y' ∈ s := (h2.2.1 y').1 (by simp)
      have a1 : y ≤ y' := headLe hI hr y l h1.2.2.1 h1.2.2.2 h1.1 y' ((h1.2.1 y').2 hy')
        (fun u hu => headSource hr h2 u ((h1.2.1 u).1 hu))
      have a2 : y' ≤ y := headLe hI hr y' l' h2.2.2.1 h2.2.2.2 h2.1 y ((h2.2.1 y).2 hy)
        (fun u hu => headSource hr h1 u ((h2.2.1 u).1 hu))
      have e : y = y' := le_antisymm a1 a2
      subst e
      rw [uniq hI hr l l' (s.erase y) (vwTail h1) (vwTail h2)]

theorem existsVW (hr : ∀ x y, D x y = true ↔ G.Adj x y ∧ r x < r y) :
    ∀ (k : ℕ) (s : Finset (Fin n)), s.card = k → ∃ w, VW G D s w := by
  classical
  intro k
  induction k with
  | zero =>
    intro s hs
    rw [Finset.card_eq_zero] at hs
    subst hs
    exact ⟨[], List.nodup_nil, by simp, List.Pairwise.nil, List.isChain_nil⟩
  | succ k ih =>
    intro s hs
    have hne : s.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨x0, hx0, hmin⟩ := s.exists_min_image r hne
    have hS : (s.filter (fun x => ∀ u ∈ s, D u x = false)).Nonempty := by
      refine ⟨x0, Finset.mem_filter.2 ⟨hx0, fun u hu => ?_⟩⟩
      cases h : D u x0
      · rfl
      · exact absurd ((hr u x0).1 h).2 (not_lt.2 (hmin u hu))
    set S := s.filter (fun x => ∀ u ∈ s, D u x = false)
    set z := S.min' hS
    have hzS : z ∈ S := S.min'_mem hS
    have hzs : z ∈ s := (Finset.mem_filter.1 hzS).1
    have hzsrc : ∀ u ∈ s, D u z = false := (Finset.mem_filter.1 hzS).2
    obtain ⟨w', hw'⟩ := ih (s.erase z) (by rw [Finset.card_erase_of_mem hzs]; omega)
    refine ⟨z :: w', ?_, ?_, ?_, ?_⟩
    · exact List.nodup_cons.2 ⟨fun h => by simpa using (hw'.2.1 z).1 h, hw'.1⟩
    · intro x
      rw [List.mem_cons, hw'.2.1, Finset.mem_erase]
      constructor
      · rintro (h | ⟨-, h⟩)
        · exact h ▸ hzs
        · exact h
      · intro h
        by_cases hx : x = z
        · exact Or.inl hx
        · exact Or.inr ⟨hx, h⟩
    · refine List.pairwise_cons.2 ⟨fun u hu => hzsrc u ?_, hw'.2.2.1⟩
      exact (Finset.mem_erase.1 ((hw'.2.1 u).1 hu)).2
    · unfold NoDescents
      cases hw : w' with
      | nil => simp
      | cons y l =>
        rw [hw] at hw'
        rw [List.isChain_cons_cons]
        refine ⟨?_, hw'.2.2.2⟩
        by_cases hzy : z ≤ y
        · exact Or.inl hzy
        · right
          have hysrc := headSource hr hw'
          cases hD : D z y
          · exfalso
            have hy : y ∈ s.erase z := (hw'.2.1 y).1 (by simp)
            have hyS : y ∈ S := by
              refine Finset.mem_filter.2 ⟨(Finset.mem_erase.1 hy).2, fun u hu => ?_⟩
              by_cases huz : u = z
              · subst huz; exact hD
              · exact hysrc u (Finset.mem_erase.2 ⟨huz, hu⟩)
            exact hzy (S.min'_le y hyS)
          · exact ((hr z y).1 hD).1

theorem cardBW (hI : IsInterval G) (hr : ∀ x y, D x y = true ↔ G.Adj x y ∧ r x < r y)
    (s : Finset (Fin n)) : (BlockWords G D s).card = 1 := by
  obtain ⟨w, hw⟩ := existsVW hr s.card s rfl
  refine Finset.card_eq_one.2 ⟨w, Finset.eq_singleton_iff_unique_mem.2 ⟨(memBW G D s w).2 hw, ?_⟩⟩
  intro w' hw'
  exact uniq hI hr w' w s ((memBW G D s w').1 hw') hw

theorem rec1 (hr : ∀ x y, D x y = true ↔ G.Adj x y ∧ r x < r y) {t : Finset (Fin n)}
    {w : List (Fin n)} (hw : VW G D t w) (x : Fin n)
    (hx : ∀ v ∈ t, (∀ u ∈ t, D u v = false) → v = x) : NoRecords G w := by
  intro l r' x' hwe hl hrec
  have hx't : x' ∈ t := (hw.2.1 x').1 (by rw [hwe]; simp)
  by_cases hsrc : ∀ u ∈ t, D u x' = false
  · obtain ⟨a, l0, rfl⟩ := List.exists_cons_of_ne_nil hl
    rw [hwe] at hw
    have ha : ∀ u ∈ t, D u a = false := headSource hr (l := l0 ++ x' :: r') (by simpa using hw)
    have hat : a ∈ t := (hw.2.1 a).1 (by simp)
    have e1 := hx a hat ha
    have e2 := hx x' hx't hsrc
    have hd := hw.1
    rw [List.cons_append, List.nodup_cons] at hd
    exact hd.1 (by rw [e1, ← e2]; simp)
  · push Not at hsrc
    obtain ⟨u, hut, hD⟩ := hsrc
    have hD' : D u x' = true := by simpa using hD
    have huw : u ∈ w := (hw.2.1 u).2 hut
    rw [hwe, List.mem_append, List.mem_cons] at huw
    rcases huw with h | h | h
    · exact (hrec u h).2 ((hr u x').1 hD').1
    · subst h; rw [irr hr] at hD'; exact absurd hD' (by simp)
    · have hR := hw.2.2.1
      unfold Respects at hR
      rw [hwe, List.pairwise_append, List.pairwise_cons] at hR
      rw [hR.2.1.1 u h] at hD'; exact absurd hD' (by simp)

theorem firstFail (P : Fin n → Prop) : ∀ (w : List (Fin n)), (∃ v ∈ w, ¬ P v) →
    ∃ a v b, w = a ++ v :: b ∧ (∀ u ∈ a, P u) ∧ ¬ P v
  | [], ⟨v, hv, _⟩ => by simp at hv
  | y :: l, h => by
    by_cases hy : P y
    · have : ∃ v ∈ l, ¬ P v := by
        obtain ⟨v, hv, hp⟩ := h
        rcases List.mem_cons.1 hv with e | e
        · exact absurd (e ▸ hy) hp
        · exact ⟨v, e, hp⟩
      obtain ⟨a, v, b, rfl, h1, h2⟩ := firstFail P l this
      refine ⟨y :: a, v, b, rfl, ?_, h2⟩
      intro u hu
      rcases List.mem_cons.1 hu with e | e
      · exact e ▸ hy
      · exact h1 u e
    · exact ⟨[], y, l, rfl, by simp, hy⟩

def E (s : Finset (Fin n)) (a b : Fin n) : Prop := D a b = true ∧ b ∈ s

theorem rec2 (hI : IsInterval G) (hr : ∀ x y, D x y = true ↔ G.Adj x y ∧ r x < r y)
    {s t : Finset (Fin n)} (hts : t ⊆ s) {x : Fin n} {l : List (Fin n)}
    (hw : VW G D t (x :: l)) (hnr : NoRecords G (x :: l)) :
    ∀ v ∈ t, Relation.ReflTransGen (E (D := D) s) x v := by
  by_contra hcon
  push Not at hcon
  obtain ⟨v0, hv0t, hv0⟩ := hcon
  obtain ⟨a, v, b, hwe, hP, hv⟩ := firstFail (Relation.ReflTransGen (E (D := D) s) x) (x :: l)
    ⟨v0, (hw.2.1 v0).2 hv0t, hv0⟩
  have ha : a ≠ [] := by
    rintro rfl
    simp only [List.nil_append, List.cons.injEq] at hwe
    exact hv (hwe.1 ▸ Relation.ReflTransGen.refl)
  have hvt : v ∈ t := (hw.2.1 v).1 (by rw [hwe]; simp)
  have hR := hw.2.2.1
  unfold Respects at hR
  rw [hwe, List.pairwise_append] at hR
  have hsrc : ∀ u ∈ t, D u v = false := by
    intro u hut
    cases hD : D u v
    · rfl
    · exfalso
      have huw : u ∈ a ++ v :: b := by rw [← hwe]; exact (hw.2.1 u).2 hut
      rw [List.mem_append, List.mem_cons] at huw
      rcases huw with h | h | h
      · exact hv (Relation.ReflTransGen.tail (hP u h) ⟨hD, hts hvt⟩)
      · subst h; rw [irr hr] at hD; exact absurd hD (by simp)
      · rw [(List.pairwise_cons.1 hR.2.1).1 u h] at hD; exact absurd hD (by simp)
  apply hnr a b v hwe ha
  intro y hy
  have hnd := hw.1
  rw [hwe, List.nodup_append] at hnd
  have hyv : y ≠ v := hnd.2.2 y hy v (by simp)
  refine ⟨?_, ?_⟩
  · obtain ⟨a1, a2, rfl⟩ := List.append_of_mem hy
    have hwe2 : x :: l = a1 ++ (y :: (a2 ++ v :: b)) := by rw [hwe]; simp
    have hR2 : Respects D (y :: (a2 ++ v :: b)) := by
      have := hw.2.2.1
      unfold Respects at this ⊢
      rw [hwe2] at this
      exact this.sublist (List.sublist_append_right _ _)
    have hN2 : NoDescents G (y :: (a2 ++ v :: b)) := by
      have := hw.2.2.2
      unfold NoDescents at this ⊢
      rw [hwe2, List.isChain_append] at this
      exact this.2.1
    have hd2 : (y :: (a2 ++ v :: b)).Nodup := by
      have := hw.1
      rw [hwe2] at this
      exact this.sublist (List.sublist_append_right _ _)
    have := headLe hI hr y (a2 ++ v :: b) hR2 hN2 hd2 v (by simp) (by
      intro u hu
      apply hsrc u
      apply (hw.2.1 u).1
      rw [hwe2]
      exact List.mem_append_right _ hu)
    exact lt_of_le_of_ne this hyv
  · intro hadj
    rcases adjDir hr hadj with h | h
    · exact hv (Relation.ReflTransGen.tail (hP y hy) ⟨h, hts hvt⟩)
    · rw [hR.2.2 y hy v (by simp)] at h; exact absurd h (by simp)

open Classical in
noncomputable def up (s : Finset (Fin n)) (x : Fin n) : Finset (Fin n) :=
  s.filter (fun v => Relation.ReflTransGen (E (D := D) s) x v)

theorem rtg_mem {s : Finset (Fin n)} {x v : Fin n} (hx : x ∈ s)
    (h : Relation.ReflTransGen (E (D := D) s) x v) : v ∈ s := by
  rcases Relation.ReflTransGen.cases_tail h with e | ⟨c, -, hc⟩
  · exact e ▸ hx
  · exact hc.2

theorem rtg_r (hr : ∀ x y, D x y = true ↔ G.Adj x y ∧ r x < r y) {s : Finset (Fin n)}
    {x v : Fin n} (h : Relation.ReflTransGen (E (D := D) s) x v) : x = v ∨ r x < r v := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hbc ih =>
    have := ((hr _ _).1 hbc.1).2
    rcases ih with e | e
    · exact Or.inr (e ▸ this)
    · exact Or.inr (e.trans this)

theorem mem_up {s : Finset (Fin n)} {x v : Fin n} :
    v ∈ up (D := D) s x ↔ v ∈ s ∧ Relation.ReflTransGen (E (D := D) s) x v := by
  classical
  unfold up
  rw [Finset.mem_filter]

theorem lastIff (hI : IsInterval G) (hr : ∀ x y, D x y = true ↔ G.Adj x y ∧ r x < r y)
    (s t : Finset (Fin n)) :
    (t ∈ s.powerset ∧ IsLastBlock G D s t) ↔ t ∈ s.image (up (D := D) s) := by
  classical
  rw [Finset.mem_powerset, Finset.mem_image]
  constructor
  · rintro ⟨hts, hne, hupc, w, hwB, hnr⟩
    have hw := (memBW G D t w).1 hwB
    cases w with
    | nil =>
      obtain ⟨y, hy⟩ := hne
      exact absurd ((hw.2.1 y).2 hy) (by simp)
    | cons x l =>
      have hxt : x ∈ t := (hw.2.1 x).1 (by simp)
      refine ⟨x, hts hxt, ?_⟩
      ext v
      rw [mem_up]
      constructor
      · rintro ⟨-, hv⟩
        induction hv with
        | refl => exact hxt
        | tail _ hbc ih => exact hupc _ ih _ hbc.2 hbc.1
      · intro hv
        exact ⟨hts hv, rec2 hI hr hts hw hnr v hv⟩
  · rintro ⟨x, hxs, rfl⟩
    have hsub : up (D := D) s x ⊆ s := fun v hv => (mem_up.1 hv).1
    refine ⟨hsub, ⟨x, mem_up.2 ⟨hxs, Relation.ReflTransGen.refl⟩⟩, ?_, ?_⟩
    · intro a ha b hb hab
      exact mem_up.2 ⟨hb, Relation.ReflTransGen.tail (mem_up.1 ha).2 ⟨hab, hb⟩⟩
    · obtain ⟨w, hw⟩ := existsVW hr _ (up (D := D) s x) rfl
      refine ⟨w, (memBW G D _ w).2 hw, rec1 hr hw x ?_⟩
      intro v hv hsrc
      rcases Relation.ReflTransGen.cases_tail (mem_up.1 hv).2 with e | ⟨c, hc, hcv⟩
      · exact e
      · exfalso
        have hcu : c ∈ up (D := D) s x := mem_up.2 ⟨rtg_mem hxs hc, hc⟩
        have h5 := hcv.1
        rw [hsrc c hcu] at h5
        exact absurd h5 (by simp)

theorem cardLast (hI : IsInterval G) (hr : ∀ x y, D x y = true ↔ G.Adj x y ∧ r x < r y)
    (s : Finset (Fin n)) [DecidablePred (IsLastBlock G D s)] :
    (s.powerset.filter (IsLastBlock G D s)).card = s.card := by
  classical
  have : s.powerset.filter (IsLastBlock G D s) = s.image (up (D := D) s) := by
    ext t
    rw [Finset.mem_filter, lastIff hI hr]
  rw [this]
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have h1 : y ∈ up (D := D) s x := by
    rw [hxy]; exact mem_up.2 ⟨hy, Relation.ReflTransGen.refl⟩
  have h2 : x ∈ up (D := D) s y := by
    rw [← hxy]; exact mem_up.2 ⟨hx, Relation.ReflTransGen.refl⟩
  rcases rtg_r hr (mem_up.1 h1).2 with e | e
  · exact e
  · rcases rtg_r hr (mem_up.1 h2).2 with e' | e'
    · exact e'.symm
    · exact absurd (e.trans e') (lt_irrefl _)

theorem rwOne (hI : IsInterval G) (hr : ∀ x y, D x y = true ↔ G.Adj x y ∧ r x < r y) :
    ∀ (fuel : ℕ) (s : Finset (Fin n)), s.card ≤ fuel → RefinementWeight G D fuel s = 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro s hs
    have : s = ∅ := Finset.card_eq_zero.1 (by omega)
    subst this
    simp [RefinementWeight]
  | succ k ih =>
    intro s hs
    classical
    simp only [RefinementWeight]
    split_ifs with h0
    · rfl
    · have hpos : (0 : ℚ) < s.card := by
        have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h0)
        exact_mod_cast this
      rw [Finset.sum_congr rfl (g := fun _ => 1 / (s.card : ℚ))]
      · rw [Finset.sum_const, cardLast hI hr, nsmul_eq_mul]
        field_simp
      · intro t ht
        rw [Finset.mem_filter, Finset.mem_powerset] at ht
        have hts := ht.1
        have hne := ht.2.1
        rw [ih]
        rw [Finset.card_sdiff_of_subset hts]
        have := Finset.card_pos.2 hne
        omega
end

end OMA.W215c

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_09685.main := by
  intro n G hI k β _
  have key : ∀ D, OMA.S_arxiv_2311_09685.IsOrientation G D →
      OMA.S_arxiv_2311_09685.LeftCoeff G D β = OMA.S_arxiv_2311_09685.RightCoeff G D β := by
    intro D hD
    obtain ⟨r, hr⟩ := hD
    unfold OMA.S_arxiv_2311_09685.LeftCoeff OMA.S_arxiv_2311_09685.RightCoeff
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.prod_congr rfl
    intro i _
    rw [OMA.W215c.cardBW hI hr, OMA.W215c.rwOne hI hr]
    · simp
    · exact (Finset.card_le_univ _).trans (by simp)
  refine ⟨key, fun e => ?_⟩
  apply Finset.sum_congr rfl
  intro D hD
  classical
  unfold OMA.S_arxiv_2311_09685.Orientations at hD
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD
  exact key D hD.1
