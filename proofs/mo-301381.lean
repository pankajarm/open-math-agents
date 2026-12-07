import OMAStatements.S_mo_301381
import Mathlib

namespace W245b

open OMA.S_mo_301381

theorem meets_pairMask {n : ℕ} (c : Fin n → Fin n) (i j : Fin n) :
    Meets (pairMask c) i j ↔ c i = c j := by
  unfold Meets pairMask edges
  rcases lt_trichotomy i j with h | rfl | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h' | ⟨_, h'⟩)
      · exact absurd h' h.ne
      · exact h'
    · intro h'; exact Or.inr ⟨h, h'⟩
  · simp
  · rw [min_eq_right h.le, max_eq_left h.le]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h' | ⟨_, h'⟩)
      · exact absurd h' h.ne'
      · exact h'.symm
    · intro h'; exact Or.inr ⟨h, h'.symm⟩

theorem codes_exist : ∀ (n : ℕ) (S : Setoid (Fin n)),
    ∃ c ∈ partitionCodes n, ∀ i j, c i = c j ↔ S.r i j := by
  intro n
  induction n with
  | zero =>
    intro S
    exact ⟨Fin.elim0, by simp [partitionCodes], fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro S
    obtain ⟨c, hc, hcS⟩ := ih (S.comap Fin.castSucc)
    classical
    let t : Fin (n + 1) := if h : ∃ i : Fin n, S.r (Fin.last n) i.castSucc
      then (c h.choose).castSucc else Fin.last n
    refine ⟨Fin.lastCases t (fun i => (c i).castSucc), ?_, ?_⟩
    · simp only [partitionCodes, Finset.mem_biUnion, Finset.mem_image]
      refine ⟨c, hc, t, ?_, rfl⟩
      simp only [t]
      split_ifs with h
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      · exact Finset.mem_insert_self _ _
    · have key : ∀ j : Fin n, t = (c j).castSucc ↔ S.r (Fin.last n) j.castSucc := by
        intro j
        simp only [t]
        split_ifs with h
        · rw [Fin.castSucc_inj, hcS]
          have h0 := h.choose_spec
          show S.r h.choose.castSucc j.castSucc ↔ _
          constructor
          · intro h1; exact S.iseqv.trans h0 h1
          · intro h1; exact S.iseqv.trans (S.iseqv.symm h0) h1
        · constructor
          · intro h1; exact absurd h1.symm (Fin.castSucc_ne_last _)
          · intro h1; exact absurd ⟨j, h1⟩ h
      intro i j
      refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [Fin.lastCases_last]
        exact ⟨fun _ => S.iseqv.refl _, fun _ => by simp⟩
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        exact key j
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        rw [eq_comm, key i]
        exact ⟨S.iseqv.symm, S.iseqv.symm⟩
      · simp only [Fin.lastCases_castSucc]
        rw [Fin.castSucc_inj, hcS]
        rfl

theorem mem_rounds_of {n : ℕ} (f : Fin n → Fin n) : pairMask f ∈ rounds n := by
  obtain ⟨c, hc, hcS⟩ := codes_exist n (Setoid.ker f)
  have : pairMask c = pairMask f := by
    unfold pairMask
    apply Finset.filter_congr
    intro e _
    exact hcS e.1 e.2
  rw [← this]
  exact Finset.mem_image_of_mem _ hc

theorem rounds_sub {n : ℕ} {r : Round n} (hr : r ∈ rounds n) : r ⊆ edges n := by
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hr
  exact Finset.filter_subset _ _

theorem mem_iff_meets {n : ℕ} {r : Round n} (hr : r ⊆ edges n) (e : Edge n) :
    e ∈ r ↔ e.1 < e.2 ∧ Meets r e.1 e.2 := by
  constructor
  · intro he
    have hl : e.1 < e.2 := by
      have := hr he
      simp only [edges, Finset.mem_filter] at this
      exact this.2
    refine ⟨hl, Or.inr ?_⟩
    rw [min_eq_left hl.le, max_eq_right hl.le]
    exact he
  · rintro ⟨hl, h | h⟩
    · exact absurd h hl.ne
    · rw [min_eq_left hl.le, max_eq_right hl.le] at h
      exact h

theorem partA (n : ℕ) (S : Setoid (Fin n)) :
    ∃! r, r ∈ rounds n ∧ ∀ i j, Meets r i j ↔ S.r i j := by
  obtain ⟨c, hc, hcS⟩ := codes_exist n S
  refine ⟨pairMask c, ⟨Finset.mem_image_of_mem _ hc, fun i j => ?_⟩, ?_⟩
  · rw [meets_pairMask]; exact hcS i j
  · rintro r ⟨hr, hrS⟩
    have h1 := rounds_sub hr
    have h2 := rounds_sub (Finset.mem_image_of_mem pairMask hc)
    ext e
    rw [mem_iff_meets h1, mem_iff_meets h2, hrS, meets_pairMask, hcS]

section cover
variable {E : Type*}

theorem cover_sound {inst : LinearOrder E} (rows : Finset (Finset E)) :
    ∀ (t : ℕ) (U : Finset E) (K : Finset (Finset E)),
      K ∈ coverSearch rows t U → IsExactCover rows U K := by
  intro t
  induction t with
  | zero =>
    intro U K hK
    rw [coverSearch] at hK
    split_ifs at hK with hU
    · rw [Finset.mem_singleton] at hK
      subst hK; subst hU
      exact ⟨by simp, by simp⟩
    · simp at hK
  | succ t ih =>
    intro U K hK
    rw [coverSearch] at hK
    split_ifs at hK with hu
    · simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image] at hK
      obtain ⟨r, ⟨hrows, hmr, hrU⟩, K', hK', rfl⟩ := hK
      have hc := ih _ _ hK'
      refine ⟨?_, ?_⟩
      · intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hs
        · exact ⟨hrows, ⟨_, hmr⟩, hrU⟩
        · obtain ⟨a, b, c⟩ := hc.1 s hs
          exact ⟨a, b, c.trans Finset.sdiff_subset⟩
      · intro u hu
        by_cases hur : u ∈ r
        · refine ⟨r, ⟨Finset.mem_insert_self _ _, hur⟩, ?_⟩
          rintro s ⟨hs, hus⟩
          rcases Finset.mem_insert.mp hs with rfl | hs
          · rfl
          · have := (hc.1 s hs).2.2 hus
            exact absurd hur (Finset.mem_sdiff.mp this).2
        · obtain ⟨s, ⟨hs, hus⟩, hu2⟩ := hc.2 u (Finset.mem_sdiff.mpr ⟨hu, hur⟩)
          refine ⟨s, ⟨Finset.mem_insert_of_mem hs, hus⟩, ?_⟩
          rintro s' ⟨hs', hus'⟩
          rcases Finset.mem_insert.mp hs' with rfl | hs'
          · exact absurd hus' hur
          · exact hu2 s' ⟨hs', hus'⟩
    · rw [Finset.mem_singleton] at hK
      subst hK
      rw [Finset.not_nonempty_iff_eq_empty] at hu
      subst hu
      exact ⟨by simp, by simp⟩

theorem empty_of_cover {inst : LinearOrder E} {rows : Finset (Finset E)} {K : Finset (Finset E)}
    (h : IsExactCover rows ∅ K) : K = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro s hs
  obtain ⟨_, ⟨x, hx⟩, hsub⟩ := h.1 s hs
  exact absurd (hsub hx) (Finset.notMem_empty x)

theorem cover_complete {inst : LinearOrder E} (rows : Finset (Finset E)) :
    ∀ (t : ℕ) (U : Finset E) (K : Finset (Finset E)),
      U.card ≤ t → IsExactCover rows U K → K ∈ coverSearch rows t U := by
  intro t
  induction t with
  | zero =>
    intro U K hU hK
    have : U = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this
    rw [empty_of_cover (inst := inst) hK, coverSearch]
    simp
  | succ t ih =>
    intro U K hU hK
    rw [coverSearch]
    split_ifs with hu
    · have hm := Finset.min'_mem U hu
      obtain ⟨r, ⟨hrK, hmr⟩, huniq⟩ := hK.2 _ hm
      obtain ⟨hrows, hrne, hrU⟩ := hK.1 r hrK
      have hK' : IsExactCover rows (U \ r) (K.erase r) := by
        refine ⟨?_, ?_⟩
        · intro s hs
          obtain ⟨hsr, hsK⟩ := Finset.mem_erase.mp hs
          obtain ⟨a, b, c⟩ := hK.1 s hsK
          refine ⟨a, b, fun x hx => Finset.mem_sdiff.mpr ⟨c hx, fun hxr => hsr ?_⟩⟩
          obtain ⟨s0, _, hs0⟩ := hK.2 x (c hx)
          exact (hs0 s ⟨hsK, hx⟩).trans (hs0 r ⟨hrK, hxr⟩).symm
        · intro u hu'
          obtain ⟨huU, hur⟩ := Finset.mem_sdiff.mp hu'
          obtain ⟨s, ⟨hs, hus⟩, hu2⟩ := hK.2 u huU
          refine ⟨s, ⟨Finset.mem_erase.mpr ⟨fun h => hur (h ▸ hus), hs⟩, hus⟩, ?_⟩
          rintro s' ⟨hs', hus'⟩
          exact hu2 s' ⟨Finset.mem_of_mem_erase hs', hus'⟩
      have hlt : (U \ r).card < U.card :=
        Finset.card_lt_card (Finset.sdiff_ssubset hrU hrne)
      have := ih (U \ r) (K.erase r) (by omega) hK'
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
      exact ⟨r, ⟨hrows, hmr, hrU⟩, K.erase r, this, Finset.insert_erase hrK⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hu
      subst hu
      rw [empty_of_cover (inst := inst) hK]
      simp

end cover

section orbit
variable {A G : Type*} [Fintype G]

theorem aux_sub {inst : LinearOrder A} (act : G → A → A) :
    ∀ (k : ℕ) (X : Finset A), fastOrbitAux act k X ⊆ X := by
  intro k
  induction k with
  | zero => intro X; simp [fastOrbitAux]
  | succ k ih =>
    intro X
    rw [fastOrbitAux]
    split_ifs with h
    · exact Finset.insert_subset (Finset.min'_mem X h)
        ((ih _).trans Finset.sdiff_subset)
    · exact Finset.empty_subset _

theorem aux_sep {inst : LinearOrder A} (act : G → A → A)
    (hsym : ∀ a b, b ∈ orbitOf act a → a ∈ orbitOf act b) :
    ∀ (k : ℕ) (X : Finset A) (a b : A), a ∈ fastOrbitAux act k X →
      b ∈ fastOrbitAux act k X → b ∈ orbitOf act a → a = b := by
  intro k
  induction k with
  | zero => intro X a b ha; simp [fastOrbitAux] at ha
  | succ k ih =>
    intro X a b ha hb hab
    rw [fastOrbitAux] at ha hb
    split_ifs at ha hb with h
    · rcases Finset.mem_insert.mp ha with rfl | ha'
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · rfl
        · exact absurd hab (Finset.mem_sdiff.mp (aux_sub act k _ hb')).2
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact absurd (hsym _ _ hab) (Finset.mem_sdiff.mp (aux_sub act k _ ha')).2
        · exact ih _ a b ha' hb' hab
    · simp at ha

theorem aux_cover {inst : LinearOrder A} (act : G → A → A)
    (hself : ∀ a, a ∈ orbitOf act a) :
    ∀ (k : ℕ) (X : Finset A) (x : A), x ∈ X → X.card ≤ k →
      ∃ a ∈ fastOrbitAux act k X, x ∈ orbitOf act a := by
  intro k
  induction k with
  | zero =>
    intro X x hx hX
    have : X = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this; simp at hx
  | succ k ih =>
    intro X x hx hX
    have h : X.Nonempty := ⟨x, hx⟩
    rw [fastOrbitAux, dif_pos h]
    by_cases hxo : x ∈ orbitOf act (X.min' h)
    · exact ⟨_, Finset.mem_insert_self _ _, hxo⟩
    · have hlt : (X \ orbitOf act (X.min' h)).card < X.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
        exact ⟨X.min' h, Finset.min'_mem X h, fun hm => (Finset.mem_sdiff.mp hm).2 (hself _)⟩
      obtain ⟨a, ha, hxa⟩ := ih _ x (Finset.mem_sdiff.mpr ⟨hx, hxo⟩) (by omega)
      exact ⟨a, Finset.mem_insert_of_mem ha, hxa⟩

end orbit

theorem moveEdge_one {n : ℕ} (e : Edge n) : moveEdge 1 e = e := by
  unfold moveEdge
  split_ifs with h
  · simp [min_eq_left h.le, max_eq_right h.le]
  · rfl

theorem moveEdge_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (e : Edge n) :
    moveEdge σ (moveEdge τ e) = moveEdge (σ * τ) e := by
  unfold moveEdge
  by_cases h : e.1 < e.2
  · have hne : τ e.1 ≠ τ e.2 := fun h' => h.ne (τ.injective h')
    have hmm : (min (τ e.1) (τ e.2), max (τ e.1) (τ e.2)).1
        < (min (τ e.1) (τ e.2), max (τ e.1) (τ e.2)).2 := min_lt_max.mpr hne
    simp only [if_pos h]
    rw [if_pos hmm]
    simp only [Equiv.Perm.mul_apply]
    rcases le_total (τ e.1) (τ e.2) with h3 | h3
    · rw [min_eq_left h3, max_eq_right h3]
    · rw [min_eq_right h3, max_eq_left h3, min_comm, max_comm]
  · simp only [if_neg h]

theorem relabel_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (K : Schedule n) :
    relabel σ (relabel τ K) = relabel (σ * τ) K := by
  unfold relabel moveRound
  rw [Finset.image_image]
  apply Finset.image_congr
  intro r _
  simp only [Function.comp_apply]
  rw [Finset.image_image]
  apply Finset.image_congr
  intro e _
  exact moveEdge_mul σ τ e

theorem relabel_one {n : ℕ} (K : Schedule n) : relabel 1 K = K := by
  unfold relabel moveRound
  have : (fun r : Round n => r.image (moveEdge 1)) = id := by
    funext r
    simp only [id]
    conv_rhs => rw [← Finset.image_id (s := r)]
    apply Finset.image_congr
    intro e _
    exact moveEdge_one e
  rw [this, Finset.image_id]

theorem mem_orbit {A G : Type*} [Fintype G] {inst : LinearOrder A} (act : G → A → A)
    (a x : A) : x ∈ orbitOf act a ↔ ∃ g, act g a = x := by
  simp [orbitOf]

theorem hself (n : ℕ) {inst : LinearOrder (Schedule n)} (a : Schedule n) :
    a ∈ orbitOf relabel a :=
  (mem_orbit _ _ _).mpr ⟨1, relabel_one a⟩

theorem hsym (n : ℕ) {inst : LinearOrder (Schedule n)} (a b : Schedule n)
    (h : b ∈ orbitOf relabel a) : a ∈ orbitOf relabel b := by
  obtain ⟨σ, rfl⟩ := (mem_orbit _ _ _).mp h
  refine (mem_orbit _ _ _).mpr ⟨σ⁻¹, ?_⟩
  rw [relabel_mul, inv_mul_cancel, relabel_one]

theorem rounds_mem {n : ℕ} {r : Round n} (hr : r ∈ rounds n) : ∃ c, pairMask c = r := by
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hr
  exact ⟨c, rfl⟩

theorem card_bound {n : ℕ} (K : Schedule n) (hK : IsKlatsch K) :
    K.card ≤ (edges n).card + 1 := by
  have h1 := Finset.pred_card_le_card_erase (s := K) (a := ∅)
  have hsub : ∀ r ∈ K, r ⊆ edges n := by
    intro r hr
    obtain ⟨f, rfl⟩ := hK.1 r hr
    exact Finset.filter_subset _ _
  have hdisj : ∀ x ∈ K.erase ∅, ∀ y ∈ K.erase ∅, x ≠ y → Disjoint (id x) (id y) := by
    intro x hx y hy hxy
    rw [Finset.disjoint_left]
    intro e hex hey
    have he := hsub x (Finset.mem_of_mem_erase hx) hex
    obtain ⟨s, _, hu⟩ := hK.2 e he
    exact hxy ((hu x ⟨Finset.mem_of_mem_erase hx, hex⟩).trans
      (hu y ⟨Finset.mem_of_mem_erase hy, hey⟩).symm)
  have h2 := Finset.card_biUnion hdisj
  have h3 : ((K.erase ∅).biUnion id).card ≤ (edges n).card := by
    apply Finset.card_le_card
    intro e he
    obtain ⟨r, hr, her⟩ := Finset.mem_biUnion.mp he
    exact hsub r (Finset.mem_of_mem_erase hr) her
  have h4 : (K.erase ∅).card ≤ ∑ u ∈ K.erase ∅, (id u).card := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro r hr
    exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hr))
  omega

theorem empty_round (n : ℕ) : pairMask (id : Fin n → Fin n) = ∅ := by
  unfold pairMask edges
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, id, Finset.notMem_empty, iff_false]
  rintro ⟨h1, h2⟩
  exact h1.ne h2

theorem labeled_klatsch (n : ℕ) (K : Schedule n) (hK : K ∈ labeled n) : IsKlatsch K := by
  let _ : LinearOrder (Edge n) := OMA.S_mo_301381.edgeOrder n
  have base : ∀ K' ∈ exactCovers (rounds n) (edges n), IsKlatsch K' := by
    intro K' hK'
    have hc := cover_sound _ _ _ _ hK'
    refine ⟨fun r hr => ?_, hc.2⟩
    exact rounds_mem (hc.1 r hr).1
  unfold labeled at hK
  simp only [Finset.mem_union, Finset.mem_image] at hK
  rcases hK with hK | ⟨K', hK', rfl⟩
  · exact base K hK
  · have hb := base K' hK'
    refine ⟨fun r hr => ?_, fun e he => ?_⟩
    · rcases Finset.mem_insert.mp hr with rfl | hr
      · exact ⟨id, empty_round n⟩
      · exact hb.1 r hr
    · obtain ⟨s, ⟨hs, hes⟩, hu⟩ := hb.2 e he
      refine ⟨s, ⟨Finset.mem_insert_of_mem hs, hes⟩, ?_⟩
      rintro s' ⟨hs', hes'⟩
      rcases Finset.mem_insert.mp hs' with rfl | hs'
      · simp at hes'
      · exact hu s' ⟨hs', hes'⟩

theorem klatsch_labeled (n : ℕ) (K : Schedule n) (hK : IsKlatsch K) : K ∈ labeled n := by
  let _ : LinearOrder (Edge n) := OMA.S_mo_301381.edgeOrder n
  have hc : IsExactCover (rounds n) (edges n) (K.erase ∅) := by
    refine ⟨fun r hr => ?_, fun e he => ?_⟩
    · obtain ⟨hr0, hrK⟩ := Finset.mem_erase.mp hr
      obtain ⟨f, rfl⟩ := hK.1 _ hrK
      exact ⟨mem_rounds_of f, Finset.nonempty_iff_ne_empty.mpr hr0, Finset.filter_subset _ _⟩
    · obtain ⟨s, ⟨hs, hes⟩, hu⟩ := hK.2 e he
      refine ⟨s, ⟨Finset.mem_erase.mpr ⟨fun h => by simp [h] at hes, hs⟩, hes⟩, ?_⟩
      rintro s' ⟨hs', hes'⟩
      exact hu s' ⟨Finset.mem_of_mem_erase hs', hes'⟩
  have hX : K.erase ∅ ∈ exactCovers (rounds n) (edges n) :=
    cover_complete _ _ _ _ le_rfl hc
  unfold labeled
  simp only [Finset.mem_union, Finset.mem_image]
  by_cases h0 : ∅ ∈ K
  · exact Or.inr ⟨_, hX, Finset.insert_erase h0⟩
  · rw [Finset.erase_eq_of_notMem h0] at hX
    exact Or.inl hX

end W245b

theorem OMA.solution : type_of% @OMA.S_mo_301381.main := by
  intro n
  let _ : LinearOrder (OMA.S_mo_301381.Schedule n) :=
    LinearOrder.lift' (OMA.S_mo_301381.scheduleKey n) (OMA.S_mo_301381.scheduleKey n).injective
  have hg : OMA.S_mo_301381.generate n =
      OMA.S_mo_301381.fastOrbitAux OMA.S_mo_301381.relabel (OMA.S_mo_301381.labeled n).card
        (OMA.S_mo_301381.labeled n) := rfl
  refine ⟨W245b.partA n, ?_, ?_⟩
  · intro K hK
    rw [hg] at hK
    exact W245b.labeled_klatsch n K (W245b.aux_sub _ _ _ hK)
  · intro K hK
    refine ⟨?_, W245b.card_bound K hK⟩
    have hL := W245b.klatsch_labeled n K hK
    obtain ⟨a, ha, hKa⟩ := W245b.aux_cover OMA.S_mo_301381.relabel (W245b.hself n)
      (OMA.S_mo_301381.labeled n).card (OMA.S_mo_301381.labeled n) K hL le_rfl
    rw [← hg] at ha
    obtain ⟨σ, hσ⟩ := (W245b.mem_orbit _ _ _).mp hKa
    refine ⟨a, ⟨ha, σ⁻¹, ?_⟩, ?_⟩
    · rw [← hσ, W245b.relabel_mul, inv_mul_cancel, W245b.relabel_one]
    · rintro R ⟨hR, τ, hτ⟩
      have hRa : R ∈ OMA.S_mo_301381.orbitOf OMA.S_mo_301381.relabel a := by
        refine (W245b.mem_orbit _ _ _).mpr ⟨τ * σ, ?_⟩
        rw [← W245b.relabel_mul, hσ, hτ]
      rw [hg] at ha hR
      exact (W245b.aux_sep OMA.S_mo_301381.relabel (W245b.hsym n) _ _ a R ha hR hRa).symm
