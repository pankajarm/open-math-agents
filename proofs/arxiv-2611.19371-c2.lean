import OMAStatements.S_arxiv_2611_19371_c2
open OMA.S_arxiv_2611_19371_c2 Finset
open scoped Classical
noncomputable section
variable {n i m k j a l r u : ℕ} {D : Diagram}

private lemma boardMem : (k,j) ∈ board n ↔ 1 ≤ j ∧ j ≤ k ∧ k ≤ n := by
  simp [board]
  omega

private lemma admissible : D ∈ dreams n i m ↔ Good n i m D := by
  rw [dreams,mem_filter,mem_powerset]
  refine ⟨And.right,fun hg => ⟨?_,hg⟩⟩
  rintro ⟨k,j⟩ hk
  have := hg.1 k j hk
  exact boardMem.mpr (by omega)

private lemma lower (D : Diagram) (k j : ℕ) : j ≤ pos D k j := Nat.le_add_right _ _

private lemma raised (D : Diagram) (k j : ℕ) :
    j < pos D k j ↔ ∃ t, (t,j) ∈ D ∧ t < k := by
  rw [pos,lt_add_iff_pos_right,card_pos]
  constructor
  · rintro ⟨⟨t,u⟩,hu⟩
    simp only [mem_filter] at hu
    obtain ⟨ht,he,rfl⟩ := hu
    exact ⟨t,ht,he⟩
  · rintro ⟨t,ht,he⟩
    exact ⟨(t,j),mem_filter.mpr ⟨ht,he,rfl⟩⟩

private lemma straight (hg : Good n i m D) (hk : k ≤ n) (hj : 1 ≤ j) (hjk : j ≤ k)
    (hs : ∀ m, j ≤ m → m < k → pos D k m ≠ pos D k (m+1)) : pos D k j = j := by
  have aux : ∀ m, m ≤ k → j ≤ m → pos D k m = m := by
    intro m hm
    induction hm using Nat.decreasingInduction with
    | self =>
      intro _
      have h := lower D k k
      by_contra hn
      obtain ⟨t,ht,he⟩ := (raised D k k).mp (by omega)
      have := hg.1 t k ht
      omega
    | of_succ m hm ih =>
      intro hjm
      have h := lower D k m
      have h' := ih (by omega)
      have he := hs m hjm hm
      have hu := (hg.2.1 k m (by omega) hm hk).1
      omega
  exact aux j hjk le_rfl

private lemma lastFixed (hg : Good n i m D) (him : i+2 ≤ m) (hk : k ≤ n)
    (hmj : m < j) (hjk : j ≤ k) : pos D k j = j := by
  apply straight hg hk (by omega) hjk
  intro a ha hak he
  have h := ((hg.2.1 k a (by omega) hak hk).2 he).1
  omega

private lemma lastCross (hg : Good n i m D) (hi : 1 ≤ i) (him : i+2 ≤ m) (hmk : m < k)
    (hc : pos D k m = pos D k (m+1)) (hk : k ≤ n) : k = n := by
  by_contra hn
  have hs := ((hg.2.1 k m (by omega) hmk hk).2 hc).2 (by omega)
  have he := lastFixed hg him (k:=n) le_rfl (j:=m+1) (by omega) (by omega)
  have hh := (raised D n (m+1)).mpr ⟨k,hs.2,by omega⟩
  omega

private lemma middleFixed (hg : Good n i m D) (hi : 1 ≤ i) (him : i+2 ≤ m) (hk : k < n)
    (hij : i < j) (hjk : j ≤ k) : pos D k j = j := by
  apply straight hg (by omega) (by omega) hjk
  intro a ha hak he
  have h := ((hg.2.1 k a (by omega) hak (by omega)).2 he).1
  have ham : a = m := by omega
  subst a
  exact (ne_of_lt hk) (lastCross hg hi him hak he (by omega))

private lemma firstCross (hg : Good n i m D) (hi : 1 ≤ i) (him : i+2 ≤ m) (hik : i < k)
    (hc : pos D k i = pos D k (i+1)) (hk : k ≤ n) : n ≤ k+1 := by
  by_contra! hn
  have hs := ((hg.2.1 k i hi hik hk).2 hc).2 (by omega)
  have he := middleFixed hg hi him (k:=k+1) hn (j:=i+1) (by omega) (by omega)
  have hh := (raised D (k+1) (i+1)).mpr ⟨k,hs.2,by omega⟩
  omega

private lemma moveBound (hg : Good n i m D) (hi : 1 ≤ i) (him : i+2 ≤ m) (he : (k,j) ∈ D) :
    1 ≤ j ∧ j ≤ m ∧ k < n ∧ n ≤ k+2 ∧ (k+1 < n → j ≤ i) := by
  obtain ⟨hj,hjk,hk⟩ := hg.1 k j he
  have hx := (raised D (k+1) j).mpr ⟨k,he,by omega⟩
  refine ⟨hj,?_,hk,?_,?_⟩
  · by_contra! h
    have hh := lastFixed hg him (k:=k+1) hk h (by omega)
    omega
  · by_contra! h
    have he' : pos D (k+1) j = j := by
      refine straight hg hk hj (by omega) ?_
      intro a ha hak eq
      rcases ((hg.2.1 (k+1) a (by omega) hak hk).2 eq).1 with rfl | rfl
      · have := firstCross hg hi him hak eq hk
        omega
      · have := lastCross hg hi him hak eq hk
        omega
    omega
  · intro hh
    by_contra! h
    have := middleFixed hg hi him (k:=k+1) hh h (by omega)
    omega

private lemma noRepeat (hg : Good n i m D) (hi : 1 ≤ i) (him : i+2 ≤ m)
    (hmn : m < n) (he : (n-2,j) ∈ D) : (n-1,j) ∉ D := by
  obtain ⟨hj,_,_,_,hb⟩ := moveBound hg hi him he
  have hji := hb (by omega)
  have bound : pos D n j ≤ j+1 := by
    have all : ∀ a, a ≤ i → 1 ≤ a → pos D n a ≤ a+1 := by
      intro a ha
      induction ha using Nat.decreasingInduction with
      | self =>
        intro _
        have hnot : ¬ ((n-2,i) ∈ D ∧ (n-1,i) ∈ D) := by
          rintro ⟨hp,hq⟩
          have ht := middleFixed hg hi him (k:=n-1) (by omega) (j:=i+1) (by omega) (by omega)
          have hx := (raised D (n-1) i).mpr ⟨n-2,hp,by omega⟩
          obtain ⟨h₁,h₂⟩ := hg.2.1 (n-1) i hi (by omega) (by omega)
          exact ((h₂ (by omega)).2 (by omega)).1 hq
        have hc : (D.filter (fun p => p.1 < n ∧ p.2 = i)).card ≤ 1 := by
          refine card_le_one.mpr ?_
          rintro ⟨t,b⟩ ht ⟨v,c⟩ hv
          simp only [mem_filter] at ht hv
          obtain ⟨ht,_,hb⟩ := ht
          obtain ⟨hv,_,hc⟩ := hv
          subst b
          subst c
          have hm := moveBound hg hi him ht
          have hn := moveBound hg hi him hv
          have hv' : v = t := by
            by_contra h
            apply hnot
            rcases lt_or_gt_of_ne h with hl | hl
            · rw [show n-2 = v by omega,show n-1 = t by omega]
              exact ⟨hv,ht⟩
            · rw [show n-2 = t by omega,show n-1 = v by omega]
              exact ⟨ht,hv⟩
          rw [hv']
        exact Nat.add_le_add_left hc _
      | of_succ a ha ih =>
        intro ha'
        have hb' := ih (by omega)
        obtain ⟨hl,heq⟩ := hg.2.1 n a ha' (by omega) le_rfl
        have hn : pos D n a ≠ pos D n (a+1) := by
          intro eq
          have := (heq eq).1
          omega
        omega
    exact all j hji hj
  intro hf
  have hc : 1 < (D.filter (fun p => p.1 < n ∧ p.2 = j)).card := by
    refine one_lt_card.mpr ⟨(n-2,j),mem_filter.mpr ⟨he,by omega,rfl⟩,
      (n-1,j),mem_filter.mpr ⟨hf,by omega,rfl⟩,?_⟩
    simp only [ne_eq,Prod.mk.injEq]
    omega
  unfold pos at bound
  omega

private lemma threshold (hg : Good n i m D) (hk : k ≤ n) (ha : 1 ≤ a) (hal : a ≤ l)
    (hlk : l ≤ k) (hs : ∀ j, a ≤ j → j < l → j ≠ i ∧ j ≠ m) :
    ∃ t, a ≤ t ∧ t ≤ l+1 ∧ ∀ j, a ≤ j → j ≤ l → (j < pos D k j ↔ t ≤ j) := by
  by_cases hex : ∃ j, a ≤ j ∧ j ≤ l ∧ j < pos D k j
  · obtain ⟨ht,htl,hh⟩ := Nat.find_spec hex
    refine ⟨Nat.find hex,ht,by omega,?_⟩
    intro j hj hjl
    refine ⟨fun h => Nat.find_min' hex ⟨hj,hjl,h⟩,?_⟩
    intro htj
    clear hj
    induction j,htj using Nat.le_induction with
    | base => exact hh
    | succ j hj ih =>
      have hp := ih (by omega)
      obtain ⟨hle,he⟩ := hg.2.1 k j (by omega) (by omega) hk
      have hn := hs j (by omega) (by omega)
      have hh' : pos D k j ≠ pos D k (j+1) := by
        intro eq
        have := (he eq).1
        omega
      omega
  · refine ⟨l+1,by omega,le_rfl,?_⟩
    intro j hj hjl
    exact iff_of_false (fun h => hex ⟨j,hj,hjl,h⟩) (by omega)

private def Valid (n i m u r l : ℕ) :=
  1 ≤ u ∧ u ≤ i ∧ u ≤ r ∧ r ≤ i+1 ∧ i+2 ≤ m ∧ m < n ∧
  i+1 ≤ l ∧ l ≤ m ∧ (r ≤ i ↔ l = i+1)

private def shape (n i m u r l : ℕ) : Diagram :=
  (board n).filter (fun p =>
    (p.1 = n-2 ∧ r ≤ p.2 ∧ p.2 ≤ i) ∨
    (p.1 = n-1 ∧ ((u ≤ p.2 ∧ p.2 < r) ∨ (l ≤ p.2 ∧ p.2 ≤ m))))

private lemma shapeMem (hv : Valid n i m u r l) :
    (k,j) ∈ shape n i m u r l ↔ (k = n-2 ∧ r ≤ j ∧ j ≤ i) ∨
      (k = n-1 ∧ ((u ≤ j ∧ j < r) ∨ (l ≤ j ∧ j ≤ m))) := by
  simp only [shape,mem_filter,boardMem]
  unfold Valid at hv
  omega

private lemma shapes (hg : Good n i m D) (hi : 1 ≤ i) (him : i+2 ≤ m) (hmn : m < n) :
    ∃ u r l, Valid n i m u r l ∧ D = shape n i m u r l := by
  obtain ⟨u,hu,hui,hu'⟩ := threshold hg (k:=n) le_rfl (a:=1) le_rfl (l:=i) hi (by omega)
    (by intro j _ _;omega)
  obtain ⟨r,hr,hri,hr'⟩ := threshold hg (k:=n-1) (by omega) (a:=1) le_rfl (l:=i) hi (by omega)
    (by intro j _ _;omega)
  obtain ⟨l,hl,hlm,hl'⟩ := threshold hg (k:=n) le_rfl (a:=i+1) (by omega) (l:=m) (by omega)
    (by omega) (by intro j _ _;omega)
  have early (j) (hj : 1 ≤ j) (hji : j ≤ i) : (n-2,j) ∈ D ↔ r ≤ j := by
    rw [← hr' j hj hji, raised]
    refine ⟨fun h => ⟨n-2,h,by omega⟩,?_⟩
    rintro ⟨k,hk,hk'⟩
    have := moveBound hg hi him hk
    rwa [show n-2 = k by omega]
  have final (j) (hj : 1 ≤ j) (hjm : j ≤ m) :
      j < pos D n j ↔ (u ≤ j ∧ j ≤ i) ∨ l ≤ j := by
    by_cases h : j ≤ i
    · rw [hu' j hj h]
      omega
    · rw [hl' j (by omega) hjm]
      omega
  have ll : l ≤ m := by
    obtain ⟨k,hk,hkn,he⟩ := hg.2.2.2
    have := lastCross hg hi him hk he hkn
    subst k
    have hp := lower D n (m+1)
    exact (hl' m (by omega) le_rfl).mp (by omega)
  have uu : u ≤ i := by
    obtain ⟨k,hk,hkn,he⟩ := hg.2.2.1
    have hp := lower D k (i+1)
    obtain ⟨t,ht,hkt⟩ := (raised D k i).mp (by omega)
    exact (hu' i hi le_rfl).mp ((raised D n i).mpr ⟨t,ht,by omega⟩)
  have ur : u ≤ r := by
    by_cases h : r ≤ i
    · have h' := (early r hr h).mpr le_rfl
      exact (hu' r hr h).mp ((raised D n r).mpr ⟨n-2,h',by omega⟩)
    · omega
  have link : r ≤ i ↔ l = i+1 := by
    constructor
    · intro hr₀
      have hr₁ := (hr' i hi le_rfl).mpr hr₀
      have hp := middleFixed hg hi him (k:=n-1) (by omega) (j:=i+1) (by omega) (by omega)
      obtain ⟨hle,he⟩ := hg.2.1 (n-1) i hi (by omega) (by omega)
      have hnext := ((he (by omega)).2 (by omega)).2
      have h := (hl' (i+1) le_rfl (by omega)).mp
        ((raised _ _ _).mpr ⟨n-1,hnext,by omega⟩)
      omega
    · intro he
      obtain ⟨k,hk,hkn,hc⟩ := hg.2.2.1
      have hx := firstCross hg hi him hk hc hkn
      by_cases h : k = n
      · subst k
        have hs := (hl' (i+1) le_rfl (by omega)).mpr (by omega)
        have ht : 1 < (D.filter fun p => p.1 < n ∧ p.2 = i).card := by
          unfold pos at hc
          unfold pos at hs
          omega
        obtain ⟨⟨a,b⟩,ha,⟨c,d⟩,hd,hn⟩ := one_lt_card.mp ht
        simp only [mem_filter] at ha hd
        obtain ⟨ha,_,hb⟩ := ha
        obtain ⟨hd,_,hd'⟩ := hd
        subst b
        subst d
        have hx := moveBound hg hi him ha
        have hy := moveBound hg hi him hd
        apply (early i hi le_rfl).mp
        have hac : a ≠ c := fun h => hn (by rw [h])
        rcases show n-2 = a ∨ n-2 = c by omega with h' | h'
        · rwa [h']
        · rwa [h']
      · have hp := lower D k (i+1)
        apply (hr' i hi le_rfl).mp
        rw [show n-1 = k by omega]
        omega
  have hv : Valid n i m u r l := ⟨hu,uu,ur,hri,him,hmn,hl,ll,link⟩
  refine ⟨u,r,l,hv,?_⟩
  ext ⟨k,j⟩
  rw [shapeMem hv]
  constructor
  · intro he
    obtain ⟨hj,hjm,hk,hk',hb⟩ := moveBound hg hi him he
    by_cases h : k = n-2
    · have hji := hb (by omega)
      subst k
      exact Or.inl ⟨rfl,(early j hj hji).mp he,hji⟩
    · have h' := (final j hj hjm).mp ((raised _ _ _).mpr ⟨k,he,hk⟩)
      have hn : j ≤ i → j < r := by
        intro hji
        by_contra! hr₀
        have he' := (early j hj hji).mpr hr₀
        apply noRepeat hg hi him hmn he'
        rwa [show n-1 = k by omega]
      omega
  · rintro (⟨rfl,hj,hji⟩ | ⟨rfl,h⟩)
    · exact (early j (by omega) hji).mpr hj
    · obtain ⟨k,hk,hn⟩ := (raised D n j).mp
        ((final j (by omega) (by omega)).mpr (by omega))
      obtain ⟨hj,hjm,hk',hk'',hb⟩ := moveBound hg hi him hk
      by_cases he : k = n-1
      · rwa [← he]
      · have hji := hb (by omega)
        have hh := (early j hj hji).mp (by rwa [show n-2 = k by omega])
        omega

private def Shift (n i m u r l k j : ℕ) :=
  (k = n-1 ∧ r ≤ j ∧ j ≤ i) ∨
  (k = n ∧ ((u ≤ j ∧ j ≤ i) ∨ (l ≤ j ∧ j ≤ m)))

private lemma position (hv : Valid n i m u r l) (hk : k ≤ n) (j : ℕ) :
    pos (shape n i m u r l) k j =
      if Shift n i m u r l k j then j+1 else j := by
  have hc : ((shape n i m u r l).filter (fun p => p.1 < k ∧ p.2 = j)).card ≤ 1 := by
    refine card_le_one.mpr ?_
    rintro ⟨a,b⟩ ha ⟨c,d⟩ hd
    simp only [mem_filter,shapeMem hv] at ha hd
    simp only [Prod.mk.injEq]
    unfold Valid at hv
    omega
  have iff' : j < pos (shape n i m u r l) k j ↔ Shift n i m u r l k j := by
    rw [raised,Shift]
    simp only [shapeMem hv]
    unfold Valid at hv
    constructor
    · rintro ⟨t,he,h⟩
      omega
    · intro hs
      by_cases h : r ≤ j ∧ j ≤ i
      · exact ⟨n-2,by omega,by omega⟩
      · exact ⟨n-1,by omega,by omega⟩
  rw [← iff']
  unfold pos
  split <;> omega

private lemma shapeGood (hv : Valid n i m u r l) : Good n i m (shape n i m u r l) := by
  have h := hv
  unfold Valid at h
  refine ⟨?_,?_,?_,?_⟩
  · intro k j he
    rw [shapeMem hv] at he
    omega
  · intro k j hj hjk hk
    rw [position hv hk,position hv hk,shapeMem hv,shapeMem hv]
    unfold Shift
    split_ifs <;> omega
  · by_cases he : r ≤ i
    · refine ⟨n-1,by omega,by omega,?_⟩
      rw [position hv (by omega),position hv (by omega),if_pos (by unfold Shift;omega),
        if_neg (by unfold Shift;omega)]
    · refine ⟨n,by omega,by omega,?_⟩
      rw [position hv le_rfl,position hv le_rfl,if_pos (by unfold Shift;omega),
        if_neg (by unfold Shift;omega)]
  · refine ⟨n,by omega,by omega,?_⟩
    rw [position hv le_rfl,position hv le_rfl,if_pos (by unfold Shift;omega),
      if_neg (by unfold Shift;omega)]

private def extra (n i r l : ℕ) := if r ≤ i then (n-1,r) else (n,l)

private lemma blankAt (hv : Valid n i m u r l) :
    (k,j) ∈ blanks n (shape n i m u r l) ↔
    (1 ≤ j ∧ j ≤ k ∧ k ≤ n) ∧ Shift n i m u r l k j ∧ ¬ Shift n i m u r l k (j-1) := by
  rw [blanks,mem_filter,boardMem]
  refine and_congr_right ?_
  rintro ⟨hj,hjk,hk⟩
  constructor
  · intro hn
    have h := hn j hj hjk
    rw [position hv hk] at h
    refine ⟨by split at h <;> first | assumption | contradiction,?_⟩
    intro hp
    have hp₀ := hp
    unfold Shift at hp₀
    have hv₀ := hv
    unfold Valid at hv₀
    have h' := hn (j-1) (by omega) (by omega)
    rw [position hv hk,if_pos hp] at h'
    omega
  · rintro ⟨hp,hn⟩ a ha hak
    rw [position hv hk]
    split
    · intro h
      apply hn
      rwa [show j-1 = a by omega]
    · intro h
      subst a
      contradiction

private lemma exactlyTwo (hv : Valid n i m u r l) :
    blanks n (shape n i m u r l) = {(n,u),extra n i r l} := by
  ext ⟨k,j⟩
  rw [blankAt hv,mem_insert,mem_singleton,extra]
  unfold Shift
  unfold Valid at hv
  split <;> simp only [Prod.mk.injEq] <;> omega

private lemma turnAt (hv : Valid n i m u r l) :
    (k,j) ∈ upturns n (shape n i m u r l) ↔
    (1 ≤ j ∧ j ≤ k ∧ k ≤ n) ∧ (k-1,j-1) ∈ shape n i m u r l ∧ Shift n i m u r l k j := by
  simp only [upturns,mem_filter,boardMem]
  refine and_congr_right ?_
  rintro ⟨hj,hjk,hk⟩
  have hv₀ := hv
  unfold Valid at hv₀
  constructor
  · rintro ⟨a,ha,hak,hp,he,_,huniq⟩
    have hx : Shift n i m u r l k a := by
      rw [shapeMem hv] at he
      unfold Shift
      omega
    rw [position hv hk,if_pos hx] at hp
    refine ⟨by rwa [show j-1 = a by omega],?_⟩
    by_contra hn
    have h := huniq j hj hjk (by rw [position hv hk,if_neg hn])
    omega
  · rintro ⟨he,hs⟩
    have he₀ := he
    rw [shapeMem hv] at he₀
    refine ⟨j-1,by omega,by omega,?_,he,?_,?_⟩
    · rw [position hv hk,if_pos (by unfold Shift;omega)]
      omega
    · rw [shapeMem hv]
      omega
    · intro t ht htk hp
      rw [position hv hk] at hp
      split at hp
      · omega
      · subst t
        contradiction

private def row (k a l : ℕ) : Diagram := (Ioc a l).image fun j => (k,j)

private lemma rowMem : (k,j) ∈ row n a l ↔ k = n ∧ a < j ∧ j ≤ l := by
  simp [row]
  grind

private lemma allTurns (hv : Valid n i m u r l) :
    upturns n (shape n i m u r l) =
      row (n-1) r i ∪ row n u (min r i) ∪ row n l m := by
  ext ⟨k,j⟩
  rw [turnAt hv,shapeMem hv]
  simp only [mem_union,rowMem,Shift]
  unfold Valid at hv
  omega

private lemma extra_ne (hv : Valid n i m u r l) : (n,u) ≠ extra n i r l := by
  unfold extra
  unfold Valid at hv
  split <;> simp only [ne_eq,Prod.mk.injEq] <;> omega

private lemma unique (hv : Valid n i m u r l) {u' r' l' : ℕ} (hv' : Valid n i m u' r' l')
    (he : shape n i m u r l = shape n i m u' r' l') : u = u' ∧ r = r' ∧ l = l' := by
  have h := congrArg (blanks n) he
  rw [exactlyTwo hv,exactlyTwo hv'] at h
  have hu : (n,u) ∈ ({(n,u'),extra n i r' l'} : Diagram) := h ▸ mem_insert_self _ _
  have hx : extra n i r l ∈ ({(n,u'),extra n i r' l'} : Diagram) := by
    rw [← h]
    simp
  simp only [mem_insert,mem_singleton,extra] at hu hx
  unfold Valid at hv hv'
  split_ifs at hu hx <;> simp only [Prod.mk.injEq] at hu hx <;> omega

private lemma lateValid (_hi : 1 ≤ i) (him : i+2 ≤ m) (hmn : m < n)
    (hl : l ∈ Icc (i+2) m) (hu : u ∈ Icc 1 i) : Valid n i m u (i+1) l := by
  unfold Valid
  rw [mem_Icc] at hl hu
  omega

private lemma earlyValid (_hi : 1 ≤ i) (him : i+2 ≤ m) (hmn : m < n)
    (hr : r ∈ Icc 1 i) (hu : u ∈ Icc 1 r) : Valid n i m u r (i+1) := by
  unfold Valid
  rw [mem_Icc] at hr hu
  omega

variable {R : Type} [CommRing R]

private lemma total (hi : 1 ≤ i) (him : i+2 ≤ m) (hmn : m < n) (f : Diagram → R) :
    (∑ D ∈ dreams n i m, f D) =
    (∑ l ∈ Icc (i+2) m, ∑ u ∈ Icc 1 i, f (shape n i m u (i+1) l)) +
      ∑ r ∈ Icc 1 i, ∑ u ∈ Icc 1 r, f (shape n i m u r (i+1)) := by
  let A := Icc (i+2) m ×ˢ Icc 1 i
  let B : Finset (Σ _ : ℕ, ℕ) := (Icc 1 i).sigma fun r => Icc 1 r
  let L : ℕ × ℕ → Diagram := fun p => shape n i m p.2 (i+1) p.1
  let E : (Σ _ : ℕ, ℕ) → Diagram := fun p => shape n i m p.2 p.1 (i+1)
  have va (p) (hp : p ∈ A) : Valid n i m p.2 (i+1) p.1 :=
    lateValid hi him hmn (mem_product.mp hp).1 (mem_product.mp hp).2
  have vb (p) (hp : p ∈ B) : Valid n i m p.2 p.1 (i+1) :=
    earlyValid hi him hmn (mem_sigma.mp hp).1 (mem_sigma.mp hp).2
  have la : Set.InjOn L ↑A := by
    rintro ⟨l,u⟩ h ⟨l',u'⟩ h' he
    obtain ⟨hu,_,hl⟩ := unique (va _ h) (va _ h') he
    exact Prod.ext hl hu
  have eb : Set.InjOn E ↑B := by
    rintro ⟨r,u⟩ h ⟨r',u'⟩ h' he
    obtain ⟨hu,hr,_⟩ := unique (vb _ h) (vb _ h') he
    change u = u' at hu
    change r = r' at hr
    rw [hu,hr]
  have dis : Disjoint (A.image L) (B.image E) := by
    rw [disjoint_left]
    intro D hd hd'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    obtain ⟨q,hq,he⟩ := mem_image.mp hd'
    have he' := (unique (vb _ hq) (va _ hp) he).2.1
    have hr := (mem_Icc.mp (mem_sigma.mp hq).1).2
    omega
  have cover : dreams n i m = A.image L ∪ B.image E := by
    ext D
    rw [admissible,mem_union]
    constructor
    · intro hg
      obtain ⟨u,r,l,hv,rfl⟩ := shapes hg hi him hmn
      unfold Valid at hv
      by_cases hr : r ≤ i
      · exact Or.inr (mem_image.mpr ⟨⟨r,u⟩,mem_sigma.mpr
          ⟨mem_Icc.mpr (by dsimp;omega),mem_Icc.mpr (by dsimp;omega)⟩,by
            dsimp [E];rw [show l = i+1 by omega]⟩)
      · exact Or.inl (mem_image.mpr ⟨(l,u),mem_product.mpr
          ⟨mem_Icc.mpr (by dsimp;omega),mem_Icc.mpr (by dsimp;omega)⟩,by
            dsimp [L];rw [show r = i+1 by omega]⟩)
    · rintro (h|h)
      · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
        exact shapeGood (va p hp)
      · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
        exact shapeGood (vb p hp)
  rw [cover,sum_union dis,sum_image la,sum_image eb]
  dsimp only [A,B]
  rw [sum_product,sum_sigma]

private def series (b : R) (x : ℕ → R) (a k : ℕ) :=
  ∏ j ∈ Ioc a k, (1 + b*x j)

private def off (b : R) (x : ℕ → R) (j : ℕ) :=
  x (j+1) + x j + b*x (j+1)*x j

private lemma rowWeight (n k a l : ℕ) (b : R) (x : ℕ → R) :
    (∏ p ∈ row k a l, (1 + b*cell n b x p)) =
      series b (fun j => cell n b x (k,j)) a l := by
  rw [row,prod_image]
  · rfl
  · intro j _ t _ he
    exact congrArg Prod.snd he

private lemma shapeWeight (hv : Valid n i m u r l) (b : R) (x : ℕ → R) :
    wt n b x (shape n i m u r l) =
      x u * (if r ≤ i then off b x r else x l) *
        (series b (off b x) r i * series b x u (min r i) * series b x l m) := by
  have hv₀ := hv
  unfold Valid at hv₀
  have d₁ : Disjoint (row (n-1) r i) (row n u (min r i)) := by
    rw [disjoint_left]
    rintro ⟨k,j⟩ h h'
    rw [rowMem] at h h'
    omega
  have d₂ : Disjoint (row (n-1) r i ∪ row n u (min r i)) (row n l m) := by
    rw [disjoint_left]
    rintro ⟨k,j⟩ h h'
    simp only [mem_union,rowMem] at h h'
    omega
  have he : (fun j => cell n b x (n-1,j)) = off b x := by
    funext j
    simp only [cell,if_neg (show n-1 ≠ n by omega),off,show n-(n-1)+j = j+1 by omega]
  have hl : (fun j => cell n b x (n,j)) = x := by
    funext j
    simp [cell]
  have hx : cell n b x (extra n i r l) = if r ≤ i then off b x r else x l := by
    unfold extra
    split
    · exact congrFun he _
    · exact congrFun hl _
  rw [wt,exactlyTwo hv,allTurns hv,card_pair (extra_ne hv),Nat.sub_self,pow_zero,one_mul,
    prod_insert (by simpa only [mem_singleton] using extra_ne hv),prod_singleton,hx,
    prod_union d₂,prod_union d₁,rowWeight,rowWeight,rowWeight,he,hl]
  simp [cell]

private lemma selected (b : R) (x : ℕ → R) (i : ℕ) :
    (∑ a ∈ Icc 1 i, x a * series b x a i) = subwords b x i := by
  simp only [subwords,series,prod_one_add]

private lemma intervalSucc (i : ℕ) : Icc 1 (i+1) = insert (i+1) (Icc 1 i) := by
  ext k
  simp only [mem_Icc,mem_insert]
  omega

private lemma seriesSucc (b : R) (x : ℕ → R) (ha : a ≤ i) :
    series b x a (i+1) = (1 + b*x (i+1))*series b x a i := by
  have he : Ioc a (i+1) = insert (i+1) (Ioc a i) := by
    ext j
    simp only [mem_Ioc,mem_insert]
    omega
  rw [series,he,prod_insert (by simp),series]

private lemma seriesEq (b : R) (x : ℕ → R) {d : ℕ} (h : d ≤ a) :
    series b x a d = 1 := by
  simp [series,Ioc_eq_empty_of_le h]

private lemma selectSucc (b : R) (x : ℕ → R) (i : ℕ) :
    subwords b x (i+1) = x (i+1) + (1 + b*x (i+1))*subwords b x i := by
  rw [← selected,intervalSucc,sum_insert (by simp),seriesEq b x le_rfl,mul_one,
    ← selected,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro a ha
  rw [seriesSucc b x (mem_Icc.mp ha).2]
  ring

private lemma splitSum (b : R) (x : ℕ → R) (him : i+2 ≤ m) :
    subwords b x m = subwords b x (i+1) * series b x (i+1) m +
      ∑ l ∈ Icc (i+2) m, x l * series b x l m := by
  have he : Icc 1 m = Icc 1 (i+1) ∪ Icc (i+2) m := by
    ext j
    simp only [mem_Icc,mem_union]
    omega
  have dis : Disjoint (Icc 1 (i+1)) (Icc (i+2) m) := by
    rw [disjoint_left]
    intro j h h'
    rw [mem_Icc] at h h'
    omega
  rw [← selected,he,sum_union dis,← selected,Finset.sum_mul]
  congr 1
  apply sum_congr rfl
  intro a ha
  have h := mem_Icc.mp ha
  have hc : Ioc a m = Ioc a (i+1) ∪ Ioc (i+1) m := by
    ext j
    simp only [mem_Ioc,mem_union]
    omega
  have hd : Disjoint (Ioc a (i+1)) (Ioc (i+1) m) := by
    rw [disjoint_left]
    intro j hj hj'
    rw [mem_Ioc] at hj hj'
    omega
  rw [series,hc,prod_union hd,series,series,mul_assoc]

private lemma telescope (b : R) (x : ℕ → R) (i : ℕ) :
    (∑ r ∈ Icc 1 i, off b x r * subwords b x r * series b (off b x) r i) =
      subwords b x i * subwords b x (i+1) := by
  induction i with
  | zero => simp [subwords,Icc_eq_empty]
  | succ i ih =>
    rw [intervalSucc,sum_insert (by simp),seriesEq b (off b x) le_rfl,mul_one]
    have aux : (∑ r ∈ Icc 1 i, off b x r * subwords b x r * series b (off b x) r (i+1)) =
        (1 + b*off b x (i+1))*(subwords b x i * subwords b x (i+1)) := by
      rw [← ih,Finset.mul_sum]
      apply sum_congr rfl
      intro r hr
      rw [seriesSucc b (off b x) (mem_Icc.mp hr).2]
      ring
    rw [aux,selectSucc b x (i+1),selectSucc b x i]
    unfold off
    ring

private lemma lateSum (hi : 1 ≤ i) (him : i+2 ≤ m) (hmn : m < n) (b : R) (x : ℕ → R) :
    (∑ l ∈ Icc (i+2) m, ∑ u ∈ Icc 1 i, wt n b x (shape n i m u (i+1) l)) =
      subwords b x i * ∑ l ∈ Icc (i+2) m, x l * series b x l m := by
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro l hl
  rw [← selected,Finset.sum_mul]
  apply sum_congr rfl
  intro u hu
  rw [shapeWeight (lateValid hi him hmn hl hu),if_neg (by omega),
    seriesEq b (off b x) (by omega),min_eq_right (by omega)]
  ring

private lemma earlySum (hi : 1 ≤ i) (him : i+2 ≤ m) (hmn : m < n) (b : R) (x : ℕ → R) :
    (∑ r ∈ Icc 1 i, ∑ u ∈ Icc 1 r, wt n b x (shape n i m u r (i+1))) =
      subwords b x i * subwords b x (i+1) * series b x (i+1) m := by
  rw [← telescope,Finset.sum_mul]
  apply sum_congr rfl
  intro r hr
  have hri := (mem_Icc.mp hr).2
  rw [← selected,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  apply sum_congr rfl
  intro u hu
  rw [shapeWeight (earlyValid hi him hmn hr hu),if_pos hri,min_eq_left hri]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19371_c2.main := by
  intro n i m hi him hmn
  constructor
  · intro D hd
    obtain ⟨u,r,l,hv,rfl⟩ := shapes (admissible.mp hd) hi him hmn
    rw [exactlyTwo hv,card_pair (extra_ne hv)]
  · intro R _ b x
    rw [total hi him hmn,lateSum hi him hmn,earlySum hi him hmn,splitSum b x him]
    ring
end
