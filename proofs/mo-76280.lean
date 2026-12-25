import OMAStatements.S_mo_76280

namespace OMA.P_mo_76280

open OMA.S_mo_76280

private def Accepts (U : Set (Set ℕ)) (t : Finset ℕ) (C : Set ℕ) : Prop :=
  ∀ Y ∈ EllentuckSet t C, Y ∈ U

private def Rejects (U : Set (Set ℕ)) (t : Finset ℕ) (C : Set ℕ) : Prop :=
  ∀ D : Set ℕ, D.Infinite → D ⊆ C → ¬ Accepts U t D

private def Decides (U : Set (Set ℕ)) (t : Finset ℕ) (C : Set ℕ) : Prop :=
  Accepts U t C ∨ Rejects U t C

private def tailSet (C : Set ℕ) (m : ℕ) : Set ℕ :=
  { x ∈ C | m < x }

private lemma ellentuck_mono {t : Finset ℕ} {C D : Set ℕ} (h : D ⊆ C) :
    EllentuckSet t D ⊆ EllentuckSet t C := by
  intro Y hY
  exact ⟨hY.1, hY.2.1, hY.2.2.trans (Set.union_subset_union_right _ h)⟩

private lemma accepts_mono {U : Set (Set ℕ)} {t : Finset ℕ} {C D : Set ℕ}
    (h : Accepts U t C) (hDC : D ⊆ C) : Accepts U t D :=
  fun Y hY => h Y (ellentuck_mono hDC hY)

private lemma rejects_mono {U : Set (Set ℕ)} {t : Finset ℕ} {C D : Set ℕ}
    (h : Rejects U t C) (hDC : D ⊆ C) : Rejects U t D :=
  fun E hEinf hED => h E hEinf (hED.trans hDC)

private lemma decides_mono {U : Set (Set ℕ)} {t : Finset ℕ} {C D : Set ℕ}
    (h : Decides U t C) (hDC : D ⊆ C) : Decides U t D :=
  h.imp (fun ha => accepts_mono ha hDC) (fun hr => rejects_mono hr hDC)

private lemma tailSet_sub (C : Set ℕ) (m : ℕ) : tailSet C m ⊆ C :=
  fun _ hx => hx.1

private lemma tailSet_mono {C D : Set ℕ} (h : C ⊆ D) {m n : ℕ} (hmn : m ≤ n) :
    tailSet C n ⊆ tailSet D m :=
  fun _ hx => ⟨h hx.1, lt_of_le_of_lt hmn hx.2⟩

private lemma tailSet_infinite {C : Set ℕ} (hC : C.Infinite) (m : ℕ) :
    (tailSet C m).Infinite := by
  have heq : tailSet C m = C \ Set.Iic m := by
    ext x
    simp [tailSet, Set.mem_Iic]
  rw [heq]
  exact hC.sdiff (Set.finite_le_nat m)

private lemma exists_decides_one (U : Set (Set ℕ)) (t : Finset ℕ) {C : Set ℕ} (hC : C.Infinite) :
    ∃ D : Set ℕ, D.Infinite ∧ D ⊆ C ∧ Decides U t D := by
  by_cases h : Rejects U t C
  · exact ⟨C, hC, Set.Subset.rfl, Or.inr h⟩
  · unfold Rejects at h
    push Not at h
    rcases h with ⟨D, hDinf, hDC, hDacc⟩
    exact ⟨D, hDinf, hDC, Or.inl hDacc⟩

private lemma exists_decides_finset (U : Set (Set ℕ)) (s : Finset ℕ) (F : Finset (Finset ℕ))
    {C : Set ℕ} (hC : C.Infinite) :
    ∃ D : Set ℕ, D.Infinite ∧ D ⊆ C ∧ ∀ u ∈ F, Decides U (s ∪ u) D := by
  classical
  induction F using Finset.induction_on generalizing C with
  | empty =>
    exact ⟨C, hC, Set.Subset.rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert u F' _ ih =>
    obtain ⟨D₁, hD₁inf, hD₁sub, hD₁dec⟩ := ih hC
    obtain ⟨D₂, hD₂inf, hD₂sub, hD₂dec⟩ := exists_decides_one U (s ∪ u) hD₁inf
    refine ⟨D₂, hD₂inf, hD₂sub.trans hD₁sub, fun v hv => ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact hD₂dec
    · exact decides_mono (hD₁dec v hv') hD₂sub

private structure DiagStep (U : Set (Set ℕ)) (s : Finset ℕ) (A : Set ℕ) where
  cur : ℕ
  prev : Finset ℕ
  rem : Set ℕ
  hcur_mem : cur ∈ A
  hrem_inf : rem.Infinite
  hrem_sub : rem ⊆ A
  hrem_gt : ∀ x ∈ rem, cur < x
  hdec : ∀ u ⊆ insert cur prev, Decides U (s ∪ u) rem

private noncomputable def diagBase (U : Set (Set ℕ)) (s : Finset ℕ) {A : Set ℕ} (hA : A.Infinite) :
    DiagStep U s A := by
  classical
  let b0 : ℕ := Classical.choose hA.nonempty
  have hb0 : b0 ∈ A := Classical.choose_spec hA.nonempty
  have hspec := exists_decides_finset U s ({b0} : Finset ℕ).powerset (tailSet_infinite hA b0)
  let D : Set ℕ := Classical.choose hspec
  have hD := Classical.choose_spec hspec
  exact
    { cur := b0
      prev := ∅
      rem := D
      hcur_mem := hb0
      hrem_inf := hD.1
      hrem_sub := hD.2.1.trans (tailSet_sub A b0)
      hrem_gt := fun x hx => (hD.2.1 hx).2
      hdec := fun u hu => hD.2.2 u (Finset.mem_powerset.mpr (by simpa using hu)) }

private noncomputable def diagNext {U : Set (Set ℕ)} {s : Finset ℕ} {A : Set ℕ}
    (st : DiagStep U s A) : DiagStep U s A := by
  classical
  let b1 : ℕ := Classical.choose st.hrem_inf.nonempty
  have hb1 : b1 ∈ st.rem := Classical.choose_spec st.hrem_inf.nonempty
  let prev1 : Finset ℕ := insert st.cur st.prev
  have hspec := exists_decides_finset U s (insert b1 prev1).powerset (tailSet_infinite st.hrem_inf b1)
  let D : Set ℕ := Classical.choose hspec
  have hD := Classical.choose_spec hspec
  exact
    { cur := b1
      prev := prev1
      rem := D
      hcur_mem := st.hrem_sub hb1
      hrem_inf := hD.1
      hrem_sub := hD.2.1.trans ((tailSet_sub st.rem b1).trans st.hrem_sub)
      hrem_gt := fun x hx => (hD.2.1 hx).2
      hdec := fun u hu => hD.2.2 u (Finset.mem_powerset.mpr hu) }

private lemma diagNext_rem_sub {U : Set (Set ℕ)} {s : Finset ℕ} {A : Set ℕ}
    (st : DiagStep U s A) : (diagNext st).rem ⊆ st.rem := by
  classical
  let b1 : ℕ := Classical.choose st.hrem_inf.nonempty
  have hspec := exists_decides_finset U s (insert b1 (insert st.cur st.prev)).powerset
    (tailSet_infinite st.hrem_inf b1)
  have hD := Classical.choose_spec hspec
  exact hD.2.1.trans (tailSet_sub st.rem b1)

private lemma diagNext_cur_mem {U : Set (Set ℕ)} {s : Finset ℕ} {A : Set ℕ}
    (st : DiagStep U s A) : (diagNext st).cur ∈ st.rem := by
  classical
  exact Classical.choose_spec st.hrem_inf.nonempty

private noncomputable def diagSeq (U : Set (Set ℕ)) (s : Finset ℕ) {A : Set ℕ} (hA : A.Infinite) :
    ℕ → DiagStep U s A
  | 0 => diagBase U s hA
  | n + 1 => diagNext (diagSeq U s hA n)

private lemma diagSeq_rem_antitone (U : Set (Set ℕ)) (s : Finset ℕ) {A : Set ℕ} (hA : A.Infinite)
    {m n : ℕ} (hmn : m ≤ n) : (diagSeq U s hA n).rem ⊆ (diagSeq U s hA m).rem := by
  induction hmn with
  | refl => exact Set.Subset.rfl
  | @step k _ ih => exact (diagNext_rem_sub (diagSeq U s hA k)).trans ih

private lemma diagSeq_cur_strictMono (U : Set (Set ℕ)) (s : Finset ℕ) {A : Set ℕ} (hA : A.Infinite) :
    StrictMono (fun n => (diagSeq U s hA n).cur) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  exact (diagSeq U s hA n).hrem_gt _ (diagNext_cur_mem (diagSeq U s hA n))

private lemma diagSeq_cur_mem_rem (U : Set (Set ℕ)) (s : Finset ℕ) {A : Set ℕ} (hA : A.Infinite)
    {m n : ℕ} (hmn : m < n) : (diagSeq U s hA n).cur ∈ (diagSeq U s hA m).rem := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ hmn).elim
  | succ k =>
    have hmk : m ≤ k := Nat.lt_succ_iff.mp hmn
    exact diagSeq_rem_antitone U s hA hmk (diagNext_cur_mem (diagSeq U s hA k))

private lemma diagSeq_cur_mem_insert_prev (U : Set (Set ℕ)) (s : Finset ℕ) {A : Set ℕ}
    (hA : A.Infinite) {k n : ℕ} (hkn : k ≤ n) :
    (diagSeq U s hA k).cur ∈ insert (diagSeq U s hA n).cur (diagSeq U s hA n).prev := by
  induction hkn with
  | refl => exact Finset.mem_insert_self _ _
  | @step m _ ih =>
    refine Finset.mem_insert_of_mem ?_
    exact ih

private lemma finite_bad_next {U : Set (Set ℕ)} {t : Finset ℕ} {C : Set ℕ}
    (hrej : Rejects U t C) :
    { c ∈ C | Accepts U (insert c t) (tailSet C c) }.Finite := by
  classical
  by_contra hinf
  change { c ∈ C | Accepts U (insert c t) (tailSet C c) }.Infinite at hinf
  let Bad : Set ℕ := { c ∈ C | Accepts U (insert c t) (tailSet C c) }
  have hBad_sub : Bad ⊆ C := fun _ hx => hx.1
  refine hrej Bad hinf hBad_sub ?_
  intro Y hY
  have hdiff_inf : (Y \ (t : Set ℕ)).Infinite := hY.1.sdiff t.finite_toSet
  have hex : ∃ x : ℕ, x ∈ Y \ (t : Set ℕ) := hdiff_inf.nonempty
  let c : ℕ := Nat.find hex
  have hc_mem : c ∈ Y \ (t : Set ℕ) := Nat.find_spec hex
  have hc_bad : c ∈ Bad := by
    have hc_in := hY.2.2 hc_mem.1
    rcases hc_in with hct | hcB
    · exact (hc_mem.2 hct).elim
    · exact hcB
  have hY_in : Y ∈ EllentuckSet (insert c t) (tailSet C c) := by
    refine ⟨hY.1, ?_, ?_⟩
    · intro x hx
      rw [Finset.coe_insert, Set.mem_insert_iff] at hx
      rcases hx with rfl | hxt
      · exact hc_mem.1
      · exact hY.2.1 hxt
    · intro y hy
      by_cases hyt : y ∈ (t : Set ℕ)
      · exact Or.inl (by rw [Finset.coe_insert]; exact Set.mem_insert_of_mem c hyt)
      · by_cases hyc : y = c
        · subst hyc
          exact Or.inl (by rw [Finset.coe_insert]; exact Set.mem_insert _ _)
        · right
          have hy_bad : y ∈ Bad := by
            rcases hY.2.2 hy with h | h
            · exact (hyt h).elim
            · exact h
          have hcy : c ≤ y := Nat.find_min' hex ⟨hy, hyt⟩
          have hlt : c < y := lt_of_le_of_ne hcy (Ne.symm hyc)
          exact ⟨hy_bad.1, hlt⟩
  exact hc_bad.2 Y hY_in

private structure ThinStep (U : Set (Set ℕ)) (s : Finset ℕ) (b : ℕ → ℕ) where
  idx : ℕ
  chosen : Finset ℕ
  hchosen_sub : ∀ x ∈ chosen, ∃ j ≤ idx, x = b j
  hrej : ∀ u ⊆ chosen, Rejects U (s ∪ u) (tailSet (Set.range b) (b idx))

private lemma exists_thin_next {U : Set (Set ℕ)} {s : Finset ℕ} {b : ℕ → ℕ}
    (hb : StrictMono b)
    (hdec_b : ∀ n (u : Finset ℕ), (∀ x ∈ u, ∃ j ≤ n, x = b j) →
      Decides U (s ∪ u) (tailSet (Set.range b) (b n)))
    (st : ThinStep U s b) :
    ∃ st' : ThinStep U s b,
      st.idx < st'.idx ∧ st'.chosen = insert (b st'.idx) st.chosen := by
  classical
  let B0 : Set ℕ := Set.range b
  have hB0_inf : B0.Infinite := Set.infinite_range_of_injective hb.injective
  let C : Set ℕ := tailSet B0 (b st.idx)
  have hC_inf : C.Infinite := tailSet_infinite hB0_inf (b st.idx)
  let AllBad : Set ℕ :=
    ⋃ u ∈ st.chosen.powerset, { x ∈ C | Accepts U (insert x (s ∪ u)) (tailSet C x) }
  have hAllBad_fin : AllBad.Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun u hu => ?_
    have hu_sub : u ⊆ st.chosen := Finset.mem_powerset.mp hu
    exact finite_bad_next (st.hrej u hu_sub)
  have hgood_nonempty : (C \ AllBad).Nonempty := (hC_inf.sdiff hAllBad_fin).nonempty
  rcases hgood_nonempty with ⟨y, hyC, hyNotBad⟩
  rcases hyC.1 with ⟨idx', rfl⟩
  have hlt : st.idx < idx' := hb.lt_iff_lt.mp hyC.2
  refine ⟨{
    idx := idx'
    chosen := insert (b idx') st.chosen
    hchosen_sub := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ⟨idx', le_rfl, rfl⟩
      · rcases st.hchosen_sub x hx' with ⟨j, hj, rfl⟩
        exact ⟨j, hj.trans hlt.le, rfl⟩
    hrej := fun u hu => by
      by_cases hmem : b idx' ∈ u
      · let u0 : Finset ℕ := u.erase (b idx')
        have hu0_sub : u0 ⊆ st.chosen := by
          intro x hx
          have hx' := Finset.mem_erase.mp hx
          rcases Finset.mem_insert.mp (hu hx'.2) with hEq | hIn
          · exact (hx'.1 hEq).elim
          · exact hIn
        have hu_eq : u = insert (b idx') u0 := (Finset.insert_erase hmem).symm
        have hu_bound : ∀ x ∈ u, ∃ j ≤ idx', x = b j := fun x hx => by
          rcases Finset.mem_insert.mp (hu hx) with rfl | hx'
          · exact ⟨idx', le_rfl, rfl⟩
          · rcases st.hchosen_sub x hx' with ⟨j, hj, rfl⟩
            exact ⟨j, hj.trans hlt.le, rfl⟩
        rcases hdec_b idx' u hu_bound with hacc | hrej
        · exfalso
          apply hyNotBad
          refine Set.mem_iUnion₂.mpr ⟨u0, Finset.mem_powerset.mpr hu0_sub, hyC, ?_⟩
          have hset_eq : insert (b idx') (s ∪ u0) = s ∪ u := by
            rw [hu_eq, Finset.union_insert]
          rw [hset_eq]
          have htail_eq : tailSet C (b idx') ⊆ tailSet B0 (b idx') :=
            tailSet_mono (tailSet_sub B0 (b st.idx)) le_rfl
          exact accepts_mono hacc htail_eq
        · exact hrej
      · have hu_sub : u ⊆ st.chosen := by
          intro x hx
          rcases Finset.mem_insert.mp (hu hx) with rfl | hx'
          · exact (hmem hx).elim
          · exact hx'
        exact rejects_mono (st.hrej u hu_sub) (tailSet_mono Set.Subset.rfl (hb hlt).le)
  }, hlt, rfl⟩

private noncomputable def thinSeq {U : Set (Set ℕ)} {s : Finset ℕ} {b : ℕ → ℕ}
    (hb : StrictMono b)
    (hdec_b : ∀ n (u : Finset ℕ), (∀ x ∈ u, ∃ j ≤ n, x = b j) →
      Decides U (s ∪ u) (tailSet (Set.range b) (b n)))
    (hrej0 : Rejects U s (tailSet (Set.range b) (b 0))) : ℕ → ThinStep U s b
  | 0 =>
    { idx := 0
      chosen := ∅
      hchosen_sub := fun _ h => (Finset.notMem_empty _ h).elim
      hrej := fun u hu => by
        have : u = ∅ := Finset.subset_empty.mp hu
        subst this
        simpa using hrej0 }
  | k + 1 => Classical.choose (exists_thin_next hb hdec_b (thinSeq hb hdec_b hrej0 k))

theorem main_proof : type_of% @OMA.S_mo_76280.main := by
  classical
  intro U hU s A hA _
  by_cases hrejA : Rejects U s A
  · let seq := diagSeq U s hA
    let b : ℕ → ℕ := fun n => (seq n).cur
    have hb_strict : StrictMono b := diagSeq_cur_strictMono U s hA
    have hb_mem : ∀ n, b n ∈ A := fun n => (seq n).hcur_mem
    have hB0_sub : Set.range b ⊆ A := by
      rintro _ ⟨n, rfl⟩
      exact hb_mem n
    have hdec_b : ∀ n (u : Finset ℕ), (∀ x ∈ u, ∃ j ≤ n, x = b j) →
        Decides U (s ∪ u) (tailSet (Set.range b) (b n)) := by
      intro n u hu
      have hu_sub : u ⊆ insert (seq n).cur (seq n).prev := by
        intro x hx
        rcases hu x hx with ⟨j, hj, rfl⟩
        exact diagSeq_cur_mem_insert_prev U s hA hj
      have htail_sub : tailSet (Set.range b) (b n) ⊆ (seq n).rem := by
        rintro x ⟨⟨m, rfl⟩, hlt⟩
        have hnm : n < m := hb_strict.lt_iff_lt.mp hlt
        exact diagSeq_cur_mem_rem U s hA hnm
      exact decides_mono ((seq n).hdec u hu_sub) htail_sub
    have hrej0 : Rejects U s (tailSet (Set.range b) (b 0)) :=
      rejects_mono hrejA ((tailSet_sub _ _).trans hB0_sub)
    let thin := thinSeq hb_strict hdec_b hrej0
    have hthin_spec : ∀ k, (thin k).idx < (thin (k + 1)).idx ∧
        (thin (k + 1)).chosen = insert (b (thin (k + 1)).idx) (thin k).chosen :=
      fun k => Classical.choose_spec (exists_thin_next hb_strict hdec_b (thin k))
    let c : ℕ → ℕ := fun k => b (thin (k + 1)).idx
    have hc_strict : StrictMono c := by
      refine strictMono_nat_of_lt_succ fun k => ?_
      exact hb_strict (hthin_spec (k + 1)).1
    have hc_mem_chosen : ∀ {j k : ℕ}, j ≤ k → c j ∈ (thin (k + 1)).chosen := by
      intro j k hjk
      induction hjk with
      | refl =>
        rw [(hthin_spec j).2]
        exact Finset.mem_insert_self _ _
      | @step m _ ih =>
        rw [(hthin_spec (m + 1)).2]
        exact Finset.mem_insert_of_mem ih
    let B : Set ℕ := Set.range c
    have hB_inf : B.Infinite := Set.infinite_range_of_injective hc_strict.injective
    have hB_sub_B0 : B ⊆ Set.range b := by
      rintro _ ⟨k, rfl⟩
      exact ⟨(thin (k + 1)).idx, rfl⟩
    have hB_sub_A : B ⊆ A := hB_sub_B0.trans hB0_sub
    refine ⟨B, hB_inf, hB_sub_A, Or.inr ?_⟩
    intro Y hY hYU
    obtain ⟨N, hN⟩ := hU Y hY.1 hYU
    have hNle : N ≤ c N := hc_strict.id_le N
    let u : Finset ℕ := ((Finset.range (N + 1)).image c).filter (fun x => x ∈ Y)
    have hu_sub : u ⊆ (thin (N + 1)).chosen := by
      intro x hx
      have hx' := Finset.mem_filter.mp hx
      rcases Finset.mem_image.mp hx'.1 with ⟨j, hj, rfl⟩
      exact hc_mem_chosen (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    let D : Set ℕ := tailSet B (c N)
    have hD_inf : D.Infinite := tailSet_infinite hB_inf (c N)
    have hD_sub : D ⊆ tailSet (Set.range b) (b (thin (N + 1)).idx) :=
      tailSet_mono hB_sub_B0 le_rfl
    refine (thin (N + 1)).hrej u hu_sub D hD_inf hD_sub ?_
    intro Z hZ
    refine hN Z hZ.1 ?_
    intro n hn
    have hn_not_D : n ∉ D := fun h => not_lt_of_ge (le_trans hn.le hNle) h.2
    constructor
    · intro hnZ
      rcases hZ.2.2 hnZ with hsu | hDmem
      · rw [Finset.coe_union, Set.mem_union] at hsu
        rcases hsu with hs | hu_mem
        · exact hY.2.1 hs
        · exact (Finset.mem_filter.mp hu_mem).2
      · exact (hn_not_D hDmem).elim
    · intro hnY
      rcases hY.2.2 hnY with hs | hBmem
      · exact hZ.2.1 (by rw [Finset.coe_union]; exact Or.inl hs)
      · rcases hBmem with ⟨j, rfl⟩
        have hjle : j ≤ N := by
          by_contra hgt
          have hNj : N < j := Nat.lt_of_not_ge hgt
          have : c N < c j := hc_strict hNj
          omega
        have hmem_u : c j ∈ u := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hjle), rfl⟩, hnY⟩
        exact hZ.2.1 (by rw [Finset.coe_union]; exact Or.inr hmem_u)
  · unfold Rejects at hrejA
    push Not at hrejA
    rcases hrejA with ⟨B, hBinf, hBA, hBacc⟩
    exact ⟨B, hBinf, hBA, Or.inl hBacc⟩

end OMA.P_mo_76280

theorem OMA.solution : type_of% @OMA.S_mo_76280.main :=
  OMA.P_mo_76280.main_proof
