import OMAStatements.S_mo_353331

open OMA.S_mo_353331

private lemma omega1_eq_ord : omega1 = (Cardinal.aleph.{0} 1).ord := by
  rw [omega1, Cardinal.ord_aleph]

private lemma cof_omega1 : omega1.cof = Cardinal.aleph.{0} 1 := by
  rw [omega1_eq_ord]
  exact (Cardinal.isRegular_aleph_one).cof_eq

private lemma omega1_isSuccLimit : Order.IsSuccLimit omega1 := by
  rw [omega1_eq_ord]
  exact Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)

private lemma iSup_lt_omega1 (f : ℕ → Ordinal.{0}) (hf : ∀ n, f n < omega1) :
    (⨆ n : ℕ, f n) < omega1 := by
  apply Ordinal.iSup_lt_of_lt_cof _ hf
  rw [cof_omega1, Cardinal.mk_nat]
  exact Cardinal.aleph0_lt_aleph_one

private lemma isClub_Ioo (α₀ : Ordinal.{0}) (hα₀ : α₀ < omega1) :
    IsClub (Set.Ioo α₀ omega1) := by
  refine ⟨fun _ h => h.2, ?_, ?_⟩
  · intro α hα
    refine ⟨Order.succ (max α α₀), ⟨?_, ?_⟩, ?_⟩
    · exact lt_of_le_of_lt (le_max_right α α₀) (Order.lt_succ _)
    · exact omega1_isSuccLimit.succ_lt (max_lt hα hα₀)
    · exact lt_of_le_of_lt (le_max_left α α₀) (Order.lt_succ _)
  · intro α hα ⟨β, hβ, hβα⟩ _
    exact ⟨lt_trans hβ.1 hβα, hα⟩

private lemma isClub_iInter (C : ℕ → Set Ordinal.{0}) (hC : ∀ n, IsClub (C n)) :
    IsClub (⋂ n : ℕ, C n) := by
  refine ⟨fun α hα => (hC 0).1 α (Set.mem_iInter.mp hα 0), ?_, ?_⟩
  · intro α hα
    have hstep : ∀ (n : ℕ) (γ : Ordinal.{0}), γ < omega1 → ∃ β ∈ C n, γ < β ∧ β < omega1 := by
      intro n γ hγ
      obtain ⟨β, hβC, hγβ⟩ := (hC n).2.1 γ hγ
      exact ⟨β, hβC, hγβ, (hC n).1 β hβC⟩
    let next : ℕ → { γ : Ordinal.{0} // γ < omega1 } → { γ : Ordinal.{0} // γ < omega1 } :=
      fun k x =>
        let h := hstep k.unpair.1 x.1 x.2
        ⟨h.choose, h.choose_spec.2.2⟩
    let seq : ℕ → { γ : Ordinal.{0} // γ < omega1 } :=
      Nat.rec ⟨α, hα⟩ (fun k x => next k x)
    have hseq_lt : ∀ k : ℕ, (seq k).1 < (seq (k + 1)).1 := by
      intro k
      exact (hstep k.unpair.1 (seq k).1 (seq k).2).choose_spec.2.1
    have hseq_mem : ∀ k : ℕ, (seq (k + 1)).1 ∈ C k.unpair.1 := by
      intro k
      exact (hstep k.unpair.1 (seq k).1 (seq k).2).choose_spec.1
    have hseq_mono : StrictMono (fun k => (seq k).1) := strictMono_nat_of_lt_succ hseq_lt
    let δ : Ordinal.{0} := ⨆ k : ℕ, (seq k).1
    have hδ_lt : δ < omega1 := iSup_lt_omega1 (fun k => (seq k).1) (fun k => (seq k).2)
    have hle_δ : ∀ k : ℕ, (seq k).1 < δ := fun k =>
      (hseq_lt k).trans_le (le_ciSup Ordinal.bddAbove_of_small (k + 1))
    refine ⟨δ, Set.mem_iInter.mpr fun n => ?_, ?_⟩
    · apply (hC n).2.2 δ hδ_lt
      · refine ⟨(seq (Nat.pair n 0 + 1)).1, ?_, hle_δ (Nat.pair n 0 + 1)⟩
        have := hseq_mem (Nat.pair n 0)
        rwa [Nat.unpair_pair] at this
      · intro γ hγ
        have hex : ∃ m : ℕ, γ < (seq m).1 := by
          by_contra hall
          push_neg at hall
          exact not_le_of_gt hγ (ciSup_le' hall)
        obtain ⟨m, hm⟩ := hex
        let k := Nat.pair n m
        have hmk : m ≤ k := Nat.right_le_pair n m
        have hlt : γ < (seq (k + 1)).1 := hm.trans (hseq_mono (Nat.lt_succ_of_le hmk))
        refine ⟨(seq (k + 1)).1, ?_, hlt, hle_δ (k + 1)⟩
        have := hseq_mem k
        rwa [Nat.unpair_pair] at this
    · exact hle_δ 0
  · intro α hα ⟨β, hβ, hβα⟩ hlim
    rw [Set.mem_iInter]
    intro n
    apply (hC n).2.2 α hα ⟨β, Set.mem_iInter.mp hβ n, hβα⟩
    intro γ hγ
    obtain ⟨β', hβ', hγβ', hβ'α⟩ := hlim γ hγ
    exact ⟨β', Set.mem_iInter.mp hβ' n, hγβ', hβ'α⟩

private lemma isClub_inter (C1 C2 : Set Ordinal.{0}) (h1 : IsClub C1) (h2 : IsClub C2) :
    IsClub (C1 ∩ C2) := by
  have heq : C1 ∩ C2 = ⋂ n : ℕ, if n = 0 then C1 else C2 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨hx1, hx2⟩ n
      split_ifs <;> assumption
    · intro h
      exact ⟨by simpa using h 0, by simpa using h 1⟩
  rw [heq]
  apply isClub_iInter
  intro n
  split_ifs <;> assumption

private lemma isClub_closed_under {F : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hF : ∀ ξ < omega1, ∀ n : ℕ, F ξ n < omega1) :
    IsClub { α : Ordinal.{0} | α < omega1 ∧ ∀ ξ < α, ∀ n : ℕ, F ξ n < α } := by
  refine ⟨fun _ h => h.1, ?_, ?_⟩
  · intro α hα
    have hstep : ∀ x : { γ : Ordinal.{0} // γ < omega1 },
        ∃ y : { γ : Ordinal.{0} // γ < omega1 },
          x.1 < y.1 ∧ ∀ ξ < x.1, ∀ n : ℕ, F ξ n < y.1 := by
      intro x
      by_cases hx0 : x.1 = 0
      · refine ⟨⟨Order.succ x.1, omega1_isSuccLimit.succ_lt x.2⟩, Order.lt_succ x.1, fun ξ hξ => ?_⟩
        rw [hx0] at hξ
        exact absurd hξ (not_lt_of_ge zero_le')
      · have hle : Cardinal.mk (Set.Iio x.1) ≤ Cardinal.mk (ULift.{1, 0} ℕ) := by
          rw [Cardinal.mk_Iio_ordinal, Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_le]
          have hlt : x.1.card < Cardinal.aleph.{0} 1 :=
            Cardinal.lt_ord.mp (by rw [← omega1_eq_ord]; exact x.2)
          have hsucc : Cardinal.aleph.{0} 1 = Order.succ Cardinal.aleph0.{0} := by
            simpa using (Cardinal.succ_aleph (0 : Ordinal.{0})).symm
          rw [hsucc] at hlt
          exact Order.le_of_lt_succ hlt
        obtain ⟨⟨emb, hemb⟩⟩ := hle
        haveI : Nonempty (Set.Iio x.1) := ⟨⟨0, pos_iff_ne_zero.mpr hx0⟩⟩
        let g : ℕ → Set.Iio x.1 := fun m => Function.invFun emb (ULift.up m)
        have hg_surj : Function.Surjective g := fun ξ => by
          obtain ⟨⟨m⟩, hm⟩ := (Function.leftInverse_invFun hemb).surjective ξ
          exact ⟨m, hm⟩
        let sup_val : Ordinal.{0} := ⨆ m : ℕ, ⨆ n : ℕ, F (g m).1 n
        have hsup_lt : sup_val < omega1 :=
          iSup_lt_omega1 _ fun m => iSup_lt_omega1 _ fun n => hF (g m).1 ((g m).2.trans x.2) n
        refine ⟨⟨Order.succ (max x.1 sup_val), omega1_isSuccLimit.succ_lt (max_lt x.2 hsup_lt)⟩,
          lt_of_le_of_lt (le_max_left _ _) (Order.lt_succ _), fun ξ hξ n => ?_⟩
        obtain ⟨m, hm⟩ := hg_surj ⟨ξ, hξ⟩
        have h1 : F ξ n ≤ sup_val := by
          have hgm : (g m).1 = ξ := congrArg Subtype.val hm
          rw [← hgm]
          exact (le_ciSup Ordinal.bddAbove_of_small n).trans
            (le_ciSup (f := fun k => ⨆ j, F (g k).1 j) Ordinal.bddAbove_of_small m)
        exact lt_of_le_of_lt (h1.trans (le_max_right _ _)) (Order.lt_succ _)
    let seq : ℕ → { γ : Ordinal.{0} // γ < omega1 } :=
      Nat.rec ⟨α, hα⟩ (fun _ x => (hstep x).choose)
    have hseq_lt : ∀ k, (seq k).1 < (seq (k + 1)).1 := fun k => (hstep (seq k)).choose_spec.1
    have hseq_F : ∀ k, ∀ ξ < (seq k).1, ∀ n : ℕ, F ξ n < (seq (k + 1)).1 :=
      fun k => (hstep (seq k)).choose_spec.2
    let δ : Ordinal.{0} := ⨆ k : ℕ, (seq k).1
    have hδ_lt : δ < omega1 := iSup_lt_omega1 (fun k => (seq k).1) (fun k => (seq k).2)
    refine ⟨δ, ⟨hδ_lt, fun ξ hξ n => ?_⟩, ?_⟩
    · have hex : ∃ k : ℕ, ξ < (seq k).1 := by
        by_contra hall
        push_neg at hall
        exact not_le_of_gt hξ (ciSup_le' hall)
      obtain ⟨k, hk⟩ := hex
      exact (hseq_F k ξ hk n).trans_le (le_ciSup Ordinal.bddAbove_of_small (k + 1))
    · exact (hseq_lt 0).trans_le (le_ciSup Ordinal.bddAbove_of_small 1)
  · intro α hα _ hlim
    refine ⟨hα, fun ξ hξ n => ?_⟩
    obtain ⟨β, hβ, hξβ, hβα⟩ := hlim ξ hξ
    exact (hβ.2 ξ hξβ n).trans hβα

theorem OMA.solution : type_of% @OMA.S_mo_353331.main := by
  refine ⟨isClub_Ioo, isClub_iInter, ?_, ?_, ?_⟩
  · -- Part 3: Diamond → CH
    rintro ⟨A, _, hA⟩
    apply le_antisymm
    · have hcov : ∀ Y : Set (Set.Iio Ordinal.omega0.{0}),
          ∃ α : Set.Iio omega1, A α.1 = Subtype.val '' Y := by
        intro Y
        have hω0_lt : Ordinal.omega0.{0} < omega1 := by
          rw [omega1_eq_ord, ← Cardinal.ord_aleph0]
          exact Cardinal.ord_lt_ord.mpr Cardinal.aleph0_lt_aleph_one
        let X : Set Ordinal.{0} := Subtype.val '' Y
        have hX : X ⊆ Set.Iio omega1 := by
          rintro _ ⟨⟨ξ, hξ⟩, _, rfl⟩
          exact LT.lt.trans hξ hω0_lt
        have hstat := hA X hX
        obtain ⟨α, hαC, hαS⟩ := hstat (Set.Ioo Ordinal.omega0.{0} omega1) (isClub_Ioo _ hω0_lt)
        refine ⟨⟨α, hαC.2⟩, ?_⟩
        rw [← hαS.2]
        ext ξ
        simp only [X, Set.mem_inter_iff, Set.mem_Iio, and_iff_left_iff_imp]
        rintro ⟨⟨η, hη⟩, _, rfl⟩
        exact LT.lt.trans hη hαC.1
      choose φ hφ using hcov
      have hinj : Function.Injective φ := by
        intro Y1 Y2 h
        have h1 : Subtype.val '' Y1 = Subtype.val '' Y2 := by
          rw [← hφ Y1, ← hφ Y2, h]
        exact Set.image_injective.mpr Subtype.val_injective h1
      have hle := Cardinal.mk_le_of_injective hinj
      rw [Cardinal.mk_set, Cardinal.mk_Iio_ordinal, Cardinal.mk_Iio_ordinal,
          Ordinal.card_omega0, omega1_eq_ord, Cardinal.card_ord,
          ← Cardinal.lift_two.{1, 0}, ← Cardinal.lift_power, Cardinal.lift_le] at hle
      exact hle
    · rw [Cardinal.continuum]
      have hsucc : Cardinal.aleph.{0} 1 = Order.succ Cardinal.aleph0.{0} := by
        simpa using (Cardinal.succ_aleph (0 : Ordinal.{0})).symm
      rw [hsucc]
      exact Order.succ_le_of_lt (Cardinal.cantor Cardinal.aleph0.{0})
  · -- Part 4: Diamond ↔ DiamondMinus (Kunen's theorem)
    constructor
    · rintro ⟨A, hAsub, hA⟩
      refine ⟨fun α _ => A α, fun α hα _ => hAsub α hα, fun X hX C hC => ?_⟩
      obtain ⟨α, hαC, hαlt, hαeq⟩ := hA X hX C hC
      exact ⟨α, hαC, hαlt, 0, hαeq⟩
    · rintro ⟨B, _, hB⟩
      have hcard_eq : Cardinal.mk (ℕ × Set.Iio omega1) = Cardinal.mk (Set.Iio omega1) := by
        rw [Cardinal.mk_prod, Cardinal.mk_Iio_ordinal, omega1_eq_ord, Cardinal.card_ord,
            Cardinal.mk_nat]
        have h1 : Cardinal.lift.{1, 0} Cardinal.aleph0.{0} * Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) =
            Cardinal.lift.{1, 0} (Cardinal.aleph0.{0} * Cardinal.aleph.{0} 1) :=
          (Cardinal.lift_mul _ _).symm
        simpa [Cardinal.mul_eq_right (Cardinal.aleph0_le_aleph 1) (Cardinal.aleph0_le_aleph 1) Cardinal.aleph0_ne_zero]
      obtain ⟨e⟩ := Cardinal.eq.mp hcard_eq
      let D : ℕ → Ordinal.{0} → Set Ordinal.{0} := fun k α =>
        { ξ : Ordinal.{0} | ξ < α ∧ ∃ hξ : ξ < omega1, (e (k, ⟨ξ, hξ⟩)).1 ∈ B α k }
      by_contra hno
      have hnot : ∀ k : ℕ, ∃ X : Set Ordinal.{0}, X ⊆ Set.Iio omega1 ∧
          ∃ C : Set Ordinal.{0}, IsClub C ∧ ∀ α ∈ C, X ∩ Set.Iio α ≠ D k α := by
        intro k
        have hk : ¬ (∀ X : Set Ordinal.{0}, X ⊆ Set.Iio omega1 →
            IsStationary { α : Ordinal.{0} | α < omega1 ∧ X ∩ Set.Iio α = D k α }) := by
          intro hgood
          apply hno
          exact ⟨D k, fun α _ _ h => h.1, hgood⟩
        push_neg at hk
        obtain ⟨X, hX, hns⟩ := hk
        unfold IsStationary at hns
        push_neg at hns
        obtain ⟨C, hC, hdisj⟩ := hns
        exact ⟨X, hX, C, hC, fun α hαC heq => hdisj α hαC ⟨hC.1 α hαC, heq⟩⟩
      choose X hX C hC hCdisj using hnot
      let Xall : Set Ordinal.{0} :=
        { η : Ordinal.{0} | ∃ hη : η < omega1, (e.symm ⟨η, hη⟩).2.1 ∈ X (e.symm ⟨η, hη⟩).1 }
      have hXall : Xall ⊆ Set.Iio omega1 := fun _ h => h.1
      let F : Ordinal.{0} → ℕ → Ordinal.{0} := fun ξ k =>
        if hξ : ξ < omega1 then (e (k, ⟨ξ, hξ⟩)).1 else 0
      have hF : ∀ ξ < omega1, ∀ k, F ξ k < omega1 := by
        intro ξ hξ k
        simp only [F, dif_pos hξ]
        exact (e (k, ⟨ξ, hξ⟩)).2
      let Call := (⋂ k : ℕ, C k) ∩ { α : Ordinal.{0} | α < omega1 ∧ ∀ ξ < α, ∀ k, F ξ k < α }
      have hCall : IsClub Call :=
        isClub_inter _ _ (isClub_iInter C hC) (isClub_closed_under hF)
      obtain ⟨α, ⟨hαC, hαF⟩, hαlt, k, hαeq⟩ := hB Xall hXall Call hCall
      apply hCdisj k α (Set.mem_iInter.mp hαC k)
      ext ξ
      simp only [Set.mem_inter_iff, Set.mem_Iio, D, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hξX, hξα⟩
        have hξω : ξ < omega1 := hξα.trans hαlt
        refine ⟨hξα, hξω, ?_⟩
        rw [← hαeq]
        refine ⟨⟨(e (k, ⟨ξ, hξω⟩)).2, ?_⟩, ?_⟩
        · simp [Equiv.symm_apply_apply, hξX]
        · have := hαF.2 ξ hξα k
          simpa [F, dif_pos hξω] using this
      · rintro ⟨hξα, hξω, hmem⟩
        rw [← hαeq] at hmem
        obtain ⟨⟨_, hmemX⟩, _⟩ := hmem
        have hmemX' : (e.symm (e (k, ⟨ξ, hξω⟩))).2.1 ∈ X (e.symm (e (k, ⟨ξ, hξω⟩))).1 := hmemX
        simp only [Equiv.symm_apply_apply] at hmemX'
        exact ⟨hmemX', hξα⟩
  · -- Part 5: Diamond ↔ DiamondFunc
    classical
    constructor
    · rintro ⟨A, _, hA⟩
      have hcard_eq : Cardinal.mk (Set.Iio omega1 × Set.Iio omega1) = Cardinal.mk (Set.Iio omega1) := by
        rw [Cardinal.mk_prod, Cardinal.mk_Iio_ordinal, omega1_eq_ord, Cardinal.card_ord]
        have h1 : Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) * Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) =
            Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1 * Cardinal.aleph.{0} 1) :=
          (Cardinal.lift_mul _ _).symm
        simp [Cardinal.lift_id, h1, Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph 1)]
      obtain ⟨e⟩ := Cardinal.eq.mp hcard_eq
      let G : Ordinal.{0} → Ordinal.{0} → Ordinal.{0} := fun α ξ =>
        if h : ∃ η : Ordinal.{0}, ∃ hξ : ξ < omega1, ∃ hη : η < omega1,
            (e (⟨ξ, hξ⟩, ⟨η, hη⟩)).1 ∈ A α
        then h.choose else 0
      refine ⟨G, fun f hf C hC => ?_⟩
      let X : Set Ordinal.{0} :=
        { γ : Ordinal.{0} | ∃ ξ : Ordinal.{0}, ∃ hξ : ξ < omega1,
            γ = (e (⟨ξ, hξ⟩, ⟨f ξ, hf ξ hξ⟩)).1 }
      have hX : X ⊆ Set.Iio omega1 := by
        rintro _ ⟨ξ, hξ, rfl⟩
        exact (e (⟨ξ, hξ⟩, ⟨f ξ, hf ξ hξ⟩)).2
      let F : Ordinal.{0} → ℕ → Ordinal.{0} := fun ξ n =>
        if hξ : ξ < omega1 then
          if n = 0 then f ξ else (e (⟨ξ, hξ⟩, ⟨f ξ, hf ξ hξ⟩)).1
        else 0
      have hF : ∀ ξ < omega1, ∀ n, F ξ n < omega1 := by
        intro ξ hξ n
        simp only [F, dif_pos hξ]
        split_ifs
        · exact hf ξ hξ
        · exact (e (⟨ξ, hξ⟩, ⟨f ξ, hf ξ hξ⟩)).2
      let C' := C ∩ { α : Ordinal.{0} | α < omega1 ∧ ∀ ξ < α, ∀ n, F ξ n < α }
      have hC' : IsClub C' := isClub_inter C _ hC (isClub_closed_under hF)
      obtain ⟨α, ⟨hαC, hαF⟩, hαlt, hαeq⟩ := hA X hX C' hC'
      refine ⟨α, hαC, hαlt, fun ξ hξα => ?_⟩
      have hξω : ξ < omega1 := hξα.trans hαlt
      have hex : ∃ η : Ordinal.{0}, ∃ hξ : ξ < omega1, ∃ hη : η < omega1,
          (e (⟨ξ, hξ⟩, ⟨η, hη⟩)).1 ∈ A α := by
        refine ⟨f ξ, hξω, hf ξ hξω, ?_⟩
        rw [← hαeq]
        refine ⟨⟨ξ, hξω, rfl⟩, ?_⟩
        have := hαF.2 ξ hξα 1
        simpa [F, dif_pos hξω] using this
      simp only [G, dif_pos hex]
      obtain ⟨hξ', hη', hmem⟩ := hex.choose_spec
      have hmem' : (e (⟨ξ, hξ'⟩, ⟨hex.choose, hη'⟩)).1 ∈ X ∩ Set.Iio α := hαeq.symm ▸ hmem
      obtain ⟨⟨ξ0, hξ0, heq⟩, _⟩ := hmem'
      have hpair : ((⟨ξ, hξ'⟩, ⟨hex.choose, hη'⟩) : Set.Iio omega1 × Set.Iio omega1) =
          (⟨ξ0, hξ0⟩, ⟨f ξ0, hf ξ0 hξ0⟩) :=
        e.injective (Subtype.ext heq)
      have h1 : ξ = ξ0 := congrArg (fun p : Set.Iio omega1 × Set.Iio omega1 => p.1.1) hpair
      have h2 : hex.choose = f ξ0 := congrArg (fun p : Set.Iio omega1 × Set.Iio omega1 => p.2.1) hpair
      rw [h2, ← h1]
    · rintro ⟨G, hG⟩
      let A : Ordinal.{0} → Set Ordinal.{0} := fun α => { ξ : Ordinal.{0} | ξ < α ∧ G α ξ = 1 }
      refine ⟨A, fun _ _ _ h => h.1, fun X _ C hC => ?_⟩
      let f : Ordinal.{0} → Ordinal.{0} := fun ξ => if ξ ∈ X then 1 else 0
      have hf : ∀ ξ < omega1, f ξ < omega1 := by
        intro ξ _
        simp only [f]
        split_ifs
        · exact (by simpa using Ordinal.natCast_lt_omega0 1 : (1 : Ordinal.{0}) < Ordinal.omega0.{0}).trans
            (by rw [omega1_eq_ord, ← Cardinal.ord_aleph0]; exact Cardinal.ord_lt_ord.mpr Cardinal.aleph0_lt_aleph_one)
        · exact pos_iff_ne_zero.mpr (omega1_isSuccLimit.ne_bot)
      obtain ⟨α, hαC, hαlt, hαeq⟩ := hG f hf C hC
      refine ⟨α, hαC, hαlt, ?_⟩
      ext ξ
      simp only [Set.mem_inter_iff, Set.mem_Iio, A, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hξX, hξα⟩
        refine ⟨hξα, ?_⟩
        rw [← hαeq ξ hξα]
        simp [f, hξX]
      · rintro ⟨hξα, hG1⟩
        rw [← hαeq ξ hξα] at hG1
        refine ⟨?_, hξα⟩
        by_contra hξX
        simp [f, hξX] at hG1
