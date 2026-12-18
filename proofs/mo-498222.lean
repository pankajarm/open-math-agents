import OMAStatements.S_mo_498222

open OMA.S_mo_498222

open Classical in
private lemma dense_lower_bound_or_incompat (P : ForcingPoset) (W : WellOrder)
    (hclosed : IsHereditarilyClosed P W) (f : W.Idx → P.Carrier)
    (hchain : ∀ i j : W.Idx, W.lt i j → P.le (f j) (f i)) :
    IsDense P (fun p => (∀ i : W.Idx, P.le p (f i)) ∨
      (∃ i : W.Idx, ∀ q : P.Carrier, P.le q p → ¬ P.le q (f i))) := by
  intro p
  by_cases hincompat : ∃ d : P.Carrier, P.le d p ∧
      ∃ i : W.Idx, ∀ q : P.Carrier, P.le q d → ¬ P.le q (f i)
  · obtain ⟨d, hdp, i, hi⟩ := hincompat
    exact ⟨d, Or.inr ⟨i, hi⟩, hdp⟩
  · -- For every d ≤ p and every i, there exists q ≤ d with q ≤ f i
    have hcompat : ∀ d : P.Carrier, P.le d p → ∀ i : W.Idx,
        ∃ q : P.Carrier, P.le q d ∧ P.le q (f i) := by
      intro d hdp i
      exact Classical.byContradiction fun hno =>
        hincompat ⟨d, hdp, i, fun q hqd hqfi => hno ⟨q, hqd, hqfi⟩⟩
    -- Build a descending W-chain g below p with g i ≤ f i by well-founded recursion on W.wf
    let P_step : W.Idx → Type := fun i =>
      { g : (j : W.Idx) → W.lt j i → P.Carrier //
        (∀ j hj, P.le (g j hj) p) ∧
        (∀ j hj, P.le (g j hj) (f j)) ∧
        (∀ j₁ hj₁ j₂ hj₂, W.lt j₁ j₂ → P.le (g j₂ hj₂) (g j₁ hj₁)) }
    -- Actually easier: use WellFounded.fix to produce g : W.Idx → { x : P.Carrier // P.le x p ∧ P.le x (f i) }?
    -- Better: carry the chain property on initial segments via Classical.choose on the recursion!
    -- Even simpler: build a function F : (i : W.Idx) → P.Carrier using WellFounded.fix
    -- where at step i, given rec : (j : W.Idx) → W.lt j i → P.Carrier:
    -- if rec is a descending chain below p on initSeg W i, pick a lower bound c ≤ p of rec,
    -- then pick q ≤ c with q ≤ f i; otherwise pick p.
    let step : (i : W.Idx) → ((j : W.Idx) → W.lt j i → P.Carrier) → P.Carrier := fun i rec =>
      if h : (∀ j hj, P.le (rec j hj) p) ∧
          (∀ j₁ hj₁ j₂ hj₂, W.lt j₁ j₂ → P.le (rec j₂ hj₂) (rec j₁ hj₁)) then
        let c : P.Carrier :=
          if hne : ∃ j : W.Idx, W.lt j i then
            Classical.choose (hclosed.2 i (fun a => rec a.val a.property)
              ⟨fun _ => trivial, fun a b hab => h.2 a.val a.property b.val b.property hab⟩)
          else p
        have hc_le_p : P.le c p := by
          dsimp only [c]
          split
          · rename_i hne
            obtain ⟨j₀, hj₀⟩ := hne
            have hspec := Classical.choose_spec
              (hclosed.2 i (fun a => rec a.val a.property)
                ⟨fun _ => trivial, fun a b hab => h.2 a.val a.property b.val b.property hab⟩)
            exact P.le_trans (hspec.2 ⟨j₀, hj₀⟩) (h.1 j₀ hj₀)
          · exact P.le_refl p
        Classical.choose (hcompat c hc_le_p i)
      else p
    let g : W.Idx → P.Carrier := W.wf.fix step
    have hg_prop : ∀ i : W.Idx,
        P.le (g i) p ∧ P.le (g i) (f i) ∧ ∀ j : W.Idx, W.lt j i → P.le (g i) (g j) := by
      intro i
      refine W.wf.induction (C := fun i => P.le (g i) p ∧ P.le (g i) (f i) ∧ ∀ j : W.Idx, W.lt j i → P.le (g i) (g j)) i ?_
      intro i ih
      have hcond : (∀ j (hj : W.lt j i), P.le (g j) p) ∧
          (∀ j₁ (hj₁ : W.lt j₁ i) j₂ (hj₂ : W.lt j₂ i), W.lt j₁ j₂ → P.le (g j₂) (g j₁)) :=
        ⟨fun j hj => (ih j hj).1, fun j₁ _ j₂ hj₂ hlt => (ih j₂ hj₂).2.2 j₁ hlt⟩
      have hgi : g i = step i (fun j _ => g j) := W.wf.fix_eq step i
      rw [hgi]
      dsimp only [step]
      rw [dif_pos hcond]
      let c : P.Carrier :=
        if hne : ∃ j : W.Idx, W.lt j i then
          Classical.choose (hclosed.2 i (fun a => g a.val)
            ⟨fun _ => trivial, fun a b hab => hcond.2 a.val a.property b.val b.property hab⟩)
        else p
      have hc_le_p : P.le c p := by
        dsimp only [c]
        split
        · rename_i hne
          obtain ⟨j₀, hj₀⟩ := hne
          have hspec := Classical.choose_spec
            (hclosed.2 i (fun a => g a.val)
              ⟨fun _ => trivial, fun a b hab => hcond.2 a.val a.property b.val b.property hab⟩)
          exact P.le_trans (hspec.2 ⟨j₀, hj₀⟩) (hcond.1 j₀ hj₀)
        · exact P.le_refl p
      have hc_le_g : ∀ j : W.Idx, W.lt j i → P.le c (g j) := by
        intro j hj
        have hne : ∃ j : W.Idx, W.lt j i := ⟨j, hj⟩
        dsimp only [c]
        rw [dif_pos hne]
        have hspec := Classical.choose_spec
          (hclosed.2 i (fun a => g a.val)
            ⟨fun _ => trivial, fun a b hab => hcond.2 a.val a.property b.val b.property hab⟩)
        exact hspec.2 ⟨j, hj⟩
      have hq := Classical.choose_spec (hcompat c hc_le_p i)
      refine ⟨P.le_trans hq.1 hc_le_p, hq.2, fun j hj => P.le_trans hq.1 (hc_le_g j hj)⟩
    by_cases hne : Nonempty W.Idx
    · obtain ⟨i₀⟩ := hne
      have hg_chain : IsDescChain P (fun _ => True) W g :=
        ⟨fun _ => trivial, fun i j hij => (hg_prop j).2.2 i hij⟩
      obtain ⟨b, _, hb⟩ := hclosed.1 g hg_chain
      refine ⟨b, Or.inl (fun i => P.le_trans (hb i) (hg_prop i).2.1),
        P.le_trans (hb i₀) (hg_prop i₀).1⟩
    · refine ⟨p, Or.inl (fun i => False.elim (hne ⟨i⟩)), P.le_refl p⟩

theorem OMA.solution : type_of% @OMA.S_mo_498222.main := by
  intro iter D G W hD hG
  have hpart1 : IsDense (quotientPoset iter G) (sliceSet iter G D) := by
    intro r
    let E : iter.P.Carrier → Prop := fun p =>
      (∃ d : iter.R.Carrier, D d ∧ iter.R.le d r.val ∧ iter.P.le p (iter.π d)) ∨
      (∀ q : iter.P.Carrier, iter.P.le q p → ¬ iter.P.le q (iter.π r.val))
    have hE_dense : IsDense iter.P E := by
      intro p
      by_cases hcompat : ∃ q : iter.P.Carrier, iter.P.le q p ∧ iter.P.le q (iter.π r.val)
      · obtain ⟨q, hqp, hqr⟩ := hcompat
        let r' := iter.restrict q r.val hqr
        obtain ⟨d, hDd, hdr'⟩ := hD r'
        have hdr : iter.R.le d r.val := iter.R.le_trans hdr' (iter.restrict_le q r.val hqr)
        have hπd : iter.P.le (iter.π d) p := by
          have h1 := iter.π_mono hdr'
          rw [iter.π_restrict q r.val hqr] at h1
          exact iter.P.le_trans h1 hqp
        exact ⟨iter.π d, Or.inl ⟨d, hDd, hdr, iter.P.le_refl _⟩, hπd⟩
      · exact ⟨p, Or.inr (fun q hqp hqr => hcompat ⟨q, hqp, hqr⟩), iter.P.le_refl p⟩
    obtain ⟨p, hGp, hEp⟩ := hG.2 E hE_dense
    rcases hEp with ⟨d, hDd, hdr, hpπd⟩ | hincompat
    · have hGπd : G (iter.π d) := hG.1.2.1 p (iter.π d) hGp hpπd
      exact ⟨⟨d, hGπd⟩, hDd, hdr⟩
    · obtain ⟨q, _, hqp, hqr⟩ := hG.1.2.2 p (iter.π r.val) hGp r.property
      exact False.elim (hincompat q hqp hqr)
  have hpart2 : IsHereditarilyClosed iter.P W → IsClosedFor iter.P G W := by
    intro hclosed f hf
    have hE_dense := dense_lower_bound_or_incompat iter.P W hclosed f hf.2
    obtain ⟨b, hGb, hEb⟩ := hG.2 _ hE_dense
    rcases hEb with hlb | ⟨i, hincompat⟩
    · exact ⟨b, hGb, hlb⟩
    · obtain ⟨q, _, hqb, hqfi⟩ := hG.1.2.2 b (f i) hGb (hf.1 i)
      exact False.elim (hincompat q hqb hqfi)
  refine ⟨hpart1, hpart2, ?_⟩
  intro hclosed hDclosed hDopen f hf
  by_cases hne : Nonempty W.Idx
  · obtain ⟨i₀⟩ := hne
    let E : iter.P.Carrier → Prop := fun p =>
      (∃ b : iter.R.Carrier, D b ∧ iter.P.le p (iter.π b) ∧ ∀ i : W.Idx, iter.R.le b (f i).val) ∨
      (∃ i : W.Idx, ∀ q : iter.P.Carrier, iter.P.le q p → ¬ iter.P.le q (iter.π (f i).val))
    have hE_dense : IsDense iter.P E := by
      intro p
      have hπchain : ∀ i j : W.Idx, W.lt i j → iter.P.le (iter.π (f j).val) (iter.π (f i).val) :=
        fun i j hij => iter.π_mono (hf.2 i j hij)
      obtain ⟨q₀, hq₀E, hq₀p⟩ :=
        dense_lower_bound_or_incompat iter.P W hclosed (fun i => iter.π (f i).val) hπchain p
      rcases hq₀E with hlb | hincompat
      · let f' : W.Idx → iter.R.Carrier := fun i => iter.restrict q₀ (f i).val (hlb i)
        have hf'_chain : IsDescChain iter.R D W f' :=
          ⟨fun i => hDopen (f i).val q₀ (hlb i) (hf.1 i),
           fun i j hij => iter.restrict_mono (hlb j) (hlb i) (iter.P.le_refl q₀) (hf.2 i j hij)⟩
        obtain ⟨b, hDb, hb⟩ := hDclosed f' hf'_chain
        have hb_f : ∀ i : W.Idx, iter.R.le b (f i).val :=
          fun i => iter.R.le_trans (hb i) (iter.restrict_le q₀ (f i).val (hlb i))
        have hπb_p : iter.P.le (iter.π b) p := by
          have h1 := iter.π_mono (hb i₀)
          rw [iter.π_restrict q₀ (f i₀).val (hlb i₀)] at h1
          exact iter.P.le_trans h1 hq₀p
        exact ⟨iter.π b, Or.inl ⟨b, hDb, iter.P.le_refl _, hb_f⟩, hπb_p⟩
      · exact ⟨q₀, Or.inr hincompat, hq₀p⟩
    obtain ⟨p, hGp, hEp⟩ := hG.2 E hE_dense
    rcases hEp with ⟨b, hDb, hpπb, hbf⟩ | ⟨i, hincompat⟩
    · have hGπb : G (iter.π b) := hG.1.2.1 p (iter.π b) hGp hpπb
      exact ⟨⟨b, hGπb⟩, hDb, hbf⟩
    · obtain ⟨q, _, hqp, hqfi⟩ := hG.1.2.2 p (iter.π (f i).val) hGp (f i).property
      exact False.elim (hincompat q hqp hqfi)
  · -- W.Idx is empty: just need any element of D_G
    have hE_ne : IsDense iter.P (fun p => ∃ r : iter.R.Carrier, iter.P.le p (iter.π r)) := by
      intro p
      obtain ⟨r, hr⟩ := iter.π_surj_below p
      exact ⟨iter.π r, ⟨r, iter.P.le_refl _⟩, hr⟩
    obtain ⟨p, hGp, r, hpr⟩ := hG.2 _ hE_ne
    have hGr : G (iter.π r) := hG.1.2.1 p (iter.π r) hGp hpr
    obtain ⟨d, hDd, _⟩ := hpart1 ⟨r, hGr⟩
    exact ⟨d, hDd, fun i => False.elim (hne ⟨i⟩)⟩
