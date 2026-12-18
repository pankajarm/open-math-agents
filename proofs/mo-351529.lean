import OMAStatements.S_mo_351529

namespace OMA.S_mo_351529

open Finset MvPolynomial
noncomputable section

private lemma remainder_unique {σ K : Type} [Field K] [DecidableEq σ] (I : Ideal (MvPolynomial σ K))
    (m : TermOrder σ) {p r₁ r₂ : MvPolynomial σ K}
    (h₁ : remainder I m p r₁) (h₂ : remainder I m p r₂) : r₁ = r₂ := by
  by_contra hne
  have hdiff_ne : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hne
  have hdiff_mem : r₁ - r₂ ∈ I := by
    have : r₁ - r₂ = (p - r₂) - (p - r₁) := by ring
    rw [this]
    exact I.sub_mem h₂.1 h₁.1
  have hd_mem : m.degree (r₁ - r₂) ∈ (r₁ - r₂).support :=
    m.degree_mem_support hdiff_ne
  have hsub : (r₁ - r₂).support ⊆ r₁.support ∪ r₂.support := by
    intro t ht
    rw [mem_support_iff] at ht
    rw [Finset.mem_union, mem_support_iff, mem_support_iff]
    by_contra h
    push Not at h
    rw [coeff_sub, h.1, h.2, sub_self] at ht
    exact ht rfl
  rcases Finset.mem_union.mp (hsub hd_mem) with hr1 | hr2
  · exact h₁.2 _ hr1 (r₁ - r₂) hdiff_mem hdiff_ne le_rfl
  · exact h₂.2 _ hr2 (r₁ - r₂) hdiff_mem hdiff_ne le_rfl

private lemma exists_remainder {σ K : Type} [Field K] [DecidableEq σ] (I : Ideal (MvPolynomial σ K))
    (m : TermOrder σ) : ∀ p : MvPolynomial σ K, ∃ r : MvPolynomial σ K, remainder I m p r := by
  have hwf : ∀ s : m.syn, ∀ p : MvPolynomial σ K,
      (p ≠ 0 → m.toSyn (m.degree p) ≤ s) → ∃ r, remainder I m p r := by
    intro s
    induction s using WellFoundedLT.induction with
    | ind s ih =>
      intro p hp
      by_cases hp0 : p = 0
      · subst hp0
        exact ⟨0, by simp [remainder]⟩
      · let d := m.degree p
        have hds : m.toSyn d ≤ s := hp hp0
        by_cases hstd : standard I m d
        · let p' := p - monomial d (coeff d p)
          by_cases hp'0 : p' = 0
          · refine ⟨p, by rw [sub_self]; exact I.zero_mem, ?_⟩
            intro t ht
            have hpeq : p = monomial d (coeff d p) := sub_eq_zero.mp hp'0
            rw [hpeq] at ht
            have htd : t = d := by
              rw [mem_support_iff, coeff_monomial] at ht
              by_contra hne
              rw [if_neg (Ne.symm hne)] at ht
              exact ht rfl
            rw [htd]
            exact hstd
          · have hlt : m.toSyn (m.degree p') < m.toSyn d := by
              have hmem : m.degree p' ∈ p'.support := m.degree_mem_support hp'0
              rw [mem_support_iff, coeff_sub, coeff_monomial] at hmem
              have hne_d : m.degree p' ≠ d := by
                intro heq
                rw [heq, if_pos rfl, sub_self] at hmem
                exact hmem rfl
              rw [if_neg (Ne.symm hne_d), sub_zero] at hmem
              have hle : m.toSyn (m.degree p') ≤ m.toSyn d :=
                m.le_degree (mem_support_iff.mpr hmem)
              exact lt_of_le_of_ne hle (fun h => hne_d (m.toSyn.injective h))
            obtain ⟨r', hr'⟩ := ih (m.toSyn (m.degree p')) (lt_of_lt_of_le hlt hds) p' (fun _ => le_rfl)
            refine ⟨monomial d (coeff d p) + r', ?_, ?_⟩
            · have heq : p - (monomial d (coeff d p) + r') = p' - r' := by dsimp [p']; ring
              rw [heq]
              exact hr'.1
            · intro t ht
              rw [mem_support_iff, coeff_add, coeff_monomial] at ht
              by_cases htd : t = d
              · rw [htd]; exact hstd
              · rw [if_neg (Ne.symm htd), zero_add] at ht
                exact hr'.2 t (mem_support_iff.mpr ht)
        · unfold standard at hstd
          push Not at hstd
          obtain ⟨g, hgI, hg0, hdg_le⟩ := hstd
          let u : ExpVec σ := d - m.degree g
          have hu_add : u + m.degree g = d := tsub_add_cancel_of_le hdg_le
          let c : K := coeff d p / m.leadingCoeff g
          let p' := p - monomial u c * g
          have hlc_ne : m.leadingCoeff g ≠ 0 := m.leadingCoeff_ne_zero_iff.mpr hg0
          have hcoeff_mul : ∀ t : ExpVec σ, coeff t (monomial u c * g) =
              if u ≤ t then c * coeff (t - u) g else 0 := by
            intro t
            rw [coeff_monomial_mul']
          have hp'_lt : p' ≠ 0 → m.toSyn (m.degree p') < m.toSyn d := by
            intro hp'0
            have hmem : m.degree p' ∈ p'.support := m.degree_mem_support hp'0
            rw [mem_support_iff, coeff_sub] at hmem
            have hle : m.toSyn (m.degree p') ≤ m.toSyn d := by
              by_contra hgt
              push Not at hgt
              have hcp : coeff (m.degree p') p = 0 := by
                by_contra hne
                exact not_lt_of_ge (m.le_degree (mem_support_iff.mpr hne)) hgt
              have hcg : coeff (m.degree p') (monomial u c * g) = 0 := by
                rw [hcoeff_mul]
                split_ifs with hule
                · have hgt_g : m.toSyn (m.degree g) < m.toSyn (m.degree p' - u) := by
                    by_contra hle_g
                    push Not at hle_g
                    have hadd : m.toSyn (u + (m.degree p' - u)) ≤ m.toSyn (u + m.degree g) := by
                      rw [map_add, map_add]
                      exact add_le_add le_rfl hle_g
                    rw [add_tsub_cancel_of_le hule, hu_add] at hadd
                    exact not_lt_of_ge hadd hgt
                  have hzero : coeff (m.degree p' - u) g = 0 := by
                    by_contra hne
                    exact not_lt_of_ge (m.le_degree (mem_support_iff.mpr hne)) hgt_g
                  rw [hzero, mul_zero]
                · rfl
              rw [hcp, hcg, sub_zero] at hmem
              exact hmem rfl
            have hne_d : m.degree p' ≠ d := by
              intro heq
              rw [heq, hcoeff_mul] at hmem
              have hule : u ≤ d := by
                rw [← hu_add]; exact le_self_add
              rw [if_pos hule] at hmem
              have hdu : d - u = m.degree g := by
                rw [← hu_add, add_tsub_cancel_left]
              rw [hdu] at hmem
              have hlc : coeff (m.degree g) g = m.leadingCoeff g := rfl
              rw [hlc] at hmem
              have hmul : c * m.leadingCoeff g = coeff d p := div_mul_cancel₀ _ hlc_ne
              rw [hmul, sub_self] at hmem
              exact hmem rfl
            exact lt_of_le_of_ne hle (fun h => hne_d (m.toSyn.injective h))
          by_cases hp'0 : p' = 0
          · refine ⟨0, ?_, by simp⟩
            rw [sub_zero]
            have hpeq : p = monomial u c * g := sub_eq_zero.mp hp'0
            rw [hpeq]
            exact I.mul_mem_left _ hgI
          · obtain ⟨r', hr'⟩ := ih (m.toSyn (m.degree p')) (lt_of_lt_of_le (hp'_lt hp'0) hds) p' (fun _ => le_rfl)
            refine ⟨r', ?_, hr'.2⟩
            have heq : p - r' = monomial u c * g + (p' - r') := by dsimp [p']; ring
            rw [heq]
            exact I.add_mem (I.mul_mem_left _ hgI) hr'.1
  intro p
  exact hwf (m.toSyn (m.degree p)) p (fun _ => le_rfl)

private lemma exists_avoid_nonzero_linforms {K V : Type} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V]
    (L : List (V →ₗ[K] K)) (hL : ∀ f ∈ L, f ≠ 0) :
    ∃ v : V, ∀ f ∈ L, f v ≠ 0 := by
  classical
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons f fs ih =>
    obtain ⟨v, hv⟩ := ih (fun g hg => hL g (List.mem_cons_of_mem f hg))
    by_cases hfv : f v ≠ 0
    · refine ⟨v, ?_⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hgs
      · exact hfv
      · exact hv g hgs
    · push Not at hfv
      have hfne : f ≠ 0 := hL f (List.mem_cons_self)
      have hex_w : ∃ w : V, f w ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hfne (LinearMap.ext hall)
      obtain ⟨w, hfw⟩ := hex_w
      let bad : Finset K := insert 0 (fs.toFinset.image (fun g => -(g v) / g w))
      obtain ⟨lam, hlam⟩ := Infinite.exists_notMem_finset bad
      refine ⟨v + lam • w, ?_⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hgs
      · rw [map_add, map_smul, smul_eq_mul, hfv, zero_add]
        have hlam0 : lam ≠ 0 := fun h => hlam (h ▸ Finset.mem_insert_self 0 _)
        exact mul_ne_zero hlam0 hfw
      · rw [map_add, map_smul, smul_eq_mul]
        intro hzero
        by_cases hgw : g w = 0
        · rw [hgw, mul_zero, add_zero] at hzero
          exact hv g hgs hzero
        · have hlam_eq : lam = -(g v) / g w := by
            have : lam * g w = -(g v) := eq_neg_of_add_eq_zero_right hzero
            exact eq_div_of_mul_eq hgw this
          apply hlam
          apply Finset.mem_insert_of_mem
          rw [Finset.mem_image]
          exact ⟨g, List.mem_toFinset.mpr hgs, hlam_eq.symm⟩

end
end OMA.S_mo_351529

theorem OMA.solution : type_of% @OMA.S_mo_351529.main := by
  open OMA.S_mo_351529 Finset MvPolynomial in
  intro σ K _ _ I
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Existence and uniqueness of normal form map
    intro m
    let f : MvPolynomial σ K → MvPolynomial σ K :=
      fun p => Classical.choose (exists_remainder I m p)
    have hf : ∀ p, remainder I m p (f p) :=
      fun p => Classical.choose_spec (exists_remainder I m p)
    let F : NFMap σ K :=
      { toFun := f
        map_add' := fun p q => by
          apply remainder_unique I m (hf (p + q))
          refine ⟨?_, ?_⟩
          · have : p + q - (f p + f q) = (p - f p) + (q - f q) := by ring
            rw [this]
            exact I.add_mem (hf p).1 (hf q).1
          · intro t ht
            rw [mem_support_iff, coeff_add] at ht
            by_cases h1 : coeff t (f p) ≠ 0
            · exact (hf p).2 t (mem_support_iff.mpr h1)
            · push Not at h1
              rw [h1, zero_add] at ht
              exact (hf q).2 t (mem_support_iff.mpr ht)
        map_smul' := fun c p => by
          apply remainder_unique I m (hf (c • p))
          refine ⟨?_, ?_⟩
          · simp only [RingHom.id_apply]
            rw [← smul_sub, smul_eq_C_mul]
            exact I.mul_mem_left (C c) (hf p).1
          · intro t ht
            simp only [RingHom.id_apply, mem_support_iff, coeff_smul, smul_eq_mul] at ht
            exact (hf p).2 t (mem_support_iff.mpr (right_ne_zero_of_mul ht)) }
    refine ⟨F, hf, ?_⟩
    intro F' hF'
    exact LinearMap.ext (fun p => remainder_unique I m (hF' p) (hf p))
  · -- Part 2: Gröbner characterization of remainder
    intro m G hG F hF p r
    have hstd_iff : ∀ t : ExpVec σ, standard I m t ↔ ∀ g ∈ G, ¬ m.degree g ≤ t := by
      intro t
      constructor
      · intro hstd g hg
        exact hstd g (hG.1 g hg).1 (hG.1 g hg).2
      · intro hnot f hfI hf0 hle
        obtain ⟨g, hgG, hgle⟩ := hG.2 f hfI hf0
        exact hnot g hgG (le_trans hgle hle)
    constructor
    · rintro rfl
      exact ⟨(hF p).1, fun t ht => (hstd_iff t).mp ((hF p).2 t ht)⟩
    · rintro ⟨hsub, hnot⟩
      exact remainder_unique I m (hF p) ⟨hsub, fun t ht => (hstd_iff t).mpr (hnot t ht)⟩
  · -- Part 3: Support budget, positions, work, and one-term optimality
    intro T m F hF
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      have hpeq : p = ∑ t ∈ T, coeff t p • monomial t (1 : K) := by
        ext s
        rw [coeff_sum]
        simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq']
        split_ifs with hs
        · rfl
        · by_contra hne
          exact hs (hp (mem_support_iff.mpr hne))
      have hFp : F p = ∑ t ∈ T, coeff t p • row F t := by
        conv_lhs => rw [hpeq]
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro t _
        rw [map_smul]
        rfl
      refine ⟨hFp, ?_⟩
      intro s hs
      rw [hFp, mem_support_iff, coeff_sum] at hs
      have hex : ∃ t ∈ T, coeff s (coeff t p • row F t) ≠ 0 := by
        by_contra hall
        push Not at hall
        rw [Finset.sum_eq_zero hall] at hs
        exact hs rfl
      obtain ⟨t, htT, htne⟩ := hex
      rw [coeff_smul, smul_eq_mul] at htne
      exact Finset.mem_biUnion.mpr ⟨t, htT, mem_support_iff.mpr (right_ne_zero_of_mul htne)⟩
    · exact Finset.card_biUnion_le
    · intro hone
      refine ⟨?_, ?_⟩
      · calc work F T = ∑ t ∈ T, (row F t).support.card := rfl
          _ ≤ ∑ _t ∈ T, 1 := Finset.sum_le_sum (fun t ht => hone t ht)
          _ = T.card := by simp
      · intro m' F' hF'
        apply Finset.sum_le_sum
        intro t ht
        by_cases h0 : row F t = 0
        · rw [h0, support_zero, Finset.card_empty]
          exact Nat.zero_le _
        · have hnotI : monomial t (1 : K) ∉ I := by
            intro hmem
            have hrem0 : remainder I m (monomial t 1) 0 := ⟨by simpa using hmem, by simp⟩
            exact h0 (remainder_unique I m (hF (monomial t 1)) hrem0)
          have h0' : row F' t ≠ 0 := by
            intro hzero
            have hmem := (hF' (monomial t 1)).1
            change monomial t 1 - row F' t ∈ I at hmem
            rw [hzero, sub_zero] at hmem
            exact hnotI hmem
          have hpos' : 1 ≤ (row F' t).support.card :=
            Finset.one_le_card.mpr (MvPolynomial.support_nonempty.mpr h0')
          exact le_trans (hone t ht) hpos'
  · -- Part 4: Minimizers over W and universal input over infinite K
    intro T W hW F hF
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨m, hmW, hmin⟩ := Finset.exists_min_image W (fun m => work (F m) T) hW
      exact ⟨m, hmW, hmin⟩
    · obtain ⟨m, hmW, hmin⟩ := Finset.exists_min_image W (fun m => (positions (F m) T).card) hW
      exact ⟨m, hmW, hmin⟩
    · intro hInf
      let V := T → K
      let eForm : T → (V →ₗ[K] K) := fun t => LinearMap.proj t
      let posForm : ∀ (m : TermOrder σ), ExpVec σ → (V →ₗ[K] K) := fun m s =>
        { toFun := fun v => ∑ t : T, v t * coeff s (row (F m) t.1)
          map_add' := fun v₁ v₂ => by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro t _
            exact add_mul (v₁ t) (v₂ t) _
          map_smul' := fun c v => by
            simp only [RingHom.id_apply, smul_eq_mul]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro t _
            change (c * v t) * coeff s (row (F m) t.1) = c * (v t * coeff s (row (F m) t.1))
            ring }
      let L₁ : List (V →ₗ[K] K) := (Finset.univ : Finset T).toList.map eForm
      let L₂ : List (V →ₗ[K] K) :=
        W.toList.flatMap fun m => (positions (F m) T).toList.map (posForm m)
      have hL_ne : ∀ f ∈ L₁ ++ L₂, f ≠ 0 := by
        intro f hf
        rw [List.mem_append] at hf
        rcases hf with hf1 | hf2
        · rw [List.mem_map] at hf1
          obtain ⟨t, _, rfl⟩ := hf1
          intro hzero
          have h1 : eForm t (fun _ => (1 : K)) = 0 := by rw [hzero]; rfl
          exact one_ne_zero h1
        · rw [List.mem_flatMap] at hf2
          obtain ⟨m, _, hf2⟩ := hf2
          rw [List.mem_map] at hf2
          obtain ⟨s, hs, rfl⟩ := hf2
          rw [Finset.mem_toList] at hs
          obtain ⟨t, htT, hts⟩ := Finset.mem_biUnion.mp hs
          intro hzero
          have h1 : posForm m s (Pi.single ⟨t, htT⟩ (1 : K)) = 0 := by rw [hzero]; rfl
          simp only [posForm, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, ite_mul, one_mul,
            zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
          exact (mem_support_iff.mp hts) h1
      obtain ⟨v, hv⟩ := exists_avoid_nonzero_linforms (L₁ ++ L₂) hL_ne
      let p : MvPolynomial σ K := ∑ t : T, v t • monomial t.1 (1 : K)
      have hp_supp : p.support = T := by
        ext s
        rw [mem_support_iff]
        dsimp [p]
        rw [coeff_sum]
        simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
        by_cases hs : s ∈ T
        · have hsum : (∑ t ∈ T.attach, if t.1 = s then v t else 0) = v ⟨s, hs⟩ := by
            rw [Finset.sum_eq_single ⟨s, hs⟩]
            · simp
            · intro b _ hne
              rw [if_neg (fun h => hne (Subtype.ext h))]
            · intro h; exact absurd (Finset.mem_attach T ⟨s, hs⟩) h
          rw [hsum]
          have hne : v ⟨s, hs⟩ ≠ 0 :=
            hv (eForm ⟨s, hs⟩) (List.mem_append_left L₂
              (List.mem_map.mpr ⟨⟨s, hs⟩, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩))
          exact ⟨fun _ => hs, fun _ => hne⟩
        · have hsum : (∑ t ∈ T.attach, if t.1 = s then v t else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro b _
            rw [if_neg (fun h : b.1 = s => hs (h ▸ b.2))]
          rw [hsum]
          exact ⟨fun h => absurd rfl h, fun h => absurd h hs⟩
      refine ⟨p, hp_supp, ?_⟩
      intro m hmW
      apply Finset.Subset.antisymm
      · intro s hs
        rw [mem_support_iff] at hs
        have hFp : F m p = ∑ t : T, v t • row (F m) t.1 := by
          dsimp [p]
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro t _
          rw [map_smul]
          rfl
        rw [hFp, coeff_sum] at hs
        have hex : ∃ t : T, coeff s (v t • row (F m) t.1) ≠ 0 := by
          by_contra hall
          push Not at hall
          rw [Finset.sum_eq_zero (fun t _ => hall t)] at hs
          exact hs rfl
        obtain ⟨t, htne⟩ := hex
        rw [coeff_smul, smul_eq_mul] at htne
        exact Finset.mem_biUnion.mpr ⟨t.1, t.2, mem_support_iff.mpr (right_ne_zero_of_mul htne)⟩
      · intro s hs
        rw [mem_support_iff]
        have hFp : F m p = ∑ t : T, v t • row (F m) t.1 := by
          dsimp [p]
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro t _
          rw [map_smul]
          rfl
        rw [hFp, coeff_sum]
        have hmem : posForm m s ∈ L₁ ++ L₂ := by
          apply List.mem_append_right L₁
          rw [List.mem_flatMap]
          refine ⟨m, Finset.mem_toList.mpr hmW, ?_⟩
          rw [List.mem_map]
          exact ⟨s, Finset.mem_toList.mpr hs, rfl⟩
        simpa [posForm, coeff_smul, smul_eq_mul] using hv (posForm m s) hmem
