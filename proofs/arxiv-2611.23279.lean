import OMAStatements.S_arxiv_2611_23279

open Set OMA.S_arxiv_2611_23279

private lemma deriv_eq_of_hasDerivWithinAt_Icc {f : ℝ → ℝ} {a b x y : ℝ}
    (hx : x ∈ Ioo a b) (h : HasDerivWithinAt f y (Icc a b) x) : deriv f x = y := by
  have hmem : Icc a b ∈ nhds x := Icc_mem_nhds hx.1 hx.2
  exact (h.hasDerivAt hmem).deriv

private lemma G_eq_of_isMaxOn {g : ℝ → ℝ → ℝ} {sm sp c s : ℝ}
    (hs : s ∈ Icc sm sp) (hmax : IsMaxOn (fun t => g t c) (Icc sm sp) s) :
    G g sm sp c = g s c := by
  dsimp only [G]
  apply le_antisymm
  · refine csSup_le ⟨g s c, ⟨s, hs, rfl⟩⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hmax ht
  · refine le_csSup ?_ ⟨s, hs, rfl⟩
    refine ⟨g s c, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hmax ht

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_23279.main := by
  intro sm sp cL cR hsmsp hcLcR g gs gss gc hg_cont hgs_deriv hgss_deriv hgc_deriv hT1 hT2 hT3 hT4
  have hpart1 :
      ∀ c ∈ Icc cL cR, ∃ s ∈ Ioo sm sp, gs s c = 0 ∧ IsMaxOn (fun t => g t c) (Icc sm sp) s ∧
        ∀ t ∈ Icc sm sp, gs t c = 0 → t = s := by
    intro c hc
    have hgs_cont : ContinuousOn (fun t => gs t c) (Icc sm sp) := fun t ht =>
      (hgss_deriv t ht c hc).continuousWithinAt
    have hgs_anti : StrictAntiOn (fun t => gs t c) (Icc sm sp) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc sm sp) hgs_cont ?_
      intro t ht
      rw [interior_Icc] at ht
      rw [deriv_eq_of_hasDerivWithinAt_Icc ht (hgss_deriv t (Ioo_subset_Icc_self ht) c hc)]
      exact hT1 t (Ioo_subset_Icc_self ht) c hc
    have h0mem : (0 : ℝ) ∈ Icc (gs sp c) (gs sm c) := ⟨(hT2 c hc).2.le, (hT2 c hc).1.le⟩
    obtain ⟨s, hsIcc, hgs0⟩ := intermediate_value_Icc' hsmsp.le hgs_cont h0mem
    have hs_ne_sm : s ≠ sm := by
      intro h
      subst h
      linarith [(hT2 c hc).1]
    have hs_ne_sp : s ≠ sp := by
      intro h
      subst h
      linarith [(hT2 c hc).2]
    have hsIoo : s ∈ Ioo sm sp := ⟨lt_of_le_of_ne hsIcc.1 (Ne.symm hs_ne_sm), lt_of_le_of_ne hsIcc.2 hs_ne_sp⟩
    have hg_cont_c : ContinuousOn (fun t => g t c) (Icc sm sp) := fun t ht =>
      (hgs_deriv t ht c hc).continuousWithinAt
    have hmono_left : MonotoneOn (fun t => g t c) (Icc sm s) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc sm s)
        (hg_cont_c.mono (Icc_subset_Icc_right hsIcc.2)) ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        have htIoo : t ∈ Ioo sm sp := ⟨ht.1, ht.2.trans hsIoo.2⟩
        exact ((hgs_deriv t (Ioo_subset_Icc_self htIoo) c hc).hasDerivAt
          (Icc_mem_nhds htIoo.1 htIoo.2)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have htIoo : t ∈ Ioo sm sp := ⟨ht.1, ht.2.trans hsIoo.2⟩
        rw [deriv_eq_of_hasDerivWithinAt_Icc htIoo (hgs_deriv t (Ioo_subset_Icc_self htIoo) c hc)]
        have : gs s c < gs t c := hgs_anti (Ioo_subset_Icc_self htIoo) hsIcc ht.2
        linarith
    have hanti_right : AntitoneOn (fun t => g t c) (Icc s sp) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc s sp)
        (hg_cont_c.mono (Icc_subset_Icc_left hsIcc.1)) ?_ ?_
      · intro t ht
        rw [interior_Icc] at ht
        have htIoo : t ∈ Ioo sm sp := ⟨hsIoo.1.trans ht.1, ht.2⟩
        exact ((hgs_deriv t (Ioo_subset_Icc_self htIoo) c hc).hasDerivAt
          (Icc_mem_nhds htIoo.1 htIoo.2)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have htIoo : t ∈ Ioo sm sp := ⟨hsIoo.1.trans ht.1, ht.2⟩
        rw [deriv_eq_of_hasDerivWithinAt_Icc htIoo (hgs_deriv t (Ioo_subset_Icc_self htIoo) c hc)]
        have : gs t c < gs s c := hgs_anti hsIcc (Ioo_subset_Icc_self htIoo) ht.1
        linarith
    have hmax : IsMaxOn (fun t => g t c) (Icc sm sp) s := by
      intro t ht
      rcases le_total t s with hts | hst
      · exact hmono_left ⟨ht.1, hts⟩ ⟨hsIcc.1, le_rfl⟩ hts
      · exact hanti_right ⟨le_rfl, hsIcc.2⟩ ⟨hst, ht.2⟩ hst
    have huniq : ∀ t ∈ Icc sm sp, gs t c = 0 → t = s := fun t ht hgt =>
      hgs_anti.injOn ht hsIcc (hgt.trans hgs0.symm)
    exact ⟨s, hsIoo, hgs0, hmax, huniq⟩
  have hpart2 : ContinuousOn (G g sm sp) (Icc cL cR) := by
    have hKcomp : IsCompact (Icc sm sp ×ˢ Icc cL cR) := isCompact_Icc.prod isCompact_Icc
    have hunif : UniformContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc sm sp ×ˢ Icc cL cR) :=
      hKcomp.uniformContinuousOn_of_continuous hg_cont
    rw [Metric.uniformContinuousOn_iff] at hunif
    intro c hc
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδpos, hδ⟩ := hunif ε hε
    refine ⟨δ, hδpos, fun c' hc' hdist => ?_⟩
    obtain ⟨s, hsIoo, _, hmax, _⟩ := hpart1 c hc
    obtain ⟨s', hs'Ioo, _, hmax', _⟩ := hpart1 c' hc'
    have hs : s ∈ Icc sm sp := Ioo_subset_Icc_self hsIoo
    have hs' : s' ∈ Icc sm sp := Ioo_subset_Icc_self hs'Ioo
    rw [G_eq_of_isMaxOn hs' hmax', G_eq_of_isMaxOn hs hmax, Real.dist_eq, abs_lt]
    have h1 : |g s' c' - g s' c| < ε := by
      have hp : dist (s', c') (s', c) < δ := by
        rw [Prod.dist_eq]
        simpa [dist_self] using hdist
      simpa [Real.dist_eq] using hδ (s', c') ⟨hs', hc'⟩ (s', c) ⟨hs', hc⟩ hp
    have h2 : |g s c' - g s c| < ε := by
      have hp : dist (s, c') (s, c) < δ := by
        rw [Prod.dist_eq]
        simpa [dist_self] using hdist
      simpa [Real.dist_eq] using hδ (s, c') ⟨hs, hc'⟩ (s, c) ⟨hs, hc⟩ hp
    have hle1 : g s' c ≤ g s c := hmax hs'
    have hle2 : g s c' ≤ g s' c' := hmax' hs
    rw [abs_lt] at h1 h2
    constructor <;> linarith
  have hpart3 : StrictMonoOn (G g sm sp) (Icc cL cR) := by
    intro c1 hc1 c2 hc2 hlt
    obtain ⟨s1, hs1Ioo, _, hmax1, _⟩ := hpart1 c1 hc1
    obtain ⟨s2, hs2Ioo, _, hmax2, _⟩ := hpart1 c2 hc2
    have hs1 : s1 ∈ Icc sm sp := Ioo_subset_Icc_self hs1Ioo
    have hs2 : s2 ∈ Icc sm sp := Ioo_subset_Icc_self hs2Ioo
    have hgc_cont : ContinuousOn (fun u => g s1 u) (Icc cL cR) := fun u hu =>
      (hgc_deriv s1 hs1 u hu).continuousWithinAt
    have hgc_mono : StrictMonoOn (fun u => g s1 u) (Icc cL cR) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc cL cR) hgc_cont ?_
      intro u hu
      rw [interior_Icc] at hu
      rw [deriv_eq_of_hasDerivWithinAt_Icc hu (hgc_deriv s1 hs1 u (Ioo_subset_Icc_self hu))]
      exact hT4 s1 hs1 u (Ioo_subset_Icc_self hu)
    rw [G_eq_of_isMaxOn hs1 hmax1, G_eq_of_isMaxOn hs2 hmax2]
    exact (hgc_mono hc1 hc2 hlt).trans_le (hmax2 hs1)
  have hGL_neg : G g sm sp cL < 0 := by
    obtain ⟨sL, hsLIoo, _, hmaxL, _⟩ := hpart1 cL ⟨le_rfl, hcLcR.le⟩
    rw [G_eq_of_isMaxOn (Ioo_subset_Icc_self hsLIoo) hmaxL]
    exact hT3.1 sL (Ioo_subset_Icc_self hsLIoo)
  have hGR_pos : 0 < G g sm sp cR := by
    obtain ⟨sR, hsRIoo, _, hmaxR, _⟩ := hpart1 cR ⟨hcLcR.le, le_rfl⟩
    obtain ⟨s₀, hs₀, hs₀pos⟩ := hT3.2
    rw [G_eq_of_isMaxOn (Ioo_subset_Icc_self hsRIoo) hmaxR]
    exact hs₀pos.trans_le (hmaxR hs₀)
  have hpart4 :
      ∃ c ∈ Ioo cL cR, G g sm sp c = 0 ∧ ∀ c' ∈ Icc cL cR, G g sm sp c' = 0 → c' = c := by
    obtain ⟨c, hcIcc, hGc0⟩ := intermediate_value_Icc hcLcR.le hpart2 ⟨hGL_neg.le, hGR_pos.le⟩
    have hc_ne_L : c ≠ cL := by
      intro h
      subst h
      linarith
    have hc_ne_R : c ≠ cR := by
      intro h
      subst h
      linarith
    have hcIoo : c ∈ Ioo cL cR := ⟨lt_of_le_of_ne hcIcc.1 (Ne.symm hc_ne_L), lt_of_le_of_ne hcIcc.2 hc_ne_R⟩
    have huniq : ∀ c' ∈ Icc cL cR, G g sm sp c' = 0 → c' = c := fun c' hc' hGc' =>
      hpart3.injOn hc' hcIcc (hGc'.trans hGc0.symm)
    exact ⟨c, hcIoo, hGc0, huniq⟩
  refine ⟨hpart1, hpart2, hpart3, hpart4, ?_⟩
  obtain ⟨c, hcIoo, hGc0, hc_uniq⟩ := hpart4
  have hcIcc : c ∈ Icc cL cR := Ioo_subset_Icc_self hcIoo
  obtain ⟨s, hsIoo, hgs0, hmax, hs_uniq⟩ := hpart1 c hcIcc
  have hsIcc : s ∈ Icc sm sp := Ioo_subset_Icc_self hsIoo
  have hgc0 : g s c = 0 := by
    rw [← G_eq_of_isMaxOn hsIcc hmax]
    exact hGc0
  refine ⟨s, hsIoo, c, hcIoo, hGc0, hgc0, hgs0, hT1 s hsIcc c hcIcc, hT4 s hsIcc c hcIcc, ?_⟩
  intro s' hs' c' hc' hgs'0 hgss'0
  obtain ⟨s1, hs1Ioo, _, hmax1, hs1_uniq⟩ := hpart1 c' hc'
  have hs'eq : s' = s1 := hs1_uniq s' hs' hgss'0
  have hGc'0 : G g sm sp c' = 0 := by
    rw [G_eq_of_isMaxOn (Ioo_subset_Icc_self hs1Ioo) hmax1, ← hs'eq]
    exact hgs'0
  have hc'eq : c' = c := hc_uniq c' hc' hGc'0
  subst hc'eq
  exact ⟨hs_uniq s' hs' hgss'0, rfl⟩
