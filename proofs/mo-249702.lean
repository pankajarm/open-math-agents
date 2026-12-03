import OMAStatements.S_mo_249702
import Mathlib

open Set in
theorem OMA.aux249702_local (γ : ℝ → ℝ × ℝ) (hc : ContinuousOn γ (Icc 0 1))
    (q : ℝ → ℝ) (hq : ContinuousOn q (Icc 0 1))
    (hqγ : ∀ s t, q s = q t → (γ s).2 = (γ t).2)
    (t0 : ℝ) (ht0 : t0 ∈ Ioo (0 : ℝ) 1) (hmax : ∀ t ∈ Icc (0 : ℝ) 1, q t ≤ q t0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, s ≠ t ∧ (γ s).2 = (γ t).2 ∧
      dist (γ s) (γ t0) < ε ∧ dist (γ t) (γ t0) < ε := by
  obtain ⟨h0, h1⟩ := ht0
  have hcw : ContinuousWithinAt γ (Icc 0 1) t0 := hc t0 ⟨h0.le, h1.le⟩
  obtain ⟨δ, hδ, hδγ⟩ := Metric.continuousWithinAt_iff.mp hcw ε hε
  set s1 := max (t0 / 2) (t0 - δ / 2) with hs1
  set t1 := min ((t0 + 1) / 2) (t0 + δ / 2) with ht1
  have hs1a : t0 / 2 ≤ s1 := le_max_left _ _
  have hs1b : t0 - δ / 2 ≤ s1 := le_max_right _ _
  have hs1c : s1 < t0 := max_lt (by linarith) (by linarith)
  have ht1a : t1 ≤ (t0 + 1) / 2 := min_le_left _ _
  have ht1b : t1 ≤ t0 + δ / 2 := min_le_right _ _
  have ht1c : t0 < t1 := lt_min (by linarith) (by linarith)
  have hs1I : s1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have ht1I : t1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hnear : ∀ t, s1 ≤ t → t ≤ t1 → t ∈ Icc (0 : ℝ) 1 ∧ dist (γ t) (γ t0) < ε := by
    intro t ha hb
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine ⟨htI, hδγ htI ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  rcases le_or_gt (q t1) (q s1) with hle | hlt
  · have hsub : Icc t0 t1 ⊆ Icc (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hivt := intermediate_value_Icc' ht1c.le (hq.mono hsub)
    obtain ⟨t, ht, hqt⟩ := hivt ⟨hle, hmax s1 hs1I⟩
    obtain ⟨htI, htd⟩ := hnear t (by linarith [ht.1]) ht.2
    obtain ⟨hsI, hsd⟩ := hnear s1 le_rfl (by linarith)
    exact ⟨s1, hsI, t, htI, by linarith [ht.1], (hqγ _ _ hqt).symm, hsd, htd⟩
  · have hsub : Icc s1 t0 ⊆ Icc (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hivt := intermediate_value_Icc hs1c.le (hq.mono hsub)
    obtain ⟨s, hs, hqs⟩ := hivt ⟨hlt.le, hmax t1 ht1I⟩
    obtain ⟨hsI, hsd⟩ := hnear s hs.1 (by linarith [hs.2])
    obtain ⟨htI, htd⟩ := hnear t1 (by linarith) le_rfl
    exact ⟨s, hsI, t1, htI, by linarith [hs.2], hqγ _ _ hqs, hsd, htd⟩

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_249702.main := by
  intro γ hc hinj h0 h1 chords
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (γ s).2 = (γ t).2 →
      |(γ t).1 - (γ s).1| ∈ chords := by
    intro s hs t ht hst
    rcases le_total (γ s).1 (γ t).1 with h | h
    · refine ⟨abs_nonneg _, s, hs, t, ht, ?_⟩
      rw [abs_of_nonneg (by linarith)]
      ext
      · rfl
      · simp [hst]
    · refine ⟨abs_nonneg _, t, ht, s, hs, ?_⟩
      rw [abs_of_nonpos (by linarith)]
      ext
      · simp
      · simp [hst]
  refine ⟨?_, ?_, ?_⟩
  · -- compactness
    let F : ℝ × ℝ → ℝ × ℝ := fun p => γ p.2 - γ p.1
    have hF : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
      refine (hc.comp continuousOn_snd ?_).sub (hc.comp continuousOn_fst ?_)
      · intro p hp; exact hp.2
      · intro p hp; exact hp.1
    have hC : IsClosed {v : ℝ × ℝ | 0 ≤ v.1 ∧ v.2 = 0} :=
      (isClosed_le continuous_const continuous_fst).inter (isClosed_eq continuous_snd continuous_const)
    have hK : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ F ⁻¹' {v : ℝ × ℝ | 0 ≤ v.1 ∧ v.2 = 0}) :=
      (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
        (hF.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) hC) inter_subset_left
    have himg := hK.image_of_continuousOn (f := fun p => (F p).1)
      (continuous_fst.comp_continuousOn (hF.mono inter_subset_left))
    convert himg using 1
    ext d
    constructor
    · rintro ⟨hd, s, hs, t, ht, hst⟩
      refine ⟨(s, t), ⟨⟨hs, ht⟩, ?_⟩, ?_⟩
      · show 0 ≤ (γ t - γ s).1 ∧ (γ t - γ s).2 = 0
        rw [hst]; exact ⟨hd, rfl⟩
      · show (γ t - γ s).1 = d
        rw [hst]
    · rintro ⟨⟨s, t⟩, ⟨⟨hs, ht⟩, hv⟩, rfl⟩
      have hv' : 0 ≤ (γ t - γ s).1 ∧ (γ t - γ s).2 = 0 := hv
      refine ⟨hv'.1, s, hs, t, ht, ?_⟩
      ext
      · rfl
      · exact hv'.2
  · refine ⟨zero_le_one, 0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [h0, h1]; simp
  · -- small chords
    have key : ∀ q : ℝ → ℝ, ContinuousOn q (Icc 0 1) → (∀ s t, q s = q t → (γ s).2 = (γ t).2) →
        ∀ t0 ∈ Ioo (0 : ℝ) 1, (∀ t ∈ Icc (0 : ℝ) 1, q t ≤ q t0) →
        0 ∈ closure (chords \ {0}) := by
      intro q hq hqγ t0 ht0 hmax
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨s, hs, t, ht, hne, hst, hsd, htd⟩ :=
        OMA.aux249702_local γ hc q hq hqγ t0 ht0 hmax (ε / 3) (by linarith)
      refine ⟨|(γ t).1 - (γ s).1|, ⟨hmem s hs t ht hst, ?_⟩, ?_⟩
      · intro hz
        rw [mem_singleton_iff, abs_eq_zero, sub_eq_zero] at hz
        apply hne
        apply hinj hs ht
        ext
        · exact hz.symm
        · exact hst
      · rw [dist_zero_left, Real.norm_eq_abs, abs_abs]
        have h3 : dist (γ s) (γ t) < 2 * (ε / 3) := by
          calc dist (γ s) (γ t) ≤ dist (γ s) (γ t0) + dist (γ t) (γ t0) := dist_triangle_right _ _ _
            _ < ε / 3 + ε / 3 := add_lt_add hsd htd
            _ = 2 * (ε / 3) := by ring
        have h4 : dist (γ s).1 (γ t).1 ≤ dist (γ s) (γ t) := by
          rw [Prod.dist_eq]; exact le_max_left _ _
        rw [Real.dist_eq, abs_sub_comm] at h4
        linarith
    have hg : ContinuousOn (fun t => (γ t).2) (Icc 0 1) := continuous_snd.comp_continuousOn hc
    obtain ⟨tM, htM, hM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hg
    by_cases hMi : tM ∈ Ioo (0 : ℝ) 1
    · exact key (fun t => (γ t).2) hg (fun s t h => h) tM hMi (fun t ht => hM ht)
    · have hMval : (γ tM).2 = 0 := by
        rcases eq_or_lt_of_le htM.1 with h | h
        · rw [← h, h0]
        · rcases eq_or_lt_of_le htM.2 with h' | h'
          · rw [h', h1]
          · exact absurd ⟨h, h'⟩ hMi
      have hle : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).2 ≤ 0 := fun t ht => hMval ▸ hM ht
      obtain ⟨tm, htm, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hg
      by_cases hmi : tm ∈ Ioo (0 : ℝ) 1
      · refine key (fun t => -(γ t).2) hg.neg (fun s t h => by linarith) tm hmi ?_
        intro t ht
        have := hm ht
        have h' : (γ tm).2 ≤ (γ t).2 := this
        show -(γ t).2 ≤ -(γ tm).2
        linarith
      · have hmval : (γ tm).2 = 0 := by
          rcases eq_or_lt_of_le htm.1 with h | h
          · rw [← h, h0]
          · rcases eq_or_lt_of_le htm.2 with h' | h'
            · rw [h', h1]
            · exact absurd ⟨h, h'⟩ hmi
        have hge : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (γ t).2 := fun t ht => hmval ▸ hm ht
        refine key (fun t => (γ t).2) hg (fun s t h => h) (1 / 2) ⟨by norm_num, by norm_num⟩ ?_
        intro t ht
        have a1 := hle t ht
        have a2 := hge (1 / 2) ⟨by norm_num, by norm_num⟩
        show (γ t).2 ≤ (γ (1 / 2)).2
        linarith
