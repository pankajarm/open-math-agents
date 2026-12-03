import OMAStatements.S_mo_56853
import Mathlib

namespace OMA.W208

open MeasureTheory ProbabilityTheory Set

theorem cdf_cont (m : Measure ℝ) [IsProbabilityMeasure m] [NullSingletonClass m] : Continuous (cdf m) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hmono : Monotone (cdf m) := monotone_cdf m
  rw [hmono.continuousAt_iff_leftLim_eq_rightLim, (cdf m).rightLim_eq]
  have h1 := (cdf m).measure_singleton x
  rw [measure_cdf, measure_singleton] at h1
  have h2 : cdf m x - Function.leftLim (cdf m) x ≤ 0 := ENNReal.ofReal_eq_zero.mp h1.symm
  have h3 : Function.leftLim (cdf m) x ≤ cdf m x := hmono.leftLim_le le_rfl
  linarith

theorem pit (m : Measure ℝ) [IsProbabilityMeasure m] [NullSingletonClass m] :
    m.map (cdf m) = volume.restrict (Icc 0 1) := by
  have hc := cdf_cont m
  have hmono : Monotone (cdf m) := monotone_cdf m
  have hmeas : Measurable (cdf m) := hc.measurable
  have : IsFiniteMeasure (volume.restrict (Icc (0:ℝ) 1)) := by
    constructor; rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
    simp
  refine Measure.ext_of_Iic _ _ (fun a => ?_)
  rw [Measure.map_apply hmeas measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge a 0 with ha | ha
  · have e1 : cdf m ⁻¹' Iic a = ∅ := by
      ext x; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le ha (cdf_nonneg m x)
    have e2 : Iic a ∩ Icc (0:ℝ) 1 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]
      intro h; linarith [h.1, h.2.1]
    rw [e1, e2]; simp
  rcases le_or_gt 1 a with ha1 | ha1
  · have e1 : cdf m ⁻¹' Iic a = univ := by
      ext x; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      exact (cdf_le_one m x).trans ha1
    have e2 : Iic a ∩ Icc (0:ℝ) 1 = Icc 0 1 := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h.2.trans ha1, h⟩
    rw [e1, e2, Real.volume_Icc]; simp
  · have e2 : Iic a ∩ Icc (0:ℝ) 1 = Icc 0 a := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      constructor
      · intro h; exact ⟨h.2.1, h.1⟩
      · intro h; exact ⟨h.2, h.1, h.2.trans ha1.le⟩
    rw [e2, Real.volume_Icc, sub_zero]
    set S := cdf m ⁻¹' Iic a with hS
    have hcl : IsClosed S := isClosed_Iic.preimage hc
    obtain ⟨y, hy⟩ : ∃ y, a < cdf m y := by
      have := (tendsto_cdf_atTop m).eventually (lt_mem_nhds ha1)
      exact this.exists
    have hbdd : BddAbove S := by
      refine ⟨y, fun x hx => ?_⟩
      by_contra hxy
      push Not at hxy
      have := hmono hxy.le
      simp only [hS, mem_preimage, mem_Iic] at hx
      linarith
    rcases S.eq_empty_or_nonempty with hem | hne
    · rw [hem, measure_empty]
      by_contra hpos
      have ha0 : 0 < a := by
        rcases ha.lt_or_eq with h | h
        · exact h
        · exfalso; apply hpos; rw [← h]; simp
      obtain ⟨z, hz⟩ := ((tendsto_cdf_atBot m).eventually (gt_mem_nhds ha0)).exists
      have : z ∈ S := by simp only [hS, mem_preimage, mem_Iic]; exact hz.le
      rw [hem] at this; exact this
    · set b := sSup S
      have hb : b ∈ S := hcl.csSup_mem hne hbdd
      have hbS : S = Iic b := by
        ext x
        constructor
        · intro hx; exact le_csSup hbdd hx
        · intro hx
          have hb' : cdf m b ≤ a := hb
          show cdf m x ≤ a
          exact (hmono hx).trans hb'
      have hby : b ≤ y := by
        by_contra h; push Not at h
        have := hmono h.le
        have hb' : cdf m b ≤ a := hb
        linarith
      obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc hby hc.continuousOn ⟨(hb : cdf m b ≤ a), hy.le⟩
      have hcS : c ∈ S := by simp only [hS, mem_preimage, mem_Iic]; exact hc2.le
      have hcb : c = b := le_antisymm (le_csSup hbdd hcS) hc1.1
      rw [hbS, ← ofReal_cdf, ← hcb, hc2]

end OMA.W208

theorem OMA.solution : type_of% @OMA.S_mo_56853.main := by
  intro n μ ν hμ hν _ _ γ _ _ _ _ hac
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨id, measurable_id, ?_⟩
    rw [MeasureTheory.Measure.map_id]
    ext s hs
    rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · simp [h]
    · have : s = Set.univ := by
        ext y; simp only [Set.mem_univ, iff_true]
        have : y = x := Subsingleton.elim y x
        rw [this]; exact hx
      simp [this]
  · have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      infer_instance
    obtain ⟨f, hf, hfν⟩ := MeasureTheory.Measure.exists_measurable_map_eq ν
    have he := MeasureTheory.measurableEmbedding_embeddingReal (EuclideanSpace ℝ (Fin n))
    set e := MeasureTheory.embeddingReal (EuclideanSpace ℝ (Fin n))
    set m := μ.map e with hm
    have : MeasureTheory.IsProbabilityMeasure m :=
      MeasureTheory.Measure.isProbabilityMeasure_map he.measurable.aemeasurable
    have : MeasureTheory.NullSingletonClass m := by
      constructor
      intro x
      rw [hm, he.map_apply]
      apply hac
      apply Set.Subsingleton.measure_zero
      intro a ha b hb
      exact he.injective (ha.trans hb.symm)
    set G := ProbabilityTheory.cdf m
    have hGm : Measurable G := (OMA.W208.cdf_cont m).measurable
    let g : EuclideanSpace ℝ (Fin n) → unitInterval :=
      fun x => ⟨G (e x), ProbabilityTheory.cdf_nonneg m _, ProbabilityTheory.cdf_le_one m _⟩
    have hg : Measurable g := (hGm.comp he.measurable).subtype_mk
    refine ⟨f ∘ g, hf.comp hg, ?_⟩
    rw [← MeasureTheory.Measure.map_map hf hg, ← hfν]
    congr 1
    have hv : MeasurableEmbedding (Subtype.val : unitInterval → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    rw [← hv.comap_map (μ.map g), MeasureTheory.Measure.map_map hv.measurable hg,
      show Subtype.val ∘ g = G ∘ e from rfl, ← MeasureTheory.Measure.map_map hGm he.measurable,
      ← hm, OMA.W208.pit m, unitInterval.volume_def]
    have h2 := hv.map_comap (MeasureTheory.volume : MeasureTheory.Measure ℝ)
    rw [Subtype.range_coe] at h2
    rw [← h2, hv.comap_map]
