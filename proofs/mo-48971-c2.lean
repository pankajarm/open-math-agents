import OMAStatements.S_mo_48971_c2
import Mathlib


namespace OMA.W3_mo_48971

open MeasureTheory ProbabilityTheory

theorem mix_invariant (κ : Kernel unitInterval unitInterval)
    (h0 : κ 0 = Measure.dirac 0) (h1 : κ 1 = Measure.dirac 1) (c d : ENNReal) :
    Kernel.Invariant κ (c • Measure.dirac 0 + d • Measure.dirac 1) := by
  unfold Kernel.Invariant
  ext s hs
  rw [Measure.bind_apply hs κ.aemeasurable, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac, h0, h1]
  simp

theorem interior_null (κ : Kernel unitInterval unitInterval) [IsMarkovKernel κ]
    (h0 : κ 0 = Measure.dirac 0) (h1 : κ 1 = Measure.dirac 1)
    (hpos : ∀ x : unitInterval, x ≠ 0 → x ≠ 1 → 0 < κ x {0, 1})
    (μ : Measure unitInterval) [IsProbabilityMeasure μ] (hinv : Kernel.Invariant κ μ) :
    μ ({0, 1} : Set unitInterval)ᶜ = 0 := by
  set B : Set unitInterval := {0, 1} with hBdef
  have hB : MeasurableSet B := (Set.toFinite B).measurableSet
  have hT : MeasurableSet Bᶜ := hB.compl
  have key : μ Bᶜ = ∫⁻ x, κ x Bᶜ ∂μ := by
    conv_lhs => rw [← hinv]
    rw [Measure.bind_apply hT κ.aemeasurable]
  have hzero : ∫⁻ x in B, κ x Bᶜ ∂μ = 0 := by
    rw [setLIntegral_congr_fun hB (g := fun _ => (0 : ENNReal)) (fun x hx => by
      rcases hx with hx | hx
      · subst hx; rw [h0]; simp [B]
      · rw [Set.mem_singleton_iff] at hx; subst hx; rw [h1]; simp [B])]
    simp
  have hsplit : μ Bᶜ = ∫⁻ x in Bᶜ, κ x Bᶜ ∂μ := by
    rw [key, ← lintegral_add_compl (fun x => κ x Bᶜ) hB, hzero, zero_add]
  have hone : ∫⁻ x in Bᶜ, (κ x Bᶜ + κ x B) ∂μ = μ Bᶜ := by
    have : ∀ x, κ x Bᶜ + κ x B = 1 := fun x => by
      rw [add_comm, measure_add_measure_compl hB, measure_univ]
    simp only [this, lintegral_one, Measure.restrict_apply_univ]
  rw [lintegral_add_left (κ.measurable_coe hT)] at hone
  have hfin : ∫⁻ x in Bᶜ, κ x Bᶜ ∂μ ≠ ⊤ := by
    rw [← hsplit]; exact measure_ne_top μ _
  have hB0 : ∫⁻ x in Bᶜ, κ x B ∂μ = 0 := by
    have h2 : ∫⁻ x in Bᶜ, κ x Bᶜ ∂μ + ∫⁻ x in Bᶜ, κ x B ∂μ = ∫⁻ x in Bᶜ, κ x Bᶜ ∂μ + 0 := by
      rw [add_zero, hone, hsplit]
    exact (ENNReal.add_right_inj hfin).1 h2
  rw [lintegral_eq_zero_iff (κ.measurable_coe hB), Filter.EventuallyEq,
    ae_restrict_iff' hT] at hB0
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hB0] with x hx hxT
  have hx' := hx hxT
  simp only [Pi.zero_apply] at hx'
  have hne0 : x ≠ 0 := fun h => hxT (by simp [B, h])
  have hne1 : x ≠ 1 := fun h => hxT (by simp [B, h])
  exact (hpos x hne0 hne1).ne' hx'

theorem decomp (μ : Measure unitInterval) [IsProbabilityMeasure μ]
    (h : μ ({0, 1} : Set unitInterval)ᶜ = 0) :
    μ = μ {0} • Measure.dirac 0 + μ {1} • Measure.dirac 1 := by
  have h01 : (0 : unitInterval) ≠ 1 := by
    intro e; have := congrArg Subtype.val e; norm_num at this
  ext s hs
  rw [← measure_inter_conull h]
  simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  by_cases a : (0 : unitInterval) ∈ s <;> by_cases b : (1 : unitInterval) ∈ s
  · have : s ∩ {0, 1} = {0, 1} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · exact fun hx => hx.2
      · rintro (rfl | rfl) <;> simp_all
    rw [this, Set.insert_eq, measure_union (by simpa using h01) (measurableSet_singleton _)]
    simp [a, b]
  · have : s ∩ {0, 1} = {0} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hx, rfl | rfl⟩; · rfl
        · exact absurd hx b
      · rintro rfl; simp_all
    rw [this]; simp [a, b]
  · have : s ∩ {0, 1} = {1} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hx, rfl | rfl⟩
        · exact absurd hx a
        · rfl
      · rintro rfl; simp_all
    rw [this]; simp [a, b]
  · have : s ∩ {0, 1} = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro hx (rfl | rfl)
      · exact a hx
      · exact b hx
    rw [this]; simp [a, b]

end OMA.W3_mo_48971

theorem OMA.solution : type_of% @OMA.S_mo_48971_c2.main := by
  intro κ hκ h0 h1 hpos μ hμ
  constructor
  · intro hinv
    have hc := OMA.W3_mo_48971.interior_null κ h0 h1 hpos μ hinv
    have hd := OMA.W3_mo_48971.decomp μ hc
    have htot : μ {0} + μ {1} = 1 := by
      have := congrArg (fun m : MeasureTheory.Measure unitInterval => m Set.univ) hd
      simpa using this.symm
    have hf0 : μ {0} ≠ ⊤ := MeasureTheory.measure_ne_top μ _
    have hf1 : μ {1} ≠ ⊤ := MeasureTheory.measure_ne_top μ _
    have hr : (μ {0}).toReal + (μ {1}).toReal = 1 := by
      rw [← ENNReal.toReal_add hf0 hf1, htot, ENNReal.toReal_one]
    refine ⟨(μ {0}).toReal, ENNReal.toReal_nonneg, ?_, ?_⟩
    · linarith [(μ {1}).toReal_nonneg]
    · rw [ENNReal.ofReal_toReal hf0, show 1 - (μ {0}).toReal = (μ {1}).toReal by linarith,
        ENNReal.ofReal_toReal hf1]
      exact hd
  · rintro ⟨p, -, -, rfl⟩
    exact OMA.W3_mo_48971.mix_invariant κ h0 h1 _ _
