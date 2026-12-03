import OMAStatements.S_mo_58245
import Mathlib

open Filter MeasureTheory ProbabilityTheory Topology in
noncomputable abbrev tauEv58245 (X : Type) [MeasurableSpace X] :
    TopologicalSpace (ProbabilityMeasure X) :=
  ⨅ (s : Set X) (_ : MeasurableSet s),
    TopologicalSpace.induced (fun μ => OMA.S_mo_58245.eventReading μ s) inferInstance

open Filter MeasureTheory ProbabilityTheory Topology in
theorem tauEv58245_cont (X : Type) [MeasurableSpace X] (s : Set X) (hs : MeasurableSet s) :
    @Continuous _ _ (tauEv58245 X) inferInstance
      (fun μ => OMA.S_mo_58245.eventReading μ s) := by
  unfold tauEv58245
  refine continuous_iInf_dom (i := s) ?_
  refine continuous_iInf_dom (i := hs) ?_
  exact continuous_induced_dom

open Filter MeasureTheory ProbabilityTheory Topology in
theorem binary_reading58245 (s : Set Bool) :
    ∃ g : unitInterval → ℝ, Continuous g ∧
      (∀ p, ((OMA.S_mo_58245.binaryMeasure p : ProbabilityMeasure Bool) : Measure Bool).real s
        = g p) ∧
      ((∀ p, g p = 0) ∨ ∀ p : unitInterval, 0 < (p:ℝ) → (p:ℝ) < 1 → g p ≠ 0) := by
  classical
  have hs : MeasurableSet s := MeasurableSet.of_discrete
  by_cases h1 : true ∈ s <;> by_cases h2 : false ∈ s
  · refine ⟨fun _ => 1, continuous_const, fun p => ?_, Or.inr fun _ _ _ => one_ne_zero⟩
    exact bernoulliMeasure_real_apply_of_mem_of_mem p hs h1 h2
  · refine ⟨fun p => p, continuous_subtype_val, fun p => ?_, Or.inr fun _ h _ => h.ne'⟩
    exact bernoulliMeasure_real_apply_of_mem_of_notMem p hs h1 h2
  · refine ⟨fun p => 1 - p, continuous_const.sub continuous_subtype_val, fun p => ?_,
      Or.inr fun _ _ h => (sub_pos.2 h).ne'⟩
    exact bernoulliMeasure_real_apply_of_notMem_of_mem p hs h1 h2
  · refine ⟨fun _ => 0, continuous_const, fun p => ?_, Or.inl fun _ => rfl⟩
    show (bernoulliMeasure true false p).real s = 0
    rw [bernoulliMeasure_real_apply p hs]; simp [h1, h2]

open Filter MeasureTheory ProbabilityTheory Topology in
theorem OMA.solution : type_of% @OMA.S_mo_58245.main := by
  refine ⟨fun X _ => tauEv58245 X, fun X _ s hs => tauEv58245_cont X s hs, ?_, ?_⟩
  · intro a ha0 ha1
    show Tendsto OMA.S_mo_58245.binaryMeasure (𝓝 a)
      (@nhds _ (tauEv58245 Bool) (OMA.S_mo_58245.binaryMeasure a))
    unfold tauEv58245
    rw [nhds_iInf, tendsto_iInf]
    intro s
    rw [nhds_iInf, tendsto_iInf]
    intro hs
    rw [nhds_induced (fun μ : ProbabilityMeasure Bool => OMA.S_mo_58245.eventReading μ s),
      tendsto_comap_iff]
    obtain ⟨g, hg, hgeq, hg0⟩ := binary_reading58245 s
    have hfun : ((fun μ => OMA.S_mo_58245.eventReading μ s) ∘ OMA.S_mo_58245.binaryMeasure) =
        fun p => (g p, decide (g p = 0)) := by
      funext p
      simp only [Function.comp, OMA.S_mo_58245.eventReading, hgeq]
    have hfa : OMA.S_mo_58245.eventReading (OMA.S_mo_58245.binaryMeasure a) s =
        (g a, decide (g a = 0)) := congrFun hfun a
    rw [hfun, hfa]
    refine Tendsto.prodMk_nhds (hg.tendsto a) ?_
    rcases hg0 with h | h
    · simp only [h]; exact tendsto_const_nhds (x := (true:Bool))
    · have hne : ∀ᶠ p in 𝓝 a, g p ≠ 0 := hg.continuousAt.eventually_ne (h a ha0 ha1)
      have : ∀ᶠ p in 𝓝 a, decide (g p = 0) = decide (g a = 0) := by
        filter_upwards [hne] with p hp
        simp [hp, h a ha0 ha1]
      exact tendsto_const_nhds.congr' (EventuallyEq.symm this)
  · intro p hp hpos htend
    have hc := @Continuous.continuousAt _ _ (tauEv58245 Bool) _ _
      (OMA.S_mo_58245.binaryMeasure 0) (tauEv58245_cont Bool {true} MeasurableSet.of_discrete)
    have h2 := Tendsto.comp hc htend
    have h3 := (continuous_snd.tendsto _).comp h2
    obtain ⟨g, hg, hgeq, hg0⟩ := binary_reading58245 {true}
    have hgp : ∀ q : unitInterval, g q = q := by
      intro q
      rw [← hgeq q]
      exact bernoulliMeasure_real_apply_of_mem_of_notMem q MeasurableSet.of_discrete rfl
        (by simp)
    have hval : ∀ q : unitInterval, (Prod.snd ∘ (fun μ => OMA.S_mo_58245.eventReading μ {true}))
        (OMA.S_mo_58245.binaryMeasure q) = decide ((q:ℝ) = 0) := by
      intro q
      simp only [Function.comp, OMA.S_mo_58245.eventReading, hgeq, hgp]
    have h3' : Tendsto (fun n => decide (((p n : unitInterval) : ℝ) = 0)) atTop
        (𝓝 (decide (((0:unitInterval):ℝ) = 0))) := by
      rw [← hval 0]
      refine h3.congr fun n => ?_
      exact hval (p n)
    clear h3
    have h3 := h3'
    have h4 : ∀ᶠ n in atTop, decide (((p n : unitInterval) : ℝ) = 0) ∈
        ({decide (((0:unitInterval):ℝ) = 0)} : Set Bool) := tendsto_nhds.mp h3 {decide (((0:unitInterval):ℝ) = 0)} (isOpen_discrete _) rfl
    obtain ⟨n, hn⟩ := h4.exists
    simp at hn
    exact (hpos n).ne' (by rw [hn]; rfl)

