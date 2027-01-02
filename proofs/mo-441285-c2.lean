import OMAStatements.S_mo_441285_c2
import Mathlib

open MeasureTheory Set Filter Topology ProbabilityTheory

namespace Push441285
open OMA.S_mo_441285_c2

lemma cdf_cont (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ∀ x, μ {x} = 0) : Continuous (cdf μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hm := (cdf μ).measure_singleton x
  rw [measure_cdf, h x] at hm
  have h1 : cdf μ x - Function.leftLim (cdf μ) x ≤ 0 := ENNReal.ofReal_eq_zero.1 hm.symm
  have h2 : Function.leftLim (cdf μ) x ≤ cdf μ x := (monotone_cdf μ).leftLim_le le_rfl
  rw [(monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
  linarith

/-- For `p` in `(0, 1)` the set where the distribution function is at most `p` has mass `p`. -/
lemma level (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ∀ x, μ {x} = 0) (p : ℝ) (h0 : 0 < p) (h1 : p < 1) :
    μ {x | cdf μ x ≤ p} = ENNReal.ofReal p := by
  have hc := cdf_cont μ h
  obtain ⟨a, ha⟩ : ∃ a, cdf μ a < p := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds h0)).exists
  obtain ⟨b, hb⟩ : ∃ b, p < cdf μ b := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds h1)).exists
  obtain ⟨c, hcp⟩ : p ∈ range (cdf μ) := mem_range_of_exists_le_of_exists_ge hc ⟨a, ha.le⟩ ⟨b, hb.le⟩
  set S : Set ℝ := {x | cdf μ x ≤ p} with hS
  have hbdd : BddAbove S := ⟨b, fun x hx => by
    by_contra hlt
    exact absurd ((monotone_cdf μ) (not_le.1 hlt).le) (not_le.2 (lt_of_le_of_lt hx hb))⟩
  have hcS : c ∈ S := hcp.le
  have hcl : IsClosed S := isClosed_le hc continuous_const
  have hmem : sSup S ∈ S := hcl.csSup_mem ⟨c, hcS⟩ hbdd
  have hval : cdf μ (sSup S) = p :=
    le_antisymm hmem (hcp ▸ (monotone_cdf μ) (le_csSup hbdd hcS))
  have hSe : S = Iic (sSup S) := by
    ext x
    exact ⟨fun hx => le_csSup hbdd hx, fun hx => ((monotone_cdf μ) hx).trans hmem⟩
  rw [hSe, ← ofReal_cdf, hval]

lemma low (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ∀ x, μ {x} = 0) : μ {x | cdf μ x ≤ 0} = 0 := by
  by_contra hne
  have hpos : 0 < μ.real {x | cdf μ x ≤ 0} := ENNReal.toReal_pos hne (measure_ne_top _ _)
  set d := μ.real {x | cdf μ x ≤ 0}
  have hd1 : d ≤ 1 := measureReal_le_one
  have hle : μ {x | cdf μ x ≤ 0} ≤ μ {x | cdf μ x ≤ d / 2} :=
    measure_mono fun x (hx : cdf μ x ≤ 0) => show cdf μ x ≤ d / 2 by linarith
  rw [level μ h (d / 2) (by linarith) (by linarith)] at hle
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (by linarith)] at this
  change d ≤ d / 2 at this
  linarith

lemma high (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ∀ x, μ {x} = 0) : μ {x | 1 ≤ cdf μ x} = 0 := by
  by_contra hne
  have hpos : 0 < μ.real {x | 1 ≤ cdf μ x} := ENNReal.toReal_pos hne (measure_ne_top _ _)
  set d := μ.real {x | 1 ≤ cdf μ x}
  have hd1 : d ≤ 1 := measureReal_le_one
  have hm : MeasurableSet {x | cdf μ x ≤ 1 - d / 2} := measurableSet_le (cdf_cont μ h).measurable measurable_const
  have hle : μ.real {x | 1 ≤ cdf μ x} ≤ μ.real {x | cdf μ x ≤ 1 - d / 2}ᶜ :=
    measureReal_mono fun x (hx : 1 ≤ cdf μ x) => show ¬ cdf μ x ≤ 1 - d / 2 by linarith
  rw [probReal_compl_eq_one_sub hm, measureReal_def (s := {x | cdf μ x ≤ 1 - d / 2}),
    level μ h _ (by linarith) (by linarith), ENNReal.toReal_ofReal (by linarith)] at hle
  change d ≤ _ at hle
  linarith

/-- The quantile function of `ν`. -/
noncomputable def Q (ν : Measure ℝ) (p : ℝ) : ℝ := sInf {x | p ≤ cdf ν x}

lemma Q_le (ν : Measure ℝ) [IsProbabilityMeasure ν] (p y : ℝ) (h0 : 0 < p) (h1 : p < 1) :
    Q ν p ≤ y ↔ p ≤ cdf ν y := by
  obtain ⟨a, ha⟩ : ∃ a, cdf ν a < p := ((tendsto_cdf_atBot ν).eventually (gt_mem_nhds h0)).exists
  obtain ⟨b, hb⟩ : ∃ b, p < cdf ν b := ((tendsto_cdf_atTop ν).eventually (lt_mem_nhds h1)).exists
  have hbdd : BddBelow {x | p ≤ cdf ν x} := ⟨a, fun x (hx : p ≤ cdf ν x) => by
    by_contra hlt
    have := (monotone_cdf ν) (not_le.1 hlt).le
    linarith⟩
  constructor
  · intro h
    refine le_trans ?_ ((monotone_cdf ν) h)
    have ht : Tendsto (cdf ν) (𝓝[>] (Q ν p)) (𝓝 (cdf ν (Q ν p))) :=
      ((cdf ν).right_continuous (Q ν p)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    refine ge_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨z, hz, hzx⟩ := (csInf_lt_iff hbdd ⟨b, hb.le⟩).1 (show sInf _ < x from hx)
    exact le_trans hz ((monotone_cdf ν) hzx.le)
  · exact fun h => csInf_le hbdd h

lemma realcase (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ∀ x, μ {x} = 0) :
    ∃ T : ℝ → ℝ, Measurable T ∧ μ.map T = ν := by
  classical
  have hf : Measurable (cdf μ) := (cdf_cont μ h).measurable
  set A : Set ℝ := {x | 0 < cdf μ x ∧ cdf μ x < 1} with hA
  have hAm : MeasurableSet A := (measurableSet_lt measurable_const hf).inter (measurableSet_lt hf measurable_const)
  have hA0 : μ Aᶜ = 0 := by
    refine measure_mono_null (t := {x | cdf μ x ≤ 0} ∪ {x | 1 ≤ cdf μ x}) ?_ (measure_union_null (low μ h) (high μ h))
    intro x hx
    by_cases h0 : 0 < cdf μ x
    · exact Or.inr (not_lt.1 fun h1 => hx ⟨h0, h1⟩)
    · exact Or.inl (not_lt.1 h0)
  let T : ℝ → ℝ := fun x => if x ∈ A then Q ν (cdf μ x) else 0
  have hpre : ∀ y, T ⁻¹' Iic y = (A ∩ {x | cdf μ x ≤ cdf ν y}) ∪ (Aᶜ ∩ {_x | (0 : ℝ) ≤ y}) := by
    intro y
    ext x
    by_cases hx : x ∈ A
    · simp only [T, mem_preimage, hx, if_true, mem_Iic, mem_union, mem_inter_iff, true_and, mem_compl_iff,
        not_true, false_and, or_false, mem_setOf_eq]
      exact Q_le ν _ y hx.1 hx.2
    · simp [T, hx]
  have hTm : Measurable T := by
    refine measurable_of_Iic fun y => ?_
    rw [hpre]
    exact (hAm.inter (measurableSet_le hf measurable_const)).union (hAm.compl.inter (MeasurableSet.const _))
  refine ⟨T, hTm, ?_⟩
  have : IsProbabilityMeasure (μ.map T) := Measure.isProbabilityMeasure_map hTm.aemeasurable
  refine Measure.ext_of_Iic _ _ fun y => ?_
  rw [Measure.map_apply hTm measurableSet_Iic, hpre, ← ofReal_cdf ν y]
  have e1 : μ ((A ∩ {x | cdf μ x ≤ cdf ν y}) ∪ (Aᶜ ∩ {_x | (0 : ℝ) ≤ y})) = μ {x | cdf μ x ≤ cdf ν y} := by
    refine measure_congr ?_
    have hae : ∀ᵐ x ∂μ, x ∈ A := by rw [ae_iff]; exact hA0
    filter_upwards [hae] with x hx
    apply propext
    change ((x ∈ A ∧ cdf μ x ≤ cdf ν y) ∨ (x ∉ A ∧ (0 : ℝ) ≤ y)) ↔ cdf μ x ≤ cdf ν y
    tauto
  rw [e1]
  rcases (cdf_nonneg ν y).eq_or_lt with h0 | h0
  · rw [← h0, low μ h, ENNReal.ofReal_zero]
  rcases (cdf_le_one ν y).eq_or_lt with h1 | h1
  · rw [h1, ENNReal.ofReal_one]
    have : {x | cdf μ x ≤ 1} = univ := eq_univ_of_forall fun x => cdf_le_one μ x
    rw [this, measure_univ]
  · exact level μ h _ h0 h1

lemma general (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (h : ∀ x, μ {x} = 0) : PushesToAll μ := by
  intro ν hν
  by_cases h0 : μ univ = 0
  · refine ⟨id, measurable_id, ?_⟩
    rw [Measure.map_id, Measure.measure_univ_eq_zero.1 h0, Measure.measure_univ_eq_zero.1 (hν.trans h0)]
  have hX : ¬ Countable X := fun hc => h0 (by
    have : NullSingletonClass μ := ⟨h⟩
    exact (countable_univ).measure_zero μ)
  have hR : ¬ Countable ℝ := not_countable
  let e : X ≃ᵐ ℝ := PolishSpace.measurableEquivOfNotCountable hX hR
  set c := μ univ with hc
  have htop : c ≠ ⊤ := measure_ne_top _ _
  have hprob : ∀ ρ : Measure X, ρ univ = c → IsProbabilityMeasure (c⁻¹ • ρ.map e) := fun ρ hρ => ⟨by
    rw [Measure.smul_apply, Measure.map_apply e.measurable MeasurableSet.univ, preimage_univ, hρ, smul_eq_mul,
      ENNReal.inv_mul_cancel h0 htop]⟩
  have := hprob μ rfl
  have := hprob ν hν
  obtain ⟨T, hT, hTe⟩ := realcase (c⁻¹ • μ.map e) (c⁻¹ • ν.map e) (fun x => by
    have : e ⁻¹' {x} = {e.symm x} := by
      ext z; simp [MeasurableEquiv.eq_symm_apply]
    rw [Measure.smul_apply, Measure.map_apply e.measurable (measurableSet_singleton x), this, h, smul_zero])
  refine ⟨fun x => e.symm (T (e x)), e.symm.measurable.comp (hT.comp e.measurable), ?_⟩
  rw [Measure.map_smul] at hTe
  have hTe' : (μ.map e).map T = ν.map e := by
    have := congrArg (fun ρ : Measure ℝ => c • ρ) hTe
    simpa [smul_smul, ENNReal.mul_inv_cancel h0 htop] using this
  have h2 : μ.map (fun x => e.symm (T (e x))) = ((μ.map e).map T).map e.symm := by
    rw [Measure.map_map hT e.measurable, Measure.map_map e.symm.measurable (hT.comp e.measurable)]
    rfl
  rw [h2, hTe', Measure.map_map e.symm.measurable e.measurable]
  simp

lemma converse (X : Type) [MeasurableSpace X] [StandardBorelSpace X] [hX : Uncountable X] (μ : Measure X)
    (h : PushesToAll μ) (x : X) : μ {x} = 0 := by
  have hR : ¬ Countable ℝ := not_countable
  let e : X ≃ᵐ ℝ := PolishSpace.measurableEquivOfNotCountable (not_countable_iff.2 hX) hR
  let lam : Measure X := μ univ • ((volume : Measure ℝ).restrict (Icc 0 1)).map e.symm
  obtain ⟨T, hT, hTe⟩ := h lam (by
    simp [lam, Measure.map_apply e.symm.measurable MeasurableSet.univ])
  have hz : lam {T x} = 0 := by
    have : e.symm ⁻¹' {T x} = {e (T x)} := by
      ext z; simp [MeasurableEquiv.symm_apply_eq]
    simp only [lam, Measure.smul_apply, Measure.map_apply e.symm.measurable (measurableSet_singleton _), this]
    simp
  refine measure_mono_null (t := T ⁻¹' {T x}) (fun z hz => by rw [mem_singleton_iff.1 hz]; rfl) ?_
  rw [← Measure.map_apply hT (measurableSet_singleton _), hTe, hz]

lemma haus (n : ℕ) (m : ℝ) (hm : 0 < m) (M : Set (EuclideanSpace ℝ (Fin n))) (hM : MeasurableSet M)
    (hf : Measure.hausdorffMeasure m M ≠ ⊤) : PushesToAll (Measure.hausdorffMeasure m : Measure M) := by
  have : StandardBorelSpace M := hM.standardBorel
  have hu : (Measure.hausdorffMeasure m : Measure M) univ = Measure.hausdorffMeasure m M := by
    rw [← (isometry_subtype_coe (s := M)).hausdorffMeasure_image (Or.inl hm.le) univ, image_univ, Subtype.range_coe]
  have : IsFiniteMeasure (Measure.hausdorffMeasure m : Measure M) := ⟨by rw [hu]; exact lt_top_iff_ne_top.2 hf⟩
  have := Measure.nullSingletonClass_hausdorff M hm
  exact general M _ fun x => measure_singleton x

lemma cover (n m : ℕ) (M : Set (EuclideanSpace ℝ (Fin n)))
    (h : ∃ (k : ℕ) (g : Fin k → (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)) (K : NNReal),
        (∀ i, LipschitzOnWith K (g i) (Set.Icc 0 1)) ∧ M ⊆ ⋃ i, g i '' Set.Icc 0 1) :
    Measure.hausdorffMeasure (m : ℝ) M ≠ ⊤ := by
  obtain ⟨k, g, K, hg, hM⟩ := h
  refine ne_top_of_le_ne_top ?_ ((measure_mono hM).trans (measure_iUnion_le _))
  rw [tsum_fintype]
  refine ENNReal.sum_ne_top.2 fun i _ => ?_
  refine ne_top_of_le_ne_top ?_ ((hg i).hausdorffMeasure_image_le (Nat.cast_nonneg m))
  refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg m) ENNReal.coe_ne_top) ?_
  have := hausdorffMeasure_pi_real (ι := Fin m)
  rw [Fintype.card_fin] at this
  rw [this]
  exact isCompact_Icc.measure_lt_top.ne

end Push441285

open Push441285 in
theorem OMA.solution : type_of% @OMA.S_mo_441285_c2.main := by
  refine ⟨fun X _ _ μ _ h => general X μ h, fun X _ _ _ μ _ => ⟨converse X μ, general X μ⟩, haus, ?_⟩
  intro n m hm M hM h
  exact haus n m (Nat.cast_pos.2 hm) M hM (cover n m M h)
