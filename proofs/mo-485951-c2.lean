import OMAStatements.S_mo_485951_c2

open MeasureTheory Set Filter ProbabilityTheory
open OMA.S_mo_485951_c2

namespace OMA.S_mo_485951_c2_Proof

/-!
## Part 1. Quantile-transform embedding (preserving parent `mo-485951`)
Adapted from the upstream proof by `@bigdegenenergy` (PR #244329).
-/

private lemma part1_quantile :
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ],
      ∃ e : Ioo (0 : ℝ) 1 → ℝ,
        MeasurableEmbedding e ∧
        Measure.map e (volume.comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ)) = μ := by
  intro μ hμ hn
  let F := cdf μ
  have hc : Continuous (F : ℝ → ℝ) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply F.mono.continuousAt_iff_leftLim_eq_rightLim.mpr
    rw [F.rightLim_eq]
    have h := F.measure_singleton x
    change (cdf μ).measure {x} = _ at h
    rw [measure_cdf μ, measure_singleton] at h
    have h₁ := ENNReal.ofReal_eq_zero.mp h.symm
    have h₂ := F.mono.leftLim_le (le_refl x)
    linarith
  have hlow (t : Ioo (0 : ℝ) 1) : ∃ x : ℝ, F x < t.val :=
    ((tendsto_cdf_atBot μ).eventually_lt tendsto_const_nhds t.property.1).exists
  have hhigh (t : Ioo (0 : ℝ) 1) : ∃ x : ℝ, t.val < F x :=
    (tendsto_const_nhds.eventually_lt (tendsto_cdf_atTop μ) t.property.2).exists
  let S (t : Ioo (0 : ℝ) 1) := {x : ℝ | t.val ≤ F x}
  have hne (t : Ioo (0 : ℝ) 1) : (S t).Nonempty := by
    obtain ⟨x, hx⟩ := hhigh t
    exact ⟨x, hx.le⟩
  have hb (t : Ioo (0 : ℝ) 1) : BddBelow (S t) := by
    obtain ⟨x, hx⟩ := hlow t
    refine ⟨x, fun y hy => ?_⟩
    change t.val ≤ F y at hy
    by_contra! hh
    exact (not_lt_of_ge (hy.trans (F.mono hh.le))) hx
  let e (t : Ioo (0 : ℝ) 1) : ℝ := sInf (S t)
  have hmem (t : Ioo (0 : ℝ) 1) : t.val ≤ F (e t) := by
    have hs : IsClosed (S t) := isClosed_le continuous_const hc
    exact hs.csInf_mem (hne t) (hb t)
  have he (t : Ioo (0 : ℝ) 1) (x : ℝ) : e t ≤ x ↔ t.val ≤ F x := by
    constructor
    · intro h
      exact (hmem t).trans (F.mono h)
    · intro h
      exact csInf_le (hb t) h
  have heq (t : Ioo (0 : ℝ) 1) : F (e t) = t.val := by
    obtain ⟨x, hx⟩ := hlow t
    obtain ⟨y, hy⟩ := hhigh t
    obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨x, hx.le⟩ ⟨y, hy.le⟩
    exact le_antisymm ((F.mono ((he t z).2 hz.ge)).trans hz.le) (hmem t)
  have hm : Measurable e := by
    apply measurable_of_Iic
    intro x
    have hh : e ⁻¹' Iic x = (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) ⁻¹' Iic (F x) := by
      ext t
      exact he t x
    rw [hh]
    exact measurable_subtype_coe measurableSet_Iic
  have hi : Function.Injective e := by
    intro a b hab
    apply Subtype.ext
    rw [← heq a, ← heq b, hab]
  let _ : PolishSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.polishSpace
  refine ⟨e, hm.measurableEmbedding hi, ?_⟩
  symm
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply hm measurableSet_Iic,
    (MeasurableEmbedding.subtype_coe measurableSet_Ioo).comap_apply, ← ofReal_cdf μ x]
  have hx : (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) '' (e ⁻¹' Iic x) = Ioo 0 1 ∩ Iic (F x) := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t.property, (he t x).1 ht⟩
    · rintro ⟨hy, hy'⟩
      exact ⟨⟨y, hy⟩, (he ⟨y, hy⟩ x).2 hy', rfl⟩
  rw [hx]
  have hle := cdf_le_one μ x
  by_cases hlt : F x < 1
  · have hh : Ioo 0 1 ∩ Iic (F x) = Ioc 0 (F x) := by
      ext y
      simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
      constructor
      · tauto
      · intro h
        exact ⟨⟨h.1, h.2.trans_lt hlt⟩, h.2⟩
    rw [hh, Real.volume_Ioc, sub_zero]
  · have hh : F x = 1 := le_antisymm hle (le_of_not_gt hlt)
    change ENNReal.ofReal (F x) = volume (Ioo 0 1 ∩ Iic (F x))
    rw [hh, inter_eq_left.mpr (fun y hy => hy.2.le), Real.volume_Ioo, sub_zero]

/-!
## Part 2. Borel isomorphisms, reference atomless measure, and product disintegration
-/

private lemma not_countable_real_type : ¬ Countable ℝ := by
  intro h
  exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr h)

private lemma not_countable_real_prod : ¬ Countable (ℝ × ℝ) := by
  intro h
  have : Countable ℝ := Function.Surjective.countable (Prod.fst_surjective (β := ℝ))
  exact not_countable_real_type this

private lemma not_countable_Ioo_unit : ¬ Countable (Ioo (0 : ℝ) 1) := by
  intro h
  have hsurj : Function.Surjective (fun t : Ioo (0 : ℝ) 1 =>
      Real.log (t.1 / (1 - t.1))) := by
    intro y
    let x := Real.exp y / (1 + Real.exp y)
    have hpos : 0 < Real.exp y := Real.exp_pos y
    have hden : 0 < 1 + Real.exp y := by linarith
    have hx0 : 0 < x := div_pos hpos hden
    have hx1 : x < 1 := by
      rw [div_lt_one hden]
      linarith
    refine ⟨⟨x, hx0, hx1⟩, ?_⟩
    dsimp only
    have h1x : 1 - x = 1 / (1 + Real.exp y) := by
      dsimp only [x]
      field_simp
      ring
    rw [h1x]
    have hdiv : x / (1 / (1 + Real.exp y)) = Real.exp y := by
      dsimp only [x]
      field_simp
    rw [hdiv, Real.log_exp]
  exact not_countable_real_type hsurj.countable

private noncomputable def equivRealIoo : ℝ ≃ᵐ Ioo (0 : ℝ) 1 := by
  let _ : PolishSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.polishSpace
  exact PolishSpace.measurableEquivOfNotCountable not_countable_real_type not_countable_Ioo_unit

private noncomputable def equivProdReal : ℝ × ℝ ≃ᵐ ℝ :=
  PolishSpace.measurableEquivOfNotCountable not_countable_real_prod not_countable_real_type

private noncomputable def unitLeb : Measure (Ioo (0 : ℝ) 1) :=
  volume.comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ)

private lemma unitLeb_isProbability : IsProbabilityMeasure unitLeb := by
  constructor
  rw [unitLeb, (MeasurableEmbedding.subtype_coe measurableSet_Ioo).comap_apply,
    Set.image_univ, Subtype.range_coe, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]

private lemma unitLeb_nullSingleton : NullSingletonClass unitLeb := by
  constructor
  intro t
  rw [unitLeb, (MeasurableEmbedding.subtype_coe measurableSet_Ioo).comap_apply,
    Set.image_singleton, measure_singleton]

private noncomputable def refMeasure : Measure ℝ :=
  unitLeb.map equivRealIoo.symm

private lemma refMeasure_isProbability : IsProbabilityMeasure refMeasure := by
  have : IsProbabilityMeasure unitLeb := unitLeb_isProbability
  exact Measure.isProbabilityMeasure_map equivRealIoo.symm.measurable.aemeasurable

private lemma refMeasure_nullSingleton : NullSingletonClass refMeasure := by
  have : NullSingletonClass unitLeb := unitLeb_nullSingleton
  constructor
  intro x
  rw [refMeasure, Measure.map_apply equivRealIoo.symm.measurable (measurableSet_singleton x)]
  have hpre : equivRealIoo.symm ⁻¹' {x} = {equivRealIoo x} := by
    ext t
    simp only [mem_preimage, mem_singleton_iff]
    exact equivRealIoo.symm_apply_eq
  rw [hpre, measure_singleton]

private lemma exists_emb_from_ref (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∃ ψ : ℝ → ℝ, MeasurableEmbedding ψ ∧ refMeasure.map ψ = μ := by
  obtain ⟨e, he, hmap⟩ := part1_quantile μ
  refine ⟨e ∘ equivRealIoo, he.comp equivRealIoo.measurableEmbedding, ?_⟩
  rw [refMeasure, Measure.map_map (he.measurable.comp equivRealIoo.measurable)
    equivRealIoo.symm.measurable]
  have hcomp : (e ∘ equivRealIoo) ∘ equivRealIoo.symm = e := by
    funext t
    simp
  rw [hcomp]
  exact hmap

private lemma measurableEmbedding_prodMk_left (y : ℝ) :
    MeasurableEmbedding (fun v : ℝ => (y, v)) := by
  refine ⟨fun _ _ h => (Prod.mk.inj h).2, measurable_const.prodMk measurable_id, fun s hs => ?_⟩
  have himg : (fun v : ℝ => (y, v)) '' s = {y} ×ˢ s := by
    ext ⟨a, b⟩
    simp [eq_comm, and_comm]
  rw [himg]
  exact (measurableSet_singleton y).prod hs

private lemma map_measurableEmbedding_nullSingleton {μ : Measure ℝ} [NullSingletonClass μ]
    {e : ℝ → ℝ} (he : MeasurableEmbedding e) : NullSingletonClass (μ.map e) := by
  constructor
  intro y
  rw [Measure.map_apply he.measurable (measurableSet_singleton y)]
  by_cases h : ∃ x, e x = y
  · obtain ⟨x, rfl⟩ := h
    have hpre : e ⁻¹' {e x} = {x} := by
      ext z
      simp [he.injective.eq_iff]
    rw [hpre, measure_singleton]
  · have hpre : e ⁻¹' {y} = ∅ := by
      ext z
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro hz
      exact h ⟨z, hz⟩
    rw [hpre, measure_empty]

private lemma prod_map_equivProdReal_nullSingleton (α : Measure ℝ) [IsProbabilityMeasure α] :
    NullSingletonClass ((refMeasure.prod α).map equivProdReal) := by
  have : IsProbabilityMeasure refMeasure := refMeasure_isProbability
  have : NullSingletonClass refMeasure := refMeasure_nullSingleton
  constructor
  intro z
  rw [Measure.map_apply equivProdReal.measurable (measurableSet_singleton z)]
  have hpre : equivProdReal ⁻¹' {z} =
      {(equivProdReal.symm z).1} ×ˢ {(equivProdReal.symm z).2} := by
    ext p
    simp only [mem_preimage, mem_singleton_iff, mem_prod]
    constructor
    · intro hp
      have h' : p = equivProdReal.symm z := by
        rw [← hp, equivProdReal.symm_apply_apply]
      rw [h']
      exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      have h' : p = equivProdReal.symm z := Prod.ext h1 h2
      rw [h', equivProdReal.apply_symm_apply]
  rw [hpre, Measure.prod_prod, measure_singleton, zero_mul]

private noncomputable def prodFiberKernel (α : Measure ℝ) : Kernel ℝ ℝ :=
  (Kernel.id.prod (Kernel.const ℝ α)).map equivProdReal

private lemma prodFiberKernel_apply (α : Measure ℝ) [IsProbabilityMeasure α] (y : ℝ) :
    prodFiberKernel α y = α.map (fun v => equivProdReal (y, v)) := by
  have hmy : Measurable (fun v : ℝ => equivProdReal (y, v)) :=
    equivProdReal.measurable.comp (measurable_const.prodMk measurable_id)
  rw [prodFiberKernel, Kernel.map_apply _ equivProdReal.measurable, Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply]
  ext s hs
  rw [Measure.map_apply equivProdReal.measurable hs, Measure.map_apply hmy hs,
    Measure.prod_apply (equivProdReal.measurable hs), lintegral_dirac]
  rfl

private lemma prodFiberKernel_isRegularCondDist (α : Measure ℝ) [IsProbabilityMeasure α] :
    let μ := (refMeasure.prod α).map equivProdReal
    let f : ℝ → ℝ := Prod.fst ∘ equivProdReal.symm
    μ.map f = refMeasure ∧ IsRegularCondDist μ f (prodFiberKernel α) := by
  have : IsProbabilityMeasure refMeasure := refMeasure_isProbability
  let μ := (refMeasure.prod α).map equivProdReal
  let f : ℝ → ℝ := Prod.fst ∘ equivProdReal.symm
  have hf : Measurable f := measurable_fst.comp equivProdReal.symm.measurable
  have hmap : μ.map f = refMeasure := by
    rw [Measure.map_map hf equivProdReal.measurable]
    have hcomp : f ∘ equivProdReal = Prod.fst := by
      funext p
      simp [f]
    rw [hcomp, Measure.map_fst_prod, measure_univ, one_smul]
  refine ⟨hmap, ?_, ?_, ?_⟩
  · constructor
    intro y
    rw [prodFiberKernel_apply α y]
    exact Measure.isProbabilityMeasure_map
      (equivProdReal.measurable.comp (measurable_const.prodMk measurable_id)).aemeasurable
  · intro A B hA hB
    rw [hmap]
    have hmeas_int : MeasurableSet (equivProdReal ⁻¹' (A ∩ f ⁻¹' B)) :=
      equivProdReal.measurable (hA.inter (hf hB))
    rw [Measure.map_apply equivProdReal.measurable (hA.inter (hf hB)),
      Measure.prod_apply hmeas_int]
    rw [← lintegral_indicator hB]
    apply lintegral_congr
    intro y
    have hmy : Measurable (fun v : ℝ => equivProdReal (y, v)) :=
      equivProdReal.measurable.comp (measurable_const.prodMk measurable_id)
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy, prodFiberKernel_apply α y, Measure.map_apply hmy hA]
      have hsec : Prod.mk y ⁻¹' (equivProdReal ⁻¹' (A ∩ f ⁻¹' B)) =
          (fun v => equivProdReal (y, v)) ⁻¹' A := by
        ext v
        simp [f, hy]
      rw [hsec]
    · rw [Set.indicator_of_notMem hy]
      have hsec : Prod.mk y ⁻¹' (equivProdReal ⁻¹' (A ∩ f ⁻¹' B)) = ∅ := by
        ext v
        simp [f, hy]
      rw [hsec, measure_empty]
  · refine Filter.Eventually.of_forall fun y => ?_
    have hmy : Measurable (fun v : ℝ => equivProdReal (y, v)) :=
      equivProdReal.measurable.comp (measurable_const.prodMk measurable_id)
    rw [prodFiberKernel_apply α y, Measure.map_apply hmy (hf (measurableSet_singleton y))]
    have hpre : (fun v => equivProdReal (y, v)) ⁻¹' (f ⁻¹' {y}) = Set.univ := by
      ext v
      simp [f]
    rw [hpre, measure_univ]

/-!
## Part 3. Reparametrization constancy and atomless chain-rule collapse
-/

private lemma part2_reparam_and_atomless :
    ∀ H : Measure ℝ → ℝ,
      (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
        (e : ℝ → ℝ), MeasurableEmbedding e → H (μ.map e) = H μ) →
      (∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
        [IsProbabilityMeasure ν] [NullSingletonClass ν], H μ = H ν) ∧
      (SatisfiesAtomlessChainRule H →
        ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ], H μ = 0) := by
  have : IsProbabilityMeasure refMeasure := refMeasure_isProbability
  have : NullSingletonClass refMeasure := refMeasure_nullSingleton
  intro H hinv
  have hconst : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ],
      H μ = H refMeasure := by
    intro μ hμ hns
    obtain ⟨ψ, hψ, hmap⟩ := exists_emb_from_ref μ
    rw [← hmap, hinv refMeasure ψ hψ]
  refine ⟨fun μ ν _ _ _ _ => (hconst μ).trans (hconst ν).symm, ?_⟩
  intro hcr μ _ _
  rw [hconst μ]
  let μp := (refMeasure.prod refMeasure).map equivProdReal
  let f : ℝ → ℝ := Prod.fst ∘ equivProdReal.symm
  have : IsProbabilityMeasure μp :=
    Measure.isProbabilityMeasure_map equivProdReal.measurable.aemeasurable
  have : NullSingletonClass μp := prod_map_equivProdReal_nullSingleton refMeasure
  have hf : Measurable f := measurable_fst.comp equivProdReal.symm.measurable
  obtain ⟨hmap, hreg⟩ := prodFiberKernel_isRegularCondDist refMeasure
  have hfib_ns : ∀ y, NullSingletonClass (prodFiberKernel refMeasure y) := by
    intro y
    rw [prodFiberKernel_apply refMeasure y]
    have hemb : MeasurableEmbedding (fun v : ℝ => equivProdReal (y, v)) :=
      equivProdReal.measurableEmbedding.comp (measurableEmbedding_prodMk_left y)
    exact map_measurableEmbedding_nullSingleton hemb
  have hfib_val : ∀ y, H (prodFiberKernel refMeasure y) = H refMeasure := by
    intro y
    have : IsProbabilityMeasure (prodFiberKernel refMeasure y) := hreg.1.isProbabilityMeasure y
    have : NullSingletonClass (prodFiberKernel refMeasure y) := hfib_ns y
    exact hconst (prodFiberKernel refMeasure y)
  have hint : Integrable (fun y => H (prodFiberKernel refMeasure y)) (μp.map f) := by
    rw [hmap]
    simp_rw [hfib_val]
    exact integrable_const (H refMeasure)
  have hns_map : NullSingletonClass (μp.map f) := by
    rw [hmap]; exact refMeasure_nullSingleton
  have heq := hcr μp f hf hns_map (prodFiberKernel refMeasure) hreg hfib_ns hint
  rw [hconst μp, hmap] at heq
  simp_rw [hfib_val] at heq
  rw [integral_const, probReal_univ, one_smul] at heq
  linarith

/-!
## Part 4. Full continuous chain-rule collapse (no extra invariance hypothesis)
-/

private lemma dirac_zero_of_chainRule {H : Measure ℝ → ℝ} (hcr : SatisfiesContinuousChainRule H)
    (a : ℝ) : H (Measure.dirac a) = 0 := by
  classical
  have hreg : IsRegularCondDist (Measure.dirac a) id Kernel.id := by
    refine ⟨inferInstance, ?_, ?_⟩
    · intro A B hA hB
      rw [Measure.map_id, Set.preimage_id, setLIntegral_dirac' (Kernel.measurable_coe Kernel.id hA) hB]
      by_cases haB : a ∈ B
      · rw [if_pos haB, Kernel.id_apply, Measure.dirac_apply' a hA,
          Measure.dirac_apply' a (hA.inter hB)]
        by_cases haA : a ∈ A
        · simp [haA, haB]
        · simp [haA]
      · rw [if_neg haB, Measure.dirac_apply' a (hA.inter hB)]
        have : a ∉ A ∩ B := fun h => haB h.2
        simp [this]
    · refine Filter.Eventually.of_forall fun y => ?_
      rw [Kernel.id_apply, Set.preimage_id, Measure.dirac_apply' y (measurableSet_singleton y)]
      simp
  have hint : Integrable (fun y => H (Kernel.id y)) ((Measure.dirac a).map id) := by
    rw [Measure.map_id]
    exact integrable_dirac (by norm_num)
  have heq := hcr (Measure.dirac a) id measurable_id Kernel.id hreg hint
  rw [Measure.map_id, integral_dirac] at heq
  simp only [Kernel.id_apply] at heq
  linarith

private lemma measurable_leftInv_of_emb {e : ℝ → ℝ} (he : MeasurableEmbedding e) :
    ∃ g : ℝ → ℝ, Measurable g ∧ ∀ x, g (e x) = x := by
  classical
  let g : ℝ → ℝ := fun y => if h : ∃ x, e x = y then Classical.choose h else 0
  have hge : ∀ x, g (e x) = x := by
    intro x
    have hex : ∃ z, e z = e x := ⟨x, rfl⟩
    dsimp only [g]
    rw [dif_pos hex]
    exact he.injective (Classical.choose_spec hex)
  have hg : Measurable g := by
    intro A hA
    have hpre : g ⁻¹' A = e '' A ∪ (if (0 : ℝ) ∈ A then (Set.range e)ᶜ else ∅) := by
      ext y
      simp only [mem_preimage, mem_union, mem_image]
      by_cases hy : ∃ x, e x = y
      · obtain ⟨x, rfl⟩ := hy
        rw [hge x]
        split_ifs
        · simp [he.injective.eq_iff]
        · simp [he.injective.eq_iff]
      · have hgy : g y = 0 := dif_neg hy
        rw [hgy]
        have hnoimg : ¬ ∃ x ∈ A, e x = y := fun ⟨x, _, hx⟩ => hy ⟨x, hx⟩
        split_ifs with h0
        · simp [h0, hnoimg, hy]
        · simp [h0, hnoimg]
    rw [hpre]
    apply MeasurableSet.union (he.measurableSet_image.mpr hA)
    split_ifs
    · exact he.measurableSet_range.compl
    · exact MeasurableSet.empty
  exact ⟨g, hg, hge⟩

private lemma emb_invariance_of_chainRule {H : Measure ℝ → ℝ} (hcr : SatisfiesContinuousChainRule H)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (e : ℝ → ℝ) (he : MeasurableEmbedding e) :
    H (μ.map e) = H μ := by
  obtain ⟨g, hg, hge⟩ := measurable_leftInv_of_emb he
  let κ : Kernel ℝ ℝ := Kernel.deterministic g hg
  have hreg : IsRegularCondDist μ e κ := by
    refine ⟨inferInstance, ?_, ?_⟩
    · intro A B hA hB
      rw [setLIntegral_map hB (Kernel.measurable_coe κ hA) he.measurable]
      have hcongr : ∀ x ∈ e ⁻¹' B, κ (e x) A = A.indicator 1 x := by
        intro x _
        rw [Kernel.deterministic_apply, hge x, Measure.dirac_apply' x hA]
      rw [setLIntegral_congr_fun (he.measurable hB) hcongr,
        lintegral_indicator_one hA, Measure.restrict_apply hA]
    · have hnull : (μ.map e) (Set.range e)ᶜ = 0 := by
        rw [Measure.map_apply he.measurable he.measurableSet_range.compl]
        have : e ⁻¹' (Set.range e)ᶜ = ∅ := by ext x; simp
        rw [this, measure_empty]
      rw [ae_iff]
      apply measure_mono_null _ hnull
      intro y hy hmem
      obtain ⟨x, rfl⟩ := hmem
      apply hy
      rw [Kernel.deterministic_apply, hge x,
        Measure.dirac_apply' x (he.measurable (measurableSet_singleton (e x)))]
      simp
  have hzero : ∀ y, H (κ y) = 0 := fun y => by
    rw [Kernel.deterministic_apply]
    exact dirac_zero_of_chainRule hcr (g y)
  have hint : Integrable (fun y => H (κ y)) (μ.map e) := by
    simp_rw [hzero]
    exact integrable_zero _ _ _
  have heq := hcr μ e he.measurable κ hreg hint
  simp_rw [hzero] at heq
  rw [integral_zero, add_zero] at heq
  exact heq.symm

private lemma part3_continuous_chain_rule :
    ∀ H : Measure ℝ → ℝ,
      SatisfiesContinuousChainRule H →
      (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (e : ℝ → ℝ),
        MeasurableEmbedding e → H (μ.map e) = H μ) ∧
      (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], H μ = 0) := by
  have : IsProbabilityMeasure refMeasure := refMeasure_isProbability
  have : NullSingletonClass refMeasure := refMeasure_nullSingleton
  intro H hcr
  have hinv : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (e : ℝ → ℝ),
      MeasurableEmbedding e → H (μ.map e) = H μ :=
    fun μ _ e he => emb_invariance_of_chainRule hcr μ e he
  refine ⟨hinv, ?_⟩
  intro α hα
  let μp := (refMeasure.prod α).map equivProdReal
  let f : ℝ → ℝ := Prod.fst ∘ equivProdReal.symm
  have : IsProbabilityMeasure μp :=
    Measure.isProbabilityMeasure_map equivProdReal.measurable.aemeasurable
  have : NullSingletonClass μp := prod_map_equivProdReal_nullSingleton α
  have hf : Measurable f := measurable_fst.comp equivProdReal.symm.measurable
  obtain ⟨hmap, hreg⟩ := prodFiberKernel_isRegularCondDist α
  have hfib_val : ∀ y, H (prodFiberKernel α y) = H α := by
    intro y
    rw [prodFiberKernel_apply α y]
    have hemb : MeasurableEmbedding (fun v : ℝ => equivProdReal (y, v)) :=
      equivProdReal.measurableEmbedding.comp (measurableEmbedding_prodMk_left y)
    exact hinv α (fun v => equivProdReal (y, v)) hemb
  have hint : Integrable (fun y => H (prodFiberKernel α y)) (μp.map f) := by
    rw [hmap]
    simp_rw [hfib_val]
    exact integrable_const (H α)
  have hμp_ref : H μp = H refMeasure := by
    obtain ⟨ψ, hψ, hψmap⟩ := exists_emb_from_ref μp
    rw [← hψmap, hinv refMeasure ψ hψ]
  have heq := hcr μp f hf (prodFiberKernel α) hreg hint
  rw [hμp_ref, hmap] at heq
  simp_rw [hfib_val] at heq
  rw [integral_const, probReal_univ, one_smul] at heq
  linarith

/-!
## Part 5. Smooth Lebesgue-density contradiction with Shannon entropy
-/

private noncomputable def unifSym : Measure ℝ :=
  (2⁻¹ : ENNReal) • volume.restrict (Ioo (-1 : ℝ) 1)

private noncomputable def unifUnit : Measure ℝ :=
  volume.restrict (Ioo (0 : ℝ) 1)

private lemma unifSym_isProbability : IsProbabilityMeasure unifSym := by
  constructor
  rw [unifSym, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Ioo, show (1 : ℝ) - (-1) = 2 by norm_num, ENNReal.ofReal_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma unifUnit_isProbability : IsProbabilityMeasure unifUnit := by
  constructor
  rw [unifUnit, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]

private lemma unifSym_ac : unifSym ≪ volume :=
  Measure.AbsolutelyContinuous.mk fun s _ hs => by
    rw [unifSym, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_le_self.absolutelyContinuous hs, mul_zero]

private lemma unifUnit_ac : unifUnit ≪ volume :=
  Measure.restrict_le_self.absolutelyContinuous

private lemma volume_Ioo_neg_one_one_split (S : Set ℝ) (hS : MeasurableSet S) :
    volume (S ∩ Ioo (-1 : ℝ) 1) =
      volume (S ∩ Ioo (0 : ℝ) 1) + volume ((Neg.neg ⁻¹' S) ∩ Ioo (0 : ℝ) 1) := by
  have hunion : S ∩ Ioo (-1 : ℝ) 1 =
      (S ∩ Ioo (0 : ℝ) 1) ∪ (S ∩ Ioo (-1 : ℝ) 0) ∪ (S ∩ {0}) := by
    ext x
    simp only [mem_inter_iff, mem_Ioo, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨hxS, h1, h2⟩
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · exact Or.inl (Or.inr ⟨hxS, h1, hlt⟩)
      · exact Or.inr ⟨hxS, rfl⟩
      · exact Or.inl (Or.inl ⟨hxS, hgt, h2⟩)
    · rintro ((⟨hxS, h1, h2⟩ | ⟨hxS, h1, h2⟩) | ⟨hxS, rfl⟩)
      · exact ⟨hxS, by linarith, h2⟩
      · exact ⟨hxS, h1, by linarith⟩
      · exact ⟨hxS, by norm_num, by norm_num⟩
  have hzero : volume (S ∩ {0}) = 0 :=
    measure_mono_null Set.inter_subset_right (measure_singleton 0)
  have hdisj1 : Disjoint (S ∩ Ioo (0 : ℝ) 1) (S ∩ Ioo (-1 : ℝ) 0) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, h1, _⟩ ⟨_, _, h2⟩
    linarith
  have hdisj2 : Disjoint ((S ∩ Ioo (0 : ℝ) 1) ∪ (S ∩ Ioo (-1 : ℝ) 0)) (S ∩ {0}) := by
    rw [Set.disjoint_left]
    rintro x (⟨_, h1, _⟩ | ⟨_, _, h2⟩) ⟨_, rfl⟩ <;> linarith
  rw [hunion, measure_union hdisj2 (hS.inter (measurableSet_singleton 0)), hzero, add_zero,
    measure_union hdisj1 (hS.inter measurableSet_Ioo)]
  congr 1
  have hneg : volume (S ∩ Ioo (-1 : ℝ) 0) =
      (Measure.map Neg.neg volume) (S ∩ Ioo (-1 : ℝ) 0) := by
    rw [Measure.map_neg_eq_self]
  rw [hneg, Measure.map_apply measurable_neg (hS.inter measurableSet_Ioo)]
  congr 1
  ext x
  simp only [mem_preimage, mem_inter_iff, mem_Ioo]
  constructor <;> rintro ⟨hx, h1, h2⟩ <;> exact ⟨hx, by linarith, by linarith⟩

private lemma unifSym_map_abs : unifSym.map abs = unifUnit := by
  ext B hB
  rw [Measure.map_apply measurable_abs hB, unifSym, unifUnit, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurable_abs hB), Measure.restrict_apply hB,
    volume_Ioo_neg_one_one_split (abs ⁻¹' B) (measurable_abs hB)]
  have hpos : abs ⁻¹' B ∩ Ioo (0 : ℝ) 1 = B ∩ Ioo (0 : ℝ) 1 := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨hx, h1, h2⟩
    · rw [abs_of_pos h1] at hx; exact ⟨hx, h1, h2⟩
    · rw [abs_of_pos h1]; exact ⟨hx, h1, h2⟩
  have hneg : Neg.neg ⁻¹' (abs ⁻¹' B) ∩ Ioo (0 : ℝ) 1 = B ∩ Ioo (0 : ℝ) 1 := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ioo, abs_neg]
    constructor <;> rintro ⟨hx, h1, h2⟩
    · rw [abs_of_pos h1] at hx; exact ⟨hx, h1, h2⟩
    · rw [abs_of_pos h1]; exact ⟨hx, h1, h2⟩
  rw [hpos, hneg, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
    one_mul]

private lemma unifSym_map_affine :
    unifSym.map (fun x : ℝ => (2⁻¹ : ℝ) * x + 2⁻¹) = unifUnit := by
  have hm : Measurable (fun x : ℝ => (2⁻¹ : ℝ) * x + 2⁻¹) :=
    (measurable_const.mul measurable_id).add measurable_const
  have : IsProbabilityMeasure unifSym := unifSym_isProbability
  have : IsProbabilityMeasure unifUnit := unifUnit_isProbability
  have : IsProbabilityMeasure (unifSym.map (fun x : ℝ => (2⁻¹ : ℝ) * x + 2⁻¹)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  apply Measure.ext_of_Iic
  intro y
  rw [Measure.map_apply hm measurableSet_Iic, unifSym, unifUnit, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (hm measurableSet_Iic), Measure.restrict_apply measurableSet_Iic]
  have hset1 : volume ((fun x : ℝ => (2⁻¹ : ℝ) * x + 2⁻¹) ⁻¹' Iic y ∩ Ioo (-1 : ℝ) 1) =
      ENNReal.ofReal (min 1 (2 * y - 1) - (-1)) := by
    have hsub1 : Ioo (-1 : ℝ) (min 1 (2 * y - 1)) ⊆
        (fun x : ℝ => (2⁻¹ : ℝ) * x + 2⁻¹) ⁻¹' Iic y ∩ Ioo (-1 : ℝ) 1 := by
      intro x hx
      simp only [mem_Ioo, lt_min_iff] at hx
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo]
      exact ⟨by linarith, hx.1, hx.2.1⟩
    have hsub2 : (fun x : ℝ => (2⁻¹ : ℝ) * x + 2⁻¹) ⁻¹' Iic y ∩ Ioo (-1 : ℝ) 1 ⊆
        Ioo (-1 : ℝ) (min 1 (2 * y - 1)) ∪ {2 * y - 1} := by
      rintro x ⟨hxy, h1, h2⟩
      simp only [mem_preimage, mem_Iic] at hxy
      by_cases heq : x = 2 * y - 1
      · exact Or.inr heq
      · exact Or.inl ⟨h1, lt_min h2 (lt_of_le_of_ne (by linarith) heq)⟩
    have hle1 : volume (Ioo (-1 : ℝ) (min 1 (2 * y - 1))) ≤
        volume ((fun x : ℝ => (2⁻¹ : ℝ) * x + 2⁻¹) ⁻¹' Iic y ∩ Ioo (-1 : ℝ) 1) :=
      measure_mono hsub1
    have hle2 : volume ((fun x : ℝ => (2⁻¹ : ℝ) * x + 2⁻¹) ⁻¹' Iic y ∩ Ioo (-1 : ℝ) 1) ≤
        volume (Ioo (-1 : ℝ) (min 1 (2 * y - 1))) := by
      calc
        volume ((fun x : ℝ => (2⁻¹ : ℝ) * x + 2⁻¹) ⁻¹' Iic y ∩ Ioo (-1 : ℝ) 1)
            ≤ volume (Ioo (-1 : ℝ) (min 1 (2 * y - 1)) ∪ {2 * y - 1}) := measure_mono hsub2
        _ ≤ volume (Ioo (-1 : ℝ) (min 1 (2 * y - 1))) + volume ({2 * y - 1} : Set ℝ) :=
            measure_union_le _ _
        _ = volume (Ioo (-1 : ℝ) (min 1 (2 * y - 1))) := by rw [measure_singleton, add_zero]
    rw [le_antisymm hle2 hle1, Real.volume_Ioo]
  have hset2 : volume (Iic y ∩ Ioo (0 : ℝ) 1) = ENNReal.ofReal (min 1 y - 0) := by
    have hsub1 : Ioo (0 : ℝ) (min 1 y) ⊆ Iic y ∩ Ioo (0 : ℝ) 1 := by
      intro x hx
      simp only [mem_Ioo, lt_min_iff] at hx
      exact ⟨hx.2.2.le, hx.1, hx.2.1⟩
    have hsub2 : Iic y ∩ Ioo (0 : ℝ) 1 ⊆ Ioo (0 : ℝ) (min 1 y) ∪ {y} := by
      rintro x ⟨hxy, h1, h2⟩
      by_cases heq : x = y
      · exact Or.inr heq
      · exact Or.inl ⟨h1, lt_min h2 (lt_of_le_of_ne hxy heq)⟩
    have hle1 : volume (Ioo (0 : ℝ) (min 1 y)) ≤ volume (Iic y ∩ Ioo (0 : ℝ) 1) :=
      measure_mono hsub1
    have hle2 : volume (Iic y ∩ Ioo (0 : ℝ) 1) ≤ volume (Ioo (0 : ℝ) (min 1 y)) := by
      calc
        volume (Iic y ∩ Ioo (0 : ℝ) 1)
            ≤ volume (Ioo (0 : ℝ) (min 1 y) ∪ {y}) := measure_mono hsub2
        _ ≤ volume (Ioo (0 : ℝ) (min 1 y)) + volume ({y} : Set ℝ) := measure_union_le _ _
        _ = volume (Ioo (0 : ℝ) (min 1 y)) := by rw [measure_singleton, add_zero]
    rw [le_antisymm hle2 hle1, Real.volume_Ioo]
  rw [hset1, hset2]
  have halg : min (1 : ℝ) (2 * y - 1) - (-1) = 2 * (min 1 y - 0) := by
    rcases le_total 1 y with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]; ring
    · rw [min_eq_right h, min_eq_right (by linarith)]; ring
  rw [halg, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

private noncomputable def symKernel : Kernel ℝ ℝ :=
  { toFun := fun y => (2⁻¹ : ENNReal) • Measure.dirac y + (2⁻¹ : ENNReal) • Measure.dirac (-y)
    measurable' := by
      refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
      have heq : (fun y : ℝ =>
          ((2⁻¹ : ENNReal) • Measure.dirac y + (2⁻¹ : ENNReal) • Measure.dirac (-y)) s) =
          fun y : ℝ => (2⁻¹ : ENNReal) * s.indicator 1 y +
            (2⁻¹ : ENNReal) * (Neg.neg ⁻¹' s).indicator 1 y := by
        funext y
        rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
          Measure.dirac_apply' y hs, Measure.dirac_apply' (-y) hs]
        rfl
      rw [heq]
      exact (measurable_const.mul (measurable_one.indicator hs)).add
        (measurable_const.mul (measurable_one.indicator (measurable_neg hs))) }

private lemma symKernel_apply (y : ℝ) :
    symKernel y = (2⁻¹ : ENNReal) • Measure.dirac y + (2⁻¹ : ENNReal) • Measure.dirac (-y) :=
  rfl

private lemma symKernel_isRegularCondDist :
    IsRegularCondDist unifSym abs symKernel := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    intro y
    constructor
    rw [symKernel_apply, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      smul_eq_mul, smul_eq_mul, measure_univ, measure_univ, mul_one]
    exact ENNReal.inv_two_add_inv_two
  · intro A B hA hB
    rw [unifSym_map_abs]
    have hcongr : ∀ y, symKernel y A =
        (2⁻¹ : ENNReal) * A.indicator 1 y + (2⁻¹ : ENNReal) * (Neg.neg ⁻¹' A).indicator 1 y := by
      intro y
      rw [symKernel_apply, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        smul_eq_mul, smul_eq_mul, Measure.dirac_apply' y hA, Measure.dirac_apply' (-y) hA]
      rfl
    simp_rw [hcongr]
    have hm1 : Measurable (fun y : ℝ => (2⁻¹ : ENNReal) * A.indicator 1 y) :=
      measurable_const.mul (measurable_one.indicator hA)
    rw [lintegral_add_left hm1,
      lintegral_const_mul _ (measurable_one.indicator hA),
      lintegral_const_mul _ (measurable_one.indicator (measurable_neg hA)),
      lintegral_indicator_one hA, lintegral_indicator_one (measurable_neg hA),
      Measure.restrict_apply hA, Measure.restrict_apply (measurable_neg hA),
      unifUnit, Measure.restrict_apply (hA.inter hB),
      Measure.restrict_apply ((measurable_neg hA).inter hB)]
    rw [unifSym, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply (hA.inter (measurable_abs hB)),
      volume_Ioo_neg_one_one_split (A ∩ abs ⁻¹' B) (hA.inter (measurable_abs hB)), mul_add]
    have h1 : A ∩ abs ⁻¹' B ∩ Ioo (0 : ℝ) 1 = A ∩ B ∩ Ioo (0 : ℝ) 1 := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Ioo]
      constructor <;> rintro ⟨⟨hxA, hxB⟩, h1, h2⟩
      · rw [abs_of_pos h1] at hxB; exact ⟨⟨hxA, hxB⟩, h1, h2⟩
      · rw [abs_of_pos h1]; exact ⟨⟨hxA, hxB⟩, h1, h2⟩
    have h2 : Neg.neg ⁻¹' (A ∩ abs ⁻¹' B) ∩ Ioo (0 : ℝ) 1 =
        Neg.neg ⁻¹' A ∩ B ∩ Ioo (0 : ℝ) 1 := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Ioo, abs_neg]
      constructor <;> rintro ⟨⟨hxA, hxB⟩, h1, h2⟩
      · rw [abs_of_pos h1] at hxB; exact ⟨⟨hxA, hxB⟩, h1, h2⟩
      · rw [abs_of_pos h1]; exact ⟨⟨hxA, hxB⟩, h1, h2⟩
    rw [h1, h2]
  · rw [unifSym_map_abs, ae_iff]
    have hnull : unifUnit (Ioo (0 : ℝ) 1)ᶜ = 0 := by
      rw [unifUnit, Measure.restrict_apply measurableSet_Ioo.compl, Set.compl_inter_self,
        measure_empty]
    apply measure_mono_null _ hnull
    intro y hy hyIoo
    apply hy
    rw [symKernel_apply, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' y (measurable_abs (measurableSet_singleton y)),
      Measure.dirac_apply' (-y) (measurable_abs (measurableSet_singleton y))]
    have hypos : 0 < y := hyIoo.1
    have hmem1 : y ∈ abs ⁻¹' {y} := by simp [abs_of_pos hypos]
    have hmem2 : -y ∈ abs ⁻¹' {y} := by simp [abs_of_pos hypos]
    rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2]
    simp only [Pi.one_apply, mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma fairBernoulli_isProbability : IsProbabilityMeasure fairBernoulli := by
  constructor
  rw [fairBernoulli, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul, measure_univ, measure_univ, mul_one]
  exact ENNReal.inv_two_add_inv_two

private lemma fairBernoulli_map_affine (y : ℝ) :
    fairBernoulli.map (fun t : ℝ => (2 * y) * t + (-y)) = symKernel y := by
  have hm : Measurable (fun t : ℝ => (2 * y) * t + (-y)) :=
    (measurable_const.mul measurable_id).add measurable_const
  ext s hs
  rw [Measure.map_apply hm hs, fairBernoulli, symKernel_apply,
    Measure.add_apply, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' (0 : ℝ) (hm hs), Measure.dirac_apply' (1 : ℝ) (hm hs),
    Measure.dirac_apply' y hs, Measure.dirac_apply' (-y) hs]
  have h0 : (0 : ℝ) ∈ (fun t : ℝ => (2 * y) * t + (-y)) ⁻¹' s ↔ -y ∈ s := by
    simp only [mem_preimage]; rw [show (2 * y) * 0 + -y = -y by ring]
  have h1 : (1 : ℝ) ∈ (fun t : ℝ => (2 * y) * t + (-y)) ⁻¹' s ↔ y ∈ s := by
    simp only [mem_preimage]; rw [show (2 * y) * 1 + -y = y by ring]
  have hi0 : ((fun t : ℝ => (2 * y) * t + (-y)) ⁻¹' s).indicator (1 : ℝ → ENNReal) 0 =
      s.indicator (1 : ℝ → ENNReal) (-y) := by
    by_cases h : -y ∈ s
    · rw [Set.indicator_of_mem (h0.mpr h), Set.indicator_of_mem h]; rfl
    · rw [Set.indicator_of_notMem (mt h0.mp h), Set.indicator_of_notMem h]
  have hi1 : ((fun t : ℝ => (2 * y) * t + (-y)) ⁻¹' s).indicator (1 : ℝ → ENNReal) 1 =
      s.indicator (1 : ℝ → ENNReal) y := by
    by_cases h : y ∈ s
    · rw [Set.indicator_of_mem (h1.mpr h), Set.indicator_of_mem h]; rfl
    · rw [Set.indicator_of_notMem (mt h1.mp h), Set.indicator_of_notMem h]
  rw [hi0, hi1, add_comm]

private lemma part4_density_contradiction :
    ∀ H : Measure ℝ → ℝ,
      SatisfiesDensityChainRule H →
      (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b : ℝ),
        a ≠ 0 → H (μ.map (fun x => a * x + b)) = H μ) →
      H fairBernoulli = 0 := by
  have : IsProbabilityMeasure unifSym := unifSym_isProbability
  have : IsProbabilityMeasure unifUnit := unifUnit_isProbability
  have : IsProbabilityMeasure fairBernoulli := fairBernoulli_isProbability
  intro H hdcr haff
  have hH_eq : H unifUnit = H unifSym := by
    rw [← unifSym_map_affine]
    exact haff unifSym (2⁻¹ : ℝ) (2⁻¹ : ℝ) (by norm_num)
  have hfib_ae : (fun y => H (symKernel y)) =ᵐ[unifUnit] fun _ => H fairBernoulli := by
    have hnull : unifUnit (Ioo (0 : ℝ) 1)ᶜ = 0 := by
      rw [unifUnit, Measure.restrict_apply measurableSet_Ioo.compl, Set.compl_inter_self,
        measure_empty]
    rw [Filter.EventuallyEq, ae_iff]
    apply measure_mono_null _ hnull
    intro y hy hyIoo
    apply hy
    have h2y : (2 : ℝ) * y ≠ 0 := by linarith [hyIoo.1]
    rw [← fairBernoulli_map_affine y]
    exact haff fairBernoulli (2 * y) (-y) h2y
  have hint : Integrable (fun y => H (symKernel y)) (unifSym.map abs) := by
    rw [unifSym_map_abs]
    exact (integrable_const (H fairBernoulli)).congr hfib_ae.symm
  have heq := hdcr unifSym unifSym_ac abs continuous_abs (by rw [unifSym_map_abs]; exact unifUnit_ac)
    symKernel symKernel_isRegularCondDist hint
  rw [unifSym_map_abs, integral_congr_ae hfib_ae, integral_const, probReal_univ, one_smul,
    hH_eq] at heq
  linarith

end OMA.S_mo_485951_c2_Proof

theorem OMA.solution : type_of% @OMA.S_mo_485951_c2.main :=
  ⟨OMA.S_mo_485951_c2_Proof.part1_quantile,
   OMA.S_mo_485951_c2_Proof.part2_reparam_and_atomless,
   OMA.S_mo_485951_c2_Proof.part3_continuous_chain_rule,
   OMA.S_mo_485951_c2_Proof.part4_density_contradiction⟩
