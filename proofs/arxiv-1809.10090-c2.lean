import OMAStatements.S_arxiv_1809_10090_c2
import Mathlib

namespace Horo
open OMA.S_arxiv_1809_10090_c2
open MeasureTheory Filter Topology UpperHalfPlane Set
open scoped MatrixGroups OnePoint

instance ccs : ContinuousConstSMul SL(2, ℤ) ℍ :=
  ⟨fun g => continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ g : GL (Fin 2) ℝ)⟩

instance pdsl : ProperlyDiscontinuousSMul SL(2, ℤ) ℍ := by
  constructor
  intro K L hK hL
  let φ : SL(2, ℤ) →* GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ
  have h := (properlyDiscontinuousSL2ZRange).finite_disjoint_inter_image hK hL
  have hinj : Function.Injective (fun γ : SL(2, ℤ) => (⟨φ γ, ⟨γ, rfl⟩⟩ : 𝒮ℒ)) := by
    intro a b hab
    have h1 : φ a = φ b := congrArg Subtype.val hab
    exact Matrix.SpecialLinearGroup.mapGL_injective h1
  have h2 := Set.Finite.preimage hinj.injOn h
  exact h2

lemma im_bound (g : SL(2, ℤ)) (z : ℍ) : (g • z).im ≤ max z.im (1 / z.im) := by
  have hy := z.im_pos
  rw [ModularGroup.im_smul_eq_div_normSq]
  have hd : Complex.normSq (denom g z) = ((g 1 0 : ℝ) * z.re + g 1 1) ^ 2 + (g 1 0 : ℝ) ^ 2 * z.im ^ 2 := by
    rw [ModularGroup.denom_apply, Complex.normSq_apply]
    simp
    ring
  rw [hd]
  by_cases hc : g 1 0 = 0
  · apply le_max_of_le_left
    have hdet := Matrix.det_fin_two g.1
    rw [g.2, hc, mul_zero, sub_zero] at hdet
    have h1 : (g 1 1) ^ 2 = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet.symm with h | h <;> rw [h.2] <;> norm_num
    have h2 : ((g 1 1 : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast h1
    rw [hc]; simp [h2]
  · apply le_max_of_le_right
    have h1 : (1 : ℝ) ≤ (g 1 0 : ℝ) ^ 2 := by
      have : 1 ≤ (g 1 0) ^ 2 := by have := sq_pos_of_ne_zero hc; omega
      exact_mod_cast this
    have h2 : z.im ^ 2 ≤ ((g 1 0 : ℝ) * z.re + g 1 1) ^ 2 + (g 1 0 : ℝ) ^ 2 * z.im ^ 2 := by nlinarith [sq_nonneg z.im, sq_nonneg ((g 1 0 : ℝ) * z.re + g 1 1)]
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h2) hy]
    nlinarith

lemma quot_open : IsOpenQuotientMap (fun z : ℍ => (Quotient.mk _ z : Modular)) :=
  MulAction.isOpenQuotientMap_quotientMk

lemma compact_bound (s : Set Modular) (hs : IsCompact s) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℍ, (Quotient.mk _ z : Modular) ∈ s → z.im ≤ M := by
  let U : ℕ → Set Modular := fun n => (fun z : ℍ => (Quotient.mk _ z : Modular)) ''
    {z : ℍ | 1 / ((n : ℝ) + 1) < z.im ∧ z.im < n + 1}
  have hUo : ∀ n, IsOpen (U n) := fun n => quot_open.isOpenMap _
    ((isOpen_lt continuous_const UpperHalfPlane.continuous_im).inter
      (isOpen_lt UpperHalfPlane.continuous_im continuous_const))
  have hUm : Monotone U := by
    intro m n hmn
    apply image_mono
    rintro z ⟨h1, h2⟩
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    refine ⟨lt_of_le_of_lt ?_ h1, by linarith⟩
    apply one_div_le_one_div_of_le (by positivity); linarith
  have hcov : s ⊆ ⋃ n, U n := by
    intro q _
    obtain ⟨z, rfl⟩ := quot_open.surjective q
    obtain ⟨n, hn⟩ := exists_nat_gt (max z.im (1 / z.im))
    have h1 := lt_of_le_of_lt (le_max_left _ _) hn
    have h2 := lt_of_le_of_lt (le_max_right _ _) hn
    refine mem_iUnion.2 ⟨n, z, ⟨?_, by linarith⟩, rfl⟩
    rw [div_lt_iff₀ z.im_pos] at h2
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [z.im_pos]
  obtain ⟨n, hn⟩ := hs.elim_directed_cover U hUo hcov hUm.directed_le
  refine ⟨n + 1, by positivity, fun z hz => ?_⟩
  obtain ⟨w, ⟨h1, h2⟩, hw⟩ := hn hz
  have hrel : MulAction.orbitRel SL(2, ℤ) ℍ z w := Quotient.exact hw.symm
  obtain ⟨g, rfl⟩ := hrel
  refine (im_bound g w).trans (max_le h2.le ?_)
  rw [div_lt_iff₀ (by positivity)] at h1
  rw [div_le_iff₀ w.im_pos]; linarith

lemma point_zero (x : ℝ) : point 0 x = ∞ := by simp [point]

lemma point_cont_t (x : ℝ) : ContinuousOn (fun t => point t x) (Ici 0) := by
  intro t ht
  rcases (mem_Ici.1 ht).eq_or_lt with h | h
  · subst h
    rw [ContinuousWithinAt, point_zero, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro s ⟨-, hs⟩
    obtain ⟨M, hM, hb⟩ := compact_bound s hs
    have : Iio (1 / M) ∈ 𝓝[Ici 0] (0 : ℝ) := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
    filter_upwards [this] with t ht'
    by_cases h0 : 0 < t
    · left
      rw [point, dif_pos h0]
      refine ⟨_, ?_, rfl⟩
      intro hmem
      have h1 := hb _ hmem
      have h2 : t⁻¹ ≤ M := h1
      have h3 : t < 1 / M := ht'
      rw [lt_div_iff₀ hM] at h3
      rw [inv_le_iff_one_le_mul₀ h0] at h2
      linarith
    · right; rw [point, dif_neg h0]; rfl
  · apply ContinuousAt.continuousWithinAt
    have h1 : ContinuousOn (fun t => point t x) (Ioi 0) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h2 : (Ioi (0 : ℝ)).domRestrict (fun t => point t x) = fun t : Ioi (0 : ℝ) =>
          ((Quotient.mk _ (⟨⟨x, t.1⁻¹⟩, inv_pos.2 t.2⟩ : ℍ) : Modular) : OnePoint Modular) := by
        funext t
        change point t.1 x = _
        rw [point, dif_pos (mem_Ioi.1 t.2)]
      rw [h2]
      refine OnePoint.continuous_coe.comp (quot_open.continuous.comp ?_)
      rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
      have h3 : Continuous (fun t : Ioi (0 : ℝ) => t.1⁻¹) :=
        continuous_subtype_val.inv₀ (fun t => (mem_Ioi.1 t.2).ne')
      have h4 : Continuous (fun t : Ioi (0 : ℝ) => (x : ℂ) + (t.1⁻¹ : ℝ) * Complex.I) := by fun_prop
      convert h4 using 2 with t
      apply Complex.ext <;> simp
    exact h1.continuousAt (Ioi_mem_nhds h)

lemma point_cont_x (t : ℝ) : Continuous (fun x => point t x) := by
  by_cases h : 0 < t
  · have h2 : (fun x => point t x) = fun x : ℝ =>
        ((Quotient.mk _ (⟨⟨x, t⁻¹⟩, inv_pos.2 h⟩ : ℍ) : Modular) : OnePoint Modular) := by
      funext x; rw [point, dif_pos h]
    rw [h2]
    refine OnePoint.continuous_coe.comp (quot_open.continuous.comp ?_)
    rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
    have h4 : Continuous (fun x : ℝ => (x : ℂ) + (t⁻¹ : ℝ) * Complex.I) := by fun_prop
    convert h4 using 2 with x
    apply Complex.ext <;> simp
  · have h2 : (fun x => point t x) = fun _ => ∞ := by
      funext x; rw [point, dif_neg h]
    rw [h2]; exact continuous_const

lemma point_eq_infty (t x : ℝ) (ht : 0 ≤ t) : point t x = ∞ ↔ t = 0 := by
  constructor
  · intro h
    by_contra h0
    rw [point, dif_pos (lt_of_le_of_ne ht (Ne.symm h0))] at h
    exact OnePoint.coe_ne_infty _ h
  · rintro rfl; exact point_zero x

/-- The one-point compactification of a nice second countable space is second countable. -/
lemma onePoint_sc (X : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] : SecondCountableTopology (OnePoint X) := by
  let K : CompactExhaustion X := default
  let B : Set (Set (OnePoint X)) := ((fun b : Set X => ((↑) : X → OnePoint X) '' b) ''
    TopologicalSpace.countableBasis X) ∪ range (fun n : ℕ => (((↑) : X → OnePoint X) '' (K n))ᶜ)
  have hB : TopologicalSpace.IsTopologicalBasis B := by
    apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ (⟨b, hb, rfl⟩ | ⟨n, rfl⟩)
      · exact OnePoint.isOpen_image_coe.2 (TopologicalSpace.isOpen_of_mem_countableBasis hb)
      · exact OnePoint.isOpen_compl_image_coe.2 ⟨(K.isCompact n).isClosed, K.isCompact n⟩
    · intro a U ha hU
      induction a using OnePoint.rec with
      | infty =>
        have h1 := (OnePoint.isOpen_iff_of_mem ha).1 hU
        obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact h1.2
        refine ⟨_, Or.inr ⟨n, rfl⟩, OnePoint.infty_notMem_image_coe, ?_⟩
        intro y hy
        induction y using OnePoint.rec with
        | infty => exact ha
        | coe y =>
          by_contra hyU
          exact hy ⟨y, hn hyU, rfl⟩
      | coe a =>
        have h1 : IsOpen (((↑) : X → OnePoint X) ⁻¹' U) := hU.preimage OnePoint.continuous_coe
        obtain ⟨b, hb, hab, hbU⟩ := (TopologicalSpace.isBasis_countableBasis X).exists_subset_of_mem_open ha h1
        exact ⟨_, Or.inl ⟨b, hb, rfl⟩, ⟨a, hab, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hbU hy⟩
  exact hB.secondCountableTopology
    (((TopologicalSpace.countable_countableBasis X).image _).union (countable_range _))

instance : LocallyCompactSpace Modular := quot_open.locallyCompactSpace
instance : SecondCountableTopology Modular := ContinuousConstSMul.secondCountableTopology
instance : T2Space Modular := t2Space_of_properlyDiscontinuousSMul_of_t2Space
instance : SecondCountableTopology (OnePoint Modular) := onePoint_sc _
instance (r : ℕ) : TopologicalSpace.MetrizableSpace (Satake r) :=
  TopologicalSpace.metrizableSpace_of_t3_secondCountable _

lemma param_cont {r : ℕ} (t : Fin r → ℝ) :
    Continuous (fun x : Fin r → ℝ => (fun j => point (t j) (x j) : Satake r)) :=
  continuous_pi fun j => (point_cont_x (t j)).comp (continuous_apply j)

instance cube_prob (r : ℕ) : IsProbabilityMeasure ((volume : Measure (Fin r → ℝ)).restrict (Icc 0 1)) := by
  constructor
  rw [Measure.restrict_apply_univ, Real.volume_Icc_pi]
  simp

lemma horo_prob {r : ℕ} (t : Fin r → ℝ) : IsProbabilityMeasure (horo t) :=
  Measure.isProbabilityMeasure_map (param_cont t).measurable.aemeasurable

theorem main (r : ℕ) : ∃ μ : (Fin r → ℝ) → ProbabilityMeasure (Satake r),
    (∀ t, (μ t : Measure (Satake r)) = horo t) ∧
    ContinuousOn μ {t | ∀ j, 0 ≤ t j} ∧
    (∀ t, (∀ j, 0 ≤ t j) → (μ t : Measure (Satake r)) (stratum {j | t j = 0}) = 1) ∧
    ∀ d : ℝ, 0 < d →
      IsCompact (μ '' {t | ∀ j, 0 ≤ t j ∧ t j ≤ d}) ∧
      ∀ (t : ℕ → Fin r → ℝ) (ν : ProbabilityMeasure (Satake r)), (∀ n j, 0 < t n j ∧ t n j ≤ d) →
        Tendsto (fun n => μ (t n)) atTop (𝓝 ν) →
        ∃ s : Fin r → ℝ, (∀ j, 0 ≤ s j ∧ s j ≤ d) ∧ ν = μ s ∧
          ∀ I : Set (Fin r), (ν : Measure (Satake r)) (stratum I) ≠ 0 ↔ I = {j | s j = 0} := by
  let μ : (Fin r → ℝ) → ProbabilityMeasure (Satake r) := fun t => ⟨horo t, horo_prob t⟩
  have hcont : ContinuousOn μ {t | ∀ j, 0 ≤ t j} := by
    intro t ht
    rw [ContinuousWithinAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hint : ∀ s : Fin r → ℝ, ∫ z, f z ∂(μ s : Measure (Satake r)) =
        ∫ x in Icc (0 : Fin r → ℝ) 1, f (fun j => point (s j) (x j)) := by
      intro s
      exact integral_map (param_cont s).measurable.aemeasurable f.continuous.aestronglyMeasurable
    simp_rw [hint]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
    · exact Eventually.of_forall fun s => (f.continuous.comp (param_cont s)).aestronglyMeasurable
    · exact Eventually.of_forall fun s => Eventually.of_forall fun x => f.norm_coe_le_norm _
    · exact integrable_const _
    · refine Eventually.of_forall fun x => (f.continuous.tendsto _).comp ?_
      rw [tendsto_pi_nhds]
      intro j
      have h1 := point_cont_t (x j) (t j) (ht j)
      refine h1.tendsto.comp ?_
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact ((continuous_apply j).tendsto t).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs using hs j
  have hstr : ∀ t : Fin r → ℝ, (∀ j, 0 ≤ t j) → ∀ I : Set (Fin r), (μ t : Measure (Satake r)) (stratum I) =
      if I = {j | t j = 0} then 1 else 0 := by
    intro t ht I
    have hmeas : MeasurableSet (stratum I : Set (Satake r)) := by
      have : (stratum I : Set (Satake r)) = ⋂ j, {z : Satake r | z j = ∞ ↔ j ∈ I} := by
        ext z; simp [stratum]
      rw [this]
      refine MeasurableSet.iInter fun j => ?_
      have hcl : MeasurableSet {z : Satake r | z j = ∞} :=
        (isClosed_eq (continuous_apply j) continuous_const).measurableSet
      by_cases hj : j ∈ I
      · simpa [hj] using hcl
      · have h2 : {z : Satake r | z j = ∞ ↔ j ∈ I} = {z : Satake r | z j = ∞}ᶜ := by
          ext z; simp [hj]
        rw [h2]; exact hcl.compl
    change horo t (stratum I) = _
    rw [horo, Measure.map_apply (param_cont t).measurable hmeas]
    have hpre : (fun x : Fin r → ℝ => (fun j => point (t j) (x j) : Satake r)) ⁻¹' (stratum I) =
        if I = {j | t j = 0} then univ else ∅ := by
      ext x
      simp only [mem_preimage, stratum, mem_ofPred_eq, point_eq_infty _ _ (ht _)]
      split_ifs with hI
      · simp [hI]
      · simp only [mem_empty_iff_false, iff_false]
        intro h
        exact hI (by ext j; exact (h j).symm)
    rw [hpre]
    split_ifs
    · exact measure_univ
    · exact measure_empty
  refine ⟨μ, fun t => rfl, hcont, fun t ht => by rw [hstr t ht, if_pos rfl], fun d hd => ?_⟩
  have hcomp : IsCompact (μ '' {t | ∀ j, 0 ≤ t j ∧ t j ≤ d}) := by
    have h1 : {t : Fin r → ℝ | ∀ j, 0 ≤ t j ∧ t j ≤ d} = univ.pi fun _ => Icc 0 d := by
      ext t; simp only [mem_ofPred_eq, Set.mem_pi, mem_univ, forall_true_left, mem_Icc]
    refine IsCompact.image_of_continuousOn ?_ (hcont.mono fun t ht j => (ht j).1)
    rw [h1]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  refine ⟨hcomp, fun t ν ht hν => ?_⟩
  have hmem : ν ∈ μ '' {t | ∀ j, 0 ≤ t j ∧ t j ≤ d} :=
    hcomp.isClosed.mem_of_tendsto hν (Eventually.of_forall fun n => ⟨t n, fun j => ⟨(ht n j).1.le, (ht n j).2⟩, rfl⟩)
  obtain ⟨s, hs, rfl⟩ := hmem
  refine ⟨s, hs, rfl, fun I => ?_⟩
  rw [hstr s (fun j => (hs j).1)]
  split_ifs with h <;> simp [h]

end Horo

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_10090_c2.main := Horo.main
