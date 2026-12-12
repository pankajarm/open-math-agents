import OMAStatements.S_mo_352928
import Mathlib
-- Credit: @pankajarm

namespace OMA.R352928
open MeasureTheory
open scoped ENNReal

theorem singl {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (g : X ≃ X) (hg : Measurable g) (μ : Measure X) (hμ : Measure.map g μ = μ) (y : X) :
    μ {g y} = μ {y} := by
  have h : (Measure.map g μ) {g y} = μ {g y} := by rw [hμ]
  rw [Measure.map_apply hg (measurableSet_singleton _)] at h
  have : g ⁻¹' {g y} = {y} := by
    ext z; simp
  rw [this] at h
  exact h.symm

theorem fwd {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {ι : Type}
    (f : ι → X ≃ X) (hf : ∀ i, Measurable (f i))
    (s : Set X) (hs : s.Finite) (hne : s.Nonempty) (hinv : ∀ i, f i '' s = s) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧
      (∀ i, Measure.map (f i) μ = μ) ∧ ∃ x, 0 < μ {x} := by
  refine ⟨ProbabilityTheory.uniformOn s, ProbabilityTheory.isProbabilityMeasure_uniformOn hs hne,
    fun i => ?_, ?_⟩
  · ext A hA
    rw [Measure.map_apply (hf i) hA, ProbabilityTheory.uniformOn,
      ProbabilityTheory.cond_apply hs.measurableSet, ProbabilityTheory.cond_apply hs.measurableSet]
    congr 1
    rw [Measure.count_apply (hs.subset Set.inter_subset_left).measurableSet,
      Measure.count_apply (hs.subset Set.inter_subset_left).measurableSet]
    have himg : (f i) '' (s ∩ (f i) ⁻¹' A) = s ∩ A := by
      rw [Set.image_inter_preimage, hinv i]
    rw [← himg, ((f i).injective.injOn).encard_image]
  · obtain ⟨x, hx⟩ := hne
    refine ⟨x, ?_⟩
    rw [ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply hs.measurableSet,
      Set.inter_singleton_of_mem hx, Measure.count_singleton, mul_one]
    exact ENNReal.inv_pos.mpr (Measure.count_apply_lt_top.2 hs).ne

theorem bwd {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {ι : Type}
    (f : ι → X ≃ X) (hf : ∀ i, Measurable (f i)) (μ : Measure X) (hP : IsProbabilityMeasure μ)
    (hinv : ∀ i, Measure.map (f i) μ = μ) (x : X) (hx : 0 < μ {x}) :
    ∃ s : Set X, s.Finite ∧ s.Nonempty ∧ ∀ i, f i '' s = s := by
  have hT : Set.Finite {y : X | μ {x} ≤ μ ({y} : Set X)} := by
    apply Measure.finite_const_le_meas_of_disjoint_iUnion μ hx (fun y => measurableSet_singleton y)
    · intro a b hab
      simpa using hab
    · exact measure_ne_top μ _
  obtain ⟨y0, hy0, hmax⟩ := Set.exists_max_image _ (fun y => μ ({y} : Set X)) hT ⟨x, show μ {x} ≤ μ {x} from le_rfl⟩
  have hle : ∀ y, μ {y} ≤ μ {y0} := by
    intro y
    by_cases hy : μ {x} ≤ μ {y}
    · exact hmax y hy
    · exact le_trans (le_of_lt (not_le.mp hy)) hy0
  refine ⟨{y | μ {y} = μ {y0}}, hT.subset ?_, ⟨y0, rfl⟩, fun i => ?_⟩
  · intro y hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    rw [hy]; exact hy0
  · ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [singl (f i) (hf i) μ (hinv i) z, hz]
    · intro hy
      refine ⟨(f i).symm y, ?_, by simp⟩
      have := singl (f i) (hf i) μ (hinv i) ((f i).symm y)
      simp only [Equiv.apply_symm_apply] at this
      rw [← this, hy]

end OMA.R352928

theorem OMA.solution : type_of% @OMA.S_mo_352928.main := by
  intro ι f
  have hf : ∀ i, Measurable ((f i).toEquiv) := fun i => (f i).continuous.measurable
  constructor
  · rintro ⟨s, hs, hne, hinv⟩
    exact OMA.R352928.fwd (fun i => (f i).toEquiv) hf s hs hne hinv
  · rintro ⟨μ, hP, hinv, x, hx⟩
    exact OMA.R352928.bwd (fun i => (f i).toEquiv) hf μ hP hinv x hx
