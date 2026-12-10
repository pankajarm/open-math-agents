import OMAStatements.S_mo_154874
import Mathlib

namespace OMA.W225_154874

open MeasureTheory Filter Topology
open OMA.S_mo_154874

noncomputable def mass (μ : P₁) : ℝ := test (BoundedContinuousFunction.const ℝ 1) μ

lemma mass_eq (μ : P₁) : mass μ = 1 + ∫ x, |x| ∂(μ.val : Measure ℝ) := by
  have hi : Integrable (fun x : ℝ => |x|) (μ.val : Measure ℝ) := μ.2
  simp only [mass, test, weight, BoundedContinuousFunction.const_apply, mul_one]
  rw [integral_add (integrable_const 1) hi]
  simp

lemma mass_pos (μ : P₁) : 0 < mass μ := by
  rw [mass_eq]
  have : 0 ≤ ∫ x, |x| ∂(μ.val : Measure ℝ) := integral_nonneg fun x => abs_nonneg x
  linarith

noncomputable def dens (μ : P₁) (x : ℝ) : NNReal := Real.toNNReal ((1 + |x|) / mass μ)

lemma dens_coe (μ : P₁) (x : ℝ) : (dens μ x : ℝ) = (1 + |x|) / mass μ := by
  rw [dens, Real.coe_toNNReal]
  exact div_nonneg (by positivity) (mass_pos μ).le

lemma dens_meas (μ : P₁) : Measurable (dens μ) := by
  unfold dens
  fun_prop

lemma integrable_weight (μ : P₁) (g : BoundedContinuousFunction ℝ ℝ) :
    Integrable (fun x => weight x * g x) (μ.val : Measure ℝ) := by
  have hi : Integrable (fun x : ℝ => 1 + |x|) (μ.val : Measure ℝ) :=
    (integrable_const 1).add μ.2
  refine (hi.mul_const ‖g‖).mono' ?_ ?_
  · exact (by unfold weight; fun_prop : Continuous fun x => weight x * g x).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    rw [norm_mul, weight]
    have h1 : ‖(1 + |x| : ℝ)‖ = 1 + |x| := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [h1]
    exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm x) (by positivity)

lemma integral_dens (μ : P₁) (g : BoundedContinuousFunction ℝ ℝ) :
    ∫ x, g x ∂((μ.val : Measure ℝ).withDensity fun x => (dens μ x : ENNReal)) =
      test g μ / mass μ := by
  rw [integral_withDensity_eq_integral_smul (dens_meas μ)]
  simp only [NNReal.smul_def, dens_coe, smul_eq_mul, test, weight]
  rw [← integral_div]
  congr 1
  funext x
  ring

lemma isProb (μ : P₁) :
    IsProbabilityMeasure ((μ.val : Measure ℝ).withDensity fun x => (dens μ x : ENNReal)) := by
  constructor
  have h := integral_dens μ (BoundedContinuousFunction.const ℝ 1)
  have hm := mass_pos μ
  change _ = mass μ / mass μ at h
  rw [div_self hm.ne'] at h
  simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one,
    Measure.real] at h
  exact (ENNReal.toReal_eq_one_iff _).1 h

noncomputable def nu (μ : P₁) : ProbabilityMeasure ℝ :=
  ⟨(μ.val : Measure ℝ).withDensity fun x => (dens μ x : ENNReal), isProb μ⟩

lemma integral_nu (μ : P₁) (g : BoundedContinuousFunction ℝ ℝ) :
    ∫ x, g x ∂((nu μ : ProbabilityMeasure ℝ) : Measure ℝ) = test g μ / mass μ :=
  integral_dens μ g

noncomputable def Phi (μ : P₁) : ProbabilityMeasure ℝ × ℝ := (nu μ, mass μ)

lemma cont_test (g : BoundedContinuousFunction ℝ ℝ) :
    @Continuous P₁ ℝ momentTopology _ (test g) :=
  continuous_iInf_dom (t₁ := fun g : BoundedContinuousFunction ℝ ℝ =>
    TopologicalSpace.induced (test g) (inferInstance : TopologicalSpace ℝ)) (i := g)
    continuous_induced_dom

lemma gen {X : Type*} [TopologicalSpace X] (Ph : X → ProbabilityMeasure ℝ × ℝ)
    (T : BoundedContinuousFunction ℝ ℝ → X → ℝ)
    (hT : ∀ g μ, T g μ = (Ph μ).2 * ∫ x, g x ∂(((Ph μ).1 : ProbabilityMeasure ℝ) : Measure ℝ))
    (hnu : ∀ g μ, ∫ x, g x ∂(((Ph μ).1 : ProbabilityMeasure ℝ) : Measure ℝ) =
      T g μ / (Ph μ).2)
    (hpos : ∀ μ, 0 < (Ph μ).2) (hm : Continuous fun μ => (Ph μ).2) :
    (∀ g, Continuous (T g)) ↔ Continuous Ph := by
  constructor
  · intro h
    refine Continuous.prodMk ?_ hm
    refine ProbabilityMeasure.continuous_iff_forall_continuous_integral.2 fun g => ?_
    have : (fun μ => ∫ x, g x ∂(((Ph μ).1 : ProbabilityMeasure ℝ) : Measure ℝ)) =
        fun μ => T g μ / (Ph μ).2 := funext fun μ => hnu g μ
    rw [this]
    exact (h g).div hm fun μ => (hpos μ).ne'
  · intro hP g
    have : T g = fun μ => (Ph μ).2 * ∫ x, g x ∂(((Ph μ).1 : ProbabilityMeasure ℝ) : Measure ℝ) :=
      funext fun μ => hT g μ
    rw [this]
    exact (continuous_snd.comp hP).mul
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).comp
        (continuous_fst.comp hP))

lemma topo_eq : momentTopology = TopologicalSpace.induced Phi inferInstance := by
  have hT : ∀ (g : BoundedContinuousFunction ℝ ℝ) μ, test g μ =
      (Phi μ).2 * ∫ x, g x ∂(((Phi μ).1 : ProbabilityMeasure ℝ) : Measure ℝ) := by
    intro g μ
    simp only [Phi, integral_nu]
    field_simp [(mass_pos μ).ne']
  have hnu : ∀ (g : BoundedContinuousFunction ℝ ℝ) μ,
      ∫ x, g x ∂(((Phi μ).1 : ProbabilityMeasure ℝ) : Measure ℝ) = test g μ / (Phi μ).2 :=
    fun g μ => integral_nu μ g
  have hpos : ∀ μ, 0 < (Phi μ).2 := fun μ => mass_pos μ
  apply le_antisymm
  · apply continuous_iff_le_induced.1
    exact (@gen P₁ momentTopology Phi test hT hnu hpos (cont_test _)).1 cont_test
  · refine le_iInf fun g => continuous_iff_le_induced.1 ?_
    have hP : Continuous[TopologicalSpace.induced Phi inferInstance, inferInstance] Phi :=
      continuous_induced_dom
    exact (@gen P₁ (TopologicalSpace.induced Phi inferInstance) Phi test hT hnu hpos
      (@Continuous.comp P₁ (ProbabilityMeasure ℝ × ℝ) ℝ (TopologicalSpace.induced Phi inferInstance)
        _ _ _ _ continuous_snd hP)).2 hP g

end OMA.W225_154874

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_154874.main := by
  refine ⟨?_, fun μs μ => ?_⟩
  · rw [OMA.W225_154874.topo_eq]
    exact TopologicalSpace.firstCountableTopology_induced _ _ _
  · unfold OMA.S_mo_154874.momentTopology
    rw [nhds_iInf, tendsto_iInf]
    simp only [nhds_induced, tendsto_comap_iff, Function.comp_def]
