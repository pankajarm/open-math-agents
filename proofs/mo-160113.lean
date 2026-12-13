import OMAStatements.S_mo_160113
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

namespace X199w6D

open OMA.S_mo_160113

theorem integrable_g {n : ℕ} [MeasurableSpace (Sphere n)] [BorelSpace (Sphere n)]
    (μ : Measure (Sphere n)) [IsFiniteMeasure μ] (v : EuclideanSpace ℝ (Fin (n + 1))) :
    Integrable (fun ξ : Sphere n => |@inner ℝ _ _ ξ.1 v|) μ := by
  have hc : Continuous (fun ξ : Sphere n => |@inner ℝ _ _ ξ.1 v|) := by fun_prop
  refine Integrable.of_bound hc.aestronglyMeasurable ‖v‖ (Filter.Eventually.of_forall ?_)
  intro ξ
  rw [Real.norm_eq_abs, abs_abs]
  have h1 := abs_real_inner_le_norm ξ.1 v
  have h2 : ‖ξ.1‖ = 1 := by simpa using ξ.2
  rw [h2, one_mul] at h1
  exact h1

end X199w6D

theorem OMA.solution : type_of% @OMA.S_mo_160113.main := by
  intro n _ _ μ _
  have hint := X199w6D.integrable_g μ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    exact integral_nonneg (fun _ => abs_nonneg _)
  · intro c v
    unfold OMA.S_mo_160113.cosineTransform
    simp_rw [real_inner_smul_right, abs_mul]
    exact integral_const_mul _ _
  · intro v w
    unfold OMA.S_mo_160113.cosineTransform
    rw [← integral_add (hint v) (hint w)]
    refine integral_mono (hint (v + w)) ((hint v).add (hint w)) ?_
    intro ξ
    simp only [inner_add_right]
    exact abs_add_le _ _
  · constructor
    · intro hF v hv
      by_contra hcon
      push Not at hcon
      apply hv
      apply hF
      unfold OMA.S_mo_160113.cosineTransform
      have hae : (fun ξ : OMA.S_mo_160113.Sphere n => |@inner ℝ _ _ ξ.1 v|) =ᵐ[μ] 0 := by
        filter_upwards [Measure.support_mem_ae (μ := μ)] with ξ hξ
        simp [hcon ξ hξ]
      rw [integral_congr_ae hae]
      simp
    · intro hS v hv
      by_contra hne
      obtain ⟨ξ, hξ, hin⟩ := hS v hne
      have hc : Continuous (fun η : OMA.S_mo_160113.Sphere n => @inner ℝ _ _ η.1 v) := by
        fun_prop
      have hU : IsOpen {η : OMA.S_mo_160113.Sphere n | @inner ℝ _ _ η.1 v ≠ 0} :=
        isOpen_ne.preimage hc
      have hpos := (Measure.mem_support_iff_forall ξ).mp hξ _ (hU.mem_nhds hin)
      have h0 := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) (hint v)).mp hv
      rw [Filter.EventuallyEq, ae_iff] at h0
      have : {η : OMA.S_mo_160113.Sphere n | @inner ℝ _ _ η.1 v ≠ 0} =
          {a | ¬ (|@inner ℝ _ _ a.1 v| = (0 : OMA.S_mo_160113.Sphere n → ℝ) a)} := by
        ext a; simp
      rw [this, h0] at hpos
      exact lt_irrefl _ hpos
