import OMAStatements.S_mo_135747
import Mathlib

namespace OMA.W3008

open scoped Matrix.Norms.Operator ContDiff
open Filter MeasureTheory OMA.S_mo_135747

noncomputable def trivRep (d : ℕ) : Rep d where
  action := 1
  continuous_action := continuous_const

lemma coeff_triv (d : ℕ) (v w : Fin d → ℂ) (g : G) :
    coefficient (trivRep d) v w g = ∑ i, star (w i) * v i := by
  simp [coefficient, trivRep]

lemma trace_triv (d : ℕ) (g : G) : ((trivRep d).action g).val.trace = d := by
  simp [trivRep]

lemma irred_one : OMA.S_mo_135747.Irreducible (trivRep 1) := by
  refine ⟨one_pos, fun W _ => ?_⟩
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · right
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    have h0 : w 0 ≠ 0 := by
      intro h
      apply hw0
      funext i
      fin_cases i
      exact h
    rw [eq_top_iff]
    intro v _
    have hv : v = (v 0 / w 0) • w := by
      funext i
      fin_cases i
      simp [h0]
    rw [hv]
    exact W.smul_mem _ hw

lemma fell : FellConverges (fun _ => trivRep 1) (trivRep 2) := by
  intro v w
  refine ⟨fun _ _ => ∑ i, star (w i) * v i, fun _ _ => 1, ?_⟩
  have h1 : (fun n : ℕ => coefficient ((fun _ => trivRep 1) n)
      ((fun (_ : ℕ) (_ : Fin 1) => ∑ i, star (w i) * v i) n)
        ((fun (_ : ℕ) (_ : Fin 1) => (1 : ℂ)) n)) =
      fun (_ : ℕ) (_ : G) => ∑ i, star (w i) * v i := by
    funext n g
    simp [coeff_triv]
  have h2 : coefficient (trivRep 2) v w = fun _ => ∑ i, star (w i) * v i := by
    funext g
    exact coeff_triv 2 v w g
  rw [h1, h2]
  exact (tendsto_const_nhds (x := ∑ i, star (w i) * v i)).tendstoUniformly_const.tendstoLocallyUniformly

noncomputable def bump : ContDiffBump (1 : Ambient) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

noncomputable def realFn (g : G) : ℝ := bump (g : Ambient)

noncomputable def testFn (g : G) : ℂ := (realFn g : ℂ)

lemma isUnit_of_mem_ball (x : Ambient) (hx : x ∈ Metric.closedBall (1 : Ambient) (1 / 2)) :
    IsUnit x := by
  have h : ‖(1 : Ambient) - x‖ < 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hx
    linarith
  have := (Units.oneSub ((1 : Ambient) - x) h).isUnit
  simpa using this

lemma realFn_compact : HasCompactSupport realFn := by
  set K1 : Set Ambient := Metric.closedBall (1 : Ambient) (1 / 2)
  have hK1 : IsCompact K1 := isCompact_closedBall _ _
  have hcont : ContinuousOn Ring.inverse K1 := by
    intro x hx
    obtain ⟨u, rfl⟩ := isUnit_of_mem_ball x hx
    exact (NormedRing.inverse_continuousAt u).continuousWithinAt
  set K2 : Set Ambient := Ring.inverse '' K1
  have hK2 : IsCompact K2 := hK1.image_of_continuousOn hcont
  have hK : IsCompact (Units.embedProduct Ambient ⁻¹' (K1 ×ˢ (MulOpposite.op '' K2))) :=
    Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (hK1.prod (hK2.image MulOpposite.continuous_op))
  refine IsCompact.of_isClosed_subset hK (isClosed_tsupport _) ?_
  have hsub : tsupport realFn ⊆ (fun g : G => (g : Ambient)) ⁻¹' K1 := by
    apply closure_minimal
    · intro g hg
      have : (g : Ambient) ∈ Function.support bump := hg
      rw [bump.support_eq] at this
      exact Metric.ball_subset_closedBall this
    · exact Metric.isClosed_closedBall.preimage Units.continuous_val
  intro g hg
  have hg1 : (g : Ambient) ∈ K1 := hsub hg
  simp only [Set.mem_preimage, Units.embedProduct_apply, Set.mem_prod]
  refine ⟨hg1, ⟨Ring.inverse (g : Ambient), ⟨g, hg1, rfl⟩, ?_⟩⟩
  rw [Ring.inverse_unit]

lemma testFn_isTest : IsTestFunction testFn := by
  refine ⟨?_, fun A => ((bump A : ℝ) : ℂ), ?_, fun g => rfl⟩
  · exact realFn_compact.comp_left Complex.ofReal_zero
  · exact (Complex.ofRealCLM.contDiff.comp bump.contDiff).contDiffOn

end OMA.W3008

open scoped Matrix.Norms.Operator ContDiff in
open Filter MeasureTheory OMA.S_mo_135747 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135747.main) := by
  intro h
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  have _ : LocallyCompactSpace Ambient :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  have _ : LocallyCompactSpace G := inferInstance
  let μ : Measure G := Measure.haar
  obtain ⟨P, h1, h2⟩ := h (d := fun _ => 1) (e := 2) (fun _ => OMA.W3008.trivRep 1)
    (OMA.W3008.trivRep 2) (fun _ => OMA.W3008.irred_one) two_pos μ
  have hc := h2.mp (h1.mp OMA.W3008.fell) OMA.W3008.testFn OMA.W3008.testFn_isTest
  have e1 : character (OMA.W3008.trivRep 1) μ OMA.W3008.testFn =
      ∫ g, OMA.W3008.testFn g ∂μ := by
    simp [character, OMA.W3008.trace_triv]
  have e2 : character (OMA.W3008.trivRep 2) μ OMA.W3008.testFn =
      (∫ g, OMA.W3008.testFn g ∂μ) * 2 := by
    simp only [character, OMA.W3008.trace_triv]
    rw [integral_mul_const]
    norm_num
  simp only [e1, e2] at hc
  have heq := tendsto_nhds_unique tendsto_const_nhds hc
  have hpos : 0 < ∫ g, OMA.W3008.realFn g ∂μ := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) ?_
      OMA.W3008.realFn_compact ?_ ?_
    · exact OMA.W3008.bump.continuous.comp Units.continuous_val
    · intro g
      exact OMA.W3008.bump.nonneg
    · have : OMA.W3008.realFn 1 = 1 := by
        apply OMA.W3008.bump.one_of_mem_closedBall
        simp [OMA.W3008.bump]
      rw [this]
      exact one_ne_zero
  have hint : ∫ g, OMA.W3008.testFn g ∂μ = ((∫ g, OMA.W3008.realFn g ∂μ : ℝ) : ℂ) :=
    integral_ofReal
  rw [hint] at heq
  have : ((∫ g, OMA.W3008.realFn g ∂μ : ℝ) : ℂ) = 0 := by
    linear_combination -heq
  rw [Complex.ofReal_eq_zero] at this
  linarith
