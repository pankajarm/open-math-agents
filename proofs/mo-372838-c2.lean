import OMAStatements.S_mo_372838_c2
import Mathlib

namespace BoundedNoise
open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_372838_c2

private lemma closed (a b Δ M : ℝ) : IsClosed (boundedMoves a b Δ M) := by
  have : boundedMoves a b Δ M = ⋂ (s : Set.Icc a b) (t : Set.Icc a b) (_ : |(s : ℝ) - t| ≤ Δ), {ω | |ω s - ω t| ≤ M} := by
    ext ω; simp only [boundedMoves, Set.mem_iInter, Set.mem_setOf_eq]
  rw [this]
  exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) continuous_const

private lemma mono (a b Δ : ℝ) : Monotone (boundedMoves a b Δ) := fun _ _ h _ hω s t hst => (hω s t hst).trans h

private lemma union (a b Δ : ℝ) : ⋃ M, boundedMoves a b Δ M = Set.univ := by
  refine Set.eq_univ_of_forall fun ω => Set.mem_iUnion.2 ⟨‖ω‖ + ‖ω‖, fun s t _ => ?_⟩
  exact (abs_sub _ _).trans (add_le_add (ω.norm_coe_le_norm s) (ω.norm_coe_le_norm t))

variable {X : Type} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]

private lemma cond_real {A : Set X} (hA : MeasurableSet A) (E : Set X) :
    (cond P A).real E = (P.real A)⁻¹ * P.real (A ∩ E) := by
  rw [Measure.real, cond_apply hA, ENNReal.toReal_mul, ENNReal.toReal_inv]; rfl

private lemma tv {A E : Set X} (hA : MeasurableSet A) (h0 : 0 < P.real A) :
    |(cond P A).real E - P.real E| ≤ P.real Aᶜ := by
  rw [cond_real P hA, probReal_compl_eq_one_sub hA]
  have h1 : P.real (A ∩ E) ≤ P.real A := measureReal_mono Set.inter_subset_left
  have h2 : P.real (A ∩ E) + P.real (E \ A) = P.real E := by
    rw [Set.inter_comm]; exact measureReal_inter_add_sdiff hA
  have h3 : P.real (E \ A) ≤ 1 - P.real A := by
    rw [← probReal_compl_eq_one_sub hA]; exact measureReal_mono fun x hx => hx.2
  have h4 : 0 ≤ P.real (E \ A) := measureReal_nonneg
  have h5 : 0 ≤ P.real (A ∩ E) := measureReal_nonneg
  have h6 : P.real A ≤ 1 := measureReal_le_one
  set p := P.real A
  set x := P.real (A ∩ E)
  have h7 : p⁻¹ * x ≤ 1 := by rw [inv_mul_le_iff₀ h0]; linarith
  have h8 : x = p * (p⁻¹ * x) := by field_simp
  have h9 : 0 ≤ p⁻¹ * x := by positivity
  set y := p⁻¹ * x
  rw [← h2, abs_le, h8]
  constructor <;> nlinarith

private lemma tv_eq {A : Set X} (hA : MeasurableSet A) (h0 : 0 < P.real A) :
    |(cond P A).real A - P.real A| = P.real Aᶜ := by
  rw [cond_real P hA, probReal_compl_eq_one_sub hA, Set.inter_self, inv_mul_cancel₀ h0.ne',
    abs_of_nonneg (sub_nonneg.2 measureReal_le_one)]

end BoundedNoise

open BoundedNoise MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_372838_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_372838_c2.main := by
  intro a b Δ _ _ P _
  have hm : ∀ M, MeasurableSet (boundedMoves a b Δ M) := fun M => (closed a b Δ M).measurableSet
  have h1 : Tendsto (fun M => P.real (boundedMoves a b Δ M)) atTop (𝓝 1) := by
    have h := tendsto_measure_iUnion_atTop (μ := P) (mono a b Δ)
    rw [union, measure_univ] at h
    have h' := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
    rw [ENNReal.toReal_one] at h'
    exact h'
  refine ⟨closed a b Δ, h1, fun M h0 => ⟨cond_absolutelyContinuous, fun E _ => tv P (hm M) h0, tv_eq P (hm M) h0⟩, ?_⟩
  intro g
  have hg : Integrable (fun ω => g ω) P := g.integrable P
  have h2 := tendsto_setIntegral_of_monotone (μ := P) (f := fun ω => g ω) hm (mono a b Δ) hg.integrableOn
  rw [union, setIntegral_univ] at h2
  have h3 := (h1.inv₀ one_ne_zero).mul h2
  rw [inv_one, one_mul] at h3
  refine h3.congr fun M => ?_
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv]; rfl
