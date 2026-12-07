import OMAStatements.S_mo_495234
import Mathlib

namespace OMA.P495234

open MeasureTheory OMA.S_mo_495234
open scoped ENNReal

theorem part1 (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) : wassersteinInfinity μ ν ≤ homeomorphismDistance μ ν := by
  unfold homeomorphismDistance
  refine le_iInf₂ fun h hh => ?_
  obtain ⟨_, hmap⟩ := hh
  unfold wassersteinInfinity
  letI : MeasurableSpace (X × X) := borel (X × X)
  haveI : BorelSpace (X × X) := ⟨rfl⟩
  have hf : Measurable (fun x : X => (x, h x)) := (continuous_id.prodMk h.continuous).measurable
  have hfst : Measurable (Prod.fst : X × X → X) := continuous_fst.measurable
  have hsnd : Measurable (Prod.snd : X × X → X) := continuous_snd.measurable
  have hed : Measurable (fun p : X × X => edist p.1 p.2) := continuous_edist.measurable
  refine iInf₂_le_of_le (μ.map (fun x : X => (x, h x))) ⟨?_, ?_⟩ ?_
  · rw [Measure.map_map hfst hf]
    exact Measure.map_id
  · rw [Measure.map_map hsnd hf]
    exact hmap
  · rw [essSup_map_measure hed.aemeasurable hf.aemeasurable]
    refine essSup_le_of_ae_le _ (Filter.Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply]
    rw [edist_comm]
    exact le_iSup (fun x => edist (h x) x) x

end OMA.P495234
namespace OMA.P495234

open MeasureTheory OMA.S_mo_495234
open scoped ENNReal ComplexConjugate

def pI : UnitCircle := ⟨Complex.I, by simp⟩
def p1 : UnitCircle := ⟨1, by simp⟩
def pmI : UnitCircle := ⟨-Complex.I, by simp⟩

def cj : UnitCircle ≃ₜ UnitCircle where
  toFun z := ⟨conj z.1, by simp⟩
  invFun z := ⟨conj z.1, by simp⟩
  left_inv z := Subtype.ext (by simp)
  right_inv z := Subtype.ext (by simp)
  continuous_toFun := (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk (fun z => by simp)
  continuous_invFun := (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk (fun z => by simp)

theorem cj_pI : cj pI = pmI := Subtype.ext (by simp [cj, pI, pmI])
theorem cj_p1 : cj p1 = p1 := Subtype.ext (by simp [cj, p1])
theorem cj_pmI : cj pmI = pI := Subtype.ext (by simp [cj, pI, pmI])

theorem pI_ne_p1 : pI ≠ p1 := fun h => by
  have := congrArg Subtype.val h
  simp [pI, p1, Complex.ext_iff] at this
theorem pI_ne_pmI : pI ≠ pmI := fun h => by
  have := congrArg Subtype.val h
  norm_num [pI, pmI, Complex.ext_iff] at this
theorem p1_ne_pmI : p1 ≠ pmI := fun h => by
  have := congrArg Subtype.val h
  simp [pmI, p1, Complex.ext_iff] at this

noncomputable def q : ℝ≥0∞ := 4⁻¹

noncomputable def mu : Measure UnitCircle :=
  q • (Measure.dirac pI + Measure.dirac pI + Measure.dirac p1 + Measure.dirac pmI)

noncomputable def nu : Measure UnitCircle :=
  q • (Measure.dirac pI + Measure.dirac p1 + Measure.dirac pmI + Measure.dirac pmI)

theorem q_ne_zero : q ≠ 0 := by simp [q]
theorem q_ne_top : q ≠ ⊤ := by simp [q]

theorem mu_prob : IsProbabilityMeasure mu := by
  constructor
  simp only [mu, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [q]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem cj_meas : Measurable cj := cj.continuous.measurable

theorem map_mu : mu.map cj = nu := by
  simp only [mu, nu, Measure.map_smul, Measure.map_add _ _ cj_meas,
    Measure.map_dirac' cj_meas, cj_pI, cj_p1, cj_pmI]
  congr 1
  abel

theorem compact (h : UnitCircle ≃ₜ UnitCircle) : compactlySupported h :=
  ⟨Set.univ, isCompact_univ, fun x hx => absurd (Set.mem_univ x) hx⟩

end OMA.P495234
namespace OMA.P495234

open MeasureTheory OMA.S_mo_495234
open scoped ENNReal ComplexConjugate

theorem mu_ac : mu ≪ nu := by
  intro s hs
  simp only [nu, mu, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply, smul_eq_mul,
    mul_eq_zero, q_ne_zero, false_or, add_eq_zero, Set.indicator_apply_eq_zero] at hs ⊢
  tauto

theorem nu_ac : nu ≪ mu := by
  intro s hs
  simp only [nu, mu, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply, smul_eq_mul,
    mul_eq_zero, q_ne_zero, false_or, add_eq_zero, Set.indicator_apply_eq_zero] at hs ⊢
  tauto

theorem dist_le (a b : UnitCircle) (h : ‖a.1 - b.1‖ ^ 2 ≤ 2) : edist a b ≤ ENNReal.ofReal (3 / 2) := by
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  rw [Subtype.dist_eq, dist_eq_norm]
  nlinarith [norm_nonneg (a.1 - b.1)]

theorem w_le : wassersteinInfinity mu nu ≤ ENNReal.ofReal (3 / 2) := by
  unfold wassersteinInfinity
  letI : MeasurableSpace (UnitCircle × UnitCircle) := borel (UnitCircle × UnitCircle)
  haveI : BorelSpace (UnitCircle × UnitCircle) := ⟨rfl⟩
  have hfst : Measurable (Prod.fst : UnitCircle × UnitCircle → UnitCircle) := continuous_fst.measurable
  have hsnd : Measurable (Prod.snd : UnitCircle × UnitCircle → UnitCircle) := continuous_snd.measurable
  refine iInf₂_le_of_le (q • (Measure.dirac (pI, pI) + Measure.dirac (pI, p1) +
      Measure.dirac (p1, pmI) + Measure.dirac (pmI, pmI))) ⟨?_, ?_⟩ ?_
  · simp only [mu, Measure.map_smul, Measure.map_add _ _ hfst, Measure.map_dirac' hfst]
  · simp only [nu, Measure.map_smul, Measure.map_add _ _ hsnd, Measure.map_dirac' hsnd]
  · refine essSup_le_of_ae_le _ ?_
    have hm : MeasurableSet {p : UnitCircle × UnitCircle | edist p.1 p.2 ≤ ENNReal.ofReal (3 / 2)} :=
      (isClosed_le continuous_edist continuous_const).measurableSet
    refine Measure.ae_smul_measure ?_ q
    simp only [ae_add_measure_iff]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [ae_dirac_iff hm]; simp
    · rw [ae_dirac_iff hm]
      apply dist_le
      simp only [pI, p1]
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]; norm_num
    · rw [ae_dirac_iff hm]
      apply dist_le
      simp only [pmI, p1]
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]; norm_num
    · rw [ae_dirac_iff hm]; simp

theorem nu_single (z : UnitCircle) (hz : z ≠ pmI) : nu {z} ≤ q := by
  simp only [nu, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply, smul_eq_mul,
    Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, Ne.symm hz, if_false, add_zero]
  rcases eq_or_ne z pI with rfl | h1
  · simp [Ne.symm pI_ne_p1]
  rcases eq_or_ne z p1 with rfl | h2
  · simp [pI_ne_p1]
  · simp [Ne.symm h1, Ne.symm h2]

theorem mu_pI : mu {pI} = q + q := by
  simp [mu, Measure.dirac_apply, Set.indicator_apply, Ne.symm pI_ne_p1, Ne.symm pI_ne_pmI,
    pI_ne_p1, pI_ne_pmI]

theorem forced (g : UnitCircle ≃ₜ UnitCircle) (hg : mu.map g = nu) : g pI = pmI := by
  have h1 : (mu.map g) {g pI} = mu {pI} := by
    rw [Measure.map_apply g.continuous.measurable (measurableSet_singleton _)]
    congr 1
    ext x
    simp
  rw [hg, mu_pI] at h1
  by_contra hne
  have := nu_single _ hne
  rw [h1] at this
  exact absurd this (not_le.2 (ENNReal.lt_add_right q_ne_top q_ne_zero))

end OMA.P495234
namespace OMA.P495234

open MeasureTheory OMA.S_mo_495234

theorem two_le : (2 : ENNReal) ≤ homeomorphismDistance mu nu := by
  unfold homeomorphismDistance
  refine le_iInf₂ fun g hg => le_iSup_of_le pI ?_
  rw [forced g hg.2, edist_dist, Subtype.dist_eq, dist_eq_norm]
  simp only [pmI, pI]
  have : -Complex.I - Complex.I = -(2 * Complex.I) := by ring
  rw [this, norm_neg, norm_mul, Complex.norm_I]
  simp

end OMA.P495234

open MeasureTheory OMA.S_mo_495234 OMA.P495234 in
theorem OMA.solution : type_of% @OMA.S_mo_495234.main := by
  refine ⟨fun X _ _ _ γ μ ν _ _ _ => part1 X μ ν, ?_⟩
  refine ⟨mu, mu, nu, mu_prob, ⟨Homeomorph.refl _, compact _, by simp⟩,
    ⟨cj, compact _, map_mu⟩, mu_ac, nu_ac, ?_⟩
  refine lt_of_le_of_lt w_le (lt_of_lt_of_le ?_ two_le)
  rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
