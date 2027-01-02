import OMAStatements.S_mo_297767_c2
import Mathlib

namespace OMA.S_mo_297767_c2

open MeasureTheory


section
variable (ν : Measure ℝ) [IsFiniteMeasure ν]

theorem int_of_cont (w : ℝ → ℝ) (R C : ℝ) (hR : ∀ᵐ x ∂ν, |x| ≤ R) (hw : Measurable w)
    (hC : ∀ x, |w x| ≤ C) (φ : ℝ × ℝ → ℝ) (hφ : Continuous φ) :
    Integrable (fun p : ℝ × ℝ => w p.1 * w p.2 * φ p) (ν.prod ν) := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_Icc (a := -R) (b := R))).exists_bound_of_continuousOn hφ.continuousOn
  refine Integrable.of_bound (C := C * C * M) ?_ ?_
  · exact (((hw.comp measurable_fst).mul (hw.comp measurable_snd)).mul hφ.measurable).aestronglyMeasurable
  · have h1 : ∀ᵐ p ∂(ν.prod ν), |p.1| ≤ R := Measure.quasiMeasurePreserving_fst.ae hR
    have h2 : ∀ᵐ p ∂(ν.prod ν), |p.2| ≤ R := Measure.quasiMeasurePreserving_snd.ae hR
    filter_upwards [h1, h2] with p h1 h2
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    rw [norm_mul, norm_mul]
    refine mul_le_mul (mul_le_mul (hC _) (hC _) (abs_nonneg _) hC0) (hM p ⟨abs_le.1 h1, abs_le.1 h2⟩)
      (norm_nonneg _) (by positivity)

theorem swap_half (F : ℝ × ℝ → ℝ) (hF : ∀ p, F p.swap = F p) :
    ∫ p in {p : ℝ × ℝ | p.1 < p.2}, F p ∂(ν.prod ν) = ∫ p in {p : ℝ × ℝ | p.2 < p.1}, F p ∂(ν.prod ν) := by
  have hm : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) (ν.prod ν) (ν.prod ν) := Measure.measurePreserving_swap
  have := hm.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding F {p | p.2 < p.1}
  rw [← this]
  simp only [hF]; rfl

theorem split_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ × ℝ → E)
    (h1 : IntegrableOn F {p : ℝ × ℝ | p.1 < p.2} (ν.prod ν))
    (h2 : IntegrableOn F {p : ℝ × ℝ | p.2 < p.1} (ν.prod ν)) :
    ∫ p in {p : ℝ × ℝ | p.1 ≠ p.2}, F p ∂(ν.prod ν) =
      ∫ p in {p : ℝ × ℝ | p.1 < p.2}, F p ∂(ν.prod ν) + ∫ p in {p : ℝ × ℝ | p.2 < p.1}, F p ∂(ν.prod ν) := by
  rw [← setIntegral_union _ (measurableSet_lt measurable_snd measurable_fst) h1 h2]
  · congr 2; ext p; exact ne_iff_lt_or_gt
  · rw [Set.disjoint_left]; intro p h h'; exact lt_asymm (show p.1 < p.2 from h) (show p.2 < p.1 from h')

theorem kcont (Λ : ℝ) (hΛ : 0 < Λ) :
    Continuous fun p : ℝ × ℝ => (p.1 - p.2) ^ 2 * (1 / 2 * Real.log (|p.1 - p.2| / Λ) - 3 / 4) := by
  have h := Real.continuous_mul_log
  have h2 : Continuous fun p : ℝ × ℝ => |p.1 - p.2| / Λ := by fun_prop
  have : (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2 * (1 / 2 * Real.log (|p.1 - p.2| / Λ) - 3 / 4)) =
      fun p => Λ / 2 * |p.1 - p.2| * ((|p.1 - p.2| / Λ) * Real.log (|p.1 - p.2| / Λ)) - 3 / 4 * (p.1 - p.2) ^ 2 := by
    funext p; rw [← sq_abs]; field_simp
  rw [this]
  have h3 : Continuous fun p : ℝ × ℝ => (|p.1 - p.2| / Λ) * Real.log (|p.1 - p.2| / Λ) := h.comp h2
  fun_prop

theorem part1 (w : ℝ → ℝ) (R C Λ : ℝ) (hΛ : 0 < Λ) (hR : ∀ᵐ x ∂ν, |x| ≤ R) (hw : Measurable w)
    (hC : ∀ x, |w x| ≤ C) : energyAbs ν w Λ = energyHalf ν w Λ := by
  have hi := int_of_cont ν w R C hR hw hC _ (kcont Λ hΛ)
  rw [energyAbs, energyHalf, split_ne ν _ hi.integrableOn hi.integrableOn, swap_half ν]
  · have : ∫ p in {p : ℝ × ℝ | p.2 < p.1}, w p.1 * w p.2 * ((p.1 - p.2) ^ 2 * (1 / 2 * Real.log (|p.1 - p.2| / Λ) - 3 / 4)) ∂(ν.prod ν) =
        ∫ p in {p : ℝ × ℝ | p.2 < p.1}, w p.1 * w p.2 * ((p.1 - p.2) ^ 2 * (1 / 2 * Real.log ((p.1 - p.2) / Λ) - 3 / 4)) ∂(ν.prod ν) := by
      refine setIntegral_congr_fun (measurableSet_lt measurable_snd measurable_fst) fun p hp => ?_
      have : p.2 < p.1 := hp
      simp only [abs_of_pos (sub_pos.2 this)]
    rw [this]; ring
  · intro p
    simp only [Prod.fst_swap, Prod.snd_swap, abs_sub_comm p.2 p.1]; ring

theorem moments (w : ℝ → ℝ) (R C : ℝ) (hR : ∀ᵐ x ∂ν, |x| ≤ R) (hw : Measurable w)
    (hC : ∀ x, |w x| ≤ C) : ∫ p in {p : ℝ × ℝ | p.1 < p.2}, w p.1 * w p.2 * (p.1 - p.2) ^ 2 ∂(ν.prod ν) =
      (∫ x, w x ∂ν) * (∫ x, x ^ 2 * w x ∂ν) - (∫ x, x * w x ∂ν) ^ 2 := by
  have hi := int_of_cont ν w R C hR hw hC (fun p => (p.1 - p.2) ^ 2) (by fun_prop)
  have hs := split_ne ν _ hi.integrableOn hi.integrableOn
  rw [← swap_half ν (fun p => w p.1 * w p.2 * (p.1 - p.2) ^ 2) (fun p => by simp; ring)] at hs
  have hall : ∫ p in {p : ℝ × ℝ | p.1 ≠ p.2}, w p.1 * w p.2 * (p.1 - p.2) ^ 2 ∂(ν.prod ν) =
      ∫ p, w p.1 * w p.2 * (p.1 - p.2) ^ 2 ∂(ν.prod ν) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_
    have : p.1 = p.2 := not_not.1 hp
    simp [this]
  have a1 := int_of_cont ν w R C hR hw hC (fun p => p.1 ^ 2) (by fun_prop)
  have a2 := int_of_cont ν w R C hR hw hC (fun p => 2 * p.1 * p.2) (by fun_prop)
  have a3 := int_of_cont ν w R C hR hw hC (fun p => p.2 ^ 2) (by fun_prop)
  have e : ∫ p, w p.1 * w p.2 * (p.1 - p.2) ^ 2 ∂(ν.prod ν) =
      2 * ((∫ x, w x ∂ν) * (∫ x, x ^ 2 * w x ∂ν) - (∫ x, x * w x ∂ν) ^ 2) := by
    have : (fun p : ℝ × ℝ => w p.1 * w p.2 * (p.1 - p.2) ^ 2) = fun p =>
        (w p.1 * w p.2 * p.1 ^ 2 - w p.1 * w p.2 * (2 * p.1 * p.2)) + w p.1 * w p.2 * p.2 ^ 2 := by
      funext p; ring
    have hq := integral_add (a1.sub a2) a3
    have hq2 := integral_sub a1 a2
    simp only [Pi.sub_apply] at hq
    rw [this, hq, hq2]
    have b1 := integral_prod_mul (μ := ν) (ν := ν) (fun x => x ^ 2 * w x) w
    have b2 := integral_prod_mul (μ := ν) (ν := ν) (fun x => x * w x) (fun x => x * w x)
    have b3 := integral_prod_mul (μ := ν) (ν := ν) w (fun x => x ^ 2 * w x)
    have c1 : ∫ p : ℝ × ℝ, w p.1 * w p.2 * p.1 ^ 2 ∂(ν.prod ν) = (∫ x, x ^ 2 * w x ∂ν) * ∫ x, w x ∂ν := by
      rw [← b1]; congr 1; funext p; ring
    have c2 : ∫ p : ℝ × ℝ, w p.1 * w p.2 * (2 * p.1 * p.2) ∂(ν.prod ν) = 2 * ((∫ x, x * w x ∂ν) * ∫ x, x * w x ∂ν) := by
      rw [← b2, ← integral_const_mul]; congr 1; funext p; ring
    have c3 : ∫ p : ℝ × ℝ, w p.1 * w p.2 * p.2 ^ 2 ∂(ν.prod ν) = (∫ x, w x ∂ν) * ∫ x, x ^ 2 * w x ∂ν := by
      rw [← b3]; congr 1; funext p; ring
    rw [c1, c2, c3]; ring
  rw [hall, e] at hs
  linarith

theorem part2 (w : ℝ → ℝ) (R C Λ : ℝ) (hΛ : 0 < Λ) (hR : ∀ᵐ x ∂ν, |x| ≤ R) (hw : Measurable w)
    (hC : ∀ x, |w x| ≤ C) : energyBranch ν w Λ - energyHalf ν w Λ = -(Real.pi * Complex.I / 8) *
        (((∫ x, w x ∂ν) * (∫ x, x ^ 2 * w x ∂ν) - (∫ x, x * w x ∂ν) ^ 2 : ℝ) : ℂ) := by
  rw [← part1 ν w R C Λ hΛ hR hw hC, ← moments ν w R C hR hw hC]
  have hi := int_of_cont ν w R C hR hw hC _ (kcont Λ hΛ)
  have hj := int_of_cont ν w R C hR hw hC (fun p => (p.1 - p.2) ^ 2) (by fun_prop)
  have mlt : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
  have mgt : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} := measurableSet_lt measurable_snd measurable_fst
  have elt : Set.EqOn (fun p : ℝ × ℝ => ((w p.1 * w p.2 * (p.1 - p.2) ^ 2 : ℝ) : ℂ) *
      (1 / 2 * Complex.log (((p.1 - p.2) / Λ : ℝ) : ℂ) - 3 / 4))
      (fun p => ((w p.1 * w p.2 * ((p.1 - p.2) ^ 2 * (1 / 2 * Real.log (|p.1 - p.2| / Λ) - 3 / 4)) : ℝ) : ℂ) +
        (Real.pi * Complex.I / 2) * ((w p.1 * w p.2 * (p.1 - p.2) ^ 2 : ℝ) : ℂ)) {p | p.1 < p.2} := by
    intro p hp
    have hp : p.1 < p.2 := hp
    have hneg : (p.1 - p.2) / Λ < 0 := div_neg_of_neg_of_pos (sub_neg.2 hp) hΛ
    have : Complex.log (((p.1 - p.2) / Λ : ℝ) : ℂ) = ((Real.log (|p.1 - p.2| / Λ) : ℝ) : ℂ) + Real.pi * Complex.I := by
      rw [Complex.log, Complex.arg_ofReal_of_neg hneg, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hΛ]
    simp only [this]; push_cast; ring
  have egt : Set.EqOn (fun p : ℝ × ℝ => ((w p.1 * w p.2 * (p.1 - p.2) ^ 2 : ℝ) : ℂ) *
      (1 / 2 * Complex.log (((p.1 - p.2) / Λ : ℝ) : ℂ) - 3 / 4))
      (fun p => ((w p.1 * w p.2 * ((p.1 - p.2) ^ 2 * (1 / 2 * Real.log (|p.1 - p.2| / Λ) - 3 / 4)) : ℝ) : ℂ)) {p | p.2 < p.1} := by
    intro p hp
    have hp : p.2 < p.1 := hp
    have hpos : 0 ≤ (p.1 - p.2) / Λ := (div_pos (sub_pos.2 hp) hΛ).le
    simp only [← Complex.ofReal_log hpos, abs_of_pos (sub_pos.2 hp)]; push_cast; ring
  have i1 : Integrable (fun p : ℝ × ℝ => ((w p.1 * w p.2 * ((p.1 - p.2) ^ 2 * (1 / 2 * Real.log (|p.1 - p.2| / Λ) - 3 / 4)) : ℝ) : ℂ)) (ν.prod ν) := hi.ofReal
  have j0 : Integrable (fun p : ℝ × ℝ => ((w p.1 * w p.2 * (p.1 - p.2) ^ 2 : ℝ) : ℂ)) (ν.prod ν) := hj.ofReal
  have j1 := j0.const_mul (Real.pi * Complex.I / 2)
  have s1 := split_ne ν (fun p : ℝ × ℝ => ((w p.1 * w p.2 * (p.1 - p.2) ^ 2 : ℝ) : ℂ) *
      (1 / 2 * Complex.log (((p.1 - p.2) / Λ : ℝ) : ℂ) - 3 / 4))
      ((i1.add j1).integrableOn.congr_fun elt.symm mlt) (i1.integrableOn.congr_fun egt.symm mgt)
  have s2 := split_ne ν _ hi.integrableOn hi.integrableOn
  rw [energyBranch, energyAbs, s1, s2, setIntegral_congr_fun mlt elt, setIntegral_congr_fun mgt egt,
    integral_add i1.integrableOn j1.integrableOn, integral_const_mul]
  have r : ∀ (s : Set (ℝ × ℝ)) (F : ℝ × ℝ → ℝ), ∫ p in s, ((F p : ℝ) : ℂ) ∂(ν.prod ν) =
      ((∫ p in s, F p ∂(ν.prod ν) : ℝ) : ℂ) := fun s F => integral_ofReal
  rw [r _ (fun p => w p.1 * w p.2 * ((p.1 - p.2) ^ 2 * (1 / 2 * Real.log (|p.1 - p.2| / Λ) - 3 / 4))),
    r _ (fun p => w p.1 * w p.2 * ((p.1 - p.2) ^ 2 * (1 / 2 * Real.log (|p.1 - p.2| / Λ) - 3 / 4))),
    r _ (fun p => w p.1 * w p.2 * (p.1 - p.2) ^ 2)]
  push_cast; ring

end

theorem sol : type_of% @OMA.S_mo_297767_c2.main := by
  refine ⟨fun ν _ w R C Λ hΛ hR hw hC => ⟨part1 ν w R C Λ hΛ hR hw hC, part2 ν w R C Λ hΛ hR hw hC⟩,
    fun N a Λ hΛ h0 => ?_⟩
  have hfin : IsFiniteMeasure (Measure.sum fun l => Measure.dirac (a l)) := by
    rw [Measure.sum_fintype]; infer_instance
  have hint : ∀ g : ℝ → ℝ, ∫ x, g x ∂(Measure.sum fun l => Measure.dirac (a l)) = ∑ l, g (a l) := by
    intro g
    rw [Measure.sum_fintype, integral_finsetSum_measure]
    · simp
    · intro l _; exact integrable_dirac (by simp)
  have hR : ∀ᵐ x ∂(Measure.sum fun l => Measure.dirac (a l)), |x| ≤ ∑ l, |a l| := by
    rw [Measure.ae_sum_iff]
    intro l
    rw [ae_dirac_eq]
    exact Finset.single_le_sum (f := fun l => |a l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
  rw [part2 _ (fun _ => 2) _ 2 Λ hΛ hR measurable_const (by simp), hint, hint, hint]
  simp only [← Finset.sum_mul, h0]
  simp; ring

end OMA.S_mo_297767_c2

theorem OMA.solution : type_of% @OMA.S_mo_297767_c2.main := OMA.S_mo_297767_c2.sol
