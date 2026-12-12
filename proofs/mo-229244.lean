import OMAStatements.S_mo_229244
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

namespace OMA.X229244

instance haarE (m : ℕ) : (MeasureTheory.volume : Measure ((Fin m → ℝ) × ℝ)).IsAddHaarMeasure := by
  show ((volume : Measure (Fin m → ℝ)).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance

theorem vanish {m : ℕ} (u : (Fin m → ℝ) × ℝ → ℝ) (p : (Fin m → ℝ) × ℝ) (hp : p ∉ tsupport u) :
    u p = 0 ∧ fderiv ℝ u p = 0 := by
  have h := notMem_tsupport_iff_eventuallyEq.1 hp
  refine ⟨h.eq_of_nhds, ?_⟩
  rw [h.fderiv_eq]
  exact fderiv_const_apply _

theorem integ {m : ℕ} (u : (Fin m → ℝ) × ℝ → ℝ) (hc : HasCompactSupport u)
    (hs : tsupport u ⊆ {p | 0 < p.2}) (k : ℤ) (w : (Fin m → ℝ) × ℝ → ℝ) (hw : Continuous w)
    (hw0 : ∀ p, p ∉ tsupport u → w p = 0) :
    Integrable (fun p : (Fin m → ℝ) × ℝ => p.2 ^ k * w p) := by
  have hsup : Function.support w ⊆ tsupport u := by
    intro p hp
    by_contra h
    exact hp (hw0 p h)
  have hwc : HasCompactSupport w := hc.mono' hsup
  have hts : tsupport w ⊆ {p : (Fin m → ℝ) × ℝ | 0 < p.2} :=
    (closure_minimal hsup (isClosed_tsupport u)).trans hs
  have hopen : IsOpen {p : (Fin m → ℝ) × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  have hcont : Continuous (fun p : (Fin m → ℝ) × ℝ => p.2 ^ k * w p) := by
    apply ContinuousOn.continuous_of_tsupport_subset _ hopen
    · exact (tsupport_mul_subset_right).trans hts
    · exact (continuous_snd.continuousOn.zpow₀ k (fun p hp => Or.inl (ne_of_gt hp))).mul
        hw.continuousOn
  exact hcont.integrable_of_hasCompactSupport (hwc.mul_left)


theorem derivG {m : ℕ} (u : (Fin m → ℝ) × ℝ → ℝ) (hu : ContDiff ℝ 1 u)
    (hs : tsupport u ⊆ {p | 0 < p.2}) (p : (Fin m → ℝ) × ℝ) :
    DifferentiableAt ℝ (fun q : (Fin m → ℝ) × ℝ => q.2 ^ (-(m : ℤ)) * u q ^ 2) p ∧
    fderiv ℝ (fun q : (Fin m → ℝ) × ℝ => q.2 ^ (-(m : ℤ)) * u q ^ 2) p (0, 1) =
      -(m : ℝ) * (p.2 ^ (-((m : ℤ) + 1)) * u p ^ 2) +
        2 * (p.2 ^ (-(m : ℤ)) * (u p * fderiv ℝ u p (0, 1))) := by
  by_cases hp : 0 < p.2
  · have hz := (hasDerivAt_zpow (-(m : ℤ)) p.2 (Or.inl (ne_of_gt hp))).comp_hasFDerivAt p
      (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    have hd : HasFDerivAt u (fderiv ℝ u p) p :=
      ((hu.differentiable (by norm_num)) p).hasFDerivAt
    have h2' := hz.mul (hd.pow 2)
    have h2 : HasFDerivAt (fun q : (Fin m → ℝ) × ℝ => q.2 ^ (-(m : ℤ)) * u q ^ 2) _ p := h2'
    refine ⟨h2.differentiableAt, ?_⟩
    rw [h2.fderiv]
    have e : -((m : ℤ) + 1) = -(m : ℤ) - 1 := by ring
    rw [e]
    simp
    ring
  · have hnot : p ∉ tsupport u := fun h => hp (hs h)
    have h0 := vanish u p hnot
    have hev := notMem_tsupport_iff_eventuallyEq.1 hnot
    have hG : HasFDerivAt (fun q : (Fin m → ℝ) × ℝ => q.2 ^ (-(m : ℤ)) * u q ^ 2) (0 : (Fin m → ℝ) × ℝ →L[ℝ] ℝ) p := by
      apply (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq
      filter_upwards [hev] with q hq
      simp [hq]
    refine ⟨hG.differentiableAt, ?_⟩
    rw [hG.fderiv, h0.1, h0.2]
    simp

theorem final : ∀ (m : ℕ), 1 ≤ m → ∀ u : (Fin m → ℝ) × ℝ → ℝ,
    ContDiff ℝ 1 u → HasCompactSupport u → tsupport u ⊆ {p | 0 < p.2} →
    ((m : ℝ) ^ 2 / 4) * ∫ p in {p : (Fin m → ℝ) × ℝ | 0 < p.2}, p.2 ^ (-((m : ℤ) + 1)) * u p ^ 2
      ≤ ∫ p in {p : (Fin m → ℝ) × ℝ | 0 < p.2}, p.2 ^ (1 - (m : ℤ)) *
          ((∑ i : Fin m, (fderiv ℝ u p (Pi.single i 1, 0)) ^ 2) + (fderiv ℝ u p (0, 1)) ^ 2) := by
  intro m hm u hu hc hs
  set S := {p : (Fin m → ℝ) × ℝ | 0 < p.2} with hS
  have hSm : MeasurableSet S := (isOpen_lt continuous_const continuous_snd).measurableSet
  have hcd : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by norm_num)
  have hcu : Continuous u := hu.continuous
  have hcy : Continuous (fun p => fderiv ℝ u p (0, 1)) := hcd.clm_apply continuous_const
  -- the integrands
  set D : (Fin m → ℝ) × ℝ → ℝ := fun p => -(m : ℝ) * (p.2 ^ (-((m : ℤ) + 1)) * u p ^ 2) +
        2 * (p.2 ^ (-(m : ℤ)) * (u p * fderiv ℝ u p (0, 1))) with hD
  have iI : Integrable (fun p : (Fin m → ℝ) × ℝ => p.2 ^ (-((m : ℤ) + 1)) * u p ^ 2) :=
    integ u hc hs _ _ (hcu.pow 2) (fun p hp => by simp [(vanish u p hp).1])
  have iJ : Integrable (fun p : (Fin m → ℝ) × ℝ => p.2 ^ (1 - (m : ℤ)) *
          ((∑ i : Fin m, (fderiv ℝ u p (Pi.single i 1, 0)) ^ 2) + (fderiv ℝ u p (0, 1)) ^ 2)) :=
    integ u hc hs _ _ ((continuous_finsetSum _ (fun i _ =>
      (hcd.clm_apply continuous_const).pow 2)).add (hcy.pow 2))
      (fun p hp => by simp [(vanish u p hp).2])
  have iUY : Integrable (fun p : (Fin m → ℝ) × ℝ => p.2 ^ (-(m : ℤ)) * (u p * fderiv ℝ u p (0, 1))) :=
    integ u hc hs _ _ (hcu.mul hcy) (fun p hp => by simp [(vanish u p hp).1])
  have iD : Integrable D := (iI.const_mul _).add (iUY.const_mul _)
  have iG : Integrable (fun p : (Fin m → ℝ) × ℝ => p.2 ^ (-(m : ℤ)) * u p ^ 2) :=
    integ u hc hs _ _ (hcu.pow 2) (fun p hp => by simp [(vanish u p hp).1])
  -- integral of D vanishes
  have hD0 : ∫ p, D p = 0 := by
    have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure ((Fin m → ℝ) × ℝ)))
      (f := fun _ => (1 : ℝ)) (g := fun q : (Fin m → ℝ) × ℝ => q.2 ^ (-(m : ℤ)) * u q ^ 2)
      (v := ((0 : Fin m → ℝ), (1 : ℝ)))
      (by simp) (by
        simp only [one_mul]
        refine iD.congr (Filter.Eventually.of_forall (fun p => ?_))
        exact ((derivG u hu hs p).2).symm)
      (by simpa using iG) (fun _ _ => differentiableAt_const _)
      (fun p _ => (derivG u hu hs p).1)
    have hc1 : ∀ x, fderiv ℝ (fun _ : (Fin m → ℝ) × ℝ => (1 : ℝ)) x = 0 :=
      fun x => fderiv_const_apply _
    simp only [hc1, one_mul, zero_apply, zero_mul, integral_zero, neg_zero] at key
    rw [← key]
    congr 1
    funext p
    exact ((derivG u hu hs p).2).symm
  have hDS : ∫ p in S, D p = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, hD0]
    intro p hp
    have hnot : p ∉ tsupport u := fun h => hp (hs h)
    simp [hD, (vanish u p hnot).1]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  calc ((m : ℝ) ^ 2 / 4) * ∫ p in S, p.2 ^ (-((m : ℤ) + 1)) * u p ^ 2
      = ∫ p in S, (((m : ℝ) ^ 2 / 4) * (p.2 ^ (-((m : ℤ) + 1)) * u p ^ 2) + ((m : ℝ) / 2) * D p) := by
        rw [integral_add (iI.integrableOn.const_mul _) (iD.integrableOn.const_mul _),
          integral_const_mul, integral_const_mul, hDS]
        ring
    _ ≤ _ := by
        apply setIntegral_mono_on ((iI.const_mul _).add (iD.const_mul _)).integrableOn iJ.integrableOn hSm
        intro p hp
        have hy : 0 < p.2 := hp
        have hne : p.2 ≠ 0 := ne_of_gt hy
        set t := p.2 ^ (-((m : ℤ) + 1)) with ht
        have htp : 0 < t := zpow_pos hy _
        have e1 : p.2 ^ (-(m : ℤ)) = t * p.2 := by
          rw [ht, ← zpow_add_one₀ hne]; congr 1; ring
        have e2 : p.2 ^ (1 - (m : ℤ)) = t * p.2 ^ 2 := by
          rw [ht, ← zpow_natCast, ← zpow_add₀ hne]; congr 1; push_cast; ring
        simp only [hD, Pi.add_apply]
        rw [e1, e2, ← ht]
        have hsum : 0 ≤ ∑ i : Fin m, (fderiv ℝ u p (Pi.single i 1, 0)) ^ 2 :=
          Finset.sum_nonneg (fun i _ => sq_nonneg _)
        nlinarith [mul_nonneg htp.le (sq_nonneg (p.2 * fderiv ℝ u p (0, 1) - (m : ℝ) / 2 * u p)),
          mul_nonneg (mul_nonneg htp.le (sq_nonneg p.2)) hsum]

end OMA.X229244

theorem OMA.solution : type_of% @OMA.S_mo_229244.main := OMA.X229244.final
