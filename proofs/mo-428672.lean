import OMAStatements.S_mo_428672
import Mathlib

open MeasureTheory in
open scoped Pointwise in
theorem OMA.W207.negMem {d : ℕ} (k : (Fin d → ℝ) → ℝ) (hsym : ∀ x, k x = k (-x))
    (s : Fin d → ℝ) (hs : s ∈ OMA.S_mo_428672.essSupp k) : -s ∈ OMA.S_mo_428672.essSupp k := by
  simp only [OMA.S_mo_428672.essSupp, Set.mem_compl_iff, Set.mem_sUnion, not_exists, not_and] at hs ⊢
  intro O ⟨hO, hk⟩ hsO
  apply hs (-O) ⟨hO.neg, ?_⟩ (by simpa using hsO)
  rw [Filter.EventuallyEq, ae_restrict_iff' hO.measurableSet] at hk
  rw [Filter.EventuallyEq, ae_restrict_iff' hO.neg.measurableSet]
  have := (Measure.measurePreserving_neg (volume : Measure (Fin d → ℝ))).quasiMeasurePreserving.tendsto_ae.eventually hk
  filter_upwards [this] with x hx hxO
  have := hx hxO
  simp only [Pi.zero_apply] at this ⊢
  rw [hsym, this]

open MeasureTheory in
open scoped Pointwise in
theorem OMA.W207.innerPos {d : ℕ} (Ω : Set (Fin d → ℝ)) (k : (Fin d → ℝ) → ℝ) (hΩ : IsOpen Ω)
    (hk0 : ∀ x, 0 ≤ k x) (hkm : Measurable k) (hsym : ∀ x, k x = k (-x))
    (y : Fin d → ℝ) (hy : y ∈ Ω + OMA.S_mo_428672.essSupp k) :
    (∫⁻ x in Ω, ENNReal.ofReal (k (x - y))) ≠ 0 := by
  obtain ⟨ω, hω, s, hs, rfl⟩ := hy
  have hns := OMA.W207.negMem k hsym s hs
  intro h0
  rw [lintegral_eq_zero_iff (by fun_prop), Filter.EventuallyEq,
    ae_restrict_iff' hΩ.measurableSet] at h0
  simp only [OMA.S_mo_428672.essSupp, Set.mem_compl_iff, Set.mem_sUnion, not_exists, not_and] at hns
  apply hns ((fun w => w + (ω + s)) ⁻¹' Ω) ⟨hΩ.preimage (by fun_prop), ?_⟩ (by simpa using hω)
  have hO : MeasurableSet ((fun w => w + (ω + s)) ⁻¹' Ω) := (hΩ.preimage (by fun_prop)).measurableSet
  rw [Filter.EventuallyEq, ae_restrict_iff' hO]
  have := (measurePreserving_add_right (volume : Measure (Fin d → ℝ)) (ω + s)).quasiMeasurePreserving.tendsto_ae.eventually h0
  filter_upwards [this] with w hw hwO
  have := hw hwO
  simp only [Pi.zero_apply, add_sub_cancel_right, ENNReal.ofReal_eq_zero] at this ⊢
  exact le_antisymm this (hk0 w)

open MeasureTheory in
open scoped Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_428672.main := by
  intro d Ω k u hΩ hk0 hkm _ hum hsym _ hcomp _ hint
  set K := Ω + OMA.S_mo_428672.essSupp k with hK
  have hKo : IsOpen K := hΩ.add_right
  have hmeas : Measurable (Function.uncurry fun x y : Fin d → ℝ => ENNReal.ofReal (|u y| ^ 2 * k (x - y))) := by
    apply ENNReal.measurable_ofReal.comp
    exact ((hum.comp measurable_snd).abs.pow_const 2).mul (hkm.comp (measurable_fst.sub measurable_snd))
  rw [lintegral_lintegral_swap hmeas.aemeasurable] at hint
  have hm2 : Measurable fun y => ∫⁻ x in Ω, ENNReal.ofReal (|u y| ^ 2 * k (x - y)) := by
    exact hmeas.lintegral_prod_left' (μ := volume.restrict Ω)
  rw [lintegral_eq_zero_iff hm2, Filter.EventuallyEq, ae_restrict_iff' hKo.measurableSet] at hint
  have hKu : u =ᵐ[volume.restrict K] 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hKo.measurableSet]
    filter_upwards [hint] with y hy hyK
    have h1 := hy hyK
    simp only [Pi.zero_apply] at h1 ⊢
    have h2 : ∫⁻ x in Ω, ENNReal.ofReal (|u y| ^ 2 * k (x - y)) =
        ENNReal.ofReal (|u y| ^ 2) * ∫⁻ x in Ω, ENNReal.ofReal (k (x - y)) := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      congr 1; ext x
      rw [ENNReal.ofReal_mul (by positivity)]
    rw [h2, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · rw [ENNReal.ofReal_eq_zero] at h1
      have : |u y| ^ 2 = 0 := le_antisymm h1 (by positivity)
      simpa using this
    · exact absurd h1 (OMA.W207.innerPos Ω k hΩ hk0 hkm hsym y hyK)
  have := (ae_restrict_union_iff K Kᶜ (fun y => u y = (0 : (Fin d → ℝ) → ℝ) y)).2 ⟨hKu, hcomp⟩
  rwa [Set.union_compl_self, Measure.restrict_univ] at this
