import OMAStatements.S_mo_252375_c2
import Mathlib

namespace HeatPotC2

open MeasureTheory Filter Topology

lemma weight_le {n : ℕ} (a k t : ℝ) (hk : 0 < k) (ht : 0 ≤ t) (ξ : EuclideanSpace ℝ (Fin n))
    (hξ : k ≤ ‖ξ‖) : Real.exp (-2 * t * (‖ξ‖ ^ 2 + a)) ≤ Real.exp (-2 * t * (k ^ 2 + a)) := by
  apply Real.exp_le_exp.2
  have h2 : k ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ hk.le hξ 2
  nlinarith [mul_le_mul_of_nonneg_left h2 ht]

lemma upper (n : ℕ) (a k t : ℝ) (hk : 0 < k) (ht : 0 ≤ t) (g : EuclideanSpace ℝ (Fin n) → ℂ)
    (hg : MemLp g 2 volume) :
    OMA.S_mo_252375_c2.highPart n a k t g ≤
      Real.exp (-2 * t * (k ^ 2 + a)) * ∫ ξ, ‖g ξ‖ ^ 2 := by
  have hint : Integrable (fun ξ => ‖g ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hg.1).1 hg
  have hS : MeasurableSet {ξ : EuclideanSpace ℝ (Fin n) | k ≤ ‖ξ‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  unfold OMA.S_mo_252375_c2.highPart
  calc (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | k ≤ ‖ξ‖},
          Real.exp (-2 * t * (‖ξ‖ ^ 2 + a)) * ‖g ξ‖ ^ 2)
      ≤ ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | k ≤ ‖ξ‖},
          Real.exp (-2 * t * (k ^ 2 + a)) * ‖g ξ‖ ^ 2 := by
        apply integral_mono_of_nonneg (ae_of_all _ fun ξ => by positivity)
          ((hint.const_mul _).integrableOn)
        exact (ae_restrict_mem hS).mono fun ξ hξ =>
          mul_le_mul_of_nonneg_right (weight_le a k t hk ht ξ hξ) (by positivity)
    _ = Real.exp (-2 * t * (k ^ 2 + a)) *
          ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | k ≤ ‖ξ‖}, ‖g ξ‖ ^ 2 :=
        integral_const_mul _ _
    _ ≤ Real.exp (-2 * t * (k ^ 2 + a)) * ∫ ξ, ‖g ξ‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hint (ae_of_all _ fun _ => by positivity))
          (Real.exp_pos _).le

lemma sharp (n : ℕ) (hn : 1 ≤ n) (a k t : ℝ) (hk : 0 < k) (ht : 0 ≤ t) (c : ℝ)
    (hc : c < Real.exp (-2 * t * (k ^ 2 + a))) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℂ, MemLp g 2 volume ∧
      c * ∫ ξ, ‖g ξ‖ ^ 2 < OMA.S_mo_252375_c2.highPart n a k t g := by
  set f : ℝ → ℝ := fun r => Real.exp (-2 * t * (r ^ 2 + a)) with hf
  have hcont : Continuous f := by fun_prop
  have hev : ∀ᶠ r in 𝓝 k, c < f r := hcont.continuousAt.eventually (lt_mem_nhds hc)
  obtain ⟨r, hr1, hr2⟩ :=
    ((hev.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi k))).and
      (self_mem_nhdsWithin (s := Set.Ioi k) (a := k))).exists
  have hkr : k < r := hr2
  set S' : Set (EuclideanSpace ℝ (Fin n)) := {ξ | k ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r} with hS'def
  have hS' : MeasurableSet S' :=
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hS : MeasurableSet {ξ : EuclideanSpace ℝ (Fin n) | k ≤ ‖ξ‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  have hsub : S' ⊆ Metric.closedBall 0 r := fun ξ hξ => by
    simpa [Metric.mem_closedBall, dist_zero_right] using hξ.2
  have hfin : volume S' < ⊤ :=
    lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top
  -- a ball inside the shell
  set v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ ((k + r) / 2) with hv
  have hvn : ‖v‖ = (k + r) / 2 := by
    rw [hv, EuclideanSpace.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hball : Metric.ball v ((r - k) / 2) ⊆ S' := by
    intro ξ hξ
    rw [Metric.mem_ball, dist_eq_norm] at hξ
    have h1 := norm_sub_norm_le ξ v
    have h2 := norm_sub_norm_le v ξ
    rw [norm_sub_rev v ξ] at h2
    refine ⟨?_, ?_⟩ <;> linarith
  have hpos : 0 < volume S' :=
    lt_of_lt_of_le (Metric.measure_ball_pos volume v (by linarith)) (measure_mono hball)
  have hreal : 0 < volume.real S' := ENNReal.toReal_pos hpos.ne' hfin.ne
  refine ⟨S'.indicator (fun _ => (1 : ℂ)), memLp_indicator_const 2 hS' (1 : ℂ) (Or.inr hfin.ne), ?_⟩
  have hn1 : (fun ξ => ‖S'.indicator (fun _ => (1 : ℂ)) ξ‖ ^ 2) = S'.indicator 1 := by
    funext ξ
    by_cases h : ξ ∈ S' <;> simp [h]
  have hn2 : (fun ξ => Real.exp (-2 * t * (‖ξ‖ ^ 2 + a)) *
      ‖S'.indicator (fun _ => (1 : ℂ)) ξ‖ ^ 2) =
      S'.indicator (fun ξ => Real.exp (-2 * t * (‖ξ‖ ^ 2 + a))) := by
    funext ξ
    by_cases h : ξ ∈ S' <;> simp [h]
  have hSS : {ξ : EuclideanSpace ℝ (Fin n) | k ≤ ‖ξ‖} ∩ S' = S' :=
    Set.inter_eq_right.2 fun ξ hξ => hξ.1
  have hwint : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) =>
      Real.exp (-2 * t * (‖ξ‖ ^ 2 + a))) S' volume :=
    (ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r)
      (by fun_prop : Continuous fun ξ : EuclideanSpace ℝ (Fin n) =>
        Real.exp (-2 * t * (‖ξ‖ ^ 2 + a))).continuousOn).mono_set hsub
  have hlow : f r * volume.real S' ≤
      ∫ ξ in S', Real.exp (-2 * t * (‖ξ‖ ^ 2 + a)) := by
    have := setIntegral_ge_of_const_le (c := f r) hS' hfin.ne
      (fun ξ hξ => by
        have h3 : ‖ξ‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hξ.2 2
        show Real.exp (-2 * t * (r ^ 2 + a)) ≤ Real.exp (-2 * t * (‖ξ‖ ^ 2 + a))
        apply Real.exp_le_exp.2
        nlinarith [mul_le_mul_of_nonneg_left h3 ht]) hwint
    simpa [smul_eq_mul, mul_comm] using this
  unfold OMA.S_mo_252375_c2.highPart
  rw [hn1, hn2, setIntegral_indicator hS', hSS, integral_indicator_one hS']
  have : c * volume.real S' < f r * volume.real S' := mul_lt_mul_of_pos_right hr1 hreal
  linarith

end HeatPotC2

theorem OMA.solution : type_of% @OMA.S_mo_252375_c2.main := by
  intro n hn
  refine ⟨fun a k t hk ht g hg => HeatPotC2.upper n a k t hk ht g hg,
    fun a k t hk ht c hc => HeatPotC2.sharp n hn a k t hk ht c hc, fun a => ⟨fun h => ?_, fun ha => ?_⟩⟩
  · by_contra ha'
    have ha : a < 0 := not_le.mp ha'
    obtain ⟨g, hg, hlt⟩ := HeatPotC2.sharp n hn a 1 1 one_pos zero_le_one (Real.exp (-2 * 1 * 1 ^ 2))
      (Real.exp_lt_exp.2 (by nlinarith))
    have := h 1 1 one_pos zero_le_one g hg
    linarith
  · intro k t hk ht g hg
    refine (HeatPotC2.upper n a k t hk ht g hg).trans ?_
    apply mul_le_mul_of_nonneg_right _ (MeasureTheory.integral_nonneg fun _ => by positivity)
    apply Real.exp_le_exp.2
    nlinarith [mul_nonneg ht ha]
