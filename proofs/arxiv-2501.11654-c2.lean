import OMAStatements.S_arxiv_2501_11654_c2
import Mathlib

namespace W250111654
open OMA.S_arxiv_2501_11654_c2 Set MeasureTheory

private lemma mono {φ p : ℝ → ℝ} (h : IsDisplacement φ p) : StrictMonoOn φ (Icc 0 1) := by
  obtain ⟨_, _, _, h3⟩ := h
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := p) (convex_Icc 0 1)
    (fun z hz => (h3 z hz).1.continuousWithinAt) ?_ ?_
  · intro z hz
    exact (h3 z (interior_subset hz)).1.mono interior_subset
  · intro z hz; exact (h3 z (interior_subset hz)).2

private lemma cov {φ p : ℝ → ℝ} (h : IsDisplacement φ p) (g : ℝ → ℝ) :
    ∫ y in (0 : ℝ)..1, g y = ∫ z in (0 : ℝ)..1, p z * g (φ z) := by
  have hm := mono h
  obtain ⟨h0, h1, _, h3⟩ := h
  have him : φ '' Icc 0 1 = Icc 0 1 := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      constructor
      · rw [← h0]; exact hm.monotoneOn ⟨le_rfl, zero_le_one⟩ hz hz.1
      · conv_rhs => rw [← h1]
        exact hm.monotoneOn hz ⟨zero_le_one, le_rfl⟩ hz.2
    · have := intermediate_value_Icc (zero_le_one (α := ℝ)) (fun z hz => (h3 z hz).1.continuousWithinAt : ContinuousOn φ _)
      rwa [h0, h1] at this
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  conv_lhs => rw [← him]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Icc (fun z hz => (h3 z hz).1) hm.injOn]
  refine setIntegral_congr_fun measurableSet_Icc fun z hz => ?_
  simp [abs_of_pos (h3 z hz).2]

private lemma en {b : ℝ → Plane} {φ p : ℝ → ℝ} {B : ℝ → Plane} (h : IsDisplacement φ p) (hB : IsFrozenIn b φ p B) :
    energy B = ∫ z in (0 : ℝ)..1, ‖b z‖ ^ 2 / p z := by
  rw [energy, cov h]
  refine intervalIntegral.integral_congr fun z hz => ?_
  rw [uIcc_of_le zero_le_one] at hz
  have hp := (h.2.2.2 z hz).2
  simp only [hB z hz, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp]
  field_simp

private lemma mk (b : ℝ → Plane) (p : ℝ → ℝ) (hp : Continuous p) (h0 : ∀ z ∈ Icc (0 : ℝ) 1, 0 < p z)
    (h1 : ∫ z in (0 : ℝ)..1, p z = 1) : (∫ z in (0 : ℝ)..1, ‖b z‖ ^ 2 / p z) ∈ reachableEnergies b := by
  let φ : ℝ → ℝ := fun z => ∫ t in (0 : ℝ)..z, p t
  have hd : IsDisplacement φ p := ⟨by simp [φ], h1, hp.continuousOn, fun z hz =>
    ⟨(intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable _ _)
      (hp.stronglyMeasurableAtFilter _ _) hp.continuousAt).hasDerivWithinAt, h0 z hz⟩⟩
  let g := Function.invFunOn φ (Icc 0 1)
  have hB : IsFrozenIn b φ p (fun y => (p (g y))⁻¹ • b (g y)) := by
    intro z hz
    have : g (φ z) = z := (mono hd).injOn.leftInvOn_invFunOn hz
    simp only [this]
  exact ⟨φ, p, _, hd, hB, en hd hB⟩

private lemma defect (b : ℝ → Plane) (hb : Continuous b) {φ p : ℝ → ℝ} (h : IsDisplacement φ p) (m : ℝ)
    (hm : m = ∫ z in (0 : ℝ)..1, ‖b z‖) :
    ∫ z in (0 : ℝ)..1, p z * (‖b z‖ / p z - m) ^ 2 = (∫ z in (0 : ℝ)..1, ‖b z‖ ^ 2 / p z) - m ^ 2 := by
  have hp1 : ∫ z in (0 : ℝ)..1, p z = 1 := by
    have := cov h (fun _ => 1); simpa using this.symm
  have hpc := h.2.2.1
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have i1 : IntervalIntegrable (fun z => ‖b z‖ ^ 2 / p z) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by
      rw [hu]; exact (hb.norm.pow 2).continuousOn.div hpc fun z hz => (h.2.2.2 z hz).2.ne')
  have i2 : IntervalIntegrable (fun z => 2 * m * ‖b z‖) volume 0 1 :=
    (continuous_const.mul hb.norm).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun z => m ^ 2 * p z) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rw [hu]; exact continuousOn_const.mul hpc)
  have : ∫ z in (0 : ℝ)..1, p z * (‖b z‖ / p z - m) ^ 2 =
      ∫ z in (0 : ℝ)..1, (‖b z‖ ^ 2 / p z - 2 * m * ‖b z‖ + m ^ 2 * p z) := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [hu] at hz
    have := (h.2.2.2 z hz).2.ne'
    field_simp
    ring
  rw [this, intervalIntegral.integral_add (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hp1, ← hm]
  ring

private lemma lower (b : ℝ → Plane) (hb : Continuous b) {φ p : ℝ → ℝ} (h : IsDisplacement φ p) :
    (∫ z in (0 : ℝ)..1, ‖b z‖) ^ 2 ≤ ∫ z in (0 : ℝ)..1, ‖b z‖ ^ 2 / p z := by
  have := defect b hb h _ rfl
  have h0 : 0 ≤ ∫ z in (0 : ℝ)..1, p z * (‖b z‖ / p z - ∫ z in (0 : ℝ)..1, ‖b z‖) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun z hz => mul_nonneg (h.2.2.2 z hz).2.le (sq_nonneg _)
  linarith

private lemma glb (b : ℝ → Plane) (hb : Continuous b) :
    IsGLB (reachableEnergies b) ((∫ z in (0 : ℝ)..1, ‖b z‖) ^ 2) := by
  set m := ∫ z in (0 : ℝ)..1, ‖b z‖ with hm
  have hm0 : 0 ≤ m := intervalIntegral.integral_nonneg zero_le_one fun z _ => norm_nonneg _
  constructor
  · rintro _ ⟨φ, p, B, h, hB, rfl⟩
    rw [en h hB]; exact lower b hb h
  · intro c hc
    have key : ∀ ε : ℝ, 0 < ε → c ≤ (m + ε) * m := by
      intro ε hε
      have hme : 0 < m + ε := by linarith
      have hpc : Continuous fun z => (‖b z‖ + ε) / (m + ε) := (hb.norm.add continuous_const).div_const _
      have hpos : ∀ z, 0 < (‖b z‖ + ε) / (m + ε) := fun z => div_pos (by positivity) hme
      have hmem := mk b (fun z => (‖b z‖ + ε) / (m + ε)) hpc (fun z _ => hpos z) (by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hb.norm.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _), ← hm]
        simp [hme.ne'])
      refine (hc hmem).trans ?_
      rw [hm, ← intervalIntegral.integral_const_mul, ← hm]
      refine intervalIntegral.integral_mono_on zero_le_one
        (((hb.norm.pow 2).div hpc fun z => (hpos z).ne').intervalIntegrable _ _)
        ((continuous_const.mul hb.norm).intervalIntegrable _ _) fun z _ => ?_
      have hz : 0 < ‖b z‖ + ε := by positivity
      rw [div_div_eq_mul_div, div_le_iff₀ hz]
      nlinarith [mul_nonneg (mul_nonneg hme.le (norm_nonneg (b z))) hε.le]
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have := key (δ / (m + 1)) (by positivity)
    have h2 : δ / (m + 1) * m ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    nlinarith

private lemma attain (b : ℝ → Plane) (hb : Continuous b) :
    (∫ z in (0 : ℝ)..1, ‖b z‖) ^ 2 ∈ reachableEnergies b ↔
      (∀ z ∈ Icc (0 : ℝ) 1, b z ≠ 0) ∨ (∀ z ∈ Icc (0 : ℝ) 1, b z = 0) := by
  set m := ∫ z in (0 : ℝ)..1, ‖b z‖ with hm
  constructor
  · rintro ⟨φ, p, B, h, hB, he⟩
    rw [en h hB] at he
    have hd := defect b hb h m hm
    rw [he, sub_self] at hd
    have hz : ∀ z ∈ Icc (0 : ℝ) 1, ‖b z‖ = m * p z := by
      intro z hz
      have hpz := (h.2.2.2 z hz).2
      by_contra hne
      have hc : ContinuousOn (fun z => p z * (‖b z‖ / p z - m) ^ 2) (Icc 0 1) :=
        h.2.2.1.mul (((hb.norm.continuousOn.div h.2.2.1 fun z hz => (h.2.2.2 z hz).2.ne').sub continuousOn_const).pow 2)
      have hlt := intervalIntegral.integral_pos zero_lt_one hc
        (fun z hz => mul_nonneg (h.2.2.2 z (Ioc_subset_Icc_self hz)).2.le (sq_nonneg _)) ⟨z, hz, by
          refine mul_pos hpz (sq_pos_of_ne_zero (sub_ne_zero.2 fun h' => hne ?_))
          rw [← h', div_mul_cancel₀ _ hpz.ne']⟩
      exact hlt.ne' hd
    by_cases hm0 : m = 0
    · right; intro z hz'
      have := hz z hz'
      rw [hm0, zero_mul] at this
      exact norm_eq_zero.1 this
    · left; intro z hz' h0
      have := hz z hz'
      rw [h0, norm_zero] at this
      exact (mul_ne_zero hm0 (h.2.2.2 z hz').2.ne') this.symm
  · rintro (h | h)
    · have hmpos : 0 < m := by
        rw [hm]
        exact intervalIntegral.integral_pos zero_lt_one hb.norm.continuousOn (fun z _ => norm_nonneg _)
          ⟨0, ⟨le_rfl, zero_le_one⟩, norm_pos_iff.2 (h 0 ⟨le_rfl, zero_le_one⟩)⟩
      have := mk b (fun z => ‖b z‖ / m) (hb.norm.div_const _) (fun z hz => div_pos (norm_pos_iff.2 (h z hz)) hmpos)
        (by rw [intervalIntegral.integral_div, ← hm, div_self hmpos.ne'])
      convert this using 1
      rw [sq]
      conv_lhs => rw [hm, ← intervalIntegral.integral_const_mul, ← hm]
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [uIcc_of_le zero_le_one] at hz
      have := norm_ne_zero_iff.2 (h z hz)
      field_simp
    · have := mk b (fun _ => 1) continuous_const (fun _ _ => one_pos) (by simp)
      convert this using 1
      have e : ∀ f : ℝ → ℝ, (∀ z ∈ Icc (0 : ℝ) 1, f z = 0) → ∫ z in (0 : ℝ)..1, f z = 0 := by
        intro f hf
        rw [intervalIntegral.integral_congr (g := fun _ => 0) (by rw [uIcc_of_le zero_le_one]; exact hf)]
        simp
      rw [hm, e _ fun z hz => by simp [h z hz], e _ fun z hz => by simp [h z hz]]
      simp

end W250111654

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_11654_c2.main := by
  intro b hb
  exact ⟨W250111654.glb b hb, W250111654.attain b hb⟩
