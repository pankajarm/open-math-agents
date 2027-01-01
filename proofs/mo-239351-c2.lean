import OMAStatements.S_mo_239351_c2
import Mathlib

namespace CircleHeatC2

open Real MeasureTheory

lemma term_le_geom (a : ℝ) (ha : 0 < a) (n : ℕ) :
    exp (-a * ((n : ℝ) + 1) ^ 2) ≤ exp (-a) ^ (n + 1) := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have h1 : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  push_cast
  nlinarith

lemma summable_terms (a : ℝ) (ha : 0 < a) :
    Summable (fun n : ℕ => exp (-a * ((n : ℝ) + 1) ^ 2)) := by
  have hr : exp (-a) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hg : Summable (fun n : ℕ => exp (-a) ^ (n + 1)) :=
    (summable_geometric_of_lt_one (exp_pos _).le hr).mul_left (exp (-a)) |>.congr
      (fun n => by ring)
  exact hg.of_nonneg_of_le (fun n => (exp_pos _).le) (term_le_geom a ha)

lemma tsum_le_geom (a : ℝ) (ha : 0 < a) :
    ∑' n : ℕ, exp (-a * ((n : ℝ) + 1) ^ 2) ≤ 1 / (exp a - 1) := by
  have hr : exp (-a) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hg : HasSum (fun n : ℕ => exp (-a) ^ (n + 1)) (exp (-a) * (1 - exp (-a))⁻¹) := by
    have := (hasSum_geometric_of_lt_one (exp_pos (-a)).le hr).mul_left (exp (-a))
    exact this.congr_fun (fun n => by ring)
  have hle := (summable_terms a ha).tsum_le_tsum (term_le_geom a ha) hg.summable
  rw [hg.tsum_eq] at hle
  have hea : 1 < exp a := by rw [Real.one_lt_exp_iff]; exact ha
  have heq : exp (-a) * (1 - exp (-a))⁻¹ = 1 / (exp a - 1) := by
    rw [Real.exp_neg]
    field_simp
  linarith [heq]

lemma tsum_le_gauss (a : ℝ) (ha : 0 < a) :
    ∑' n : ℕ, exp (-a * ((n : ℝ) + 1) ^ 2) ≤ sqrt (π / a) / 2 := by
  apply Real.tsum_le_of_sum_range_le (fun n => (exp_pos _).le)
  intro N
  have hanti : AntitoneOn (fun x : ℝ => exp (-a * x ^ 2)) (Set.Icc 0 (0 + N)) := by
    intro x hx y hy hxy
    apply Real.exp_le_exp.mpr
    have : x ^ 2 ≤ y ^ 2 := by nlinarith [hx.1]
    nlinarith
  have h1 := hanti.sum_le_integral
  simp only [zero_add, Nat.cast_add, Nat.cast_one] at h1
  have hint : ∫ x in (0 : ℝ)..N, exp (-a * x ^ 2) ≤ ∫ x in Set.Ioi (0 : ℝ), exp (-a * x ^ 2) := by
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
    apply setIntegral_mono_set
    · exact (integrable_exp_neg_mul_sq ha).integrableOn
    · exact Filter.Eventually.of_forall (fun x => (exp_pos _).le)
    · exact Set.Ioc_subset_Ioi_self.eventuallyLE
  rw [integral_gaussian_Ioi] at hint
  linarith

lemma gauss_value (L t : ℝ) (hL : 0 < L) (ht : 0 < t) :
    sqrt (π / (OMA.S_mo_239351_c2.rate L * t)) = L / sqrt (4 * π * t) := by
  have hpi := Real.pi_pos
  have h : π / (OMA.S_mo_239351_c2.rate L * t) = L ^ 2 / (4 * π * t) := by
    unfold OMA.S_mo_239351_c2.rate
    field_simp
  rw [h, Real.sqrt_div (sq_nonneg L), Real.sqrt_sq hL.le]

end CircleHeatC2

open Real in
theorem OMA.solution : type_of% @OMA.S_mo_239351_c2.main := by
  intro L hL
  have hpi := Real.pi_pos
  have hrate : 0 < OMA.S_mo_239351_c2.rate L := by
    unfold OMA.S_mo_239351_c2.rate; positivity
  have hbounds : ∀ t : ℝ, 0 < t →
      Summable (fun n : ℕ => exp (-(OMA.S_mo_239351_c2.rate L * t) * ((n : ℝ) + 1) ^ 2)) ∧
      1 / L ≤ OMA.S_mo_239351_c2.K L t ∧
      OMA.S_mo_239351_c2.K L t ≤ 1 / L + 1 / sqrt (4 * π * t) ∧
      OMA.S_mo_239351_c2.K L t ≤ 1 / L + 2 / (L * (exp (OMA.S_mo_239351_c2.rate L * t) - 1)) := by
    intro t ht
    have ha : 0 < OMA.S_mo_239351_c2.rate L * t := mul_pos hrate ht
    set a := OMA.S_mo_239351_c2.rate L * t with ha_def
    set S := ∑' n : ℕ, exp (-a * ((n : ℝ) + 1) ^ 2) with hS
    have hS0 : 0 ≤ S := tsum_nonneg (fun n => (exp_pos _).le)
    have hK : OMA.S_mo_239351_c2.K L t = 1 / L + (2 / L) * S := by
      unfold OMA.S_mo_239351_c2.K; rw [← ha_def, ← hS]; ring
    have hg := CircleHeatC2.tsum_le_gauss a ha
    have hgeo := CircleHeatC2.tsum_le_geom a ha
    have hval := CircleHeatC2.gauss_value L t hL ht
    rw [← ha_def] at hval
    have h4 : 0 < sqrt (4 * π * t) := Real.sqrt_pos.mpr (by positivity)
    have hea : 0 < exp a - 1 := by linarith [Real.add_one_lt_exp ha.ne']
    refine ⟨CircleHeatC2.summable_terms a ha, ?_, ?_, ?_⟩
    · rw [hK]; have : 0 ≤ (2 / L) * S := by positivity
      linarith
    · rw [hK, ← hS] at *
      have : (2 / L) * S ≤ (2 / L) * (L / sqrt (4 * π * t) / 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); rw [← hval]; exact hg
      have heq : (2 / L) * (L / sqrt (4 * π * t) / 2) = 1 / sqrt (4 * π * t) := by
        field_simp
      linarith
    · rw [hK]
      have : (2 / L) * S ≤ (2 / L) * (1 / (exp a - 1)) :=
        mul_le_mul_of_nonneg_left hgeo (by positivity)
      have heq : (2 / L) * (1 / (exp a - 1)) = 2 / (L * (exp a - 1)) := by
        field_simp
      linarith
  refine ⟨hbounds, ?_⟩
  -- squeeze between 1/L and 1/L + 2/(L (e^{ct} - 1))
  have hup : Filter.Tendsto (fun t => 1 / L + 2 / (L * (exp (OMA.S_mo_239351_c2.rate L * t) - 1)))
      Filter.atTop (nhds (1 / L)) := by
    have h1 : Filter.Tendsto (fun t => exp (OMA.S_mo_239351_c2.rate L * t)) Filter.atTop
        Filter.atTop :=
      Real.tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop hrate)
    have h2 : Filter.Tendsto (fun t => L * (exp (OMA.S_mo_239351_c2.rate L * t) - 1))
        Filter.atTop Filter.atTop :=
      (Filter.tendsto_atTop_add_const_right _ (-1) h1 |>.congr (fun t => by ring)).const_mul_atTop hL
    have h3 := h2.const_div_atTop (2 : ℝ)
    simpa using (tendsto_const_nhds (x := 1 / L)).add h3
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · filter_upwards [Filter.eventually_gt_atTop 0] with t ht
    exact (hbounds t ht).2.1
  · filter_upwards [Filter.eventually_gt_atTop 0] with t ht
    exact (hbounds t ht).2.2.2
