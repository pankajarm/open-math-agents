import OMAStatements.S_mo_253840_c2

open MeasureTheory Filter Set Real
open OMA.S_mo_253840_c2

namespace OMA.S_mo_253840_c2_Proof

private noncomputable def threshold (k : ℕ) (alpha θ : ℝ) : ℝ :=
  1 / (1 + (1 / (1 + θ)) ^ (alpha / 2)) ^ (k + 1)

private instance instIsProbUnitUniform : IsProbabilityMeasure unitUniform := by
  constructor
  rw [unitUniform, Measure.restrict_apply_univ, Real.volume_Ioc]
  norm_num

private instance instIsProbCubeMeasure (k : ℕ) : IsProbabilityMeasure (cubeMeasure k) := by
  dsimp [cubeMeasure]
  infer_instance

private lemma threshold_mono {k : ℕ} {alpha s t : ℝ} (hα : 0 < alpha) (hs : 0 ≤ s) (hst : s ≤ t) :
    threshold k alpha s ≤ threshold k alpha t := by
  dsimp [threshold]
  have h1s : 0 < 1 + s := by linarith
  have h1t : 0 < 1 + t := by linarith
  have hdiv : 1 / (1 + t) ≤ 1 / (1 + s) :=
    one_div_le_one_div_of_le h1s (by linarith)
  have hpow : (1 / (1 + t)) ^ (alpha / 2) ≤ (1 / (1 + s)) ^ (alpha / 2) :=
    Real.rpow_le_rpow (by positivity) hdiv (by linarith)
  have hbase_pos : 0 < 1 + (1 / (1 + t)) ^ (alpha / 2) := by positivity
  have hpow_nat :
      (1 + (1 / (1 + t)) ^ (alpha / 2)) ^ (k + 1) ≤
      (1 + (1 / (1 + s)) ^ (alpha / 2)) ^ (k + 1) :=
    pow_le_pow_left₀ hbase_pos.le (by linarith) (k + 1)
  exact one_div_le_one_div_of_le (pow_pos hbase_pos _) hpow_nat

private lemma threshold_nonneg (k : ℕ) (alpha θ : ℝ) (hθ : 0 ≤ θ) :
    0 ≤ threshold k alpha θ := by
  dsimp [threshold]
  have h1 : 0 ≤ 1 / (1 + θ) := by positivity
  have h2 : 0 ≤ (1 / (1 + θ)) ^ (alpha / 2) := Real.rpow_nonneg h1 _
  positivity

private lemma threshold_le_one (k : ℕ) (alpha θ : ℝ) (hθ : 0 ≤ θ) :
    threshold k alpha θ ≤ 1 := by
  dsimp [threshold]
  have h1 : 0 ≤ 1 / (1 + θ) := by positivity
  have h2 : 0 ≤ (1 / (1 + θ)) ^ (alpha / 2) := Real.rpow_nonneg h1 _
  have h3 : 1 ≤ (1 + (1 / (1 + θ)) ^ (alpha / 2)) ^ (k + 1) := one_le_pow₀ (by linarith)
  exact div_le_one_of_le₀ h3 (by linarith)

private lemma conjunct1 (k : ℕ) (alpha : ℝ) (y : Fin k → ℝ)
    (hα : 0 < alpha) (hy : ∀ i, 1 ≤ y i) :
    lower k alpha ≤ f k alpha y ∧ f k alpha y ≤ 1 := by
  have hsum : (k : ℝ) ≤ ∑ i : Fin k, y i := by
    calc (k : ℝ) = ∑ _i : Fin k, (1 : ℝ) := by simp
      _ ≤ ∑ i : Fin k, y i := Finset.sum_le_sum (fun i _ => hy i)
  have hfl : f k alpha y = threshold k alpha (∑ i : Fin k, y i) := rfl
  have hlow : lower k alpha = threshold k alpha (k : ℝ) := rfl
  rw [hfl, hlow]
  exact ⟨threshold_mono hα (Nat.cast_nonneg k) hsum,
    threshold_le_one k alpha _ (le_trans (Nat.cast_nonneg k) hsum)⟩

private lemma ae_mem_unitCube (k : ℕ) :
    ∀ᵐ x ∂(cubeMeasure k), ∀ i : Fin k, x i ∈ Ioc (0 : ℝ) 1 := by
  let S : Set (Fin k → ℝ) := Set.univ.pi (fun _ : Fin k => Ioc (0 : ℝ) 1)
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)
  have hS_val : cubeMeasure k S = 1 := by
    rw [cubeMeasure, Measure.pi_pi]
    simp [unitUniform, Real.volume_Ioc]
  have hSc : cubeMeasure k Sᶜ = 0 := by
    rw [measure_compl hS_meas (measure_ne_top _ _), measure_univ, hS_val, tsub_self]
  have hS : ∀ᵐ x ∂(cubeMeasure k), x ∈ S := by
    rw [ae_iff]
    exact hSc
  filter_upwards [hS] with x hx i
  exact hx i (Set.mem_univ i)

private lemma one_le_rpow_neg_of_mem_Ioc {t alpha : ℝ} (hα : 0 < alpha) (ht : t ∈ Ioc (0 : ℝ) 1) :
    1 ≤ t ^ (-(alpha / 2)) := by
  rw [Real.rpow_neg ht.1.le]
  have hle : t ^ (alpha / 2) ≤ 1 := Real.rpow_le_one ht.1.le ht.2 (by linarith)
  have hpos : 0 < t ^ (alpha / 2) := Real.rpow_pos_of_pos ht.1 _
  exact one_le_inv₀ hpos |>.mpr hle

private lemma measurable_paretoSum (k : ℕ) (alpha : ℝ) : Measurable (paretoSum k alpha) := by
  unfold paretoSum
  refine Finset.measurable_sum Finset.univ (fun i _ => ?_)
  exact (measurable_pi_apply i).pow_const (-(alpha / 2))

private lemma measurable_paretoIntegrand (k : ℕ) (alpha : ℝ) :
    Measurable (paretoIntegrand k alpha) := by
  unfold paretoIntegrand f
  have hsum : Measurable (fun x : Fin k → ℝ => ∑ i : Fin k, (x i) ^ (-(alpha / 2))) :=
    measurable_paretoSum k alpha
  fun_prop

private lemma ae_bounds_paretoIntegrand (k : ℕ) {alpha : ℝ} (hα : 0 < alpha) :
    ∀ᵐ x ∂(cubeMeasure k),
      lower k alpha ≤ paretoIntegrand k alpha x ∧ paretoIntegrand k alpha x ≤ 1 := by
  filter_upwards [ae_mem_unitCube k] with x hx
  exact conjunct1 k alpha (fun i => (x i) ^ (-(alpha / 2))) hα
    (fun i => one_le_rpow_neg_of_mem_Ioc hα (hx i))

private lemma integrable_paretoIntegrand (k : ℕ) {alpha : ℝ} (hα : 0 < alpha) :
    Integrable (paretoIntegrand k alpha) (cubeMeasure k) := by
  refine Integrable.of_bound (measurable_paretoIntegrand k alpha).aestronglyMeasurable 1 ?_
  filter_upwards [ae_bounds_paretoIntegrand k hα] with x hx
  have hlow : 0 ≤ lower k alpha := threshold_nonneg k alpha k (Nat.cast_nonneg k)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_trans hlow hx.1)]
  exact hx.2

private lemma conjunct2 (k : ℕ) (alpha θ : ℝ) (hα : 0 < alpha) (hθ : 1 ≤ θ) :
    ((cubeMeasure k {x | paretoSum k alpha x ≤ θ}).toReal) * lower k alpha +
        ((cubeMeasure k {x | θ < paretoSum k alpha x}).toReal) * threshold k alpha θ ≤
      paretoExpectation k alpha ∧
    paretoExpectation k alpha ≤
      ((cubeMeasure k {x | paretoSum k alpha x ≤ θ}).toReal) * threshold k alpha θ +
        ((cubeMeasure k {x | θ < paretoSum k alpha x}).toReal) := by
  let A : Set (Fin k → ℝ) := {x | paretoSum k alpha x ≤ θ}
  let B : Set (Fin k → ℝ) := {x | θ < paretoSum k alpha x}
  have hA : MeasurableSet A := measurableSet_le (measurable_paretoSum k alpha) measurable_const
  have hB : MeasurableSet B := measurableSet_lt measurable_const (measurable_paretoSum k alpha)
  have hint_f : Integrable (paretoIntegrand k alpha) (cubeMeasure k) :=
    integrable_paretoIntegrand k hα
  have hint_A : ∀ c : ℝ, Integrable (A.indicator (fun _ => c)) (cubeMeasure k) := fun c =>
    (integrable_const c).indicator hA
  have hint_B : ∀ c : ℝ, Integrable (B.indicator (fun _ => c)) (cubeMeasure k) := fun c =>
    (integrable_const c).indicator hB
  have hθ0 : 0 ≤ θ := by linarith
  have h_eval : ∀ (S : Set (Fin k → ℝ)) (hS : MeasurableSet S) (c : ℝ),
      ∫ x, S.indicator (fun _ => c) x ∂(cubeMeasure k) = ((cubeMeasure k S).toReal) * c := by
    intro S hS c
    rw [integral_indicator_const c hS, smul_eq_mul, Measure.real]
  constructor
  · have hle : ∀ᵐ x ∂(cubeMeasure k),
        A.indicator (fun _ => lower k alpha) x + B.indicator (fun _ => threshold k alpha θ) x ≤
        paretoIntegrand k alpha x := by
      filter_upwards [ae_mem_unitCube k] with x hx
      have hy : ∀ i, 1 ≤ (x i) ^ (-(alpha / 2)) :=
        fun i => one_le_rpow_neg_of_mem_Ioc hα (hx i)
      have hc1 := conjunct1 k alpha (fun i => (x i) ^ (-(alpha / 2))) hα hy
      by_cases hmem : paretoSum k alpha x ≤ θ
      · have hA_x : x ∈ A := hmem
        have hB_x : x ∉ B := not_lt.mpr hmem
        simp only [Set.indicator_of_mem hA_x, Set.indicator_of_notMem hB_x, add_zero]
        exact hc1.1
      · have hA_x : x ∉ A := hmem
        have hB_x : x ∈ B := lt_of_not_ge hmem
        simp only [Set.indicator_of_notMem hA_x, Set.indicator_of_mem hB_x, zero_add]
        exact threshold_mono hα hθ0 hB_x.le
    have hmono := integral_mono_ae ((hint_A (lower k alpha)).add (hint_B (threshold k alpha θ))) hint_f hle
    change (∫ x, A.indicator (fun _ => lower k alpha) x +
      B.indicator (fun _ => threshold k alpha θ) x ∂(cubeMeasure k)) ≤
      paretoExpectation k alpha at hmono
    rw [integral_add (hint_A _) (hint_B _), h_eval A hA, h_eval B hB] at hmono
    exact hmono
  · have hle : ∀ᵐ x ∂(cubeMeasure k),
        paretoIntegrand k alpha x ≤
        A.indicator (fun _ => threshold k alpha θ) x + B.indicator (fun _ => (1 : ℝ)) x := by
      filter_upwards [ae_mem_unitCube k] with x hx
      have hy : ∀ i, 1 ≤ (x i) ^ (-(alpha / 2)) :=
        fun i => one_le_rpow_neg_of_mem_Ioc hα (hx i)
      have hc1 := conjunct1 k alpha (fun i => (x i) ^ (-(alpha / 2))) hα hy
      have hsum0 : 0 ≤ paretoSum k alpha x :=
        Finset.sum_nonneg (fun i _ => le_trans zero_le_one (hy i))
      by_cases hmem : paretoSum k alpha x ≤ θ
      · have hA_x : x ∈ A := hmem
        have hB_x : x ∉ B := not_lt.mpr hmem
        simp only [Set.indicator_of_mem hA_x, Set.indicator_of_notMem hB_x, add_zero]
        exact threshold_mono hα hsum0 hmem
      · have hA_x : x ∉ A := hmem
        have hB_x : x ∈ B := lt_of_not_ge hmem
        simp only [Set.indicator_of_notMem hA_x, Set.indicator_of_mem hB_x, zero_add]
        exact hc1.2
    have hmono := integral_mono_ae hint_f ((hint_A (threshold k alpha θ)).add (hint_B 1)) hle
    change paretoExpectation k alpha ≤
      (∫ x, A.indicator (fun _ => threshold k alpha θ) x +
        B.indicator (fun _ => (1 : ℝ)) x ∂(cubeMeasure k)) at hmono
    rw [integral_add (hint_A _) (hint_B _), h_eval A hA, h_eval B hB, mul_one] at hmono
    exact hmono

private lemma paretoExpectation_nonneg (k : ℕ) {alpha : ℝ} (hα : 0 < alpha) :
    0 ≤ paretoExpectation k alpha := by
  unfold paretoExpectation
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_bounds_paretoIntegrand k hα] with x hx
  exact le_trans (threshold_nonneg k alpha k (Nat.cast_nonneg k)) hx.1

private lemma paretoExpectation_le_one (k : ℕ) {alpha : ℝ} (hα : 0 < alpha) :
    paretoExpectation k alpha ≤ 1 := by
  unfold paretoExpectation
  have h1 : paretoExpectation k alpha ≤ ∫ _x, (1 : ℝ) ∂(cubeMeasure k) :=
    integral_mono_ae (integrable_paretoIntegrand k hα) (integrable_const 1)
      (by filter_upwards [ae_bounds_paretoIntegrand k hα] with x hx; exact hx.2)
  simpa [paretoExpectation] using h1

private lemma one_add_mul_le_pow_nat (u : ℝ) (hu : -1 ≤ u) :
    ∀ n : ℕ, 1 + (n : ℝ) * u ≤ (1 + u) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1u : 0 ≤ 1 + u := by linarith
    calc 1 + ((n + 1 : ℕ) : ℝ) * u
        ≤ 1 + ((n + 1 : ℕ) : ℝ) * u + (n : ℝ) * u ^ 2 := by
          have : 0 ≤ (n : ℝ) * u ^ 2 := by positivity
          linarith
      _ = (1 + (n : ℝ) * u) * (1 + u) := by push_cast; ring
      _ ≤ (1 + u) ^ n * (1 + u) := mul_le_mul_of_nonneg_right ih h1u
      _ = (1 + u) ^ (n + 1) := by rw [pow_succ]

private lemma integrable_rpow_unitUniform {alpha : ℝ} (hα2 : alpha < 2) :
    Integrable (fun t : ℝ => t ^ (-(alpha / 2))) unitUniform := by
  have hlt : -1 < -(alpha / 2) := by linarith
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (-(alpha / 2))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hlt
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp hi

private lemma integral_rpow_unitUniform {alpha : ℝ} (hα2 : alpha < 2) :
    ∫ t : ℝ, t ^ (-(alpha / 2)) ∂unitUniform = (1 - alpha / 2)⁻¹ := by
  have hlt : -1 < -(alpha / 2) := by linarith
  have hpos : 0 < -(alpha / 2) + 1 := by linarith
  rw [unitUniform, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_rpow (Or.inl hlt)]
  rw [Real.one_rpow, Real.zero_rpow hpos.ne']
  have heq : -(alpha / 2) + 1 = 1 - alpha / 2 := by ring
  rw [sub_zero, one_div, heq]

private lemma integrable_paretoSum (k : ℕ) {alpha : ℝ} (hα2 : alpha < 2) :
    Integrable (paretoSum k alpha) (cubeMeasure k) := by
  unfold paretoSum cubeMeasure
  refine integrable_finsetSum Finset.univ (fun i _ => ?_)
  exact integrable_comp_eval (μ := fun _ : Fin k => unitUniform) (integrable_rpow_unitUniform hα2)

private lemma integral_paretoSum (k : ℕ) {alpha : ℝ} (hα2 : alpha < 2) :
    ∫ x, paretoSum k alpha x ∂(cubeMeasure k) = (k : ℝ) * (1 - alpha / 2)⁻¹ := by
  unfold paretoSum cubeMeasure
  rw [integral_finsetSum _ (fun i _ =>
    integrable_comp_eval (μ := fun _ : Fin k => unitUniform) (integrable_rpow_unitUniform hα2))]
  have hcoord : ∀ i : Fin k,
      ∫ x, (x i) ^ (-(alpha / 2)) ∂(Measure.pi (fun _ : Fin k => unitUniform)) = (1 - alpha / 2)⁻¹ := by
    intro i
    rw [integral_comp_eval (μ := fun _ : Fin k => unitUniform)
        (integrable_rpow_unitUniform hα2).aestronglyMeasurable,
      integral_rpow_unitUniform hα2]
  simp [hcoord]

private lemma markov_paretoSum (k : ℕ) {alpha θ : ℝ} (hα : 0 < alpha) (hα2 : alpha < 2)
    (hθ : 0 < θ) :
    (cubeMeasure k {x | θ < paretoSum k alpha x}).toReal ≤
      (k : ℝ) * (1 - alpha / 2)⁻¹ / θ := by
  let B : Set (Fin k → ℝ) := {x | θ < paretoSum k alpha x}
  have hB : MeasurableSet B := measurableSet_lt measurable_const (measurable_paretoSum k alpha)
  have hle : ∀ᵐ x ∂(cubeMeasure k), B.indicator (fun _ => θ) x ≤ paretoSum k alpha x := by
    filter_upwards [ae_mem_unitCube k] with x hx
    have hnonneg : 0 ≤ paretoSum k alpha x :=
      Finset.sum_nonneg (fun i _ => le_trans zero_le_one (one_le_rpow_neg_of_mem_Ioc hα (hx i)))
    by_cases hmem : x ∈ B
    · rw [Set.indicator_of_mem hmem]
      exact le_of_lt hmem
    · rw [Set.indicator_of_notMem hmem]
      exact hnonneg
  have hmono := integral_mono_ae ((integrable_const θ).indicator hB) (integrable_paretoSum k hα2) hle
  rw [integral_indicator_const θ hB, smul_eq_mul, Measure.real, integral_paretoSum k hα2] at hmono
  exact (le_div_iff₀ hθ).mpr hmono

private lemma tendsto_zero_of_lt_two {alpha : ℝ} (hα : 0 < alpha) (hα2 : alpha < 2) :
    Tendsto (fun k : ℕ => paretoExpectation k alpha) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set μ : ℝ := (1 - alpha / 2)⁻¹
  have hμ : 0 < μ := inv_pos.mpr (by linarith)
  set C : ℝ := 1 + 2 * μ / ε
  have hC : 0 < C := by positivity
  have hexp : alpha / 2 - 1 < 0 := by linarith
  have htend : Tendsto (fun k : ℕ => C ^ (alpha / 2) * ((k : ℝ) ^ (alpha / 2 - 1))) atTop (nhds 0) := by
    have h0 : Tendsto (fun k : ℕ => (k : ℝ) ^ (alpha / 2 - 1)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < -(alpha / 2 - 1))).comp
        tendsto_natCast_atTop_atTop |>.congr (fun k => by
          show (k : ℝ) ^ (-(-(alpha / 2 - 1))) = (k : ℝ) ^ (alpha / 2 - 1)
          rw [neg_neg])
    simpa using h0.const_mul (C ^ (alpha / 2))
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N₁, hN₁⟩ := htend (ε / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (ε / (2 * μ))
  refine ⟨max (max N₁ N₂) 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hkN₁ : N₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hkN₂ : N₂ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set θ : ℝ := 2 * (k : ℝ) * μ / ε
  have hθ1 : 1 ≤ θ := by
    have hN2k : (N₂ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkN₂
    have hgt : ε / (2 * μ) < (k : ℝ) := lt_of_lt_of_le hN₂ hN2k
    have hmul : ε < (k : ℝ) * (2 * μ) := (div_lt_iff₀ (by positivity)).mp hgt
    rw [le_div_iff₀ hε]
    linarith
  have hθ0 : 0 < θ := by linarith
  have hc2 := (conjunct2 k alpha θ hα hθ1).2
  have hprobA : (cubeMeasure k {x | paretoSum k alpha x ≤ θ}).toReal ≤ 1 := by
    have hle : cubeMeasure k {x | paretoSum k alpha x ≤ θ} ≤ 1 := by
      calc cubeMeasure k {x | paretoSum k alpha x ≤ θ} ≤ cubeMeasure k univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
  have hprobB : (cubeMeasure k {x | θ < paretoSum k alpha x}).toReal ≤ ε / 2 := by
    have hm := markov_paretoSum k hα hα2 hθ0
    have heq : (k : ℝ) * μ / θ = ε / 2 := by
      dsimp [θ]
      field_simp [hε.ne', hμ.ne', hk_pos.ne']
    exact le_trans hm (le_of_eq heq)
  have hthresh : threshold k alpha θ ≤ C ^ (alpha / 2) * ((k : ℝ) ^ (alpha / 2 - 1)) := by
    dsimp [threshold]
    set u : ℝ := (1 / (1 + θ)) ^ (alpha / 2)
    have hu : 0 < u := Real.rpow_pos_of_pos (by positivity) _
    have hbern : ((k + 1 : ℕ) : ℝ) * u ≤ (1 + u) ^ (k + 1) := by
      have hb := one_add_mul_le_pow_nat u (by linarith) (k + 1)
      linarith
    have hstep1 : 1 / (1 + u) ^ (k + 1) ≤ 1 / (((k + 1 : ℕ) : ℝ) * u) :=
      one_div_le_one_div_of_le (by positivity) hbern
    have h1θ : 1 + θ ≤ C * (k : ℝ) := by
      have hk1r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
      have hCk : C * (k : ℝ) = (k : ℝ) + 2 * (k : ℝ) * μ / ε := by
        dsimp [C]
        ring
      dsimp [θ]
      linarith
    have hu_inv : 1 / u = (1 + θ) ^ (alpha / 2) := by
      dsimp [u]
      rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow, one_div_one_div]
    have hstep2 : 1 / (((k + 1 : ℕ) : ℝ) * u) ≤ (1 + θ) ^ (alpha / 2) / (k : ℝ) := by
      rw [mul_comm, div_mul_eq_div_div, hu_inv]
      refine div_le_div_of_nonneg_left (Real.rpow_nonneg (by positivity) _) hk_pos ?_
      push_cast
      linarith
    have hstep3 : (1 + θ) ^ (alpha / 2) / (k : ℝ) ≤ (C * (k : ℝ)) ^ (alpha / 2) / (k : ℝ) :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) h1θ (by linarith)) hk_pos.le
    have hstep4 : (C * (k : ℝ)) ^ (alpha / 2) / (k : ℝ) =
        C ^ (alpha / 2) * ((k : ℝ) ^ (alpha / 2 - 1)) := by
      rw [Real.mul_rpow hC.le hk_pos.le, mul_div_assoc, Real.rpow_sub hk_pos, Real.rpow_one]
    exact le_trans hstep1 (le_trans hstep2 (le_trans hstep3 (le_of_eq hstep4)))
  have hsmall : C ^ (alpha / 2) * ((k : ℝ) ^ (alpha / 2 - 1)) < ε / 2 := by
    have hdist := hN₁ k hkN₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact hdist
  have hnonneg : 0 ≤ paretoExpectation k alpha := paretoExpectation_nonneg k hα
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hmul : (cubeMeasure k {x | paretoSum k alpha x ≤ θ}).toReal * threshold k alpha θ ≤
      threshold k alpha θ :=
    mul_le_of_le_one_left (threshold_nonneg k alpha θ hθ0.le) hprobA
  linarith

private lemma paretoExpectation_mono_alpha (k : ℕ) {alpha : ℝ} (h2α : 2 ≤ alpha) :
    paretoExpectation k 2 ≤ paretoExpectation k alpha := by
  have hα : 0 < alpha := by linarith
  refine integral_mono_ae (integrable_paretoIntegrand k (by norm_num))
    (integrable_paretoIntegrand k hα) ?_
  filter_upwards [ae_mem_unitCube k] with x hx
  have hsum_le : paretoSum k 2 x ≤ paretoSum k alpha x := by
    unfold paretoSum
    refine Finset.sum_le_sum (fun i _ => ?_)
    exact Real.rpow_le_rpow_of_exponent_ge (hx i).1 (hx i).2 (by linarith)
  have hsum2_nonneg : 0 ≤ paretoSum k 2 x :=
    Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (hx i).1.le _)
  have hsumα_nonneg : 0 ≤ paretoSum k alpha x := le_trans hsum2_nonneg hsum_le
  have hdiv_le : 1 / (1 + paretoSum k alpha x) ≤ 1 / (1 + paretoSum k 2 x) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hdiv_pos : 0 < 1 / (1 + paretoSum k alpha x) := by positivity
  have hdiv_le1 : 1 / (1 + paretoSum k alpha x) ≤ 1 :=
    div_le_one_of_le₀ (by linarith) (by linarith)
  have hpow_le : (1 / (1 + paretoSum k alpha x)) ^ (alpha / 2) ≤
      (1 / (1 + paretoSum k 2 x)) ^ ((2 : ℝ) / 2) := by
    calc (1 / (1 + paretoSum k alpha x)) ^ (alpha / 2)
        ≤ (1 / (1 + paretoSum k alpha x)) ^ ((2 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_ge hdiv_pos hdiv_le1 (by linarith)
      _ ≤ (1 / (1 + paretoSum k 2 x)) ^ ((2 : ℝ) / 2) :=
          Real.rpow_le_rpow hdiv_pos.le hdiv_le (by norm_num)
  have hbase_pos : 0 < 1 + (1 / (1 + paretoSum k alpha x)) ^ (alpha / 2) := by positivity
  have hpow_nat :
      (1 + (1 / (1 + paretoSum k alpha x)) ^ (alpha / 2)) ^ (k + 1) ≤
      (1 + (1 / (1 + paretoSum k 2 x)) ^ ((2 : ℝ) / 2)) ^ (k + 1) :=
    pow_le_pow_left₀ hbase_pos.le (by linarith) (k + 1)
  exact one_div_le_one_div_of_le (pow_pos hbase_pos _) hpow_nat

private lemma integral_truncInv {M : ℝ} (hM : 1 < M) :
    ∫ t : ℝ, min t⁻¹ M ∂unitUniform = 1 + Real.log M := by
  have hM0 : 0 < M := by linarith
  have hMinv_pos : 0 < M⁻¹ := inv_pos.mpr hM0
  have hMinv_lt1 : M⁻¹ < 1 := inv_lt_one_of_one_lt₀ hM
  rw [unitUniform, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hint1 : IntervalIntegrable (fun t : ℝ => min t⁻¹ M) volume 0 M⁻¹ := by
    refine (intervalIntegrable_const (c := M)).congr ?_
    intro t ht
    rw [Set.uIoc_of_le hMinv_pos.le] at ht
    have hge : M ≤ t⁻¹ := (le_inv_comm₀ hM0 ht.1).mpr ht.2
    exact (min_eq_right hge).symm
  have hint2 : IntervalIntegrable (fun t : ℝ => min t⁻¹ M) volume M⁻¹ 1 := by
    have hinv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume M⁻¹ 1 :=
      intervalIntegral.intervalIntegrable_inv (fun t ht => by
        rw [Set.uIcc_of_le hMinv_lt1.le] at ht
        exact (lt_of_lt_of_le hMinv_pos ht.1).ne') continuousOn_id
    refine hinv.congr ?_
    intro t ht
    rw [Set.uIoc_of_le hMinv_lt1.le] at ht
    have hle : t⁻¹ ≤ M := (inv_le_comm₀ (lt_trans hMinv_pos ht.1) hM0).mpr ht.1.le
    exact (min_eq_left hle).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hI1 : ∫ t in (0 : ℝ)..M⁻¹, min t⁻¹ M = 1 := by
    have hcongr : ∫ t in (0 : ℝ)..M⁻¹, min t⁻¹ M = ∫ _t in (0 : ℝ)..M⁻¹, M := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [Set.uIoc_of_le hMinv_pos.le] at ht
      exact min_eq_right ((le_inv_comm₀ hM0 ht.1).mpr ht.2)
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, inv_mul_cancel₀ hM0.ne']
  have hI2 : ∫ t in M⁻¹..(1 : ℝ), min t⁻¹ M = Real.log M := by
    have hcongr : ∫ t in M⁻¹..(1 : ℝ), min t⁻¹ M = ∫ t in M⁻¹..(1 : ℝ), t⁻¹ := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [Set.uIoc_of_le hMinv_lt1.le] at ht
      exact min_eq_left ((inv_le_comm₀ (lt_trans hMinv_pos ht.1) hM0).mpr ht.1.le)
    rw [hcongr, integral_inv_of_pos hMinv_pos zero_lt_one, div_inv_eq_mul, one_mul]
  rw [hI1, hI2]

private lemma integrable_truncInv_centered {M : ℝ} (hM : 1 < M) :
    Integrable (fun t : ℝ => min t⁻¹ M - (1 + Real.log M)) unitUniform := by
  have hmeas : Measurable (fun t : ℝ => min t⁻¹ M - (1 + Real.log M)) :=
    (measurable_inv.min measurable_const).sub measurable_const
  refine Integrable.of_bound hmeas.aestronglyMeasurable M ?_
  have hlog : Real.log M ≤ M - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlog0 : 0 ≤ Real.log M := Real.log_nonneg hM.le
  rw [unitUniform, ae_restrict_iff' measurableSet_Ioc]
  filter_upwards with t ht
  have h1 : 1 ≤ min t⁻¹ M := le_min (one_le_inv₀ ht.1 |>.mpr ht.2) hM.le
  have h2 : min t⁻¹ M ≤ M := min_le_right _ _
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

private lemma integral_truncInv_centered_sq_le {M : ℝ} (hM : 1 < M) :
    ∫ t : ℝ, (min t⁻¹ M - (1 + Real.log M)) ^ 2 ∂unitUniform ≤ M ^ 2 := by
  have hlog : Real.log M ≤ M - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlog0 : 0 ≤ Real.log M := Real.log_nonneg hM.le
  have hmeas : Measurable (fun t : ℝ => (min t⁻¹ M - (1 + Real.log M)) ^ 2) :=
    ((measurable_inv.min measurable_const).sub measurable_const).pow_const 2
  have hbd : ∀ᵐ t ∂unitUniform, (min t⁻¹ M - (1 + Real.log M)) ^ 2 ≤ M ^ 2 := by
    rw [unitUniform, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with t ht
    have h1 : 1 ≤ min t⁻¹ M := le_min (one_le_inv₀ ht.1 |>.mpr ht.2) hM.le
    have h2 : min t⁻¹ M ≤ M := min_le_right _ _
    have habs : |min t⁻¹ M - (1 + Real.log M)| ≤ M := by
      rw [abs_le]
      constructor <;> linarith
    exact sq_le_sq.mpr (by rw [abs_of_pos (by linarith : 0 < M)]; exact habs)
  have hint : Integrable (fun t : ℝ => (min t⁻¹ M - (1 + Real.log M)) ^ 2) unitUniform := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable (M ^ 2) ?_
    filter_upwards [hbd] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact ht
  have hmono := integral_mono_ae hint (integrable_const (M ^ 2)) hbd
  simpa using hmono

private lemma integral_centered_sum_sq_le (k : ℕ) {M : ℝ} (hM : 1 < M) :
    ∫ x, (∑ i : Fin k, (min (x i)⁻¹ M - (1 + Real.log M))) ^ 2 ∂(cubeMeasure k) ≤
      (k : ℝ) * M ^ 2 := by
  let Z : ℝ → ℝ := fun t => min t⁻¹ M - (1 + Real.log M)
  have hZ_meas : Measurable Z := (measurable_inv.min measurable_const).sub measurable_const
  have hZ_int : Integrable Z unitUniform := integrable_truncInv_centered hM
  have hZ_mean : ∫ t, Z t ∂unitUniform = 0 := by
    have h1 : Integrable (fun t : ℝ => min t⁻¹ M) unitUniform :=
      (hZ_int.add (integrable_const (1 + Real.log M))).congr
        (Filter.Eventually.of_forall (fun t => by dsimp [Z]; ring))
    rw [show ∫ t, Z t ∂unitUniform = (∫ t, min t⁻¹ M ∂unitUniform) - ∫ _t, (1 + Real.log M) ∂unitUniform from
      integral_sub h1 (integrable_const _)]
    simp [integral_truncInv hM]
  have hpair_int : ∀ i j : Fin k, Integrable (fun x : Fin k → ℝ => Z (x i) * Z (x j)) (cubeMeasure k) := by
    intro i j
    refine Integrable.of_bound ((hZ_meas.comp (measurable_pi_apply i)).mul
      (hZ_meas.comp (measurable_pi_apply j))).aestronglyMeasurable (M ^ 2) ?_
    filter_upwards [ae_mem_unitCube k] with x hx
    have hlog : Real.log M ≤ M - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hlog0 : 0 ≤ Real.log M := Real.log_nonneg hM.le
    have hi : |Z (x i)| ≤ M := by
      have h1 : 1 ≤ min (x i)⁻¹ M := le_min (one_le_inv₀ (hx i).1 |>.mpr (hx i).2) hM.le
      have h2 : min (x i)⁻¹ M ≤ M := min_le_right _ _
      rw [abs_le]; constructor <;> linarith
    have hj : |Z (x j)| ≤ M := by
      have h1 : 1 ≤ min (x j)⁻¹ M := le_min (one_le_inv₀ (hx j).1 |>.mpr (hx j).2) hM.le
      have h2 : min (x j)⁻¹ M ≤ M := min_le_right _ _
      rw [abs_le]; constructor <;> linarith
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul hi hj (abs_nonneg _) (by linarith)
  have hexpand : ∀ x : Fin k → ℝ,
      (∑ i : Fin k, Z (x i)) ^ 2 = ∑ i : Fin k, ∑ j : Fin k, Z (x i) * Z (x j) := by
    intro x
    rw [sq, Finset.sum_mul_sum]
  change ∫ x, (∑ i : Fin k, Z (x i)) ^ 2 ∂(cubeMeasure k) ≤ (k : ℝ) * M ^ 2
  simp_rw [hexpand]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hpair_int i j))]
  have hinner : ∀ i : Fin k,
      ∫ x, ∑ j : Fin k, Z (x i) * Z (x j) ∂(cubeMeasure k) ≤ M ^ 2 := by
    intro i
    rw [integral_finsetSum _ (fun j _ => hpair_int i j)]
    have hoff : ∀ j : Fin k, j ≠ i →
        ∫ x, Z (x i) * Z (x j) ∂(cubeMeasure k) = 0 := by
      intro j hji
      let g : Fin k → ℝ → ℝ := fun r t =>
        if r = i then Z t else if r = j then Z t else 1
      have hprod_eq : ∀ x : Fin k → ℝ, Z (x i) * Z (x j) = ∏ r : Fin k, g r (x r) := by
        intro x
        rw [← Finset.mul_prod_erase Finset.univ (fun r => g r (x r)) (Finset.mem_univ i)]
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun r => g r (x r)) hj_mem]
        have hrest : ∏ r ∈ (Finset.univ.erase i).erase j, g r (x r) = 1 := by
          refine Finset.prod_eq_one (fun r hr => ?_)
          simp only [Finset.mem_erase] at hr
          dsimp [g]
          rw [if_neg hr.2.1, if_neg hr.1]
        dsimp [g]
        rw [if_pos rfl, if_neg hji, if_pos rfl, hrest, mul_one]
      simp_rw [hprod_eq]
      rw [cubeMeasure, integral_fintype_prod_eq_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [g, ↓reduceIte]
      exact hZ_mean
    rw [Finset.sum_eq_single i (fun j _ hji => hoff j hji) (by simp)]
    have hsq_eq : (fun x : Fin k → ℝ => Z (x i) * Z (x i)) = (fun x => (Z (x i)) ^ 2) := by
      ext x; rw [sq]
    rw [hsq_eq, cubeMeasure, integral_comp_eval (μ := fun _ : Fin k => unitUniform)
      (f := fun t : ℝ => (Z t) ^ 2) (hZ_meas.pow_const 2).aestronglyMeasurable]
    exact integral_truncInv_centered_sq_le hM
  calc ∑ i : Fin k, ∫ x, ∑ j : Fin k, Z (x i) * Z (x j) ∂(cubeMeasure k)
      ≤ ∑ _i : Fin k, M ^ 2 := Finset.sum_le_sum (fun i _ => hinner i)
    _ = (k : ℝ) * M ^ 2 := by simp

private lemma tendsto_one_at_two :
    Tendsto (fun k : ℕ => paretoExpectation k 2) atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε₀ hε₀
  set ε : ℝ := min ε₀ 1
  have hε : 0 < ε := lt_min hε₀ zero_lt_one
  have hε_le1 : ε ≤ 1 := min_le_right _ _
  have hε_le : ε ≤ ε₀ := min_le_left _ _
  set M : ℝ := Real.exp (8 / ε + 2)
  have hlogM : Real.log M = 8 / ε + 2 := Real.log_exp _
  have hlogM_gt : 8 / ε < Real.log M := by linarith
  have hlogM_pos : 0 < Real.log M := by
    have : 0 < 8 / ε := by positivity
    linarith
  have hM : 1 < M := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by positivity)
  have hM0 : 0 < M := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (8 * M ^ 2 / (ε * (Real.log M) ^ 2))
  refine ⟨max N 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hkN : N ≤ k := le_trans (le_max_left _ _) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
  set θ : ℝ := (k : ℝ) * Real.log M / 2
  have hθ1 : 1 ≤ θ := by
    dsimp [θ]
    have h2 : 2 ≤ Real.log M := by
      have : 0 < 8 / ε := by positivity
      linarith
    nlinarith
  have hθ0 : 0 < θ := by linarith
  let A : Set (Fin k → ℝ) := {x | paretoSum k 2 x ≤ θ}
  let B : Set (Fin k → ℝ) := {x | θ < paretoSum k 2 x}
  have hA : MeasurableSet A := measurableSet_le (measurable_paretoSum k 2) measurable_const
  have hcheb : (cubeMeasure k A).toReal ≤ 4 * M ^ 2 / ((k : ℝ) * (Real.log M) ^ 2) := by
    let Z : ℝ → ℝ := fun t => min t⁻¹ M - (1 + Real.log M)
    have hZ_meas : Measurable Z := (measurable_inv.min measurable_const).sub measurable_const
    have hSZ_sq_int : Integrable (fun x : Fin k → ℝ => (∑ i : Fin k, Z (x i)) ^ 2) (cubeMeasure k) := by
      refine Integrable.of_bound ((Finset.measurable_sum Finset.univ
        (fun i _ => hZ_meas.comp (measurable_pi_apply i))).pow_const 2).aestronglyMeasurable
        (((k : ℝ) * M) ^ 2) ?_
      filter_upwards [ae_mem_unitCube k] with x hx
      have hlog : Real.log M ≤ M - 1 := Real.log_le_sub_one_of_pos hM0
      have habs_sum : |∑ i : Fin k, Z (x i)| ≤ (k : ℝ) * M := by
        calc |∑ i : Fin k, Z (x i)|
            ≤ ∑ i : Fin k, |Z (x i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin k, M := Finset.sum_le_sum (fun i _ => by
              have h1 : 1 ≤ min (x i)⁻¹ M := le_min (one_le_inv₀ (hx i).1 |>.mpr (hx i).2) hM.le
              have h2 : min (x i)⁻¹ M ≤ M := min_le_right _ _
              rw [abs_le]; constructor <;> linarith)
          _ = (k : ℝ) * M := by simp
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hkm_nonneg : 0 ≤ (k : ℝ) * M := by positivity
      exact sq_le_sq.mpr (by rw [abs_of_nonneg hkm_nonneg]; exact habs_sum)
    have hle : ∀ᵐ x ∂(cubeMeasure k),
        A.indicator (fun _ => θ ^ 2) x ≤ (∑ i : Fin k, Z (x i)) ^ 2 := by
      filter_upwards [ae_mem_unitCube k] with x hx
      by_cases hmem : x ∈ A
      · rw [Set.indicator_of_mem hmem]
        have hW_le : ∑ i : Fin k, min (x i)⁻¹ M ≤ paretoSum k 2 x := by
          unfold paretoSum
          refine Finset.sum_le_sum (fun i _ => ?_)
          have hrpow : (x i) ^ (-((2 : ℝ) / 2)) = (x i)⁻¹ := by
            rw [show -((2 : ℝ) / 2) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
          rw [hrpow]
          exact min_le_left _ _
        have hSZ_neg : ∑ i : Fin k, Z (x i) ≤ -θ := by
          have hsub : ∑ i : Fin k, Z (x i) = (∑ i : Fin k, min (x i)⁻¹ M) - (k : ℝ) * (1 + Real.log M) := by
            simp [Z, Finset.sum_sub_distrib]
            ring
          have hmem' : paretoSum k 2 x ≤ θ := hmem
          dsimp [θ] at hmem' ⊢
          linarith
        nlinarith
      · rw [Set.indicator_of_notMem hmem]
        exact sq_nonneg _
    have hmono := integral_mono_ae ((integrable_const (θ ^ 2)).indicator hA) hSZ_sq_int hle
    rw [integral_indicator_const (θ ^ 2) hA, smul_eq_mul, Measure.real] at hmono
    have hvar := integral_centered_sum_sq_le k hM
    have hprod : (cubeMeasure k A).toReal * θ ^ 2 ≤ (k : ℝ) * M ^ 2 := le_trans hmono hvar
    have hθ2_pos : 0 < θ ^ 2 := sq_pos_of_pos hθ0
    have hdiv := (le_div_iff₀ hθ2_pos).mpr hprod
    have hsim : (k : ℝ) * M ^ 2 / θ ^ 2 = 4 * M ^ 2 / ((k : ℝ) * (Real.log M) ^ 2) := by
      dsimp [θ]
      field_simp [hk_pos.ne', hlogM_pos.ne']
      ring
    exact le_trans hdiv (le_of_eq hsim)
  have hprobA_small : (cubeMeasure k A).toReal < ε / 2 := by
    have hkgt : 8 * M ^ 2 / (ε * (Real.log M) ^ 2) < (k : ℝ) :=
      lt_of_lt_of_le hN (Nat.cast_le.mpr hkN)
    have hmul : 8 * M ^ 2 < (k : ℝ) * (ε * (Real.log M) ^ 2) :=
      (div_lt_iff₀ (by positivity)).mp hkgt
    have hlt : 4 * M ^ 2 / ((k : ℝ) * (Real.log M) ^ 2) < ε / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    exact lt_of_le_of_lt hcheb hlt
  have hprobB_ge : 1 - ε / 2 ≤ (cubeMeasure k B).toReal := by
    have hBA : B = Aᶜ := by
      ext x
      simp [A, B]
    have hAle1 : cubeMeasure k A ≤ 1 := by
      calc cubeMeasure k A ≤ cubeMeasure k univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
    have hsum1 : (cubeMeasure k A).toReal + (cubeMeasure k B).toReal = 1 := by
      rw [hBA, measure_compl hA (measure_ne_top _ _), measure_univ]
      rw [ENNReal.toReal_sub_of_le hAle1 ENNReal.one_ne_top]
      simp
    linarith
  have hthresh_ge : 1 - ε / 2 ≤ threshold k 2 θ := by
    dsimp [threshold]
    have hrpow : (1 / (1 + θ)) ^ ((2 : ℝ) / 2) = 1 / (1 + θ) := by
      rw [show ((2 : ℝ) / 2) = (1 : ℝ) by norm_num, Real.rpow_one]
    rw [hrpow]
    set u : ℝ := 1 / (1 + θ)
    have hu_pos : 0 < u := by positivity
    have hu_lt1 : u < 1 := by
      dsimp [u]
      rw [div_lt_one (by linarith)]
      linarith
    have hinv_ge : (1 - u) ^ (k + 1) ≤ 1 / (1 + u) ^ (k + 1) := by
      rw [le_div_iff₀ (pow_pos (by linarith) _), ← mul_pow]
      have hsq : (1 - u) * (1 + u) = 1 - u ^ 2 := by ring
      rw [hsq]
      exact pow_le_one₀ (by nlinarith) (by nlinarith)
    have hbern : 1 - ((k + 1 : ℕ) : ℝ) * u ≤ (1 - u) ^ (k + 1) := by
      have hb := one_add_mul_le_pow_nat (-u) (by linarith) (k + 1)
      have h1 : 1 + ((k + 1 : ℕ) : ℝ) * (-u) = 1 - ((k + 1 : ℕ) : ℝ) * u := by ring
      have h2 : 1 + (-u) = 1 - u := by ring
      rwa [h1, h2] at hb
    have hku : ((k + 1 : ℕ) : ℝ) * u ≤ ε / 2 := by
      dsimp [u, θ]
      have hnum : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
        push_cast
        linarith
      have hden : (k : ℝ) * Real.log M / 2 ≤ 1 + (k : ℝ) * Real.log M / 2 := by linarith
      have h1 : ((k + 1 : ℕ) : ℝ) * (1 / (1 + (k : ℝ) * Real.log M / 2)) ≤
          2 * (k : ℝ) / ((k : ℝ) * Real.log M / 2) := by
        rw [mul_one_div]
        exact div_le_div₀ (by positivity) hnum (by positivity) hden
      have h2 : 2 * (k : ℝ) / ((k : ℝ) * Real.log M / 2) = 4 / Real.log M := by
        field_simp [hk_pos.ne', hlogM_pos.ne']
        ring
      have h3 : 4 / Real.log M ≤ ε / 2 := by
        rw [div_le_iff₀ hlogM_pos]
        have : 8 < Real.log M * ε := (div_lt_iff₀ hε).mp hlogM_gt
        linarith
      exact le_trans h1 (le_trans (le_of_eq h2) h3)
    linarith
  have hc2 := (conjunct2 k 2 θ (by norm_num) hθ1).1
  have hfirst_nonneg : 0 ≤ (cubeMeasure k A).toReal * lower k 2 :=
    mul_nonneg ENNReal.toReal_nonneg (threshold_nonneg k 2 k (Nat.cast_nonneg k))
  have hε2_pos : 0 < 1 - ε / 2 := by linarith
  have hmul : (1 - ε / 2) * (1 - ε / 2) ≤ (cubeMeasure k B).toReal * threshold k 2 θ :=
    mul_le_mul hprobB_ge hthresh_ge hε2_pos.le ENNReal.toReal_nonneg
  have hE_ge : (1 - ε / 2) * (1 - ε / 2) ≤ paretoExpectation k 2 := by linarith
  have hE_le1 : paretoExpectation k 2 ≤ 1 := paretoExpectation_le_one k (by norm_num)
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]
  nlinarith [sq_pos_of_pos (by linarith : 0 < ε / 2)]

private lemma tendsto_one_of_ge_two {alpha : ℝ} (h2α : 2 ≤ alpha) :
    Tendsto (fun k : ℕ => paretoExpectation k alpha) atTop (nhds 1) := by
  have hα : 0 < alpha := by linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_one_at_two tendsto_const_nhds
    (fun k => paretoExpectation_mono_alpha k h2α)
    (fun k => paretoExpectation_le_one k hα)

private noncomputable def anti1 (x : ℝ) : ℝ :=
  x / 4 + Real.log (2 * x + 1) / 4 - (8 * (2 * x + 1))⁻¹

private lemma hasDerivAt_anti1 {x : ℝ} (hx : 0 < 2 * x + 1) :
    HasDerivAt anti1 (((x + 1) / (2 * x + 1)) ^ 2) x := by
  have hlin : HasDerivAt (fun t : ℝ => 2 * t + 1) 2 x := by
    simpa using ((hasDerivAt_id x).const_mul 2).add_const 1
  have h1 : HasDerivAt (fun t : ℝ => t / 4) (1 / 4) x := by
    simpa using (hasDerivAt_id x).div_const 4
  have h2 : HasDerivAt (fun t : ℝ => Real.log (2 * t + 1) / 4) (2 / (2 * x + 1) / 4) x :=
    (hlin.log hx.ne').div_const 4
  have hden : HasDerivAt (fun t : ℝ => 8 * (2 * t + 1)) (8 * 2) x :=
    hlin.const_mul 8
  have h3 : HasDerivAt (fun t : ℝ => (8 * (2 * t + 1))⁻¹)
      (-(8 * 2) / (8 * (2 * x + 1)) ^ 2) x :=
    hden.inv (by positivity)
  have htot : HasDerivAt anti1
      (1 / 4 + 2 / (2 * x + 1) / 4 - (-(8 * 2) / (8 * (2 * x + 1)) ^ 2)) x :=
    (h1.add h2).sub h3
  refine htot.congr_deriv ?_
  field_simp [hx.ne']
  ring

private lemma closed_form_k1 : paretoExpectation 1 2 = 1 / 3 + Real.log 3 / 4 := by
  unfold paretoExpectation
  have hint_eq : ∫ x : Fin 1 → ℝ, paretoIntegrand 1 2 x ∂(cubeMeasure 1) =
      ∫ t : ℝ, paretoIntegrand 1 2 (fun _ => t) ∂unitUniform := by
    have hfn : paretoIntegrand 1 2 = fun x : Fin 1 → ℝ => paretoIntegrand 1 2 (fun _ => x 0) := by
      ext x
      congr 1
      ext i
      fin_cases i
      rfl
    have hmeas1 : Measurable (fun t : ℝ => paretoIntegrand 1 2 (fun _ : Fin 1 => t)) :=
      (measurable_paretoIntegrand 1 2).comp (measurable_pi_lambda _ (fun _ => measurable_id))
    rw [hfn, cubeMeasure, integral_comp_eval (μ := fun _ : Fin 1 => unitUniform)
      (f := fun t : ℝ => paretoIntegrand 1 2 (fun _ => t)) hmeas1.aestronglyMeasurable]
  rw [hint_eq, unitUniform, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hcongr : ∫ t in (0 : ℝ)..1, paretoIntegrand 1 2 (fun _ => t) =
      ∫ t in (0 : ℝ)..1, ((t + 1) / (2 * t + 1)) ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    unfold paretoIntegrand f
    have ht0 : t ≠ 0 := ht.1.ne'
    have h2t : 2 * t + 1 ≠ 0 := by linarith [ht.1]
    have ht1 : t + 1 ≠ 0 := by linarith [ht.1]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Real.rpow_neg_one, show ((2 : ℝ) / 2) = (1 : ℝ) by norm_num, Real.rpow_one]
    rw [show (1 + 1 : ℕ) = 2 from rfl]
    field_simp [ht0, h2t, ht1]
    ring
  rw [hcongr]
  have hcont : ContinuousOn (fun t : ℝ => ((t + 1) / (2 * t + 1)) ^ 2) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine ContinuousOn.pow (ContinuousOn.div (continuous_id.add continuous_const).continuousOn
      ((continuous_const.mul continuous_id).add continuous_const).continuousOn ?_) 2
    intro t ht
    dsimp
    linarith [ht.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hasDerivAt_anti1 (by rw [Set.uIcc_of_le (by norm_num)] at ht; linarith [ht.1]))
    hcont.intervalIntegrable]
  dsimp [anti1]
  norm_num
  ring

private noncomputable def innerAnti (b y : ℝ) : ℝ :=
  b⁻¹ ^ 3 * ((b - 1) ^ 3 * y + 3 * (b - 1) ^ 2 / b * Real.log (b * y + 1)
    - 3 * (b - 1) * (b * (b * y + 1))⁻¹ - (2 * b * (b * y + 1) ^ 2)⁻¹)

private noncomputable def innerVal (x : ℝ) : ℝ :=
  ((2 * x + 1) / x)⁻¹ ^ 3 *
    (((2 * x + 1) / x - 1) ^ 3 +
     3 * ((2 * x + 1) / x - 1) ^ 2 / ((2 * x + 1) / x) * Real.log ((3 * x + 1) / x) -
     3 * ((2 * x + 1) / x - 1) / (((2 * x + 1) / x) * ((2 * x + 1) / x + 1)) -
     1 / (2 * ((2 * x + 1) / x) * ((2 * x + 1) / x + 1) ^ 2) +
     3 * ((2 * x + 1) / x - 1) / ((2 * x + 1) / x) +
     1 / (2 * ((2 * x + 1) / x)))

private lemma hasDerivAt_innerAnti {b y : ℝ} (hb : 0 < b) (hby : 0 < b * y + 1) :
    HasDerivAt (innerAnti b) ((((b - 1) * y + 1) / (b * y + 1)) ^ 3) y := by
  have hlin : HasDerivAt (fun t : ℝ => b * t + 1) b y := by
    simpa using ((hasDerivAt_id y).const_mul b).add_const 1
  have h1 : HasDerivAt (fun t : ℝ => (b - 1) ^ 3 * t) ((b - 1) ^ 3) y := by
    simpa using (hasDerivAt_id y).const_mul ((b - 1) ^ 3)
  have h2 : HasDerivAt (fun t : ℝ => 3 * (b - 1) ^ 2 / b * Real.log (b * t + 1))
      (3 * (b - 1) ^ 2 / b * (b / (b * y + 1))) y :=
    (hlin.log hby.ne').const_mul _
  have h3den : HasDerivAt (fun t : ℝ => b * (b * t + 1)) (b * b) y := hlin.const_mul b
  have h3 : HasDerivAt (fun t : ℝ => 3 * (b - 1) * (b * (b * t + 1))⁻¹)
      (3 * (b - 1) * (-(b * b) / (b * (b * y + 1)) ^ 2)) y :=
    (h3den.inv (by positivity)).const_mul (3 * (b - 1))
  have h4pow : HasDerivAt (fun t : ℝ => (b * t + 1) ^ 2) (2 * (b * y + 1) ^ 1 * b) y :=
    hlin.pow 2
  have h4den : HasDerivAt (fun t : ℝ => 2 * b * (b * t + 1) ^ 2)
      (2 * b * (2 * (b * y + 1) ^ 1 * b)) y :=
    h4pow.const_mul (2 * b)
  have h4 : HasDerivAt (fun t : ℝ => (2 * b * (b * t + 1) ^ 2)⁻¹)
      (-(2 * b * (2 * (b * y + 1) ^ 1 * b)) / (2 * b * (b * y + 1) ^ 2) ^ 2) y :=
    h4den.inv (by positivity)
  have htot : HasDerivAt (innerAnti b)
      (b⁻¹ ^ 3 * ((b - 1) ^ 3 + 3 * (b - 1) ^ 2 / b * (b / (b * y + 1)) -
        3 * (b - 1) * (-(b * b) / (b * (b * y + 1)) ^ 2) -
        (-(2 * b * (2 * (b * y + 1) ^ 1 * b)) / (2 * b * (b * y + 1) ^ 2) ^ 2))) y :=
    (((h1.add h2).sub h3).sub h4).const_mul (b⁻¹ ^ 3)
  refine htot.congr_deriv ?_
  field_simp [hb.ne', hby.ne']
  ring

private lemma inner_integral_k2 {x : ℝ} (hx : 0 < x) :
    ∫ y : ℝ, paretoIntegrand 2 2 ![x, y] ∂unitUniform = innerVal x := by
  set b : ℝ := (2 * x + 1) / x
  have hb : 0 < b := by positivity
  rw [unitUniform, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hcongr : ∫ y in (0 : ℝ)..1, paretoIntegrand 2 2 ![x, y] =
      ∫ y in (0 : ℝ)..1, (((b - 1) * y + 1) / (b * y + 1)) ^ 3 := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with y hy
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
    unfold paretoIntegrand f
    have hypos : 0 < y := hy.1
    have hy0 : y ≠ 0 := hypos.ne'
    have hby : b * y + 1 ≠ 0 := by positivity
    have hsum : ∑ i : Fin 2, (![x, y] i) ^ (-((2 : ℝ) / 2)) = x⁻¹ + y⁻¹ := by
      rw [Fin.sum_univ_two]
      simp [Real.rpow_neg_one]
    rw [hsum, show ((2 : ℝ) / 2) = (1 : ℝ) by norm_num, Real.rpow_one]
    have h1 : 1 + (x⁻¹ + y⁻¹) ≠ 0 := by positivity
    have h2 : 1 + 1 / (1 + (x⁻¹ + y⁻¹)) ≠ 0 := by positivity
    have hbase : 1 / (1 + 1 / (1 + (x⁻¹ + y⁻¹))) = ((b - 1) * y + 1) / (b * y + 1) := by
      dsimp [b]
      field_simp [hx.ne', hy0, hby, h1, h2]
      ring
    rw [show (2 + 1 : ℕ) = 3 from rfl, ← one_div_pow, hbase]
  rw [hcongr]
  have hcont : ContinuousOn (fun y : ℝ => (((b - 1) * y + 1) / (b * y + 1)) ^ 3) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine ContinuousOn.pow (ContinuousOn.div
      ((continuous_const.mul continuous_id).add continuous_const).continuousOn
      ((continuous_const.mul continuous_id).add continuous_const).continuousOn ?_) 3
    intro y hy
    have : 0 < b * y + 1 := by nlinarith [hy.1]
    exact this.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy => hasDerivAt_innerAnti hb (by rw [Set.uIcc_of_le (by norm_num)] at hy; nlinarith [hy.1]))
    hcont.intervalIntegrable]
  have hb1 : b + 1 = (3 * x + 1) / x := by
    dsimp [b]
    field_simp [hx.ne']
    ring
  have hinner_eq : innerVal x =
      b⁻¹ ^ 3 * ((b - 1) ^ 3 + 3 * (b - 1) ^ 2 / b * Real.log (b + 1) -
        3 * (b - 1) / (b * (b + 1)) - 1 / (2 * b * (b + 1) ^ 2) +
        3 * (b - 1) / b + 1 / (2 * b)) := by
    dsimp [innerVal, b]
    rw [hb1]
  rw [hinner_eq]
  dsimp [innerAnti]
  rw [show b * 1 + 1 = b + 1 by ring, show b * 0 + 1 = 1 by ring, Real.log_one, mul_zero]
  field_simp [hb.ne', (by positivity : (0 : ℝ) < b + 1).ne']
  ring

private noncomputable def outerAnti (x : ℝ) : ℝ :=
  x ^ 3 * (3 * x + 2) / (2 * (2 * x + 1) ^ 3) * Real.log ((3 * x + 1) / x) +
  5 * x / 18 + 5 * Real.log (3 * x + 1) / 54 + (54 * (3 * x + 1))⁻¹ -
  (8 * (2 * x + 1))⁻¹ - (16 * (2 * x + 1) ^ 2)⁻¹

private lemma hasDerivAt_outerAnti {x : ℝ} (hx : 0 < x) :
    HasDerivAt outerAnti (innerVal x) x := by
  have h2x : 0 < 2 * x + 1 := by linarith
  have h3x : 0 < 3 * x + 1 := by linarith
  have hnum : HasDerivAt (fun t : ℝ => t ^ 3 * (3 * t + 2))
      ((3 * x ^ 2) * (3 * x + 2) + x ^ 3 * 3) x := by
    have ha : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
      simpa using hasDerivAt_pow 3 x
    have hb : HasDerivAt (fun t : ℝ => 3 * t + 2) 3 x := by
      simpa using ((hasDerivAt_id x).const_mul 3).add_const 2
    exact ha.mul hb
  have h2lin : HasDerivAt (fun t : ℝ => 2 * t + 1) 2 x := by
    simpa using ((hasDerivAt_id x).const_mul 2).add_const 1
  have h3lin : HasDerivAt (fun t : ℝ => 3 * t + 1) 3 x := by
    simpa using ((hasDerivAt_id x).const_mul 3).add_const 1
  have hden : HasDerivAt (fun t : ℝ => 2 * (2 * t + 1) ^ 3)
      (2 * (3 * (2 * x + 1) ^ 2 * 2)) x :=
    (h2lin.pow 3).const_mul 2
  have hR : HasDerivAt (fun t : ℝ => t ^ 3 * (3 * t + 2) / (2 * (2 * t + 1) ^ 3))
      ((((3 * x ^ 2) * (3 * x + 2) + x ^ 3 * 3) * (2 * (2 * x + 1) ^ 3) -
        x ^ 3 * (3 * x + 2) * (2 * (3 * (2 * x + 1) ^ 2 * 2))) /
       (2 * (2 * x + 1) ^ 3) ^ 2) x :=
    hnum.div hden (by positivity)
  have hquot : HasDerivAt (fun t : ℝ => (3 * t + 1) / t)
      ((3 * x - (3 * x + 1) * 1) / x ^ 2) x :=
    h3lin.div (hasDerivAt_id x) hx.ne'
  have hlogq : HasDerivAt (fun t : ℝ => Real.log ((3 * t + 1) / t))
      (((3 * x - (3 * x + 1) * 1) / x ^ 2) / ((3 * x + 1) / x)) x :=
    hquot.log (by positivity)
  have hterm1 := hR.mul hlogq
  have hterm2 : HasDerivAt (fun t : ℝ => 5 * t / 18) (5 / 18) x := by
    simpa using ((hasDerivAt_id x).const_mul 5).div_const 18
  have hterm3 : HasDerivAt (fun t : ℝ => 5 * Real.log (3 * t + 1) / 54)
      (5 * (3 / (3 * x + 1)) / 54) x :=
    ((h3lin.log h3x.ne').const_mul 5).div_const 54
  have hterm4 : HasDerivAt (fun t : ℝ => (54 * (3 * t + 1))⁻¹)
      (-(54 * 3) / (54 * (3 * x + 1)) ^ 2) x :=
    (h3lin.const_mul 54).inv (by positivity)
  have hterm5 : HasDerivAt (fun t : ℝ => (8 * (2 * t + 1))⁻¹)
      (-(8 * 2) / (8 * (2 * x + 1)) ^ 2) x :=
    (h2lin.const_mul 8).inv (by positivity)
  have hterm6 : HasDerivAt (fun t : ℝ => (16 * (2 * t + 1) ^ 2)⁻¹)
      (-(16 * (2 * (2 * x + 1) ^ 1 * 2)) / (16 * (2 * x + 1) ^ 2) ^ 2) x :=
    ((h2lin.pow 2).const_mul 16).inv (by dsimp; positivity)
  have htot : HasDerivAt outerAnti
      (((((3 * x ^ 2) * (3 * x + 2) + x ^ 3 * 3) * (2 * (2 * x + 1) ^ 3) -
          x ^ 3 * (3 * x + 2) * (2 * (3 * (2 * x + 1) ^ 2 * 2))) /
         (2 * (2 * x + 1) ^ 3) ^ 2) * Real.log ((3 * x + 1) / x) +
        x ^ 3 * (3 * x + 2) / (2 * (2 * x + 1) ^ 3) *
          (((3 * x - (3 * x + 1) * 1) / x ^ 2) / ((3 * x + 1) / x)) +
        5 / 18 + 5 * (3 / (3 * x + 1)) / 54 +
        (-(54 * 3) / (54 * (3 * x + 1)) ^ 2) -
        (-(8 * 2) / (8 * (2 * x + 1)) ^ 2) -
        (-(16 * (2 * (2 * x + 1) ^ 1 * 2)) / (16 * (2 * x + 1) ^ 2) ^ 2)) x :=
    ((((hterm1.add hterm2).add hterm3).add hterm4).sub hterm5).sub hterm6
  refine htot.congr_deriv ?_
  dsimp [innerVal]
  have hb_ne : ((2 * x + 1) / x) ≠ 0 := (by positivity : (0 : ℝ) < (2 * x + 1) / x).ne'
  have hb1_ne : (2 * x + 1) / x + 1 ≠ 0 := (by positivity : (0 : ℝ) < (2 * x + 1) / x + 1).ne'
  field_simp [hx.ne', h2x.ne', h3x.ne', hb_ne, hb1_ne]
  ring

private lemma tendsto_outerAnti_zero :
    Tendsto outerAnti (nhdsWithin 0 (Ioi 0)) (nhds (-73 / 432)) := by
  have hlog_part : Tendsto (fun x : ℝ =>
      x ^ 3 * (3 * x + 2) / (2 * (2 * x + 1) ^ 3) * Real.log ((3 * x + 1) / x))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hlog1 : Tendsto (fun x : ℝ =>
        x ^ 3 * (3 * x + 2) / (2 * (2 * x + 1) ^ 3) * Real.log (3 * x + 1))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hcont : ContinuousAt (fun x : ℝ =>
          x ^ 3 * (3 * x + 2) / (2 * (2 * x + 1) ^ 3) * Real.log (3 * x + 1)) 0 := by
        refine ContinuousAt.mul (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)) ?_
        exact (Real.continuousAt_log (by norm_num)).comp (by fun_prop)
      simpa using hcont.continuousWithinAt.tendsto
    have hlog2 : Tendsto (fun x : ℝ =>
        x ^ 3 * (3 * x + 2) / (2 * (2 * x + 1) ^ 3) * Real.log x)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      refine squeeze_zero_norm' ?_ (by
        have h0 : ContinuousAt (fun x : ℝ => 3 * x ^ 2) 0 := by fun_prop
        simpa using h0.continuousWithinAt.tendsto)
      have hmem : Ioo (0 : ℝ) 1 ∈ nhdsWithin 0 (Ioi 0) :=
        Ioo_mem_nhdsGT zero_lt_one
      filter_upwards [hmem] with x hx
      have hpos : 0 < x := hx.1
      have hlt1 : x < 1 := hx.2
      have hlog_le : |Real.log x| ≤ x⁻¹ := by
        have hneg : Real.log x ≤ 0 := Real.log_nonpos hpos.le hlt1.le
        rw [abs_of_nonpos hneg, ← Real.log_inv]
        have := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
        linarith
      have hfrac_le : |x ^ 3 * (3 * x + 2) / (2 * (2 * x + 1) ^ 3)| ≤ 3 * x ^ 3 := by
        rw [abs_of_nonneg (by positivity)]
        rw [div_le_iff₀ (by positivity)]
        have hpow1 : (1 : ℝ) ≤ (2 * x + 1) ^ 3 := one_le_pow₀ (by linarith)
        have hnum_le : 3 * x + 2 ≤ 6 := by linarith
        calc x ^ 3 * (3 * x + 2)
            ≤ x ^ 3 * 6 := mul_le_mul_of_nonneg_left hnum_le (by positivity)
          _ = 3 * x ^ 3 * 2 := by ring
          _ ≤ 3 * x ^ 3 * (2 * (2 * x + 1) ^ 3) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [Real.norm_eq_abs, abs_mul]
      calc |x ^ 3 * (3 * x + 2) / (2 * (2 * x + 1) ^ 3)| * |Real.log x|
          ≤ (3 * x ^ 3) * x⁻¹ := mul_le_mul hfrac_le hlog_le (abs_nonneg _) (by positivity)
        _ = 3 * x ^ 2 := by field_simp [hpos.ne']
    have hdiff := hlog1.sub hlog2
    rw [sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h3x : (3 * x + 1) ≠ 0 := by linarith [mem_Ioi.mp hx]
    have hx0 : x ≠ 0 := (mem_Ioi.mp hx).ne'
    rw [Real.log_div h3x hx0, mul_sub]
  have hrest : Tendsto (fun x : ℝ =>
      5 * x / 18 + 5 * Real.log (3 * x + 1) / 54 + (54 * (3 * x + 1))⁻¹ -
      (8 * (2 * x + 1))⁻¹ - (16 * (2 * x + 1) ^ 2)⁻¹)
      (nhdsWithin 0 (Ioi 0)) (nhds (-73 / 432)) := by
    have hcont : ContinuousAt (fun x : ℝ =>
        5 * x / 18 + 5 * Real.log (3 * x + 1) / 54 + (54 * (3 * x + 1))⁻¹ -
        (8 * (2 * x + 1))⁻¹ - (16 * (2 * x + 1) ^ 2)⁻¹) 0 := by
      refine ContinuousAt.sub (ContinuousAt.sub (ContinuousAt.add (ContinuousAt.add (by fun_prop) ?_) ?_) ?_) ?_
      · exact ((Real.continuousAt_log (by norm_num)).comp (by fun_prop)).const_mul 5 |>.div_const 54
      · exact ContinuousAt.inv₀ (by fun_prop) (by norm_num)
      · exact ContinuousAt.inv₀ (by fun_prop) (by norm_num)
      · exact ContinuousAt.inv₀ (by fun_prop) (by norm_num)
    have hval : (5 * (0 : ℝ) / 18 + 5 * Real.log (3 * 0 + 1) / 54 + (54 * (3 * 0 + 1))⁻¹ -
        (8 * (2 * 0 + 1))⁻¹ - (16 * (2 * 0 + 1) ^ 2)⁻¹) = -73 / 432 := by
      norm_num
    rw [← hval]
    exact hcont.continuousWithinAt.tendsto
  have htot := hlog_part.add hrest
  rw [zero_add] at htot
  exact htot.congr (fun x => by dsimp [outerAnti]; ring)

private lemma closed_form_k2 : paretoExpectation 2 2 = 29 / 72 + 10 * Real.log 2 / 27 := by
  unfold paretoExpectation
  have hmp := measurePreserving_finTwoArrow unitUniform
  have hcomp_eq : ((fun p : ℝ × ℝ => paretoIntegrand 2 2 ![p.1, p.2]) ∘
      (MeasurableEquiv.finTwoArrow (α := ℝ))) = paretoIntegrand 2 2 := by
    ext x
    change paretoIntegrand 2 2 ![x 0, x 1] = paretoIntegrand 2 2 x
    congr 1
    ext i
    fin_cases i <;> rfl
  have hprod_eq : ∫ x : Fin 2 → ℝ, paretoIntegrand 2 2 x ∂(cubeMeasure 2) =
      ∫ p : ℝ × ℝ, paretoIntegrand 2 2 ![p.1, p.2] ∂(unitUniform.prod unitUniform) := by
    have h := hmp.integral_comp' (g := fun p : ℝ × ℝ => paretoIntegrand 2 2 ![p.1, p.2])
    rw [cubeMeasure, ← h]
    exact congrArg (fun fn => ∫ x, fn x ∂(Measure.pi (fun _ : Fin 2 => unitUniform))) hcomp_eq.symm
  have hint_prod : Integrable (fun p : ℝ × ℝ => paretoIntegrand 2 2 ![p.1, p.2])
      (unitUniform.prod unitUniform) := by
    have h := (hmp.integrable_comp_emb (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding
      (g := fun p : ℝ × ℝ => paretoIntegrand 2 2 ![p.1, p.2])).mp
    rw [hcomp_eq] at h
    exact h (integrable_paretoIntegrand 2 (by norm_num : (0 : ℝ) < 2))
  rw [hprod_eq, integral_prod _ hint_prod]
  have houter_eq : ∫ x : ℝ, (∫ y : ℝ, paretoIntegrand 2 2 ![x, y] ∂unitUniform) ∂unitUniform =
      ∫ x in (0 : ℝ)..1, innerVal x := by
    rw [unitUniform, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with x hx
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    exact inner_integral_k2 hx.1
  rw [houter_eq]
  have hint_inner : IntervalIntegrable innerVal volume 0 1 := by
    have hint_fub : Integrable (fun x : ℝ => ∫ y : ℝ, paretoIntegrand 2 2 ![x, y] ∂unitUniform) unitUniform :=
      hint_prod.integral_prod_left
    have hint_iv : IntervalIntegrable (fun x : ℝ => ∫ y : ℝ, paretoIntegrand 2 2 ![x, y] ∂unitUniform) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mpr hint_fub
    refine hint_iv.congr ?_
    intro x hx
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    exact inner_integral_k2 hx.1
  have hftc : ∀ δ ∈ Ioo (0 : ℝ) 1, ∫ x in δ..1, innerVal x = outerAnti 1 - outerAnti δ := by
    intro δ hδ
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hasDerivAt_outerAnti (by rw [Set.uIcc_of_le hδ.2.le] at hx; linarith [hδ.1, hx.1])) ?_
    exact hint_inner.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨hδ.1.le, hδ.2.le⟩) Set.right_mem_uIcc)
  have htend_rhs : Tendsto (fun δ : ℝ => outerAnti 1 - outerAnti δ)
      (nhdsWithin 0 (Ioi 0)) (nhds (outerAnti 1 - (-73 / 432))) :=
    tendsto_const_nhds.sub tendsto_outerAnti_zero
  have htend_lhs : Tendsto (fun δ : ℝ => ∫ x in δ..1, innerVal x)
      (nhdsWithin 0 (Ioi 0)) (nhds (∫ x in (0 : ℝ)..1, innerVal x)) := by
    have hcont : ContinuousOn (fun δ : ℝ => ∫ x in (0 : ℝ)..δ, innerVal x) (Set.Icc 0 1) := by
      have h := intervalIntegral.continuousOn_primitive_interval' hint_inner Set.left_mem_uIcc
      rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h
    have h0 : Tendsto (fun δ : ℝ => ∫ x in (0 : ℝ)..δ, innerVal x)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hc0 := hcont 0 ⟨le_rfl, zero_le_one⟩
      have hsub : nhdsWithin (0 : ℝ) (Ioo 0 1) ≤ nhdsWithin 0 (Icc 0 1) :=
        nhdsWithin_mono 0 Ioo_subset_Icc_self
      have heq_nhds : nhdsWithin (0 : ℝ) (Ioo 0 1) = nhdsWithin 0 (Ioi 0) :=
        nhdsWithin_Ioo_eq_nhdsGT zero_lt_one
      rw [← heq_nhds]
      simpa using hc0.tendsto.mono_left hsub
    have hsub := tendsto_const_nhds (x := ∫ x in (0 : ℝ)..1, innerVal x) |>.sub h0
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint_inner.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨hδ.1.le, hδ.2.le⟩)))
      (hint_inner.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨hδ.1.le, hδ.2.le⟩) Set.right_mem_uIcc))
    linarith
  have heq_lim : ∫ x in (0 : ℝ)..1, innerVal x = outerAnti 1 - (-73 / 432) := by
    have htend_lhs' : Tendsto (fun δ : ℝ => outerAnti 1 - outerAnti δ)
        (nhdsWithin 0 (Ioi 0)) (nhds (∫ x in (0 : ℝ)..1, innerVal x)) := by
      refine htend_lhs.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
      exact hftc δ hδ
    exact tendsto_nhds_unique htend_lhs' htend_rhs
  rw [heq_lim]
  dsimp [outerAnti]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    ring
  norm_num
  rw [hlog4]
  ring

end OMA.S_mo_253840_c2_Proof

theorem OMA.solution : type_of% @OMA.S_mo_253840_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_253840_c2_Proof.conjunct1
  · exact OMA.S_mo_253840_c2_Proof.conjunct2
  · intro alpha hα
    exact ⟨OMA.S_mo_253840_c2_Proof.tendsto_zero_of_lt_two hα,
      OMA.S_mo_253840_c2_Proof.tendsto_one_of_ge_two⟩
  · exact ⟨OMA.S_mo_253840_c2_Proof.closed_form_k1,
      OMA.S_mo_253840_c2_Proof.closed_form_k2⟩
