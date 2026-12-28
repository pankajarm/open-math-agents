import OMAStatements.S_mo_243567_c2
import Mathlib.Tactic

namespace WH243

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

lemma g4 (v : ℝ≥0) : ∫ y, y ^ 4 ∂(gaussianReal 0 v) =
    (v : ℝ) ^ 2 * ∫ y, y ^ 4 ∂(gaussianReal 0 1) := by
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt v)
  have h3 : Measure.map (fun x => Real.sqrt v * x) (gaussianReal 0 1) = gaussianReal 0 v := by
    rw [h, mul_zero]
    congr 1
    ext
    simp
  clear h
  have h := h3
  rw [← h, integral_map (by fun_prop) (by fun_prop)]
  rw [← integral_const_mul]
  congr 1
  ext y
  rw [mul_pow]
  have : Real.sqrt v ^ 4 = (v : ℝ) ^ 2 := by
    have : Real.sqrt v ^ 4 = (Real.sqrt v ^ 2) ^ 2 := by ring
    rw [this, Real.sq_sqrt (NNReal.coe_nonneg v)]
  rw [this]

lemma g2 (v : ℝ≥0) : ∫ y, y ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
  have h := variance_of_integral_eq_zero (μ := gaussianReal 0 v) (X := fun x : ℝ => x)
    (by fun_prop) (by simp)
  rw [← h]
  exact variance_fun_id_gaussianReal

lemma cross {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f g : Ω → ℝ) (K : ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (hf2 : Integrable (fun x => f x ^ 2) μ) (hg2 : Integrable (fun x => g x ^ 2) μ)
    (hf4 : Integrable (fun x => f x ^ 4) μ) (hg4 : Integrable (fun x => g x ^ 4) μ)
    (ef : ∫ x, f x ^ 4 ∂μ = K * (∫ x, f x ^ 2 ∂μ) ^ 2)
    (eg : ∫ x, g x ^ 4 ∂μ = K * (∫ x, g x ^ 2 ∂μ) ^ 2) :
    Integrable (fun x => f x ^ 2 * g x ^ 2) μ ∧
      ∫ x, f x ^ 2 * g x ^ 2 ∂μ ≤ K * ((∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ) := by
  have hint : Integrable (fun x => f x ^ 2 * g x ^ 2) μ := by
    refine Integrable.mono' (hf4.add hg4) (by fun_prop) (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (f x ^ 2 - g x ^ 2)]
  refine ⟨hint, ?_⟩
  set a := ∫ x, f x ^ 2 ∂μ with ha
  set b := ∫ x, g x ^ 2 ∂μ with hb
  have ha0 : 0 ≤ a := integral_nonneg fun x => by positivity
  have hb0 : 0 ≤ b := integral_nonneg fun x => by positivity
  have zero_case : ∀ (u w : Ω → ℝ), Integrable (fun x => u x ^ 2) μ → ∫ x, u x ^ 2 ∂μ = 0 →
      ∫ x, u x ^ 2 * w x ^ 2 ∂μ = 0 := by
    intro u w hu h0
    have := (integral_eq_zero_iff_of_nonneg (fun x => by positivity) hu).1 h0
    have h2 : (fun x => u x ^ 2 * w x ^ 2) =ᵐ[μ] 0 := by
      filter_upwards [this] with x hx
      simp only [Pi.zero_apply] at hx ⊢
      rw [hx, zero_mul]
    rw [integral_congr_ae h2]
    simp
  rcases ha0.eq_or_lt with h | hapos
  · rw [zero_case f g hf2 (by rw [← ha, ← h]), ← h]
    simp
  rcases hb0.eq_or_lt with h | hbpos
  · have := zero_case g f hg2 (by rw [← hb, ← h])
    have e : (fun x => f x ^ 2 * g x ^ 2) = fun x => g x ^ 2 * f x ^ 2 := by
      ext x
      ring
    rw [e, this, ← h]
    simp
  have key : ∫ x, f x ^ 2 * g x ^ 2 ∂μ ≤
      ∫ x, (b / a / 2) * f x ^ 4 + (a / b / 2) * g x ^ 4 ∂μ := by
    refine integral_mono hint ((hf4.const_mul _).add (hg4.const_mul _)) fun x => ?_
    have h1 : 0 ≤ (b * f x ^ 2 - a * g x ^ 2) ^ 2 / (2 * a * b) := by positivity
    have h2 : (b / a / 2) * f x ^ 4 + (a / b / 2) * g x ^ 4 - f x ^ 2 * g x ^ 2 =
        (b * f x ^ 2 - a * g x ^ 2) ^ 2 / (2 * a * b) := by
      field_simp
      ring
    show f x ^ 2 * g x ^ 2 ≤ (b / a / 2) * f x ^ 4 + (a / b / 2) * g x ^ 4
    linarith
  rw [integral_add (hf4.const_mul _) (hg4.const_mul _), integral_const_mul, integral_const_mul,
    ef, eg] at key
  have : b / a / 2 * (K * a ^ 2) + a / b / 2 * (K * b ^ 2) = K * (a * b) := by
    field_simp
    ring
  linarith

lemma secondMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ) (K : ℝ)
    (hX : ∀ k, Measurable (X k))
    (h2 : ∀ k, Integrable (fun x => X k x ^ 2) μ) (h4 : ∀ k, Integrable (fun x => X k x ^ 4) μ)
    (e4 : ∀ k, ∫ x, X k x ^ 4 ∂μ = K * (∫ x, X k x ^ 2 ∂μ) ^ 2) (n : ℕ) :
    Integrable (fun x => (∑ k ∈ Finset.range n, X k x ^ 2) ^ 2) μ ∧
      ∫ x, (∑ k ∈ Finset.range n, X k x ^ 2) ^ 2 ∂μ ≤
        K * (∑ k ∈ Finset.range n, ∫ x, X k x ^ 2 ∂μ) ^ 2 := by
  have e : (fun x => (∑ k ∈ Finset.range n, X k x ^ 2) ^ 2) = fun x =>
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, X j x ^ 2 * X k x ^ 2 := by
    ext x
    rw [sq, Finset.sum_mul_sum]
  have hc := fun j k => cross μ (X j) (X k) K (hX j) (hX k) (h2 j) (h2 k) (h4 j) (h4 k)
    (e4 j) (e4 k)
  have hi : ∀ j ∈ Finset.range n, Integrable
      (fun x => ∑ k ∈ Finset.range n, X j x ^ 2 * X k x ^ 2) μ :=
    fun j _ => integrable_finsetSum _ fun k _ => (hc j k).1
  rw [e]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi, sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => (hc j k).1, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => (hc j k).2

lemma pz {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Ω → ℝ) (K m : ℝ) (hK : 0 < K) (hm : 0 < m) (hS : Measurable S) (hS0 : ∀ x, 0 ≤ S x)
    (h1 : Integrable S μ) (h2 : Integrable (fun x => S x ^ 2) μ)
    (e1 : ∫ x, S x ∂μ = m) (e2 : ∫ x, S x ^ 2 ∂μ ≤ K * m ^ 2) :
    ENNReal.ofReal (1 / (4 * K)) ≤ μ {x | m / 2 ≤ S x} := by
  set E : Set Ω := {x | m / 2 ≤ S x} with hE
  have hEm : MeasurableSet E := measurableSet_le measurable_const hS
  have hind : Integrable (E.indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hEm
  have hpt : ∀ x, S x ≤ m / 2 + (1 / (4 * K * m)) * S x ^ 2 +
      (K * m) * E.indicator (fun _ => (1 : ℝ)) x := by
    intro x
    have hpos : 0 ≤ (1 / (4 * K * m)) * S x ^ 2 := by positivity
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      have h3 : (1 / (4 * K * m)) * S x ^ 2 + K * m * 1 - S x =
          (S x - 2 * K * m) ^ 2 / (4 * K * m) := by
        field_simp
        ring
      have h4 : 0 ≤ (S x - 2 * K * m) ^ 2 / (4 * K * m) := by positivity
      linarith
    · rw [Set.indicator_of_notMem hx]
      have : S x < m / 2 := not_le.1 hx
      linarith
  have hI : ∫ x, S x ∂μ ≤ ∫ x, (m / 2 + (1 / (4 * K * m)) * S x ^ 2 +
      (K * m) * E.indicator (fun _ => (1 : ℝ)) x) ∂μ :=
    integral_mono h1 (((integrable_const (m / 2)).add (h2.const_mul _)).add
      (hind.const_mul _)) hpt
  rw [integral_add (f := fun x => m / 2 + (1 / (4 * K * m)) * S x ^ 2)
      (g := fun x => (K * m) * E.indicator (fun _ => (1 : ℝ)) x)
      ((integrable_const (m / 2)).add (h2.const_mul _)) (hind.const_mul _),
    integral_add (f := fun _ => m / 2) (g := fun x => (1 / (4 * K * m)) * S x ^ 2)
      (integrable_const (m / 2)) (h2.const_mul _), integral_const_mul,
    integral_const_mul, integral_indicator_const (1 : ℝ) hEm, e1] at hI
  simp only [integral_const, probReal_univ, one_smul, smul_eq_mul, mul_one] at hI
  have h5 : (1 / (4 * K * m)) * ∫ x, S x ^ 2 ∂μ ≤ (1 / (4 * K * m)) * (K * m ^ 2) :=
    mul_le_mul_of_nonneg_left e2 (by positivity)
  have h6 : (1 / (4 * K * m)) * (K * m ^ 2) = m / 4 := by
    field_simp
  have h7 : m / 4 ≤ K * m * μ.real E := by linarith
  have h8 : 1 / (4 * K) ≤ μ.real E := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
  exact h8

lemma reverse {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hX : ∀ k, Measurable (X k))
    (h2 : ∀ k, Integrable (fun x => X k x ^ 2) μ) (h4 : ∀ k, Integrable (fun x => X k x ^ 4) μ)
    (e4 : ∀ k, ∫ x, X k x ^ 4 ∂μ = K * (∫ x, X k x ^ 2 ∂μ) ^ 2)
    (hae : ∀ᵐ x ∂μ, Summable fun k => X k x ^ 2) :
    Summable fun k => ∫ x, X k x ^ 2 ∂μ := by
  by_contra hns
  have ha0 : ∀ k, 0 ≤ ∫ x, X k x ^ 2 ∂μ := fun k => integral_nonneg fun x => by positivity
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg ha0] at hns
  set S : ℕ → Ω → ℝ := fun n x => ∑ k ∈ Finset.range n, X k x ^ 2 with hSdef
  have hSm : ∀ n, Measurable (S n) := fun n =>
    Finset.measurable_fun_sum _ fun k _ => (hX k).pow_const 2
  have hS0 : ∀ n x, 0 ≤ S n x := fun n x => Finset.sum_nonneg fun k _ => by positivity
  have hS1 : ∀ n, Integrable (S n) μ := fun n => integrable_finsetSum _ fun k _ => h2 k
  have hSe : ∀ n, ∫ x, S n x ∂μ = ∑ k ∈ Finset.range n, ∫ x, X k x ^ 2 ∂μ := fun n =>
    integral_finsetSum _ fun k _ => h2 k
  have hK1 : (0 : ℝ) < K + 1 := by linarith
  set c : ℝ≥0∞ := ENNReal.ofReal (1 / (4 * (K + 1))) with hc
  have hc0 : 0 < c := ENNReal.ofReal_pos.2 (by positivity)
  have hpz : ∀ n, 0 < ∑ k ∈ Finset.range n, ∫ x, X k x ^ 2 ∂μ →
      c ≤ μ {x | (∑ k ∈ Finset.range n, ∫ x, X k x ^ 2 ∂μ) / 2 ≤ S n x} := by
    intro n hn
    have hsm := secondMoment μ X K hX h2 h4 e4 n
    refine pz μ (S n) (K + 1) _ hK1 hn (hSm n) (hS0 n) (hS1 n) hsm.1 (hSe n) ?_
    refine hsm.2.trans ?_
    nlinarith [sq_nonneg (∑ k ∈ Finset.range n, ∫ x, X k x ^ 2 ∂μ)]
  set B : ℕ → Set Ω := fun M => {x | ∀ n, S n x ≤ M} with hB
  have hBm : ∀ M, MeasurableSet (B M) := by
    intro M
    have : B M = ⋂ n, {x | S n x ≤ M} := by
      ext x
      simp [hB]
    rw [this]
    exact MeasurableSet.iInter fun n => measurableSet_le (hSm n) measurable_const
  have hBmono : Monotone B := by
    intro M N hMN x hx n
    exact (hx n).trans (by exact_mod_cast hMN)
  have hU : μ (⋃ M, B M) = 1 := by
    rw [← prob_compl_eq_zero_iff (MeasurableSet.iUnion hBm)]
    refine measure_mono_null ?_ (ae_iff.1 hae)
    intro x hx
    simp only [Set.mem_ofPred_eq]
    intro hsum
    apply hx
    refine Set.mem_iUnion.2 ⟨⌈∑' k, X k x ^ 2⌉₊, fun n => ?_⟩
    exact (hsum.sum_le_tsum _ fun k _ => by positivity).trans (Nat.le_ceil _)
  have hT := tendsto_measure_iUnion_atTop (μ := μ) hBmono
  rw [hU] at hT
  have hlt : (1 : ℝ≥0∞) - c < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hc0.ne'
  obtain ⟨M, hM⟩ := (hT.eventually (lt_mem_nhds hlt)).exists
  obtain ⟨n, hn⟩ := (hns.eventually (eventually_gt_atTop (max 0 (2 * (M : ℝ))))).exists
  have hn0 : 0 < ∑ k ∈ Finset.range n, ∫ x, X k x ^ 2 ∂μ := lt_of_le_of_lt (le_max_left _ _) hn
  have hnM : 2 * (M : ℝ) < ∑ k ∈ Finset.range n, ∫ x, X k x ^ 2 ∂μ :=
    lt_of_le_of_lt (le_max_right _ _) hn
  have hcE := hpz n hn0
  set E : Set Ω := {x | (∑ k ∈ Finset.range n, ∫ x, X k x ^ 2 ∂μ) / 2 ≤ S n x} with hE
  have hdisj : Disjoint E (B M) := by
    rw [Set.disjoint_left]
    intro x hxE hxB
    have h1 : (∑ k ∈ Finset.range n, ∫ x, X k x ^ 2 ∂μ) / 2 ≤ S n x := hxE
    have h3 : S n x ≤ M := hxB n
    linarith
  have hun : μ E + μ (B M) ≤ 1 := by
    rw [← measure_union hdisj (hBm M)]
    exact prob_le_one
  have hc1 : c ≤ 1 := hcE.trans prob_le_one
  have h9 : (1 : ℝ≥0∞) < μ E + μ (B M) := by
    calc (1 : ℝ≥0∞) = c + (1 - c) := (add_tsub_cancel_of_le hc1).symm
      _ < μ E + μ (B M) := ENNReal.add_lt_add_of_le_of_lt
          (ne_top_of_le_ne_top ENNReal.one_ne_top hc1) hcE hM
  exact absurd hun (not_le.2 h9)

lemma forward {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (hX : ∀ k, Measurable (X k))
    (h2 : ∀ k, Integrable (fun x => X k x ^ 2) μ)
    (hs : Summable fun k => ∫ x, X k x ^ 2 ∂μ) :
    ∀ᵐ x ∂μ, Summable fun k => X k x ^ 2 := by
  have hmeas : ∀ k, Measurable fun x => ENNReal.ofReal (X k x ^ 2) := fun k =>
    ((hX k).pow_const 2).ennreal_ofReal
  have h1 : ∫⁻ x, ∑' k, ENNReal.ofReal (X k x ^ 2) ∂μ ≠ ∞ := by
    rw [lintegral_tsum fun k => (hmeas k).aemeasurable]
    have : ∀ k, ∫⁻ x, ENNReal.ofReal (X k x ^ 2) ∂μ = ENNReal.ofReal (∫ x, X k x ^ 2 ∂μ) :=
      fun k => (ofReal_integral_eq_lintegral_ofReal (h2 k)
        (Eventually.of_forall fun x => by positivity)).symm
    simp_rw [this]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg fun x => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  have h3 := ae_lt_top (Measurable.tsum hmeas) h1
  filter_upwards [h3] with x hx
  have := ENNReal.summable_toReal hx.ne
  refine this.congr fun k => ?_
  rw [ENNReal.toReal_ofReal (by positivity)]

lemma measl2 : MeasurableSet {y : ℕ → ℝ | Memℓp y 2} := by
  have e : {y : ℕ → ℝ | Memℓp y 2} =
      {y : ℕ → ℝ | ∃ c, Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, y k ^ 2) atTop (𝓝 c)} := by
    ext y
    simp only [Set.mem_ofPred_eq]
    rw [memℓp_gen_iff (by norm_num)]
    have e2 : (fun i => ‖y i‖ ^ (2 : ℝ≥0∞).toReal) = fun i => y i ^ 2 := by
      ext i
      simp
    rw [e2]
    constructor
    · intro h
      exact ⟨_, h.hasSum.tendsto_sum_nat⟩
    · rintro ⟨c, hc⟩
      exact ((hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity) c).2 hc).summable
  rw [e]
  have hm : ∀ n : ℕ, Measurable fun y : ℕ → ℝ => ∑ k ∈ Finset.range n, y k ^ 2 := fun n =>
    Finset.measurable_fun_sum _ fun k _ => (measurable_pi_apply k).pow_const 2
  exact measurableSet_exists_tendsto hm

end WH243

theorem OMA.solution : type_of% @OMA.S_mo_243567_c2.main := by
  intro _ _ μ _ hcent Q
  have hQm : Measurable Q := Q.continuous.measurable
  rw [MeasureTheory.Measure.map_apply hQm WH243.measl2]
  set X : ℕ → OMA.S_mo_243567_c2.H → ℝ := fun k x => Q x k with hXdef
  have hX : ∀ k, Measurable (X k) := fun k => (measurable_pi_apply k).comp hQm
  set L : ℕ → (OMA.S_mo_243567_c2.H →L[ℝ] ℝ) :=
    fun k => (OMA.S_mo_243567_c2.coord k).comp Q with hL
  have hLX : ∀ k x, L k x = X k x := fun k x => rfl
  have hmem : ∀ k (p : ℕ), MeasureTheory.MemLp (X k) p μ := fun k p =>
    ProbabilityTheory.IsGaussian.memLp_dual μ (L k) p (by simp)
  have h2 : ∀ k, MeasureTheory.Integrable (fun x => X k x ^ 2) μ := by
    intro k
    have := (hmem k 2).integrable_norm_pow (by norm_num)
    simpa using this
  have h4 : ∀ k, MeasureTheory.Integrable (fun x => X k x ^ 4) μ := by
    intro k
    have := (hmem k 4).integrable_norm_pow (by norm_num)
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs]
    rw [← abs_pow, abs_of_nonneg (by positivity)]
  have hmap : ∀ k, μ.map (X k) = ProbabilityTheory.gaussianReal 0
      (ProbabilityTheory.variance (L k) μ).toNNReal := by
    intro k
    have := ProbabilityTheory.IsGaussian.map_eq_gaussianReal (μ := μ) (L k)
    rw [hcent (L k)] at this
    exact this
  have e2 : ∀ k, ∫ x, X k x ^ 2 ∂μ = ((ProbabilityTheory.variance (L k) μ).toNNReal : ℝ) := by
    intro k
    rw [← WH243.g2, ← hmap k, MeasureTheory.integral_map (hX k).aemeasurable (by fun_prop)]
  have e4 : ∀ k, ∫ x, X k x ^ 4 ∂μ = (∫ y, y ^ 4 ∂(ProbabilityTheory.gaussianReal 0 1)) *
      (∫ x, X k x ^ 2 ∂μ) ^ 2 := by
    intro k
    rw [e2 k, mul_comm, ← WH243.g4, ← hmap k,
      MeasureTheory.integral_map (hX k).aemeasurable (by fun_prop)]
  have hcov : (fun k : ℕ => OMA.S_mo_243567_c2.imageCov μ Q (OMA.S_mo_243567_c2.coord k)
      (OMA.S_mo_243567_c2.coord k)) = fun k => ∫ x, X k x ^ 2 ∂μ := by
    ext k
    unfold OMA.S_mo_243567_c2.imageCov
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show X k x * X k x = X k x ^ 2
    ring
  rw [hcov]
  have hpre : Q ⁻¹' {y : ℕ → ℝ | Memℓp y 2} = {x | Summable fun k => X k x ^ 2} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [memℓp_gen_iff (by norm_num)]
    have e3 : (fun i => ‖Q x i‖ ^ (2 : ENNReal).toReal) = fun i => X i x ^ 2 := by
      ext i
      simp [hXdef]
    rw [e3]
  have hTm : MeasurableSet {x | Summable fun k => X k x ^ 2} := by
    rw [← hpre]
    exact hQm WH243.measl2
  rw [hpre, ← MeasureTheory.prob_compl_eq_zero_iff hTm]
  have hiff : μ {x | Summable fun k => X k x ^ 2}ᶜ = 0 ↔
      ∀ᵐ x ∂μ, Summable fun k => X k x ^ 2 := by
    rw [MeasureTheory.ae_iff]
    rfl
  rw [hiff]
  constructor
  · intro hae
    exact WH243.reverse μ X _ (MeasureTheory.integral_nonneg fun y => by positivity) hX h2 h4 e4 hae
  · intro hs
    exact WH243.forward μ X hX h2 hs
