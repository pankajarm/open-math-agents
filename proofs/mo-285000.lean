import OMAStatements.S_mo_285000
import Mathlib

namespace OMA_H_O
open OMA.S_mo_285000 MeasureTheory Filter Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

lemma key {a k x u : ℝ} (ha : 0 < a) (hk : 0 < k) (hx : 0 ≤ x) (hu : 0 < u) (hu1 : u ≤ 1) :
    x < a * (-Real.log u) ^ k⁻¹ ↔ u < survival a k x := by
  have hL : 0 ≤ -Real.log u := by
    have := Real.log_nonpos hu.le hu1
    linarith
  unfold survival
  rw [← div_lt_iff₀' ha, Real.lt_rpow_inv_iff_of_pos (by positivity) hL hk,
    ← Real.log_lt_iff_lt_exp hu]
  constructor <;> intro h <;> linarith

lemma surv_mem {a k x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    0 ≤ survival a k x ∧ survival a k x ≤ 1 := by
  unfold survival
  refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
  have : 0 ≤ (x / a) ^ k := by positivity
  linarith

lemma joint (μ : Measure Ω) {a k : ℝ} (ha : 0 < a) (hk : 0 < k) {U : ℕ → Ω → ℝ}
    (hU : UniformInputs μ U) (s : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    μ.real {ω | ∀ i ∈ s, x i < marks a k U i ω} = ∏ i ∈ s, survival a k (x i) := by
  rw [← hU.2.2 s (fun i => survival a k (x i)) (fun i hi => surv_mem ha (hx i hi))]
  congr 1
  ext ω
  exact forall₂_congr fun i hi => key ha hk (hx i hi) (hU.2.1 i ω).1 (hU.2.1 i ω).2

lemma marks_weibull (μ : Measure Ω) {a k : ℝ} (ha : 0 < a) (hk : 0 < k) {U : ℕ → Ω → ℝ}
    (hU : UniformInputs μ U) (i : ℕ) : Weibull μ a k (marks a k U i) := by
  refine ⟨?_, fun x hx => ?_⟩
  · have := hU.1 i
    unfold marks
    fun_prop
  · have := joint μ ha hk hU {i} (fun _ => x) (fun _ _ => hx)
    simpa using this

lemma driver_eq (Y : ℕ → Ω → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (fun ω => driver Y (t + 1) ω - driver Y t ω) = Y ⌊t⌋₊ := by
  ext ω
  unfold driver
  rw [Nat.floor_add_one ht, Finset.sum_range_succ]
  ring

lemma comono (μ : Measure Ω) {a k : ℝ} (ha : 0 < a) (hk : 0 < k) {U : ℕ → Ω → ℝ}
    (hU : UniformInputs μ U) :
    ∃ V : ℕ → Ω → ℝ, (∀ i, Weibull μ a k (V i)) ∧
        μ.real {ω | a < marks a k U 0 ω ∧ a < marks a k U 1 ω} ≠
          μ.real {ω | a < V 0 ω ∧ a < V 1 ω} := by
  refine ⟨fun _ => marks a k U 0, fun _ => marks_weibull μ ha hk hU 0, ?_⟩
  have h1 := joint μ ha hk hU {0, 1} (fun _ => a) (fun _ _ => ha.le)
  have h2 := (marks_weibull μ ha hk hU 0).2 a ha.le
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at h1
  simp only [and_self]
  rw [h1, h2, Finset.prod_pair (by norm_num)]
  have h3 : survival a k a = Real.exp (-1) := by
    unfold survival
    rw [div_self ha.ne', Real.one_rpow]
  rw [h3]
  have h4 := Real.exp_pos (-1)
  have h5 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  nlinarith

noncomputable def st (G : ℝ → ℝ → ℝ) (x₀ : ℝ) (φ : ℕ → ℝ → ℝ → ℝ) (Y : ℕ → Ω → ℝ) :
    ℕ → Ω → ℝ
  | 0, _ => x₀
  | n + 1, ω => φ n (st G x₀ φ Y n ω) (n + 1) +
      G (n + 1) (φ n (st G x₀ φ Y n ω) (n + 1)) * Y n ω

lemma st_meas {F G : ℝ → ℝ → ℝ} {x₀ : ℝ} {φ : ℕ → ℝ → ℝ → ℝ} {Y : ℕ → Ω → ℝ}
    (hφ : SolvesDrift F φ) (hG : ∀ t, Measurable (G t)) (hY : ∀ n, Measurable (Y n)) (n : ℕ) :
    Measurable (st G x₀ φ Y n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h1 := (hφ.1 n (n + 1)).comp ih
    exact h1.add (((hG (n + 1)).comp h1).mul (hY n))

lemma jump {F G : ℝ → ℝ → ℝ} {x₀ : ℝ} {φ : ℕ → ℝ → ℝ → ℝ} {Y : ℕ → Ω → ℝ}
    (hφ : SolvesDrift F φ) (hG : ∀ t, Measurable (G t)) (hY : ∀ n, Measurable (Y n)) :
    ∃ X, JumpSolution F G x₀ Y X := by
  refine ⟨fun n t ω => φ n (st G x₀ φ Y n ω) t, fun n t => ?_, fun ω => ?_, fun n ω => ?_⟩
  · exact (hφ.1 n t).comp (st_meas hφ hG hY n)
  · have := (hφ.2 0 x₀).1
    simpa [st] using this
  · refine ⟨(hφ.2 n _).2.1, (hφ.2 n _).2.2, ?_⟩
    have := (hφ.2 (n + 1) (st G x₀ φ Y (n + 1) ω)).1
    push_cast at this
    exact this

lemma cdf (μ : Measure Ω) [IsProbabilityMeasure μ] {a k : ℝ} {Y : Ω → ℝ}
    (h : Weibull μ a k Y) {x : ℝ} (hx : 0 ≤ x) :
    μ.real {ω | Y ω ≤ x} = 1 - survival a k x := by
  have h1 : MeasurableSet {ω | x < Y ω} := measurableSet_lt measurable_const h.1
  rw [← h.2 x hx, ← probReal_compl_eq_one_sub h1]
  congr 1
  ext ω
  simp

lemma ae_pos (μ : Measure Ω) [IsProbabilityMeasure μ] {a k : ℝ} (hk : 0 < k) {Y : Ω → ℝ}
    (h : Weibull μ a k Y) : ∀ᵐ ω ∂μ, 0 < Y ω := by
  have h1 := cdf μ h le_rfl
  have h2 : survival a k 0 = 1 := by simp [survival, Real.zero_rpow hk.ne']
  rw [h2, sub_self, measureReal_eq_zero_iff] at h1
  rw [ae_iff]
  simpa using h1

lemma pred_int (μ : Measure Ω) {ℱ : ℝ → MeasurableSpace Ω} {W : ℝ → Ω → ℝ}
    (hle : ∀ s, ℱ s ≤ mΩ) (hW : ∀ t, Integrable (W t) μ)
    (hm : ∀ (s t : ℝ), s < t → ∀ A : Set Ω, MeasurableSet[ℱ s] A →
        (∫ ω in A, W t ω - W s ω ∂μ) = 0) {S : Ω → ℝ} (hS : PredictableSum ℱ W S) :
    Integrable S μ ∧ ∫ ω, S ω ∂μ = 0 := by
  obtain ⟨n, s, t, c, A, h1, h2⟩ := hS
  have hi : ∀ i, Integrable (fun ω => c i * (A i).indicator
      (fun x => W (t i) x - W (s i) x) ω) μ := fun i =>
    (((hW (t i)).sub (hW (s i))).indicator (hle _ _ (h1 i).2)).const_mul _
  have h3 : S = fun ω => ∑ i, c i * (A i).indicator (fun x => W (t i) x - W (s i) x) ω :=
    funext h2
  rw [h3]
  refine ⟨integrable_finset_sum _ fun i _ => hi i, ?_⟩
  rw [integral_finset_sum _ fun i _ => hi i]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul, integral_indicator (hle _ _ (h1 i).2), hm _ _ (h1 i).1 _ (h1 i).2,
    mul_zero]

lemma no_limit (μ : Measure Ω) [IsProbabilityMeasure μ] {a k : ℝ} (hk : 0 < k)
    {ℱ : ℝ → MeasurableSpace Ω} {W : ℝ → Ω → ℝ}
    (hle : ∀ s, ℱ s ≤ mΩ) (hW : ∀ t, Integrable (W t) μ)
    (hm : ∀ (s t : ℝ), s < t → ∀ A : Set Ω, MeasurableSet[ℱ s] A →
        (∫ ω in A, W t ω - W s ω ∂μ) = 0) {Y : Ω → ℝ} (hY : Weibull μ a k Y) :
    ¬ IntegralLimit μ ℱ W Y := by
  rintro ⟨hi, S, hS, hl⟩
  have hpos := ae_pos μ hk hY
  have h1 : ∫ ω, Y ω ∂μ ≤ 0 := by
    refine ge_of_tendsto' hl fun n => ?_
    obtain ⟨h2, h3⟩ := pred_int μ hle hW hm (hS n)
    calc ∫ ω, Y ω ∂μ = ∫ ω, (Y ω - S n ω) ∂μ := by rw [integral_sub hi h2, h3, sub_zero]
      _ ≤ _ := integral_mono (hi.sub h2) (hi.sub h2).norm fun ω => Real.le_norm_self _
  have h0 : 0 ≤ᵐ[μ] Y := hpos.mono fun ω h => h.le
  have h4 : ∫ ω, Y ω ∂μ = 0 := le_antisymm h1 (integral_nonneg_of_ae h0)
  rw [integral_eq_zero_iff_of_nonneg_ae h0 hi] at h4
  have h5 : ∀ᵐ ω ∂μ, False := by
    filter_upwards [hpos, h4] with ω h6 h7
    simp only [Pi.zero_apply] at h7
    linarith
  obtain ⟨_, h⟩ := h5.exists
  exact h

lemma no_sum (μ : Measure Ω) [IsProbabilityMeasure μ] {a k : ℝ} (ha : 0 < a) (hk : 0 < k)
    {Y Z : Ω → ℝ} (hY : Weibull μ a k Y) (hZ : Weibull μ a k Z)
    (hind : ∀ x : ℝ, 0 ≤ x →
        μ.real {ω | Y ω ≤ x ∧ Z ω ≤ x} = μ.real {ω | Y ω ≤ x} * μ.real {ω | Z ω ≤ x})
    {b : ℝ} (hb : 0 < b) : ¬ Weibull μ b k (fun ω => Y ω + Z ω) := by
  intro h
  have h1 : ∀ x : ℝ, 0 ≤ x → 1 - survival b k x ≤ (1 - survival a k x) ^ 2 := by
    intro x hx
    rw [sq]
    nth_rewrite 1 [← cdf μ hY hx]
    rw [← cdf μ hZ hx, ← hind x hx, ← cdf μ h hx]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_pos μ hk hY, ae_pos μ hk hZ] with ω h2 h3 h4
    have h4' : Y ω + Z ω ≤ x := h4
    exact ⟨by linarith, by linarith⟩
  obtain ⟨α, hα⟩ : ∃ α, α = (a ^ k)⁻¹ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = (b ^ k)⁻¹ := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; positivity
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have h2 : ∀ u : ℝ, 0 < u → 1 - Real.exp (-(u * β)) ≤ (1 - Real.exp (-(u * α))) ^ 2 := by
    intro u hu
    have h3 := h1 (u ^ k⁻¹) (by positivity)
    unfold survival at h3
    rw [Real.div_rpow (by positivity) hb.le, Real.div_rpow (by positivity) ha.le,
      Real.rpow_inv_rpow hu.le hk.ne', div_eq_mul_inv, div_eq_mul_inv, ← hα, ← hβ] at h3
    exact h3
  obtain ⟨u, hu0, hu1, hu2⟩ : ∃ u : ℝ, 0 < u ∧ u * β ≤ 1 ∧ α ^ 2 * u ≤ β / 4 := by
    refine ⟨min (1 / β) (β / 4 / α ^ 2), by positivity, ?_, ?_⟩
    · rw [← le_div_iff₀ hβ0]; exact min_le_left _ _
    · rw [← le_div_iff₀' (by positivity)]; exact min_le_right _ _
  have h3 := h2 u hu0
  have hp : 0 < u * β := by positivity
  have h4 : u * β / 2 ≤ 1 - Real.exp (-(u * β)) := by
    have h5 := Real.add_one_le_exp (u * β)
    have h6 : Real.exp (-(u * β)) * Real.exp (u * β) = 1 := by
      rw [← Real.exp_add]; simp
    have h7 := Real.exp_pos (-(u * β))
    nlinarith
  have h5 : (1 - Real.exp (-(u * α))) ^ 2 ≤ (u * α) ^ 2 := by
    have h6 := Real.add_one_le_exp (-(u * α))
    have h7 : Real.exp (-(u * α)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 < u * α := by positivity
      linarith)
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h6 : (u * α) ^ 2 ≤ u * (β / 4) := by
    have := mul_le_mul_of_nonneg_left hu2 hu0.le
    calc (u * α) ^ 2 = u * (α ^ 2 * u) := by ring
      _ ≤ _ := this
  linarith

lemma euler_bound (μ : Measure Ω) [IsProbabilityMeasure μ] {a k : ℝ} (hk : 0 < k)
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Weibull μ a k (Y i)) {M δ : ℝ} (hδ : 0 < δ)
    {n : ℕ} (hn : 0 < n) (hM : 2 * M ≤ δ * Real.sqrt n) :
    μ.real {ω | euler Y n ω ≤ M} ≤ 2 * (1 - survival a k δ) := by
  classical
  let f : ℕ → Ω → ℝ := fun i => {ω | Y i ω ≤ δ}.indicator (fun _ => (1 : ℝ))
  have hms : ∀ i, MeasurableSet {ω | Y i ω ≤ δ} := fun i =>
    measurableSet_le (hY i).1 measurable_const
  have hf0 : ∀ i ω, 0 ≤ f i ω := fun i ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hfi : ∀ i, Integrable (f i) μ := fun i => (integrable_const 1).indicator (hms i)
  have hfe : ∀ i, ∫ ω, f i ω ∂μ = 1 - survival a k δ := fun i => by
    rw [← cdf μ (hY i) hδ.le]
    exact integral_indicator_one (hms i)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hE : ∫ ω, ∑ i ∈ Finset.range n, f i ω ∂μ = n * (1 - survival a k δ) := by
    rw [integral_finset_sum _ fun i _ => hfi i]
    simp only [hfe, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (f := fun ω => ∑ i ∈ Finset.range n, f i ω)
    (Eventually.of_forall fun ω => Finset.sum_nonneg fun i _ => hf0 i ω)
    (integrable_finset_sum _ fun i _ => hfi i) ((n : ℝ) / 2)
  rw [hE] at hmk
  have hsub : μ.real {ω | euler Y n ω ≤ M} ≤
      μ.real {ω | (n : ℝ) / 2 ≤ ∑ i ∈ Finset.range n, f i ω} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_all_iff.mpr fun i => ae_pos μ hk (hY i)] with ω hp he
    have he' : euler Y n ω ≤ M := he
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
    unfold euler at he'
    rw [div_le_iff₀ hs] at he'
    have h1 : ∀ i ∈ Finset.range n, δ * (1 - f i ω) ≤ Y i ω := by
      intro i _
      by_cases h : Y i ω ≤ δ
      · have : f i ω = 1 := Set.indicator_of_mem (s := {ω | Y i ω ≤ δ}) h _
        rw [this]
        have := hp i
        linarith
      · have : f i ω = 0 := Set.indicator_of_notMem (s := {ω | Y i ω ≤ δ}) h _
        rw [this]
        linarith
    have h2 := Finset.sum_le_sum h1
    rw [← Finset.mul_sum, Finset.sum_sub_distrib] at h2
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h2
    have h3 : 2 * M * Real.sqrt n ≤ δ * n := by
      calc 2 * M * Real.sqrt n ≤ δ * Real.sqrt n * Real.sqrt n :=
            mul_le_mul_of_nonneg_right hM hs.le
        _ = δ * n := by rw [mul_assoc, Real.mul_self_sqrt hn'.le]
    have h4 : δ * (n / 2) ≤ δ * ∑ i ∈ Finset.range n, f i ω := by linarith
    exact le_of_mul_le_mul_left h4 hδ
  refine hsub.trans ?_
  have h5 : (n : ℝ) * (μ.real {ω | (n : ℝ) / 2 ≤ ∑ i ∈ Finset.range n, f i ω}) ≤
      n * (2 * (1 - survival a k δ)) := by linarith
  exact le_of_mul_le_mul_left h5 hn'

lemma euler_lim (μ : Measure Ω) [IsProbabilityMeasure μ] {a k : ℝ} (ha : 0 < a) (hk : 0 < k)
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Weibull μ a k (Y i)) (M : ℝ) :
    Tendsto (fun n => μ.real {ω | euler Y n ω ≤ M}) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  have hδ : 0 < a * (ε / 4) ^ k⁻¹ := by positivity
  have hs : 1 - survival a k (a * (ε / 4) ^ k⁻¹) ≤ ε / 4 := by
    unfold survival
    rw [mul_div_cancel_left₀ _ ha.ne', Real.rpow_inv_rpow (by positivity) hk.ne']
    have := Real.add_one_le_exp (-(ε / 4))
    linarith
  have ht : Tendsto (fun n : ℕ => (a * (ε / 4) ^ k⁻¹) * Real.sqrt n) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_ge_atTop (2 * M))
  refine ⟨N, fun n hn => ?_⟩
  have := euler_bound μ hk hY hδ (Nat.zero_lt_of_lt hn) (hN n hn.le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

end OMA_H_O

open OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_285000.main := by
  intro Ω mΩ μ _ a k ha hk
  refine ⟨fun U hU => ⟨marks_weibull μ ha hk hU, joint μ ha hk hU, fun t ht => ?_,
    comono μ ha hk hU, fun F G x₀ φ hφ hG =>
      jump hφ hG fun n => (marks_weibull μ ha hk hU n).1⟩,
    fun ℱ W _ hle hW hm Y hY => no_limit μ hk hle hW hm hY,
    fun Y Z hY hZ hi b hb => no_sum μ ha hk hY hZ hi hb,
    fun Y hY M _ => euler_lim μ ha hk hY M⟩
  rw [driver_eq _ ht]
  exact marks_weibull μ ha hk hU _
