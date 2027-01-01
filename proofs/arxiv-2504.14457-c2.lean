import OMAStatements.S_arxiv_2504_14457_c2
import Mathlib

namespace Lyap2504
open MeasureTheory Filter OMA.S_arxiv_2504_14457_c2
open scoped ENNReal

lemma scal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    [FiniteDimensional ℝ V] (μ : Measure V) [μ.IsAddHaarMeasure] {l : ℝ} (hl : 0 < l) (F : V → ℝ≥0∞) :
    ∫⁻ x, F x ∂μ = ENNReal.ofReal l ^ (Module.finrank ℝ V) * ∫⁻ x, F (l • x) ∂μ := by
  have h1 : ∫⁻ x, F (l • x) ∂μ = ∫⁻ x, F x ∂(Measure.map (l • ·) μ) :=
    (lintegral_map_equiv F (MeasurableEquiv.smul₀ l hl.ne')).symm
  rw [h1, Measure.map_addHaar_smul μ hl.ne', lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    abs_of_pos (by positivity), ← ENNReal.ofReal_pow hl.le, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

lemma quad {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasureSpace V] [BorelSpace V]
    [FiniteDimensional ℝ V] [(volume : Measure V).IsAddHaarMeasure]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasureSpace W] [BorelSpace W]
    [FiniteDimensional ℝ W] [(volume : Measure W).IsAddHaarMeasure] {l m : ℝ} (hl : 0 < l) (hm : 0 < m)
    (F F' : V → V → W → W → ℝ≥0∞) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (h : ∀ s r y z, F (l • s) (l • r) (m • y) (m • z) = c * F' s r y z) :
    ∫⁻ s, ∫⁻ r, ∫⁻ y, ∫⁻ z, F s r y z = ENNReal.ofReal l ^ Module.finrank ℝ V * (ENNReal.ofReal l ^ Module.finrank ℝ V *
      (ENNReal.ofReal m ^ Module.finrank ℝ W * (ENNReal.ofReal m ^ Module.finrank ℝ W * c))) *
        ∫⁻ s, ∫⁻ r, ∫⁻ y, ∫⁻ z, F' s r y z := by
  have hA : ENNReal.ofReal l ^ Module.finrank ℝ V ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hB : ENNReal.ofReal m ^ Module.finrank ℝ W ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have i4 : ∀ s r y, ∫⁻ z, F (l • s) (l • r) (m • y) z =
      (ENNReal.ofReal m ^ Module.finrank ℝ W * c) * ∫⁻ z, F' s r y z := by
    intro s r y
    rw [scal volume hm, mul_assoc, ← lintegral_const_mul' _ _ hc]
    simp only [h]
  have i3 : ∀ s r, ∫⁻ y, ∫⁻ z, F (l • s) (l • r) y z =
      (ENNReal.ofReal m ^ Module.finrank ℝ W * (ENNReal.ofReal m ^ Module.finrank ℝ W * c)) *
        ∫⁻ y, ∫⁻ z, F' s r y z := by
    intro s r
    rw [scal volume hm, mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hB hc)]
    simp only [i4]
  have i2 : ∀ s, ∫⁻ r, ∫⁻ y, ∫⁻ z, F (l • s) r y z = (ENNReal.ofReal l ^ Module.finrank ℝ V *
      (ENNReal.ofReal m ^ Module.finrank ℝ W * (ENNReal.ofReal m ^ Module.finrank ℝ W * c))) *
        ∫⁻ r, ∫⁻ y, ∫⁻ z, F' s r y z := by
    intro s
    rw [scal volume hl, mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hB (ENNReal.mul_ne_top hB hc))]
    simp only [i3]
  rw [scal volume hl, mul_assoc,
    ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hA (ENNReal.mul_ne_top hB (ENNReal.mul_ne_top hB hc)))]
  simp only [i2]

variable {d : ℕ} {G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}

lemma snoc_smul {V : Type*} {n : ℕ} [SMul ℝ V] (l : ℝ) (s : Fin n → V) (t : V) :
    (Fin.snoc (fun i => l • s i) (l • t) : Fin (n + 1) → V) = fun i => l • (Fin.snoc s t : Fin (n + 1) → V) i := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

lemma chain_scale {n : ℕ} {l m g : ℝ} (hg : 0 < g) (hG : ∀ t x, G (l * t) (m • x) = g * G t x)
    (t : ℝ) (s : Fin n → ℝ) (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    chain G (l * t) (l • s) (m • y) = ENNReal.ofReal g ^ n * chain G t s y := by
  have e1 := snoc_smul l s t
  have e2 := snoc_smul m y 0
  rw [smul_zero] at e2
  unfold chain
  have : ENNReal.ofReal g ^ n = ∏ _i : Fin n, ENNReal.ofReal g := by simp
  rw [this, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← ENNReal.ofReal_mul hg.le, ← hG]
  have h1 := congrFun e1 i.succ
  have h2 := congrFun e2 i.succ
  simp only [smul_eq_mul] at h1
  congr 2
  · rw [mul_sub, ← h1]; rfl
  · rw [smul_sub, ← h2]; rfl

lemma kernel_scale {n : ℕ} {l m g : ℝ} (hl : 0 < l) (hg : 0 < g) (hG : ∀ t x, G (l * t) (m • x) = g * G t x)
    (t : ℝ) (s : Fin n → ℝ) (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    kernel G (l * t) (l • s) (m • y) = ENNReal.ofReal g ^ n * kernel G t s y := by
  unfold kernel
  have : (∀ i, 0 < (l • s) i) ↔ ∀ i, 0 < s i := by
    simp [hl]
  by_cases h : ∀ i, 0 < s i
  · rw [if_pos h, if_pos (this.2 h), Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => chain_scale hg hG t (s ∘ σ) (y ∘ σ)
  · rw [if_neg h, if_neg (fun h' => h (this.1 h')), mul_zero]

lemma kernel_ne {n : ℕ} {t : ℝ} {s : Fin n → ℝ} {y : Fin n → EuclideanSpace ℝ (Fin d)}
    (h : kernel G t s y ≠ 0) : ∀ i, 0 < s i := by
  by_contra hc
  exact h (by rw [kernel, if_neg hc])

lemma chaos_scale {α l m g k φ : ℝ} {K : ℝ → ℝ → ℝ} (hl : 0 < l) (hm : 0 < m) (hg : 0 < g) (hk : 0 < k) (hφ : 0 < φ)
    (hG : ∀ t x, G (l * t) (m • x) = g * G t x)
    (hK : ∀ s r, 0 < s → 0 < r → K (l * s) (l * r) = k * K s r)
    (hf : ∀ x : EuclideanSpace ℝ (Fin d), ‖m • x‖ ^ (-α) = φ * ‖x‖ ^ (-α)) (n : ℕ) (t : ℝ) :
    chaos G α K n (l * t) = ENNReal.ofReal (l ^ 2 * (m ^ d) ^ 2 * g ^ 2 * k * φ) ^ n * chaos G α K n t := by
  have hfr : Module.finrank ℝ (Fin n → ℝ) = n := by simp
  have hfr2 : Module.finrank ℝ (Fin n → EuclideanSpace ℝ (Fin d)) = d * n := by
    rw [Module.finrank_pi_fintype]; simp [mul_comm]
  set A := ENNReal.ofReal l with hA
  set B := ENNReal.ofReal m with hB
  set D := ENNReal.ofReal g with hD
  have hint : ∀ s r y z, (∏ i, ENNReal.ofReal (K ((l • s) i) ((l • r) i)) *
      ENNReal.ofReal (‖(m • y) i - (m • z) i‖ ^ (-α))) * (kernel G (l * t) (l • s) (m • y) * kernel G (l * t) (l • r) (m • z))
      = (ENNReal.ofReal k * ENNReal.ofReal φ * D ^ 2) ^ n * ((∏ i : Fin n, ENNReal.ofReal (K (s i) (r i)) *
        ENNReal.ofReal (‖y i - z i‖ ^ (-α))) * (kernel G t s y * kernel G t r z)) := by
    intro s r y z
    rw [kernel_scale hl hg hG, kernel_scale hl hg hG]
    by_cases h1 : kernel G t s y = 0
    · simp [h1]
    by_cases h2 : kernel G t r z = 0
    · simp [h2]
    have h1 := kernel_ne h1
    have h2 := kernel_ne h2
    have : (∏ i, ENNReal.ofReal (K ((l • s) i) ((l • r) i)) * ENNReal.ofReal (‖(m • y) i - (m • z) i‖ ^ (-α))) =
        (ENNReal.ofReal k * ENNReal.ofReal φ) ^ n * ∏ i : Fin n, ENNReal.ofReal (K (s i) (r i)) *
        ENNReal.ofReal (‖y i - z i‖ ^ (-α)) := by
      have e : (ENNReal.ofReal k * ENNReal.ofReal φ) ^ n = ∏ _i : Fin n, (ENNReal.ofReal k * ENNReal.ofReal φ) := by simp
      rw [e, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hK _ _ (h1 i) (h2 i), ← smul_sub, hf, ENNReal.ofReal_mul hk.le, ENNReal.ofReal_mul hφ.le]
      ring
    rw [this]; ring
  have hc : (ENNReal.ofReal k * ENNReal.ofReal φ * D ^ 2) ^ n ≠ ⊤ := by
    simp [hD, ENNReal.mul_eq_top, ENNReal.pow_eq_top_iff]
  unfold chaos
  rw [quad hl hm _ _ _ hc hint, hfr, hfr2]
  have : ENNReal.ofReal (l ^ 2 * (m ^ d) ^ 2 * g ^ 2 * k * φ) = A ^ 2 * (B ^ d) ^ 2 * D ^ 2 * ENNReal.ofReal k *
      ENNReal.ofReal φ := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hl.le, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow hm.le, ENNReal.ofReal_pow hg.le]
  rw [this]
  ring

lemma chaos_mono {α L : ℝ} {K K' : ℝ → ℝ → ℝ} (hL : 0 ≤ L) (h : ∀ s r, 0 < s → 0 < r → K s r ≤ L * K' s r) (n : ℕ) (t : ℝ) :
    chaos G α K n t ≤ ENNReal.ofReal L ^ n * chaos G α K' n t := by
  have hc : ENNReal.ofReal L ^ n ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  unfold chaos
  rw [mul_left_comm]
  refine mul_le_mul' le_rfl ?_
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_mono fun s => ?_
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_mono fun r => ?_
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_mono fun y => ?_
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_mono fun z => ?_
  by_cases h1 : kernel G t s y = 0
  · simp [h1]
  by_cases h2 : kernel G t r z = 0
  · simp [h2]
  have h1 := kernel_ne h1
  have h2 := kernel_ne h2
  rw [← mul_assoc (ENNReal.ofReal L ^ n)]
  refine mul_le_mul' ?_ le_rfl
  have : ENNReal.ofReal L ^ n = ∏ _i : Fin n, ENNReal.ofReal L := by simp
  rw [this, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod' fun i _ => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hL]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  exact h _ _ (h1 i) (h2 i)

lemma growth {ρ u v : ℝ} (hρ : 0 < ρ) (hu : 0 < u) (hv : 0 < v) {M N : ℝ → ℝ≥0∞}
    (h : ∀ t, 0 < t → N (u * t) ≤ M t ∧ M t ≤ N (v * t)) : HasGrowth ρ N → HasGrowth ρ M := by
  rintro ⟨a, b, ha, hb, hN⟩
  refine ⟨a * u ^ ρ, b * v ^ ρ, by positivity, by positivity, ?_⟩
  have h1 := (Filter.tendsto_id.const_mul_atTop hu).eventually hN
  have h2 := (Filter.tendsto_id.const_mul_atTop hv).eventually hN
  filter_upwards [h1, h2, Filter.eventually_gt_atTop 0] with t h1 h2 ht
  simp only [id] at h1 h2
  rw [Real.mul_rpow hu.le ht.le] at h1
  rw [Real.mul_rpow hv.le ht.le] at h2
  rw [mul_assoc, mul_assoc]
  exact ⟨h1.1.trans (h t ht).1, (h t ht).2.trans h2.2⟩

/-- the general statement -/
lemma general {α κ c C : ℝ} {K γ : ℝ → ℝ → ℝ} (hκ : 0 < κ) (hc : 0 < c) (hC : 0 < C)
    (hγ : ∀ s r, 0 < s → 0 < r → c * K s r ≤ γ s r ∧ γ s r ≤ C * K s r)
    (hs : ∀ l, 0 < l → ∀ n t, chaos G α K n (l * t) = ENNReal.ofReal (l ^ κ) ^ n * chaos G α K n t) :
    (∀ t, 0 < t → secondMoment G α K (c ^ (1 / κ) * t) ≤ secondMoment G α γ t ∧
      secondMoment G α γ t ≤ secondMoment G α K (C ^ (1 / κ) * t)) ∧
    ∀ ρ, 0 < ρ → (HasGrowth ρ (secondMoment G α γ) ↔ HasGrowth ρ (secondMoment G α K)) := by
  have hp : ∀ x : ℝ, 0 < x → (x ^ (1 / κ)) ^ κ = x := fun x hx => by
    rw [← Real.rpow_mul hx.le, one_div_mul_cancel hκ.ne', Real.rpow_one]
  have key : ∀ t, 0 < t → secondMoment G α K (c ^ (1 / κ) * t) ≤ secondMoment G α γ t ∧
      secondMoment G α γ t ≤ secondMoment G α K (C ^ (1 / κ) * t) := by
    intro t _
    constructor
    · refine ENNReal.tsum_le_tsum fun n => ?_
      rw [hs _ (by positivity), hp c hc]
      have := chaos_mono (G := G) (α := α) (K := K) (K' := γ) (L := c⁻¹) (by positivity)
        (fun s r h1 h2 => by rw [← div_eq_inv_mul, le_div_iff₀ hc]; linarith [(hγ s r h1 h2).1]) n t
      calc _ ≤ ENNReal.ofReal c ^ n * (ENNReal.ofReal c⁻¹ ^ n * chaos G α γ n t) := by gcongr
        _ = _ := by
          rw [← mul_assoc, ← mul_pow, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_pow,
            one_mul]
    · refine ENNReal.tsum_le_tsum fun n => ?_
      rw [hs _ (by positivity), hp C hC]
      exact chaos_mono hC.le (fun s r h1 h2 => (hγ s r h1 h2).2) n t
  refine ⟨key, fun ρ hp' => ⟨?_, growth hp' (by positivity) (by positivity) key⟩⟩
  refine growth hp' (u := (C ^ (1 / κ))⁻¹) (v := (c ^ (1 / κ))⁻¹) (by positivity) (by positivity) fun t ht => ⟨?_, ?_⟩
  · refine (key _ (by positivity)).2.trans_eq ?_
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  · refine (le_of_eq ?_).trans (key _ (by positivity)).1
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

lemma norm_scale {α m : ℝ} (hm : 0 < m) (x : EuclideanSpace ℝ (Fin d)) : ‖m • x‖ ^ (-α) = m ^ (-α) * ‖x‖ ^ (-α) := by
  rw [norm_smul, Real.norm_of_nonneg hm.le, Real.mul_rpow hm.le (norm_nonneg _)]

lemma heat_scale {l : ℝ} (hl : 0 < l) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    heat d (l * t) (l ^ (1 / 2 : ℝ) • x) = l ^ (-(d : ℝ) / 2) * heat d t x := by
  unfold heat
  have : 0 < l * t ↔ 0 < t := by constructor <;> intro h <;> [exact pos_of_mul_pos_right h hl.le; positivity]
  by_cases ht : 0 < t
  · rw [if_pos ht, if_pos (this.2 ht), ← mul_assoc (l ^ _), ← Real.mul_rpow hl.le (by positivity)]
    congr 2
    · ring
    · rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast (l ^ (1 / 2 : ℝ)),
        ← Real.rpow_mul hl.le]
      norm_num
      field_simp
  · rw [if_neg ht, if_neg (fun h => ht (this.1 h)), mul_zero]

end Lyap2504

open Lyap2504 OMA.S_arxiv_2504_14457_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_14457_c2.main := by
  intro H α c C K γ hH hH1 hα hc hC _ hK hγ
  refine ⟨fun d hα2 hαd => ?_, fun hα1 => ?_⟩
  · refine general (by linarith) hc hC hγ fun l hl n t => ?_
    rw [chaos_scale (m := l ^ (1 / 2 : ℝ)) (g := l ^ (-(d : ℝ) / 2)) (k := l ^ (2 * H - 2))
      (φ := (l ^ (1 / 2 : ℝ)) ^ (-α)) hl (by positivity) (by positivity) (by positivity) (by positivity)
      (heat_scale hl) (fun s r h1 h2 => hK l s r hl h1 h2) (norm_scale (by positivity))]
    congr 3
    simp only [← Real.rpow_natCast, ← Real.rpow_mul hl.le, ← Real.rpow_add hl]
    congr 1
    push_cast; ring
  · refine general (by linarith) hc hC hγ fun l hl n t => ?_
    rw [chaos_scale (m := l) (g := 1) (k := l ^ (2 * H - 2)) (φ := l ^ (-α)) hl hl one_pos (by positivity)
      (by positivity) (fun t x => by
        unfold wave
        rw [norm_smul, Real.norm_of_nonneg hl.le, one_mul]
        simp only [mul_lt_mul_iff_right₀ hl]) (fun s r h1 h2 => hK l s r hl h1 h2) (norm_scale hl)]
    congr 3
    rw [pow_one, one_pow, mul_one]
    simp only [← Real.rpow_natCast, ← Real.rpow_add hl]
    congr 1
    push_cast; ring
