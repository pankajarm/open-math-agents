import OMAStatements.S_arxiv_2607_08160_c2
import Mathlib

namespace WarmStart

open MeasureTheory ProbabilityTheory OMA.S_arxiv_2607_08160_c2
open scoped NNReal ENNReal

variable {α : Type} [MeasurableSpace α]

lemma real_le_of_le {P Q : Measure α} [IsFiniteMeasure P] {B : ℝ≥0} (h : Q ≤ B • P) (A : Set α) :
    Q.real A ≤ B * P.real A := by
  have h1 : Q A ≤ (B : ℝ≥0∞) * P A := by simpa using h A
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top P A)) h1
  simpa [Measure.real] using h2

lemma test_of_warm {P' P : Measure α} [IsProbabilityMeasure P] {B : ℝ≥0} {ε : ℝ}
    (h : IsWarmStart P' P B ε) : ∀ A, MeasurableSet A → P'.real A ≤ B * P.real A + ε := by
  obtain ⟨Q, _, hQ, hA⟩ := h
  intro A hm
  have h1 := (abs_le.mp (hA A hm)).2
  have h2 := real_le_of_le hQ A
  linarith

lemma one_le_of_warm {P' P : Measure α} [IsProbabilityMeasure P] {B : ℝ≥0} {ε : ℝ}
    (h : IsWarmStart P' P B ε) : 1 ≤ B := by
  obtain ⟨Q, _, hQ, _⟩ := h
  have h2 := real_le_of_le hQ Set.univ
  rw [probReal_univ, probReal_univ, mul_one] at h2
  exact_mod_cast h2

lemma warm_of_test {P' P : Measure α} [IsProbabilityMeasure P'] [IsProbabilityMeasure P]
    {B : ℝ≥0} {ε : ℝ} (hB : 1 ≤ B)
    (h : ∀ A, MeasurableSet A → P'.real A ≤ B * P.real A + ε) : IsWarmStart P' P B ε := by
  set m : Measure α := B • P with hm
  have hmr : ∀ A, m.real A = B * P.real A := by
    intro A; simp [hm, Measure.real]
  obtain ⟨s, hs, h1, h2⟩ := hahn_decomposition m P'
  -- the minimum of the two measures
  set R : Measure α := P'.restrict s + m.restrict sᶜ with hR
  have hRA : ∀ A, MeasurableSet A → R A = P' (A ∩ s) + m (A ∩ sᶜ) := by
    intro A hA
    rw [hR, Measure.add_apply, Measure.restrict_apply hA, Measure.restrict_apply hA]
  have split : ∀ (ν : Measure α) (A : Set α), ν (A ∩ s) + ν (A ∩ sᶜ) = ν A := fun ν A => by
    rw [← Set.sdiff_eq]; exact measure_inter_add_sdiff A hs
  have hRP : R ≤ P' := by
    refine Measure.le_iff.mpr fun A hA => ?_
    rw [hRA A hA, ← split P' A]
    exact add_le_add le_rfl (h2 _ (hA.inter hs.compl) Set.inter_subset_right)
  have hRm : R ≤ m := by
    refine Measure.le_iff.mpr fun A hA => ?_
    rw [hRA A hA, ← split m A]
    exact add_le_add (h1 _ (hA.inter hs) Set.inter_subset_right) le_rfl
  have real_mono : ∀ {μ ν : Measure α} [IsFiniteMeasure ν], μ ≤ ν → ∀ A, μ.real A ≤ ν.real A :=
    fun {μ ν} _ h A => ENNReal.toReal_mono (measure_ne_top ν A) (h A)
  have : IsFiniteMeasure R := isFiniteMeasure_of_le P' hRP
  set δ : ℝ := 1 - R.real Set.univ with hδ
  have hδ0 : 0 ≤ δ := by
    have := real_mono hRP Set.univ
    rw [probReal_univ (μ := P')] at this; linarith
  have hδε : δ ≤ ε := by
    have e1 : R.real Set.univ = P'.real s + m.real sᶜ := by
      rw [Measure.real, hRA _ MeasurableSet.univ, Set.univ_inter, Set.univ_inter,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]; rfl
    have e2 := probReal_add_probReal_compl (μ := P') hs
    have e3 := h sᶜ hs.compl
    rw [hmr] at e1
    linarith
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t * (B - 1 + δ) = δ := by
    rcases hδ0.eq_or_lt with h0 | h0
    · exact ⟨0, le_rfl, zero_le_one, by rw [← h0]; ring⟩
    · have : 0 < (B : ℝ) - 1 + δ := by linarith
      exact ⟨δ / (B - 1 + δ), by positivity, (div_le_one this).mpr (by linarith),
        div_mul_cancel₀ _ this.ne'⟩
  set Q : Measure α := (1 - t).toNNReal • R + t.toNNReal • m with hQ
  have hQr : ∀ A, Q.real A = (1 - t) * R.real A + t * m.real A := by
    intro A
    rw [hQ, measureReal_add_apply, measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply,
      Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ ht0]
  have hRu : R.real Set.univ = 1 - δ := by rw [hδ]; ring
  have hmu : m.real Set.univ = B := by rw [hmr, probReal_univ, mul_one]
  have hQu : Q.real Set.univ = 1 := by
    rw [hQr, hRu, hmu]; linear_combination ht
  have hQp : IsProbabilityMeasure Q := by
    constructor
    have := congrArg ENNReal.ofReal hQu
    rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_one] at this
  have hone : (1 - t).toNNReal + t.toNNReal = 1 := by
    rw [← Real.toNNReal_add (by linarith) ht0]; simp
  refine ⟨Q, hQp, ?_, ?_⟩
  · calc Q ≤ (1 - t).toNNReal • m + t.toNNReal • m := by
          rw [hQ]; gcongr
      _ = m := by rw [← add_smul, hone, one_smul]
  · have key : ∀ A, MeasurableSet A → P'.real A - Q.real A ≤ δ := by
      intro A hA
      have e1 : R.real A ≤ Q.real A := by
        rw [hQr]; nlinarith [real_mono hRm A]
      have e2 := real_mono hRP Aᶜ
      have e3 := probReal_add_probReal_compl (μ := P') hA
      have e4 := measureReal_add_measureReal_compl (μ := R) hA
      linarith
    intro A hA
    refine (abs_le.mpr ⟨?_, key A hA⟩).trans hδε
    have e1 := key Aᶜ hA.compl
    have e3 := probReal_add_probReal_compl (μ := P') hA
    have e4 := probReal_add_probReal_compl (μ := Q) hA
    linarith

lemma trans {P₁ P₂ P₃ : Measure α} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure P₃] {B₁ B₂ : ℝ≥0} {ε₁ ε₂ : ℝ}
    (h1 : IsWarmStart P₁ P₂ B₁ ε₁) (h2 : IsWarmStart P₂ P₃ B₂ ε₂) :
    IsWarmStart P₁ P₃ (B₁ * B₂) (ε₁ + B₁ * ε₂) := by
  refine warm_of_test (one_le_mul (one_le_of_warm h1) (one_le_of_warm h2)) fun A hA => ?_
  have a1 := test_of_warm h1 A hA
  have a2 := mul_le_mul_of_nonneg_left (test_of_warm h2 A hA) B₁.2
  push_cast
  change (B₁ : ℝ) * _ ≤ B₁ * _ at a2
  linarith

lemma cond {β : Type} [MeasurableSpace β] {μ' μ : Measure α}
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ] {κ' κ : Kernel α β}
    [IsMarkovKernel κ'] [IsMarkovKernel κ] {B₁ B₂ : ℝ≥0} {ε₁ ε₂ : ℝ} {S : Set α}
    (hB₁ : 1 ≤ B₁) (hB₂ : 1 ≤ B₂) (hε : 0 ≤ ε₂) (hS : MeasurableSet S)
    (hd : μ'.restrict S ≤ B₁ • μ) (hm : 1 - ε₁ ≤ μ'.real S)
    (hw : ∀ x ∈ S, IsWarmStart (κ' x) (κ x) B₂ ε₂) :
    IsWarmStart (μ' ⊗ₘ κ') (μ ⊗ₘ κ) (B₁ * B₂) (ε₁ + ε₂) := by
  have hε₁ : 0 ≤ ε₁ := by linarith [measureReal_le_one (μ := μ') (s := S)]
  refine warm_of_test (one_le_mul hB₁ hB₂) fun A hA => ?_
  have hmeas : Measurable fun x => κ x (Prod.mk x ⁻¹' A) := Kernel.measurable_kernel_prodMk_left hA
  have hpt : ∀ x ∈ S, κ' x (Prod.mk x ⁻¹' A) ≤ B₂ * κ x (Prod.mk x ⁻¹' A) + ENNReal.ofReal ε₂ := by
    intro x hx
    have h1 := test_of_warm (hw x hx) _ (measurable_prodMk_left (x := x) hA)
    have h2 := ENNReal.ofReal_le_ofReal h1
    rw [ENNReal.ofReal_add (by positivity) hε, ENNReal.ofReal_mul B₂.coe_nonneg] at h2
    simpa [Measure.real, ENNReal.ofReal_toReal] using h2
  have hc : μ' Sᶜ ≤ ENNReal.ofReal ε₁ := by
    have h1 := probReal_add_probReal_compl (μ := μ') hS
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ' Sᶜ)]
    refine ENNReal.ofReal_le_ofReal ?_
    change μ'.real Sᶜ ≤ ε₁
    linarith
  have main : (μ' ⊗ₘ κ') A ≤ (B₁ * B₂ : ℝ≥0∞) * (μ ⊗ₘ κ) A + ENNReal.ofReal (ε₁ + ε₂) := by
    rw [Measure.compProd_apply hA, Measure.compProd_apply hA, ← lintegral_add_compl _ hS]
    have i1 : ∫⁻ x in S, κ' x (Prod.mk x ⁻¹' A) ∂μ' ≤
        (B₁ * B₂ : ℝ≥0∞) * ∫⁻ x, κ x (Prod.mk x ⁻¹' A) ∂μ + ENNReal.ofReal ε₂ := by
      calc ∫⁻ x in S, κ' x (Prod.mk x ⁻¹' A) ∂μ'
          ≤ ∫⁻ x in S, (B₂ * κ x (Prod.mk x ⁻¹' A) + ENNReal.ofReal ε₂) ∂μ' :=
            setLIntegral_mono' hS hpt
        _ = B₂ * ∫⁻ x in S, κ x (Prod.mk x ⁻¹' A) ∂μ' + ENNReal.ofReal ε₂ * μ' S := by
            rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hmeas,
              setLIntegral_const]
        _ ≤ B₂ * ∫⁻ x, κ x (Prod.mk x ⁻¹' A) ∂(B₁ • μ) + ENNReal.ofReal ε₂ * 1 := by
            gcongr
            exact prob_le_one
        _ = _ := by
            rw [lintegral_smul_measure, mul_one, ENNReal.smul_def, smul_eq_mul]; ring
    have i2 : ∫⁻ x in Sᶜ, κ' x (Prod.mk x ⁻¹' A) ∂μ' ≤ ENNReal.ofReal ε₁ := by
      calc _ ≤ ∫⁻ _ in Sᶜ, 1 ∂μ' := lintegral_mono fun x => prob_le_one
        _ = μ' Sᶜ := by simp
        _ ≤ _ := hc
    calc _ ≤ _ := add_le_add i1 i2
      _ = _ := by rw [ENNReal.ofReal_add hε₁ hε]; ring
  have h3 := ENNReal.toReal_mono (by finiteness) main
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal (by linarith)] at h3
  simpa [Measure.real] using h3

end WarmStart

namespace WarmMix
open MeasureTheory Matrix OMA.S_arxiv_2607_08160_c2
open scoped NNReal

section chain
variable {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {P : Matrix Ω Ω ℝ}

lemma adj (h : IsChain p P) (f g : Ω → ℝ) :
    ∑ x, p x * f x * (P *ᵥ g) x = ∑ x, p x * (P *ᵥ f) x * g x := by
  simp only [mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  linear_combination (f y * g x) * h.rev y x

lemma mul_one' (h : IsChain p P) : P *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
  ext x; simp [mulVec, dotProduct, h.row]

lemma mean (h : IsChain p P) (f : Ω → ℝ) : ∑ x, p x * (P *ᵥ f) x = ∑ x, p x * f x := by
  have := adj h (fun _ => 1) f
  simpa [mul_one' h] using this

lemma bdd (h : IsChain p P) {f : Ω → ℝ} {a b : ℝ} (hf : ∀ x, a ≤ f x ∧ f x ≤ b) (x : Ω) :
    a ≤ (P *ᵥ f) x ∧ (P *ᵥ f) x ≤ b := by
  simp only [mulVec, dotProduct]
  constructor
  · calc a = ∑ y, P x y * a := by rw [← Finset.sum_mul, h.row, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hf y).1 (h.nonneg x y)
  · calc _ ≤ ∑ y, P x y * b := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hf y).2 (h.nonneg x y)
      _ = b := by rw [← Finset.sum_mul, h.row, one_mul]

lemma jensen (h : IsChain p P) (hp : ∀ x, 0 < p x) (g : Ω → ℝ) :
    ∑ x, p x * g x * (P *ᵥ g) x ≤ ∑ x, p x * g x ^ 2 := by
  have h1 : 0 ≤ ∑ x, ∑ y, p x * P x y * (g x - g y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (hp x).le (h.nonneg x y)) (sq_nonneg _)
  have h2 : ∑ x, ∑ y, p x * P x y * g x ^ 2 = ∑ x, p x * g x ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, h.row, mul_one]
  have h3 : ∑ x, ∑ y, p x * P x y * g y ^ 2 = ∑ x, p x * g x ^ 2 := by
    rw [Finset.sum_comm, ← h2]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [h.rev]
  have h4 : ∑ x, ∑ y, p x * P x y * (g x * g y) = ∑ x, p x * g x * (P *ᵥ g) x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h5 : ∑ x, ∑ y, p x * P x y * (g x - g y) ^ 2 = ∑ x, ∑ y, p x * P x y * g x ^ 2
      + ∑ x, ∑ y, p x * P x y * g y ^ 2 - 2 * ∑ x, ∑ y, p x * P x y * (g x * g y) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [h5, h2, h3, h4] at h1
  linarith

/-- `‖P f‖² ≤ ⟨f, P f⟩`, since `P` has no negative eigenvalues. -/
lemma sq_le (h : IsChain p P) (hp : ∀ x, 0 < p x) (f : Ω → ℝ) :
    ∑ x, p x * (P *ᵥ f) x ^ 2 ≤ ∑ x, p x * f x * (P *ᵥ f) x := by
  have h1 := h.psd (f - P *ᵥ f)
  have h2 := jensen h hp (P *ᵥ f)
  have h3 := adj h f (P *ᵥ f)
  have h4 : ∑ x, p x * (f - P *ᵥ f) x * (P *ᵥ (f - P *ᵥ f)) x = ∑ x, p x * f x * (P *ᵥ f) x
      - ∑ x, p x * f x * (P *ᵥ (P *ᵥ f)) x - ∑ x, p x * (P *ᵥ f) x ^ 2
      + ∑ x, p x * (P *ᵥ f) x * (P *ᵥ (P *ᵥ f)) x := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, mulVec_sub, Pi.sub_apply]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h5 : ∑ x, p x * (P *ᵥ f) x * (P *ᵥ f) x = ∑ x, p x * (P *ᵥ f) x ^ 2 :=
    Finset.sum_congr rfl fun x _ => by ring
  rw [h4, h3, h5] at h1
  linarith

lemma iter [Nonempty Ω] [DecidableEq Ω] (h : IsChain p P) (hp : ∀ x, 0 < p x) {c δ B : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hd : 0 ≤ δ) (hW : WeakPoincare p P c δ) {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ B) (h1 : ∑ x, p x * f x = 1) (T : ℕ) :
    (∀ x, 0 ≤ (P ^ T *ᵥ f) x ∧ (P ^ T *ᵥ f) x ≤ B) ∧ ∑ x, p x * (P ^ T *ᵥ f) x = 1 ∧
    ∑ x, p x * (P ^ T *ᵥ f) x ^ 2 - 1 ≤
      (1 - c) ^ T * (∑ x, p x * f x ^ 2 - 1) + (1 - (1 - c) ^ T) * (δ * B ^ 2) := by
  induction T with
  | zero => simpa using ⟨hf, h1⟩
  | succ T ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    set g := P ^ T *ᵥ f with hg
    have e : P ^ (T + 1) *ᵥ f = P *ᵥ g := by rw [pow_succ', hg, mulVec_mulVec]
    rw [e]
    refine ⟨bdd h i1, by rw [mean h, i2], ?_⟩
    have w := hW g
    rw [i2] at w
    have s := sq_le h hp g
    have o : ((⨆ x, g x) - ⨅ x, g x) ^ 2 ≤ B ^ 2 := by
      have a1 : ⨆ x, g x ≤ B := ciSup_le fun x => (i1 x).2
      have a2 : 0 ≤ ⨅ x, g x := le_ciInf fun x => (i1 x).1
      have a3 : ⨅ x, g x ≤ ⨆ x, g x :=
        ciInf_le_ciSup (Set.finite_range g).bddBelow (Set.finite_range g).bddAbove
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    have o' := mul_le_mul_of_nonneg_left o hd
    have d : ∑ x, p x * g x * (g x - (P *ᵥ g) x) = ∑ x, p x * g x ^ 2 - ∑ x, p x * g x * (P *ᵥ g) x := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [d] at w
    have w' := mul_le_mul_of_nonneg_left w hc.le
    have c1 : c * (1 / c * (∑ x, p x * g x ^ 2 - ∑ x, p x * g x * (P *ᵥ g) x) +
        δ * ((⨆ x, g x) - ⨅ x, g x) ^ 2) = (∑ x, p x * g x ^ 2 - ∑ x, p x * g x * (P *ᵥ g) x) +
        c * (δ * ((⨆ x, g x) - ⨅ x, g x) ^ 2) := by field_simp
    rw [c1] at w'
    have o2 := mul_le_mul_of_nonneg_left o' hc.le
    have i4 := mul_le_mul_of_nonneg_left i3 (sub_nonneg.2 hc1)
    rw [pow_succ]
    nlinarith

lemma flow [DecidableEq Ω] (h : IsChain p P) (f : Ω → ℝ) (T : ℕ) :
    (fun x => p x * f x) ᵥ* P ^ T = fun x => p x * (P ^ T *ᵥ f) x := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [pow_succ, ← vecMul_vecMul, ih, ← pow_succ, pow_succ', ← mulVec_mulVec]
    generalize P ^ T *ᵥ f = g
    ext x
    simp only [vecMul, mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by linear_combination g y * h.rev y x

lemma pow_bdd [DecidableEq Ω] (h : IsChain p P) {f : Ω → ℝ} {a b : ℝ} (hf : ∀ x, a ≤ f x ∧ f x ≤ b) (T : ℕ) :
    ∀ x, a ≤ (P ^ T *ᵥ f) x ∧ (P ^ T *ᵥ f) x ≤ b := by
  induction T with
  | zero => simpa using hf
  | succ T ih => rw [pow_succ', ← mulVec_mulVec]; exact bdd h ih

/-- a function with values in `[0,1]` tests a signed vector no better than a set -/
lemma test {d g : Ω → ℝ} {ε : ℝ} (hd : ∀ A : Finset Ω, |∑ x ∈ A, d x| ≤ ε) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    |∑ x, d x * g x| ≤ ε := by
  classical
  rw [abs_le]
  constructor
  · have h1 := (abs_le.1 (hd (Finset.univ.filter fun x => d x < 0))).1
    refine h1.trans ?_
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    obtain ⟨a, b⟩ := hg x
    split_ifs with hx <;> nlinarith
  · have h1 := (abs_le.1 (hd (Finset.univ.filter fun x => 0 < d x))).2
    refine le_trans ?_ h1
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    obtain ⟨a, b⟩ := hg x
    split_ifs with hx <;> nlinarith

lemma tv {h : Ω → ℝ} {V : ℝ} (hp : ∀ x, 0 < p x) (h0 : ∑ x, p x = 1) (h1 : ∑ x, p x * h x = 1)
    (hV : ∑ x, p x * h x ^ 2 - 1 ≤ V) (A : Finset Ω) : |∑ x ∈ A, p x * h x - ∑ x ∈ A, p x| ≤ 1 / 2 * √V := by
  classical
  let a : Ω → ℝ := fun x => (if x ∈ A then 1 else 0) - 1 / 2
  have e : ∑ x ∈ A, p x * h x - ∑ x ∈ A, p x = ∑ x, p x * (a x * (h x - 1)) := by
    have : ∑ x, p x * (a x * (h x - 1)) = (∑ x, if x ∈ A then p x * h x else 0) - (∑ x, if x ∈ A then p x else 0)
        - 1 / 2 * (∑ x, p x * h x) + 1 / 2 * ∑ x, p x := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [a]; split_ifs <;> ring
    rw [this, h0, h1, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter]; ring
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => √(p x) * a x) (fun x => √(p x) * (h x - 1))
  have e1 : ∑ x, (√(p x) * a x) * (√(p x) * (h x - 1)) = ∑ x, p x * (a x * (h x - 1)) :=
    Finset.sum_congr rfl fun x _ => by
      linear_combination (a x * (h x - 1)) * Real.mul_self_sqrt (hp x).le
  have e2 : ∑ x, (√(p x) * a x) ^ 2 = 1 / 4 := by
    have : ∀ x, (√(p x) * a x) ^ 2 = 1 / 4 * p x := fun x => by
      rw [mul_pow, Real.sq_sqrt (hp x).le]; simp only [a]; split_ifs <;> ring
    simp only [this, ← Finset.mul_sum, h0]; norm_num
  have e3 : ∑ x, (√(p x) * (h x - 1)) ^ 2 = ∑ x, p x * h x ^ 2 - 1 := by
    have : ∀ x, (√(p x) * (h x - 1)) ^ 2 = p x * h x ^ 2 - 2 * (p x * h x) + p x := fun x => by
      rw [mul_pow, Real.sq_sqrt (hp x).le]; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h0, h1]; ring
  rw [e1, e2, e3, ← e] at cs
  rw [show (1 : ℝ) / 2 = √(1 / 4) by rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num]; simp, ← Real.sqrt_mul (by norm_num)]
  exact Real.abs_le_sqrt (cs.trans (by linarith))

end chain

lemma mix (Ω : Type) [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (π ν : Measure Ω)
    [IsProbabilityMeasure π] [IsProbabilityMeasure ν] (P : Matrix Ω Ω ℝ) (c δ ε : ℝ) (B : ℝ≥0) (T : ℕ)
    (hp : ∀ x, 0 < π.real {x}) (h : IsChain (fun x => π.real {x}) P) (hc : 0 < c) (hc1 : c ≤ 1) (hd : 0 ≤ δ)
    (hW : WeakPoincare (fun x => π.real {x}) P c δ) (hS : IsWarmStart ν π B ε) (A : Finset Ω) :
    |∑ x ∈ A, ((fun x => ν.real {x}) ᵥ* P ^ T) x - π.real A| ≤
        1 / 2 * √((1 - c) ^ T * (B - 1) + δ * B ^ 2) + ε := by
  obtain ⟨Q, hQ, hQB, hQε⟩ := hS
  have : Nonempty Ω := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have := measure_univ (μ := π)
    simp [Set.eq_empty_of_isEmpty] at this
  set p : Ω → ℝ := fun x => π.real {x} with hpd
  set q : Ω → ℝ := fun x => Q.real {x} with hqd
  set f : Ω → ℝ := fun x => q x / p x with hfd
  have sm : ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Finset Ω), ∑ x ∈ A, μ.real {x} = μ.real A :=
    fun μ _ A => sum_measureReal_singleton A
  have su : ∀ (μ : Measure Ω) [IsProbabilityMeasure μ], ∑ x, μ.real {x} = 1 := fun μ _ => by
    rw [sm]; simp
  have pf : (fun x => p x * f x) = q := by
    ext x; simp only [hfd]; exact mul_div_cancel₀ _ (hp x).ne'
  have f1 : ∑ x, p x * f x = 1 := by rw [← su Q]; exact Finset.sum_congr rfl fun x _ => congrFun pf x
  have fB : ∀ x, 0 ≤ f x ∧ f x ≤ B := fun x => by
    refine ⟨div_nonneg measureReal_nonneg measureReal_nonneg, (div_le_iff₀ (hp x)).2 ?_⟩
    have h1 := hQB {x}
    have h2 := ENNReal.toReal_mono (by finiteness) h1
    simpa [Measure.real, q, p] using h2
  have V0 : ∑ x, p x * f x ^ 2 - 1 ≤ B - 1 := by
    have : ∑ x, p x * f x ^ 2 ≤ ∑ x, B * (p x * f x) := Finset.sum_le_sum fun x _ => by
      have := mul_le_mul_of_nonneg_left (fB x).2 (mul_nonneg (hp x).le (fB x).1)
      nlinarith
    rw [← Finset.mul_sum, f1, mul_one] at this
    linarith
  obtain ⟨-, i2, i3⟩ := iter h hp hc hc1 hd hW fB f1 T
  have c0 : 0 ≤ (1 - c) ^ T := pow_nonneg (by linarith) T
  have i4 : ∑ x, p x * (P ^ T *ᵥ f) x ^ 2 - 1 ≤ (1 - c) ^ T * (B - 1) + δ * B ^ 2 := by
    have a1 := mul_le_mul_of_nonneg_left V0 c0
    have a2 : 0 ≤ (1 - c) ^ T * (δ * (B : ℝ) ^ 2) := by positivity
    linarith
  have t1 := tv hp (su π) i2 i4 A
  have t2 : |∑ x ∈ A, ((fun x => ν.real {x}) ᵥ* P ^ T) x - ∑ x ∈ A, (q ᵥ* P ^ T) x| ≤ ε := by
    have hg : ∀ x, 0 ≤ (P ^ T *ᵥ fun y => if y ∈ A then (1 : ℝ) else 0) x ∧
        (P ^ T *ᵥ fun y => if y ∈ A then (1 : ℝ) else 0) x ≤ 1 :=
      pow_bdd h (fun x => by split_ifs <;> norm_num) T
    have := test (d := fun x => ν.real {x} - q x) (ε := ε) (fun A => by
      rw [Finset.sum_sub_distrib, sm, sm]; exact hQε _ A.measurableSet) hg
    convert this using 2
    have e : ∀ v : Ω → ℝ, ∑ x ∈ A, (v ᵥ* P ^ T) x = v ⬝ᵥ (P ^ T *ᵥ fun y => if y ∈ A then (1 : ℝ) else 0) := fun v => by
      rw [dotProduct_mulVec]; simp [dotProduct]
    rw [e, e, ← sub_dotProduct]; rfl
  rw [← pf, flow h] at t2
  rw [sm] at t1
  have := abs_add_le (∑ x ∈ A, ((fun x => ν.real {x}) ᵥ* P ^ T) x - ∑ x ∈ A, p x * (P ^ T *ᵥ f) x)
    (∑ x ∈ A, p x * (P ^ T *ᵥ f) x - π.real A)
  rw [sub_add_sub_cancel] at this
  linarith

/-- resampling inside the classes of an equivalence relation -/
lemma cond_chain {Ω : Type} [Fintype Ω] (r : Ω → Ω → Prop) [DecidableRel r] (hr : Equivalence r) (p : Ω → ℝ) (hp : ∀ x, 0 < p x) :
    IsChain p (fun x y => if r x y then p y / ∑ z with r x z, p z else 0) := by
  have hm : ∀ x, 0 < ∑ z with r x z, p z := fun x =>
    Finset.sum_pos (fun z _ => hp z) ⟨x, by simpa using hr.refl x⟩
  have hc : ∀ x y, r x y → ∑ z with r x z, p z = ∑ z with r y z, p z := fun x y h => by
    congr 1; ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h' => hr.trans (hr.symm h) h', fun h' => hr.trans h h'⟩
  have rev : ∀ x y, p x * (if r x y then p y / ∑ z with r x z, p z else 0) =
      p y * (if r y x then p x / ∑ z with r y z, p z else 0) := fun x y => by
    by_cases h : r x y
    · rw [if_pos h, if_pos (hr.symm h), hc x y h]; ring
    · rw [if_neg h, if_neg fun h' => h (hr.symm h')]; simp
  have row : ∀ x, ∑ y, (if r x y then p y / ∑ z with r x z, p z else 0) = 1 := fun x => by
    rw [← Finset.sum_filter, ← Finset.sum_div, div_self (hm x).ne']
  refine ⟨fun x y => by split_ifs; exacts [div_nonneg (hp y).le (hm x).le, le_rfl], row, rev, fun f => ?_⟩
  set K : Matrix Ω Ω ℝ := fun x y => if r x y then p y / ∑ z with r x z, p z else 0 with hK
  have cst : ∀ x y, r x y → (K *ᵥ f) x = (K *ᵥ f) y := fun x y h => by
    simp only [mulVec, dotProduct, hK]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hc x y h]
    congr 1
    exact if_congr ⟨fun h' => hr.trans (hr.symm h) h', fun h' => hr.trans h h'⟩ rfl rfl
  have idem : ∀ x, (K *ᵥ (K *ᵥ f)) x = (K *ᵥ f) x := fun x => by
    have : ∀ y, K x y * (K *ᵥ f) y = K x y * (K *ᵥ f) x := fun y => by
      by_cases h : r x y
      · rw [cst x y h]
      · simp [hK, h]
    change ∑ y, K x y * (K *ᵥ f) y = _
    simp only [this, ← Finset.sum_mul]
    rw [show ∑ y, K x y = 1 from row x, one_mul]
  have e : ∑ x, p x * f x * (K *ᵥ f) x = ∑ x, p x * (K *ᵥ f) x * (K *ᵥ f) x := by
    calc _ = ∑ x, p x * f x * (K *ᵥ (K *ᵥ f)) x := Finset.sum_congr rfl fun x _ => by rw [idem]
      _ = _ := by
        have : ∀ g : Ω → ℝ, ∑ x, p x * f x * (K *ᵥ g) x = ∑ x, p x * (K *ᵥ f) x * g x := fun g => by
          simp only [mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          linear_combination (f y * g x) * rev y x
        exact this _
  rw [e]
  exact Finset.sum_nonneg fun x _ => by
    rw [mul_assoc]; exact mul_nonneg (hp x).le (mul_self_nonneg _)

lemma glauber_chain (n : ℕ) (hn : 0 < n) (p : (Fin n → Bool) → ℝ) (hp : ∀ x, 0 < p x) : IsChain p (glauber p) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set K : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℝ := fun i x y =>
    if ∀ j ≠ i, x j = y j then p y / ∑ z with ∀ j ≠ i, x j = z j, p z else 0 with hK
  have C : ∀ i, IsChain p (K i) := fun i => cond_chain (fun x y : Fin n → Bool => ∀ j ≠ i, x j = y j)
    ⟨fun _ _ _ => rfl, fun h j hj => (h j hj).symm, fun h h' j hj => (h j hj).trans (h' j hj)⟩ p hp
  have g : ∀ x y, glauber p x y = 1 / n * ∑ i, K i x y := fun x y => by
    simp only [glauber, hK]
  refine ⟨fun x y => ?_, fun x => ?_, fun x y => ?_, fun f => ?_⟩
  · rw [g]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (C i).nonneg x y)
  · simp only [g, ← Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => (C i).row x]
    simp [hn'.ne']
  · rw [g, g, mul_left_comm, mul_left_comm (p y), Finset.mul_sum, Finset.mul_sum _ _ (p y)]
    congr 1
    exact Finset.sum_congr rfl fun i _ => (C i).rev x y
  · have e : ∀ x, (glauber p *ᵥ f) x = 1 / n * ∑ i, (K i *ᵥ f) x := fun x => by
      simp only [mulVec, dotProduct, g, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => by ring
    have e2 : ∑ x, p x * f x * (glauber p *ᵥ f) x = 1 / n * ∑ i, ∑ x, p x * f x * (K i *ᵥ f) x := by
      simp only [e, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => by ring
    rw [e2]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (C i).psd f)

end WarmMix

open WarmStart in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_08160_c2.main := by
  refine ⟨?_, ?_, ?_, WarmMix.mix, WarmMix.glauber_chain⟩
  · intro α _ P' P _ _ B ε hB
    exact ⟨test_of_warm, warm_of_test hB⟩
  · intro α _ P₁ P₂ P₃ _ _ _ B₁ B₂ ε₁ ε₂ h1 h2
    exact trans h1 h2
  · intro α β _ _ μ' μ _ _ κ' κ _ _ B₁ B₂ ε₁ ε₂ S h1 h2 h3 h4 h5 h6 h7
    exact cond h1 h2 h3 h4 h5 h6 h7
