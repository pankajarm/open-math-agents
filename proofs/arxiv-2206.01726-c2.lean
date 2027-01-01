import OMAStatements.S_arxiv_2206_01726_c2
import Mathlib

namespace GaussBits
open OMA.S_arxiv_2206_01726_c2 MeasureTheory ProbabilityTheory Matrix

lemma nrm_sq {n : ℕ} (x : Fin n → ℝ) : nrm x ^ 2 = ∑ i, x i ^ 2 := Real.sq_sqrt (by positivity)
lemma nrm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ nrm x := Real.sqrt_nonneg _
lemma nrm_smul {n : ℕ} (t : ℝ) (x : Fin n → ℝ) : nrm (t • x) = |t| * nrm x := by
  unfold nrm
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg t), Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun i _ => by simp [mul_pow]
lemma coord_le {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : |x i| ≤ nrm x :=
  Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
lemma nrm_pos {n : ℕ} {x : Fin n → ℝ} (h : x ≠ 0) : 0 < nrm x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact (abs_pos.2 hi).trans_le (coord_le x i)

/-- A vector orthogonal to the rows `B`, by cofactors. -/
noncomputable def Y {N : ℕ} (B : Fin N → Fin (N + 1) → ℝ) (j : Fin (N + 1)) : ℝ :=
  (Matrix.of (Fin.cons (Pi.single j 1) B : Fin (N + 1) → Fin (N + 1) → ℝ)).det

lemma Y_spec {N : ℕ} (A : Fin (N + 1) → Fin (N + 1) → ℝ) :
    (Matrix.of A) *ᵥ Y (fun i => A i.succ) = (Matrix.of A).det • Pi.single 0 1 := by
  have h : ∀ j, Y (fun i => A i.succ) j = (Matrix.of A).adjugate j 0 := by
    intro j
    rw [adjugate_apply]; unfold Y; congr 1
    ext a b
    refine Fin.cases ?_ (fun a => ?_) a
    · simp
    · simp [updateRow_ne]
  ext i
  have h2 := congrFun (congrFun (mul_adjugate (Matrix.of A)) i) 0
  rw [mul_apply] at h2
  simp only [mulVec, dotProduct, h]
  rw [h2]
  simp [Matrix.one_apply, Pi.single_apply]

/-- The deterministic part. -/
lemma lower {N : ℕ} (A : Fin (N + 1) → Fin (N + 1) → ℝ) {K s p m : ℝ} (hK : 0 < K) (hs : 0 < s)
    (h1 : ((N + 1 : ℕ) : ℝ) / s < ∑ j, A 0 j ^ 2)
    (h2 : (∑ j, A 0 j * Y (fun i => A i.succ) j) ^ 2 ≤ K ^ 2 * ∑ j, Y (fun i => A i.succ) j ^ 2)
    (h : BitsSuffice (Matrix.of A) p m) : m + Real.logb 2 ((N + 1 : ℕ) : ℝ) / 2 - Real.logb 2 (K * √s) ≤ p := by
  have hn : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hr : 0 < nrm (A 0) := by
    have : 0 < nrm (A 0) ^ 2 := by rw [nrm_sq]; exact (by positivity : (0 : ℝ) < _ / s).trans h1
    exact lt_of_le_of_ne (nrm_nonneg _) (fun e => by rw [← e] at this; simp at this)
  have hA0 : nrm (A 0) ^ 2 ≤ nrm (Matrix.of A *ᵥ A 0) := by
    refine le_trans (le_of_eq ?_) ((le_abs_self _).trans (coord_le _ 0))
    rw [nrm_sq]; simp [mulVec, dotProduct, sq]
  have hp2 : (0 : ℝ) < 2 ^ (-p) := by positivity
  by_cases hd : (Matrix.of A).det = 0
  · exfalso
    obtain ⟨z, hz, hAz⟩ := exists_mulVec_eq_zero_iff.2 hd
    have hz0 := nrm_pos hz
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (2 ^ (-m) * nrm (A 0) + 1) / nrm z := ⟨_, rfl⟩
    have ht0 : 0 < t := by rw [ht]; positivity
    have := h (A 0) (A 0 + t • z) (by
      rw [mulVec_add, mulVec_smul, hAz, smul_zero, add_zero, sub_self]
      have : nrm (0 : Fin (N + 1) → ℝ) = 0 := by simp [nrm]
      rw [this]; exact mul_nonneg hp2.le (nrm_nonneg _))
    rw [add_sub_cancel_left, nrm_smul, abs_of_pos ht0, ht, div_mul_cancel₀ _ hz0.ne'] at this
    linarith
  obtain ⟨y, hy⟩ : ∃ y, y = Y (fun i => A i.succ) := ⟨_, rfl⟩
  have hAy := Y_spec A
  rw [← hy] at hAy h2
  have hy0 : 0 < nrm y := by
    refine nrm_pos ?_
    rintro rfl
    have := congrFun hAy 0
    simp at this; exact hd this.symm
  have hdet : |(Matrix.of A).det| ≤ K * nrm y := by
    have e : ∑ j, A 0 j * y j = (Matrix.of A).det := by
      have := congrFun hAy 0
      simpa [mulVec, dotProduct] using this
    rw [e, ← nrm_sq, ← mul_pow] at h2
    exact abs_le_of_sq_le_sq h2 (by positivity)
  have hd0 := abs_pos.2 hd
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 ^ (-p) * nrm (Matrix.of A *ᵥ A 0) / |(Matrix.of A).det| := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg (mul_nonneg hp2.le (nrm_nonneg _)) hd0.le
  have hns : nrm (Pi.single 0 1 : Fin (N + 1) → ℝ) = 1 := by simp [nrm, Pi.single_apply]
  have key := h (A 0) (A 0 + t • y) (by
    rw [mulVec_add, mulVec_smul, hAy, add_sub_cancel_left, smul_smul, nrm_smul, hns, abs_mul, abs_of_nonneg ht0, ht,
      div_mul_cancel₀ _ hd0.ne', mul_one])
  rw [add_sub_cancel_left, nrm_smul, abs_of_nonneg ht0] at key
  have k1 : 2 ^ (-p) * nrm (A 0) ^ 2 / (K * nrm y) ≤ t := by
    rw [ht]
    exact div_le_div₀ (mul_nonneg hp2.le (nrm_nonneg _)) (mul_le_mul_of_nonneg_left hA0 hp2.le) hd0 hdet
  have k2 : 2 ^ (-p) * nrm (A 0) ≤ 2 ^ (-m) * K := by
    have := (mul_le_mul_of_nonneg_right k1 hy0.le).trans key
    rw [show (2 : ℝ) ^ (-p) * nrm (A 0) ^ 2 / (K * nrm y) * nrm y = 2 ^ (-p) * nrm (A 0) / K * nrm (A 0) by
      field_simp] at this
    exact (div_le_iff₀ hK).1 (le_of_mul_le_mul_right this hr)
  have k3 : √((N + 1 : ℕ) : ℝ) ≤ nrm (A 0) * √s := by
    rw [div_lt_iff₀ hs, ← nrm_sq] at h1
    rw [show nrm (A 0) = √(nrm (A 0) ^ 2) from (Real.sqrt_sq hr.le).symm, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt h1.le
  have hss := Real.sqrt_pos.2 hs
  have k4 : (2 : ℝ) ^ (-p) * √((N + 1 : ℕ) : ℝ) ≤ 2 ^ (-m) * (K * √s) := by
    calc _ ≤ 2 ^ (-p) * (nrm (A 0) * √s) := mul_le_mul_of_nonneg_left k3 hp2.le
      _ = 2 ^ (-p) * nrm (A 0) * √s := by ring
      _ ≤ 2 ^ (-m) * K * √s := mul_le_mul_of_nonneg_right k2 hss.le
      _ = _ := by ring
  have k5 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) k4
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_rpow (by norm_num) (by norm_num), Real.logb_rpow (by norm_num) (by norm_num), Real.sqrt_eq_rpow,
    Real.logb_rpow_eq_mul_logb_of_pos hn] at k5
  linarith

noncomputable abbrev gaussRow (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => gaussianReal 0 1

lemma cheb {n : ℕ} (y : Fin n → ℝ) {K : ℝ} (hK : 0 < K) :
    gaussRow n {r | K ^ 2 * ∑ j, y j ^ 2 < (∑ j, r j * y j) ^ 2} ≤ ENNReal.ofReal (1 / K ^ 2) := by
  by_cases hy : y = 0
  · subst hy; simp
  have hy0 := nrm_pos hy
  have hL : ∀ j, MemLp (fun x : ℝ => x * y j) 2 (gaussianReal 0 1) := fun j =>
    (memLp_id_gaussianReal' 2 (by simp)).mul_const _
  have hL2 : ∀ j, MemLp (fun r : Fin n → ℝ => r j * y j) 2 (gaussRow n) := fun j =>
    (hL j).comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) j)
  have hLs : MemLp (fun r : Fin n → ℝ => ∑ j, r j * y j) 2 (gaussRow n) := memLp_finsetSum _ fun j _ => hL2 j
  have hmean : ∫ r, ∑ j, r j * y j ∂(gaussRow n) = 0 := by
    rw [integral_finsetSum _ fun j _ => (hL2 j).integrable one_le_two]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := integral_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1) (i := j) (f := fun x : ℝ => x * y j)
      (by fun_prop)
    rw [this, integral_mul_const, integral_id_gaussianReal, zero_mul]
  have hvar : variance (fun r : Fin n → ℝ => ∑ j, r j * y j) (gaussRow n) = nrm y ^ 2 := by
    have := variance_sum_pi (μ := fun _ : Fin n => gaussianReal 0 1) hL
    have e : (∑ j, fun r : Fin n → ℝ => r j * y j) = fun r : Fin n → ℝ => ∑ j, r j * y j := by
      funext r; simp
    rw [e] at this
    rw [this, nrm_sq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [variance_mul_const, variance_fun_id_gaussianReal]; simp
  have h := meas_ge_le_variance_div_sq hLs (mul_pos hK hy0)
  rw [hmean, hvar] at h
  have e : nrm y ^ 2 / (K * nrm y) ^ 2 = 1 / K ^ 2 := by field_simp
  rw [e] at h
  refine (measure_mono fun r hr => ?_).trans h
  simp only [Set.mem_ofPred_eq, sub_zero] at hr ⊢
  rw [← nrm_sq, ← mul_pow] at hr
  exact (Real.lt_sqrt (by positivity)).2 hr |>.le |> fun h => by rwa [Real.sqrt_sq_eq_abs] at h

lemma laplace {s : ℝ} (hs : 0 < s) : ∫ x, Real.exp (-s * x ^ 2) ∂(gaussianReal 0 1) ≤ 1 / √s := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e : ∀ x : ℝ, gaussianPDFReal 0 1 x • Real.exp (-s * x ^ 2) = (√(2 * Real.pi))⁻¹ * Real.exp (-(s + 1 / 2) * x ^ 2) := by
    intro x
    simp only [gaussianPDFReal, smul_eq_mul, mul_assoc, ← Real.exp_add]
    congr 2
    · simp
    · simp; ring
  simp only [e]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), one_div (√s), ← Real.sqrt_inv]
  apply Real.sqrt_le_sqrt
  rw [inv_mul_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  have hpi := Real.pi_pos
  have : 2 * Real.pi * s⁻¹ * (s + 1 / 2) = 2 * Real.pi + Real.pi * s⁻¹ := by field_simp
  rw [this]
  have : 0 < Real.pi * s⁻¹ := by positivity
  linarith

lemma small {n : ℕ} {s : ℝ} (hs : 0 < s) :
    (gaussRow n).real {r | ∑ j, r j ^ 2 ≤ n / s} ≤ (Real.exp 1 / √s) ^ n := by
  have hpr : ∀ r : Fin n → ℝ, Real.exp (-s * ∑ j, r j ^ 2) = ∏ j, Real.exp (-s * r j ^ 2) := by
    intro r; rw [← Real.exp_sum, Finset.mul_sum]
  have hint : ∫ r, Real.exp (-s * ∑ j, r j ^ 2) ∂(gaussRow n) ≤ (1 / √s) ^ n := by
    simp only [hpr]
    rw [integral_fintype_prod_eq_prod (f := fun _ : Fin n => fun x : ℝ => Real.exp (-s * x ^ 2))]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) (laplace hs) n
  have hi : Integrable (fun r : Fin n → ℝ => Real.exp (-s * ∑ j, r j ^ 2)) (gaussRow n) := by
    refine Integrable.of_bound (by
      have : Continuous fun r : Fin n → ℝ => Real.exp (-s * ∑ j, r j ^ 2) := by fun_prop
      exact this.aestronglyMeasurable) 1 (Filter.Eventually.of_forall fun r => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have : 0 ≤ ∑ j, r j ^ 2 := by positivity
    nlinarith
  have hm := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun r => (Real.exp_pos _).le) hi
    (Real.exp (-(n : ℝ)))
  have hsub : {r : Fin n → ℝ | ∑ j, r j ^ 2 ≤ n / s} ⊆
      {r | Real.exp (-(n : ℝ)) ≤ Real.exp (-s * ∑ j, r j ^ 2)} := by
    intro r hr
    simp only [Set.mem_ofPred_eq] at hr ⊢
    rw [Real.exp_le_exp]
    rw [le_div_iff₀ hs] at hr; linarith
  have h1 := measureReal_mono hsub (μ := gaussRow n)
  have h2 : Real.exp (-(n : ℝ)) * (gaussRow n).real {r | ∑ j, r j ^ 2 ≤ n / s} ≤ (1 / √s) ^ n :=
    (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans (hm.trans hint)
  have e : (Real.exp 1 / √s) ^ n = Real.exp n * (1 / √s) ^ n := by
    rw [div_eq_mul_one_div, mul_pow, ← Real.exp_nat_mul, mul_one]
  rw [e]
  calc _ = Real.exp n * (Real.exp (-(n : ℝ)) * (gaussRow n).real {r | ∑ j, r j ^ 2 ≤ n / s}) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le

end GaussBits

open GaussBits OMA.S_arxiv_2206_01726_c2 MeasureTheory ProbabilityTheory Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2206_01726_c2.main := by
  intro ε hε
  obtain ⟨δ, hδ0, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ ε / 2 :=
    ⟨min 1 (ε / 2), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 1 / √δ := ⟨_, rfl⟩
  have hsδ := Real.sqrt_pos.2 hδ0
  have hK : 0 < K := by rw [hKdef]; positivity
  have hK2 : 1 / K ^ 2 = δ := by rw [hKdef, div_pow, Real.sq_sqrt hδ0.le]; field_simp
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = (Real.exp 1 / δ) ^ 2 := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hsdef]; positivity
  have hs2 : Real.exp 1 / √s = δ := by rw [hsdef, Real.sqrt_sq (by positivity)]; field_simp
  refine ⟨Real.logb 2 (K * √s), fun n hn => ?_⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  let ν : Measure (Fin N → Fin (N + 1) → ℝ) := Measure.pi fun _ => gaussRow (N + 1)
  have hmp : MeasurePreserving (fun A : Fin (N + 1) → Fin (N + 1) → ℝ => (A 0, fun i : Fin N => A i.succ))
      (gaussianMatrix (N + 1)) ((gaussRow (N + 1)).prod ν) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => gaussRow (N + 1)) 0
  let E₁ : Set ((Fin (N + 1) → ℝ) × (Fin N → Fin (N + 1) → ℝ)) :=
    {r : Fin (N + 1) → ℝ | ∑ j, r j ^ 2 ≤ ((N + 1 : ℕ) : ℝ) / s} ×ˢ Set.univ
  let E₂ : Set ((Fin (N + 1) → ℝ) × (Fin N → Fin (N + 1) → ℝ)) :=
    {q | K ^ 2 * ∑ j, Y q.2 j ^ 2 < (∑ j, q.1 j * Y q.2 j) ^ 2}
  have mY : ∀ j, Measurable fun q : (Fin (N + 1) → ℝ) × (Fin N → Fin (N + 1) → ℝ) => Y q.2 j := by
    intro j
    have : Continuous fun q : (Fin (N + 1) → ℝ) × (Fin N → Fin (N + 1) → ℝ) => Y q.2 j := by
      unfold Y
      refine Continuous.matrix_det ?_
      refine continuous_pi fun a => continuous_pi fun b => ?_
      refine Fin.cases ?_ (fun a => ?_) a
      · simpa using continuous_const
      · simp only [Matrix.of_apply, Fin.cons_succ]; fun_prop
    exact this.measurable
  have m1 : MeasurableSet E₁ := (measurableSet_le (by fun_prop) measurable_const).prod MeasurableSet.univ
  have m2 : MeasurableSet E₂ := measurableSet_lt (by fun_prop) (by fun_prop)
  have p1 : (gaussRow (N + 1)).prod ν E₁ ≤ ENNReal.ofReal δ := by
    rw [Measure.prod_prod, measure_univ, mul_one, ← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((small hs).trans ?_)
    rw [hs2]
    exact pow_le_of_le_one hδ0.le hδ1 (by omega)
  have p2 : (gaussRow (N + 1)).prod ν E₂ ≤ ENNReal.ofReal δ := by
    rw [Measure.prod_apply_symm m2]
    calc _ ≤ ∫⁻ _, ENNReal.ofReal δ ∂ν := lintegral_mono fun B => by
            have := cheb (Y B) hK
            rw [hK2] at this; exact this
      _ = _ := by simp
  calc _ ≤ gaussianMatrix (N + 1) ((fun A : Fin (N + 1) → Fin (N + 1) → ℝ => (A 0, fun i : Fin N => A i.succ)) ⁻¹' (E₁ ∪ E₂)) := by
        refine measure_mono fun A hA => ?_
        obtain ⟨p, m, hB, hlt⟩ := hA
        by_contra hc
        simp only [Set.mem_preimage, Set.mem_union, not_or, E₁, E₂, Set.mem_prod, Set.mem_univ, and_true,
          Set.mem_ofPred_eq, not_le, not_lt] at hc
        exact absurd (lower A hK hs hc.1 hc.2 hB) (not_le.2 hlt)
    _ = (gaussRow (N + 1)).prod ν (E₁ ∪ E₂) := hmp.measure_preimage (m1.union m2).nullMeasurableSet
    _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ := (measure_union_le _ _).trans (add_le_add p1 p2)
    _ = ENNReal.ofReal (δ + δ) := (ENNReal.ofReal_add hδ0.le hδ0.le).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
