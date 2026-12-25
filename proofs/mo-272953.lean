import OMAStatements.S_mo_272953
import Mathlib

namespace OMA_H_S
open MeasureTheory ProbabilityTheory OMA.S_mo_272953
open scoped RealInnerProductSpace MatrixOrder

lemma tail_cdf (q : ℝ) : tail q = 1 - cdf (gaussianReal 0 1) q := by
  have := noAtoms_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [cdf_eq_real, tail, measureReal_congr (Iio_ae_eq_Iic (a := q)).symm, ← Set.compl_Iio,
    probReal_compl_eq_one_sub measurableSet_Iio]

lemma anti : StrictAnti tail := by
  intro a b hab
  have h : tail a = (gaussianReal 0 1).real (Set.Ico a b) + tail b := by
    unfold tail
    rw [← measureReal_union _ measurableSet_Ici, Set.Ico_union_Ici_eq_Ici hab.le]
    exact Set.disjoint_left.2 fun x hx hx' => not_le.2 hx.2 hx'
  have : 0 < (gaussianReal 0 1).real (Set.Ico a b) := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    intro h0
    have := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero h0
    rw [Real.volume_Ico, ENNReal.ofReal_eq_zero] at this
    linarith
  linarith

lemma cont : Continuous tail := by
  have hi := integrable_gaussianPDFReal 0 1
  have h : tail = fun q => tail 0 - ∫ x in (0:ℝ)..q, gaussianPDFReal 0 1 x := by
    funext q
    have e : ∀ r, tail r = ∫ x in Set.Ioi r, gaussianPDFReal 0 1 x := by
      intro r
      rw [tail, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
        ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _),
        integral_Ici_eq_integral_Ioi]
    rw [e, e, ← intervalIntegral.integral_Ioi_sub_Ioi' hi.integrableOn hi.integrableOn]
    ring
  rw [h]
  exact continuous_const.sub (intervalIntegral.continuous_primitive (fun a b => hi.intervalIntegrable) 0)

lemma quant (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) : ∃ q, tail q = ε := by
  have a : Filter.Tendsto tail Filter.atTop (nhds (1 - 1)) := by
    rw [funext tail_cdf]; exact (tendsto_cdf_atTop _).const_sub 1
  have b : Filter.Tendsto tail Filter.atBot (nhds (1 - 0)) := by
    rw [funext tail_cdf]; exact (tendsto_cdf_atBot _).const_sub 1
  rw [sub_self] at a
  rw [sub_zero] at b
  obtain ⟨x, hx⟩ := (a.eventually_lt_const h0).exists
  obtain ⟨y, hy⟩ := (b.eventually_const_lt h1).exists
  exact mem_range_of_exists_le_of_exists_ge cont ⟨x, hx.le⟩ ⟨y, hy.le⟩

lemma tail0 : tail 0 = 1/2 := by
  have := noAtoms_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h : tail 0 = (gaussianReal 0 1).real (Set.Iic 0) := by
    have hm := gaussianReal_map_neg (μ := 0) (v := 1)
    rw [neg_zero] at hm
    unfold tail
    conv_lhs => rw [← hm]
    rw [map_measureReal_apply measurable_neg measurableSet_Ici]
    congr 1
    ext x; simp
  have h2 := tail_cdf 0
  rw [cdf_eq_real, ← h] at h2
  linarith

lemma law {n : ℕ} (m : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef)
    (x : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    (multivariateGaussian m S).real {ξ | b ≤ ⟪ξ, x⟫}
      = (gaussianReal ⟪m, x⟫ (‖root S x‖^2).toNNReal).real (Set.Ici b) := by
  have h := IsGaussian.map_eq_gaussianReal (μ := multivariateGaussian m S) (innerSL ℝ x)
  have hm : ∫ u, innerSL ℝ x u ∂(multivariateGaussian m S) = ⟪m, x⟫ := by
    have := ContinuousLinearMap.integral_comp_comm (innerSL ℝ x)
      (IsGaussian.integrable_id (μ := multivariateGaussian m S))
    simp only [id_eq] at this
    rw [this, integral_id_multivariateGaussian]
    simp [real_inner_comm]
  have hv : Var[innerSL ℝ x; multivariateGaussian m S] = ‖root S x‖^2 := by
    have e : (innerSL ℝ x : EuclideanSpace ℝ (Fin n) → ℝ) = fun u => ⟪x, u⟫ := rfl
    rw [e, ← covarianceBilin_self IsGaussian.memLp_two_id, covarianceBilin_multivariateGaussian hS]
    have hs : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
    have hsa : IsSelfAdjoint (root S) :=
      (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg S)).map (Matrix.toEuclideanCLM (𝕜 := ℝ))
    rw [← real_inner_self_eq_norm_sq]
    have h1 : ⟪root S x, root S x⟫ = ⟪x, root S (root S x)⟫ :=
      hsa.isSymmetric x (root S x)
    have h2 : root S (root S x) = Matrix.toEuclideanCLM (𝕜 := ℝ) S x := by
      conv_rhs => rw [← hs, map_mul]
      rfl
    rw [h1, h2, EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM]
    simp [dotProduct_comm]
  rw [hm, hv] at h
  rw [← h, map_measureReal_apply (innerSL ℝ x).continuous.measurable measurableSet_Ici]
  congr 1
  ext u
  simp [real_inner_comm]

lemma pos {n : ℕ} (m : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef)
    (b q : ℝ) (x : EuclideanSpace ℝ (Fin n)) (hx : root S x ≠ 0) :
    x ∈ feasible m S b (tail q) ↔ q * ‖root S x‖ ≤ b - ⟪m, x⟫ := by
  have hs : 0 < ‖root S x‖ := norm_pos_iff.2 hx
  show (multivariateGaussian m S).real {ξ | b ≤ ⟪ξ, x⟫} ≤ tail q ↔ _
  rw [law m S hS]
  have e : gaussianReal ⟪m, x⟫ (‖root S x‖^2).toNNReal
      = ((gaussianReal 0 1).map (‖root S x‖ * ·)).map (⟪m, x⟫ + ·) := by
    rw [gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · simp
    · ext; simp
  have e2 : (gaussianReal ⟪m, x⟫ (‖root S x‖^2).toNNReal).real (Set.Ici b)
      = tail ((b - ⟪m, x⟫) / ‖root S x‖) := by
    rw [e, map_measureReal_apply (measurable_const_add _) measurableSet_Ici,
      map_measureReal_apply (measurable_const_mul _) (measurableSet_Ici.preimage (measurable_const_add _))]
    unfold tail
    congr 1
    ext z
    simp only [Set.mem_preimage, Set.mem_Ici]
    rw [div_le_iff₀ hs]
    constructor <;> intro h <;> linarith
  rw [e2, anti.le_iff_ge, le_div_iff₀ hs]

lemma zero {n : ℕ} (m : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef)
    (b ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) (h0 : 0 ≤ ε) (h1 : ε < 1) (hx : root S x = 0) :
    x ∈ feasible m S b ε ↔ ⟪m, x⟫ < b := by
  show (multivariateGaussian m S).real {ξ | b ≤ ⟪ξ, x⟫} ≤ ε ↔ _
  rw [law m S hS, hx]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.toNNReal_zero,
    gaussianReal_zero_var, measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
  by_cases h : b ≤ ⟪m, x⟫
  · simp [Set.indicator_of_mem (Set.mem_Ici.2 h), not_lt.2 h, h1]
  · rw [Set.indicator_of_notMem (by simpa using h)]
    simp [h0, not_le.1 h]

end OMA_H_S

open MeasureTheory ProbabilityTheory OMA.S_mo_272953 OMA_H_S
open scoped RealInnerProductSpace MatrixOrder

theorem OMA.solution : type_of% @OMA.S_mo_272953.main := by
  refine ⟨?_, fun n m S hS b q x hx => pos m S hS b q x hx,
    fun n m S hS b ε x h0 h1 hx => zero m S hS b ε x h0 h1 hx, ?_, ?_⟩
  · intro ε h0 h1
    obtain ⟨q, hq⟩ := quant ε h0 h1
    exact ⟨q, hq, fun y hy => anti.injective (hy.trans hq.symm)⟩
  · intro ε h1
    constructor
    · intro H
      by_contra hc
      rw [not_lt] at hc
      have h0 : 0 ≤ ε := by linarith
      obtain ⟨q, hq⟩ := quant ε (by linarith) h1
      have hq0 : q ≤ 0 := by
        rw [← anti.le_iff_ge, tail0, hq]; exact hc
      have hS : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := Matrix.PosSemidef.one
      have hr : ∀ x : EuclideanSpace ℝ (Fin 1), root 1 x = x := by
        intro x; simp [root]
      have hC := H 1 0 1 hS 0
      have mem : ∀ x : EuclideanSpace ℝ (Fin 1), x ≠ 0 → x ∈ feasible 0 1 0 ε := by
        intro x hx
        rw [← hq, pos 0 1 hS 0 q x (by rwa [hr])]
        simp only [inner_zero_left, sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg hq0 (norm_nonneg _)
      have he : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
        intro h
        have := congrArg norm h
        simp at this
      have := hC (mem _ he) (mem _ (neg_ne_zero.2 he)) (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
      rw [smul_neg, add_neg_cancel, zero 0 1 hS 0 ε 0 h0 h1 (by simp)] at this
      simp at this
    · intro h2 n m S hS b
      rcases lt_trichotomy ε 0 with h | h0
      · have : feasible m S b ε = ∅ := by
          ext x
          simp only [feasible, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
          exact lt_of_lt_of_le h measureReal_nonneg
        rw [this]; exact convex_empty
      intro x hx y hy α β hα hβ hab
      rcases hα.eq_or_lt with rfl | hα
      · rw [zero_add] at hab; simpa [hab] using hy
      rcases hβ.eq_or_lt with rfl | hβ
      · rw [add_zero] at hab; simpa [hab] using hx
      have h0' : 0 ≤ ε := by rcases h0 with h | h <;> linarith
      have hlin : ⟪m, α • x + β • y⟫ = α * ⟪m, x⟫ + β * ⟪m, y⟫ := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have hR : root S (α • x + β • y) = α • root S x + β • root S y := by simp
      have hb : α * b + β * b = b := by rw [← add_mul, hab, one_mul]
      rcases h0 with rfl | h0
      · have key : ∀ z, z ∈ feasible m S b 0 → root S z = 0 ∧ ⟪m, z⟫ < b := by
          intro z hz
          by_cases hr : root S z = 0
          · exact ⟨hr, (zero m S hS b 0 z le_rfl one_pos hr).1 hz⟩
          · exfalso
            have hz' : (multivariateGaussian m S).real {ξ | b ≤ ⟪ξ, z⟫} ≤ 0 := hz
            have : z ∈ feasible m S b (tail (max 0 ((b - ⟪m, z⟫)/‖root S z‖ + 1))) :=
              le_trans hz' measureReal_nonneg
            rw [pos m S hS _ _ _ hr] at this
            have hs : 0 < ‖root S z‖ := norm_pos_iff.2 hr
            have := le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le) this
            rw [add_mul, div_mul_cancel₀ _ hs.ne'] at this
            linarith
        obtain ⟨a1, a2⟩ := key x hx
        obtain ⟨c1, c2⟩ := key y hy
        rw [zero m S hS b 0 _ le_rfl one_pos (by rw [hR, a1, c1]; simp), hlin]
        nlinarith [mul_lt_mul_of_pos_left a2 hα, mul_lt_mul_of_pos_left c2 hβ]
      · obtain ⟨q, hq⟩ := quant ε h0 h1
        have hq0 : 0 < q := by
          rw [← anti.lt_iff_gt, tail0, hq]; exact h2
        have key : ∀ z, z ∈ feasible m S b ε → q * ‖root S z‖ ≤ b - ⟪m, z⟫ ∧ 0 < b - ⟪m, z⟫ := by
          intro z hz
          by_cases hr : root S z = 0
          · have := (zero m S hS b ε z h0' h1 hr).1 hz
            rw [hr, norm_zero, mul_zero]
            constructor <;> linarith
          · rw [← hq, pos m S hS _ _ _ hr] at hz
            exact ⟨hz, lt_of_lt_of_le (mul_pos hq0 (norm_pos_iff.2 hr)) hz⟩
        obtain ⟨a1, a2⟩ := key x hx
        obtain ⟨c1, c2⟩ := key y hy
        have hpos : 0 < b - ⟪m, α • x + β • y⟫ := by
          rw [hlin]; nlinarith [mul_pos hα a2, mul_pos hβ c2]
        by_cases hr : root S (α • x + β • y) = 0
        · rw [zero m S hS b ε _ h0' h1 hr]; linarith
        · rw [← hq, pos m S hS _ _ _ hr, hR, hlin]
          have := norm_add_le (α • root S x) (β • root S y)
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hα.le, Real.norm_of_nonneg hβ.le] at this
          nlinarith [mul_le_mul_of_nonneg_left this hq0.le, mul_le_mul_of_nonneg_left a1 hα.le,
            mul_le_mul_of_nonneg_left c1 hβ.le]
  · intro n P _ b ε t x ht hint hle
    have h := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (Filter.Eventually.of_forall fun ξ => (Real.exp_pos (t * (⟪ξ, x⟫ - b))).le) hint 1
    have e : {ξ : EuclideanSpace ℝ (Fin n) | b ≤ ⟪ξ, x⟫} = {ξ | 1 ≤ Real.exp (t * (⟪ξ, x⟫ - b))} := by
      ext ξ
      simp only [Set.mem_setOf_eq, Real.one_le_exp_iff, mul_nonneg_iff_of_pos_left ht, sub_nonneg]
    rw [e]
    rw [one_mul] at h
    exact h.trans hle
