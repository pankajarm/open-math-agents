import OMAStatements.S_mo_381292
import Mathlib

namespace OMA.W218

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology unitInterval

theorem laplace_gamma {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    ∫ x, Real.exp (-x) ^ k ∂(gammaMeasure α β⁻¹) = (1 + β * (k : ℝ)) ^ (-α) := by
  have hr : 0 < β⁻¹ := inv_pos.mpr hβ
  have hrk : 0 < β⁻¹ + k := by positivity
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul (by
      unfold gammaPDF; fun_prop) (ae_of_all _ fun x => by simp [gammaPDF])]
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    rw [ae_iff]; simp
  have h1 : (fun x : ℝ => (gammaPDF α β⁻¹ x).toReal • Real.exp (-x) ^ k) =ᵐ[volume]
      Set.indicator (Ioi 0) (fun x => β⁻¹ ^ α / Real.Gamma α *
        (x ^ (α - 1) * Real.exp (-((β⁻¹ + k) * x)))) := by
    filter_upwards [hne] with x hx0
    rcases lt_or_gt_of_ne hx0 with hx | hx
    · simp [gammaPDF_of_neg hx, not_lt.mpr hx.le]
    · rw [Set.indicator_of_mem (show x ∈ Ioi 0 from hx),
        gammaPDF_of_nonneg hx.le, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
        ← Real.exp_nat_mul]
      rw [mul_assoc, mul_assoc]
      congr 2
      rw [← Real.exp_add]
      congr 1
      ring
  rw [integral_congr_ae h1, integral_indicator measurableSet_Ioi]
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hα hrk]
  have hG : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
  have : (1 + β * (k:ℝ))⁻¹ = β⁻¹ * (1 / (β⁻¹ + k)) := by
    field_simp
  rw [this, Real.mul_rpow hr.le (by positivity)]
  field_simp

theorem gamma_ae_nonneg {α β : ℝ} : ∀ᵐ x ∂(gammaMeasure α β⁻¹), 0 ≤ x := by
  rw [ae_iff]
  have : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by ext; simp
  rw [this, gammaMeasure, withDensity_apply _ measurableSet_Iio]
  exact lintegral_gammaPDF_of_nonpos le_rfl

theorem pi_ae_nonneg {n : ℕ} (α β : Fin n → ℝ) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) :
    ∀ᵐ x ∂(Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹)), ∀ i, 0 ≤ x i := by
  have : ∀ i, IsProbabilityMeasure (gammaMeasure (α i) (β i)⁻¹) := fun i =>
    isProbabilityMeasure_gammaMeasure (hα i) (inv_pos.mpr (hβ i))
  rw [ae_all_iff]
  intro i
  exact (Measure.tendsto_eval_ae_ae (μ := fun i => gammaMeasure (α i) (β i)⁻¹)).eventually
    gamma_ae_nonneg

theorem factor_mono {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 1) :
    (if x = 0 then 0 else (b - Real.log x) ^ (-a)) ≤
      (if y = 0 then 0 else (b - Real.log y) ^ (-a)) := by
  have hlogy : Real.log y ≤ 0 := Real.log_nonpos (hx.trans hxy) hy
  rcases eq_or_lt_of_le hx with rfl | hx'
  · by_cases hy0 : y = 0
    · simp [hy0]
    · rw [if_pos rfl, if_neg hy0]
      exact Real.rpow_nonneg (by linarith) _
  · rw [if_neg hx'.ne', if_neg (hx'.trans_le hxy).ne']
    apply Real.rpow_le_rpow_of_nonpos (by linarith) _ (by linarith)
    linarith [Real.log_le_log hx' hxy]

theorem factor_nonneg {a b : ℝ} (hb : 0 < b) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ (if x = 0 then 0 else (b - Real.log x) ^ (-a)) := by
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (by linarith [Real.log_nonpos hx hx1]) _

theorem transformed_mono {m : ℕ} (a b : Fin m → ℝ) (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    OMA.S_mo_381292.transformed a b x ≤ OMA.S_mo_381292.transformed a b y := by
  unfold OMA.S_mo_381292.transformed
  apply Finset.prod_le_prod
  · intro j _; exact factor_nonneg (hb j) hx (hxy.trans hy)
  · intro j _; exact factor_mono (ha j) (hb j) hx hxy hy

theorem factor_contOn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (fun x : ℝ => if x = 0 then 0 else (b - Real.log x) ^ (-a)) (Icc 0 1) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx'
  · have hsub : Icc (0:ℝ) 1 ⊆ insert 0 (Ioi 0) := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
    apply ContinuousWithinAt.mono _ hsub
    rw [continuousWithinAt_insert_self]
    show Tendsto _ _ _
    have hl : Tendsto (fun t => b - Real.log t) (𝓝[>] 0) atTop := by
      apply tendsto_atTop_add_const_left
      exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have := (tendsto_rpow_neg_atTop ha).comp hl
    have key : Tendsto (fun x : ℝ => if x = 0 then (0:ℝ) else (b - Real.log x) ^ (-a))
        (𝓝[>] 0) (𝓝 0) := by
      apply this.congr'
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [ht.ne']
    convert key using 2
    simp
  · apply ContinuousAt.continuousWithinAt
    have hc : ContinuousAt (fun t => (b - Real.log t) ^ (-a)) x := by
      apply ContinuousAt.rpow_const
      · exact continuousAt_const.sub (Real.continuousAt_log hx'.ne')
      · left; linarith [Real.log_nonpos hx.1 hx.2]
    apply hc.congr
    filter_upwards [lt_mem_nhds hx'] with t ht
    simp [ht.ne']

noncomputable def hfun {m : ℕ} (a b : Fin m → ℝ) (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) :
    C(I, ℝ) :=
  ⟨fun t => OMA.S_mo_381292.transformed a b t, by
    unfold OMA.S_mo_381292.transformed
    apply continuous_finsetProd
    intro j _
    exact (factor_contOn (ha j) (hb j)).comp_continuous continuous_subtype_val
      (fun t => t.2)⟩

theorem poly_eval_eq {m : ℕ} (a b : Fin m → ℝ) (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (N : ℕ) (t : I) :
    (OMA.S_mo_381292.approximationPoly a b N).eval (t : ℝ) =
      bernsteinApproximation N (hfun a b ha hb) t := by
  rw [bernsteinApproximation.apply, OMA.S_mo_381292.approximationPoly, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, smul_eq_mul, mul_comm]
  rfl

theorem cell_bound {m : ℕ} (a b : Fin m → ℝ) (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (N K : ℕ) (e : ℝ) (hc : OMA.S_mo_381292.certified a b N K e) (z : ℝ) (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) :
    |(OMA.S_mo_381292.approximationPoly a b N).eval z - OMA.S_mo_381292.transformed a b z| ≤ e := by
  obtain ⟨hK, hcell⟩ := hc
  set P := OMA.S_mo_381292.approximationPoly a b N
  have hKr : (0:ℝ) < K := by exact_mod_cast hK
  set j := min (⌊z * K⌋₊) (K - 1) with hj
  have hjK : j < K := by omega
  obtain ⟨h1, h2⟩ := hcell ⟨j, hjK⟩
  simp only at h1 h2
  have hu : (j : ℝ) / K ≤ z := by
    rw [div_le_iff₀ hKr]
    have : (j : ℝ) ≤ ⌊z * K⌋₊ := by exact_mod_cast min_le_left _ _
    exact this.trans (Nat.floor_le (by positivity))
  have hv : z ≤ ((j : ℝ) + 1) / K := by
    rw [le_div_iff₀ hKr]
    rcases le_total (⌊z * K⌋₊) (K - 1) with h | h
    · have : j = ⌊z * K⌋₊ := min_eq_left h
      rw [this]; exact (Nat.lt_floor_add_one _).le
    · have : j = K - 1 := min_eq_right h
      rw [this]
      have : ((K - 1 : ℕ) : ℝ) + 1 = K := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [this]; nlinarith
  have hu0 : (0:ℝ) ≤ (j:ℝ) / K := by positivity
  have hv1 : ((j : ℝ) + 1) / K ≤ 1 := by
    rw [div_le_one hKr]; exact_mod_cast hjK
  have hevalsum : P.eval z = P.sum fun k c => c * z ^ k := Polynomial.eval_eq_sum
  have hhi : P.eval z ≤ OMA.S_mo_381292.polyHi P ((j:ℝ)/K) (((j:ℝ)+1)/K) := by
    rw [hevalsum, OMA.S_mo_381292.polyHi, Polynomial.sum_def, Polynomial.sum_def]
    apply Finset.sum_le_sum
    intro k _
    have p1 : ((j:ℝ)/K) ^ k ≤ z ^ k := pow_le_pow_left₀ hu0 hu k
    have p2 : z ^ k ≤ (((j:ℝ)+1)/K) ^ k := pow_le_pow_left₀ hz0 hv k
    rcases le_total 0 (P.coeff k) with hc | hc
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left p2 hc)
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_left p1 hc)
  have hlo : OMA.S_mo_381292.polyLo P ((j:ℝ)/K) (((j:ℝ)+1)/K) ≤ P.eval z := by
    rw [hevalsum, OMA.S_mo_381292.polyLo, Polynomial.sum_def, Polynomial.sum_def]
    apply Finset.sum_le_sum
    intro k _
    have p1 : ((j:ℝ)/K) ^ k ≤ z ^ k := pow_le_pow_left₀ hu0 hu k
    have p2 : z ^ k ≤ (((j:ℝ)+1)/K) ^ k := pow_le_pow_left₀ hz0 hv k
    rcases le_total 0 (P.coeff k) with hc | hc
    · exact min_le_of_left_le (mul_le_mul_of_nonneg_left p1 hc)
    · exact min_le_of_right_le (mul_le_mul_of_nonpos_left p2 hc)
  have m1 := transformed_mono a b ha hb hu0 hu hz1
  have m2 := transformed_mono a b ha hb hz0 hv hv1
  rw [abs_le]
  constructor <;> linarith

end OMA.W218

open MeasureTheory ProbabilityTheory Filter Set OMA.W218 in
open scoped Topology unitInterval in
theorem OMA.solution : type_of% @OMA.S_mo_381292.main := by
  intro m n a b α β ha hb hα hβ E
  have : ∀ i, IsProbabilityMeasure (gammaMeasure (α i) (β i)⁻¹) := fun i =>
    isProbabilityMeasure_gammaMeasure (hα i) (inv_pos.mpr (hβ i))
  set μ := Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹) with hμ
  let Z : (Fin n → ℝ) → ℝ := fun x => Real.exp (-(∑ i, x i))
  have hZc : Continuous Z := by fun_prop
  have hZ : ∀ᵐ x ∂μ, 0 ≤ Z x ∧ Z x ≤ 1 := by
    filter_upwards [pi_ae_nonneg α β hα hβ] with x hx
    refine ⟨(Real.exp_pos _).le, ?_⟩
    rw [Real.exp_le_one_iff, neg_nonpos]
    exact Finset.sum_nonneg fun i _ => hx i
  set f := hfun a b ha hb
  have hEdef : E = ∫ x, OMA.S_mo_381292.transformed a b (Z x) ∂μ := by
    show (∫ x : Fin n → ℝ, ∏ j, (b j + ∑ i, x i) ^ (-a j) ∂μ) = _
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [OMA.S_mo_381292.transformed, Z, Real.exp_ne_zero]
  have hTmeas : AEStronglyMeasurable (fun x => OMA.S_mo_381292.transformed a b (Z x)) μ := by
    have : (fun x => OMA.S_mo_381292.transformed a b (Z x)) =
        fun x : Fin n → ℝ => ∏ j, (b j + ∑ i, x i) ^ (-a j) := by
      funext x; simp [OMA.S_mo_381292.transformed, Z, Real.exp_ne_zero]
    rw [this]
    exact Measurable.aestronglyMeasurable (by fun_prop)
  have hTint : Integrable (fun x => OMA.S_mo_381292.transformed a b (Z x)) μ := by
    refine Integrable.of_bound hTmeas ‖f‖ ?_
    filter_upwards [hZ] with x hx
    exact ContinuousMap.norm_coe_le_norm f ⟨Z x, hx⟩
  have hPint : ∀ N, Integrable (fun x => (OMA.S_mo_381292.approximationPoly a b N).eval (Z x)) μ := by
    intro N
    refine Integrable.of_bound ((Polynomial.continuous _).comp hZc).aestronglyMeasurable
      ‖bernsteinApproximation N f‖ ?_
    filter_upwards [hZ] with x hx
    have := poly_eval_eq a b ha hb N ⟨Z x, hx⟩
    simp only at this
    rw [this]
    exact ContinuousMap.norm_coe_le_norm _ _
  have hZpow : ∀ k : ℕ, ∫ x, Z x ^ k ∂μ = ∏ i, (1 + β i * (k : ℝ)) ^ (-α i) := by
    intro k
    have : (fun x => Z x ^ k) = fun x : Fin n → ℝ => ∏ i, Real.exp (-(x i)) ^ k := by
      funext x
      simp only [Z]
      rw [Finset.prod_pow, ← Real.exp_sum, Finset.sum_neg_distrib]
    rw [this, integral_fintype_prod_eq_prod (fun i y => Real.exp (-y) ^ k)]
    exact Finset.prod_congr rfl fun i _ => laplace_gamma (hα i) (hβ i) k
  have happrox : ∀ N, OMA.S_mo_381292.approximation a b α β N =
      ∫ x, (OMA.S_mo_381292.approximationPoly a b N).eval (Z x) ∂μ := by
    intro N
    set P := OMA.S_mo_381292.approximationPoly a b N
    simp_rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    rw [integral_finsetSum]
    · unfold OMA.S_mo_381292.approximation
      rw [Polynomial.sum_def]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul, hZpow]
    · intro k _
      refine Integrable.of_bound (by fun_prop) |P.coeff k| ?_
      filter_upwards [hZ] with x hx
      rw [norm_mul, Real.norm_eq_abs, norm_pow, Real.norm_eq_abs, abs_of_nonneg hx.1]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)
  have hbound : ∀ N (C : ℝ), (∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      |(OMA.S_mo_381292.approximationPoly a b N).eval z - OMA.S_mo_381292.transformed a b z| ≤ C) →
      |OMA.S_mo_381292.approximation a b α β N - E| ≤ C := by
    intro N C hC
    rw [happrox, hEdef, ← integral_sub (hPint N) hTint]
    have := norm_integral_le_of_norm_le_const (μ := μ) (C := C)
      (f := fun x => (OMA.S_mo_381292.approximationPoly a b N).eval (Z x) -
        OMA.S_mo_381292.transformed a b (Z x)) (by
        filter_upwards [hZ] with x hx
        exact hC _ hx.1 hx.2)
    simpa using this
  refine ⟨?_, fun N K e hc => hbound N e (cell_bound a b ha hb N K e hc)⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hB := bernsteinApproximation_uniform f
  rw [tendsto_iff_norm_sub_tendsto_zero] at hB
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hB
  rw [Real.norm_eq_abs]
  refine hbound N _ fun z hz0 hz1 => ?_
  have := poly_eval_eq a b ha hb N ⟨z, hz0, hz1⟩
  simp only at this
  rw [this]
  exact ContinuousMap.norm_coe_le_norm (bernsteinApproximation N f - f) ⟨z, hz0, hz1⟩
