import OMAStatements.S_mo_102857
import Mathlib

namespace OMA.W3040.D

open MeasureTheory OMA.S_mo_102857

theorem quad_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadForm M x = ∑ i, hM.1.eigenvalues i * (hM.1.eigenvectorBasis.repr x i) ^ 2 := by
  set b := hM.1.eigenvectorBasis with hb
  set c := fun i => b.repr x i with hc
  have hx : (WithLp.ofLp x : Fin n → ℝ) = ∑ i, c i • (WithLp.ofLp (b i) : Fin n → ℝ) := by
    conv_lhs => rw [← b.sum_repr x]
    simp [c]
  have hMx : Matrix.mulVec M (WithLp.ofLp x) =
      ∑ i, (c i * hM.1.eigenvalues i) • (WithLp.ofLp (b i) : Fin n → ℝ) := by
    rw [hx, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Matrix.mulVec_smul, hM.1.mulVec_eigenvectorBasis, smul_smul]
  have hdot : ∀ i, dotProduct (WithLp.ofLp x : Fin n → ℝ) (WithLp.ofLp (b i)) = c i := by
    intro i
    simp only [c]
    rw [b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp
  unfold quadForm
  rw [hMx, dotProduct_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [dotProduct_smul, hdot i, smul_eq_mul]
  ring

theorem det_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) (t : ℝ) :
    (1 + t • M).det = ∏ i, (1 + t * hM.eigenvalues i) := by
  have hs := hM.spectral_theorem
  set U := hM.eigenvectorUnitary with hU
  set D := Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues : Fin n → ℝ) with hD
  have hUU : (U : Matrix (Fin n) (Fin n) ℝ) * star (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.coe_mul_star_self U
  have h1 : 1 + t • M = (U : Matrix (Fin n) (Fin n) ℝ) * (1 + t • D) *
      star (U : Matrix (Fin n) (Fin n) ℝ) := by
    conv_lhs => rw [hs]
    rw [Unitary.conjStarAlgAut_apply]
    rw [mul_add, add_mul, mul_one, hUU, Matrix.mul_smul, Matrix.smul_mul]
  have h2 : (U : Matrix (Fin n) (Fin n) ℝ).det * (star (U : Matrix (Fin n) (Fin n) ℝ)).det = 1 := by
    rw [← Matrix.det_mul, hUU, Matrix.det_one]
  have h3 : (1 : Matrix (Fin n) (Fin n) ℝ) + t • D =
      Matrix.diagonal (fun i => 1 + t * hM.eigenvalues i) := by
    ext i j
    simp only [hD, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      Function.comp_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [h1, Matrix.det_mul, Matrix.det_mul, h3, Matrix.det_diagonal]
  calc (U : Matrix (Fin n) (Fin n) ℝ).det * (∏ i, (1 + t * hM.eigenvalues i)) *
        (star (U : Matrix (Fin n) (Fin n) ℝ)).det
      = (∏ i, (1 + t * hM.eigenvalues i)) * ((U : Matrix (Fin n) (Fin n) ℝ).det *
        (star (U : Matrix (Fin n) (Fin n) ℝ)).det) := by ring
    _ = ∏ i, (1 + t * hM.eigenvalues i) := by rw [h2, mul_one]

theorem gauss {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef) (t : ℝ) (ht : 0 ≤ t) :
    ∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-‖x‖ ^ 2) * Real.exp (-(t * quadForm M x)) =
      ∏ i, √(Real.pi / (1 + t * hM.1.eigenvalues i)) := by
  set b := hM.1.eigenvectorBasis with hb
  set lam := hM.1.eigenvalues with hlam
  let e := b.measurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have he : MeasurePreserving e volume volume :=
    b.measurePreserving_measurableEquiv.trans
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n))
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      Real.exp (-‖x‖ ^ 2) * Real.exp (-(t * quadForm M x)) =
        ∏ i, Real.exp (-(1 + t * lam i) * (e x i) ^ 2) := by
    intro x
    have h1 : ‖x‖ ^ 2 = ∑ i, (e x i) ^ 2 := by
      rw [← b.repr.norm_map x, EuclideanSpace.real_norm_sq_eq]
      rfl
    have h2 : quadForm M x = ∑ i, lam i * (e x i) ^ 2 := by
      rw [quad_eq M hM x]
      rfl
    rw [h1, h2, ← Real.exp_add, ← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  simp_rw [hpt]
  rw [he.integral_comp' (fun y : Fin n → ℝ => ∏ i, Real.exp (-(1 + t * lam i) * (y i) ^ 2))]
  rw [integral_fintype_prod_volume_eq_prod (fun i (s : ℝ) => Real.exp (-(1 + t * lam i) * s ^ 2))]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [integral_gaussian]

end OMA.W3040.D

namespace OMA.W3040.D

open MeasureTheory Filter Topology

theorem one_sub_exp_bounds (t a : ℝ) (ht : 0 ≤ t) (ha : 0 ≤ a) :
    0 ≤ 1 - Real.exp (-(t * a)) ∧ 1 - Real.exp (-(t * a)) ≤ t * a ∧
      1 - Real.exp (-(t * a)) ≤ 1 := by
  have h0 : 0 ≤ t * a := mul_nonneg ht ha
  have h1 : Real.exp (-(t * a)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 := Real.add_one_le_exp (-(t * a))
  have h3 := Real.exp_pos (-(t * a))
  refine ⟨by linarith, by linarith, by linarith⟩

theorem sqrt_int (a : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ => t ^ (-(3 : ℝ) / 2) * (1 - Real.exp (-(t * a)))) (Set.Ioi 0) := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hmeas : Measurable (fun t : ℝ => t ^ (-(3 : ℝ) / 2) * (1 - Real.exp (-(t * a)))) := by
    fun_prop
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hg : IntegrableOn (fun t : ℝ => a * t ^ (-(1 : ℝ) / 2)) (Set.Ioc 0 1) := by
      have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(1 : ℝ) / 2)
        (by norm_num)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at this
      exact this.const_mul a
    refine hg.mono' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ (fun t ht => ?_))
    have ht0 : 0 < t := ht.1
    obtain ⟨h1, h2, _⟩ := one_sub_exp_bounds t a ht0.le ha
    have hr : t ^ (-(3 : ℝ) / 2) * t = t ^ (-(1 : ℝ) / 2) := by
      rw [← Real.rpow_add_one ht0.ne']
      norm_num
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) h1)]
    calc t ^ (-(3 : ℝ) / 2) * (1 - Real.exp (-(t * a))) ≤ t ^ (-(3 : ℝ) / 2) * (t * a) :=
          mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg ht0.le _)
      _ = a * (t ^ (-(3 : ℝ) / 2) * t) := by ring
      _ = a * t ^ (-(1 : ℝ) / 2) := by rw [hr]
  · have hg : IntegrableOn (fun t : ℝ => t ^ (-(3 : ℝ) / 2)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
    refine hg.mono' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ (fun t ht => ?_))
    have ht0 : 0 < t := lt_trans one_pos ht
    obtain ⟨h1, _, h3⟩ := one_sub_exp_bounds t a ht0.le ha
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) h1)]
    calc t ^ (-(3 : ℝ) / 2) * (1 - Real.exp (-(t * a))) ≤ t ^ (-(3 : ℝ) / 2) * 1 :=
          mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg ht0.le _)
      _ = t ^ (-(3 : ℝ) / 2) := mul_one _

theorem sqrt_val (a : ℝ) (ha : 0 ≤ a) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (-(3 : ℝ) / 2) * (1 - Real.exp (-(t * a))) =
      2 * √Real.pi * √a := by
  rcases ha.eq_or_lt with h0 | hpos
  · subst h0
    simp
  have hu : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t => 1 - Real.exp (-(t * a)))
      (a * Real.exp (-(x * a))) x := by
    intro x _
    exact ((((hasDerivAt_id' x).mul_const a).neg.exp).const_sub 1).congr_deriv
      (by simp only [Pi.neg_apply]; ring)
  have hv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => -2 * t ^ (-(1 : ℝ) / 2))
      (x ^ (-(3 : ℝ) / 2)) x := by
    intro x hx
    have := (Real.hasDerivAt_rpow_const (x := x) (p := -(1 : ℝ) / 2)
      (Or.inl (ne_of_gt hx))).const_mul (-2)
    refine this.congr_deriv ?_
    rw [show -(1 : ℝ) / 2 - 1 = -(3 : ℝ) / 2 by norm_num]
    ring
  have huv' : IntegrableOn ((fun t => 1 - Real.exp (-(t * a))) * fun t : ℝ => t ^ (-(3 : ℝ) / 2))
      (Set.Ioi 0) := by
    refine (sqrt_int a ha).congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply]
    ring
  have hu'v : IntegrableOn ((fun t => a * Real.exp (-(t * a))) * fun t : ℝ => -2 * t ^ (-(1 : ℝ) / 2))
      (Set.Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1 : ℝ) / 2) (b := a)
      (by norm_num) one_pos hpos
    have h2 : IntegrableOn (fun x : ℝ => -2 * a * (x ^ (-(1 : ℝ) / 2) * Real.exp (-a * x ^ (1 : ℝ))))
        (Set.Ioi 0) := Integrable.const_mul this (-2 * a)
    refine h2.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply, Real.rpow_one]
    ring_nf
  have h_zero : Tendsto ((fun t => 1 - Real.exp (-(t * a))) * fun t : ℝ => -2 * t ^ (-(1 : ℝ) / 2))
      (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ => 2 * a * t ^ ((1 : ℝ) / 2)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => 2 * a * t ^ ((1 : ℝ) / 2)) :=
        continuous_const.mul (Real.continuous_rpow_const (by norm_num))
      have := hc.tendsto 0
      rw [Real.zero_rpow (by norm_num), mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    obtain ⟨h1, h2, _⟩ := one_sub_exp_bounds t a ht0.le hpos.le
    have hr : t * t ^ (-(1 : ℝ) / 2) = t ^ ((1 : ℝ) / 2) := by
      rw [mul_comm, ← Real.rpow_add_one ht0.ne']
      norm_num
    simp only [Pi.mul_apply]
    have hn : ‖(1 - Real.exp (-(t * a))) * (-2 * t ^ (-(1 : ℝ) / 2))‖ =
        (1 - Real.exp (-(t * a))) * (2 * t ^ (-(1 : ℝ) / 2)) := by
      have hr0 := Real.rpow_nonneg ht0.le (-(1 : ℝ) / 2)
      rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h1 (by linarith))]
      ring
    rw [hn]
    calc (1 - Real.exp (-(t * a))) * (2 * t ^ (-(1 : ℝ) / 2)) ≤ (t * a) * (2 * t ^ (-(1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 2 * a * (t * t ^ (-(1 : ℝ) / 2)) := by ring
      _ = 2 * a * t ^ ((1 : ℝ) / 2) := by rw [hr]
  have h_infty : Tendsto ((fun t => 1 - Real.exp (-(t * a))) * fun t : ℝ => -2 * t ^ (-(1 : ℝ) / 2))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ => 2 * t ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (y := (1 : ℝ) / 2) (by norm_num)).const_mul 2
      rw [mul_zero] at this
      refine this.congr (fun t => ?_)
      norm_num
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with t ht0
    obtain ⟨h1, _, h3⟩ := one_sub_exp_bounds t a ht0.le hpos.le
    simp only [Pi.mul_apply]
    have hn : ‖(1 - Real.exp (-(t * a))) * (-2 * t ^ (-(1 : ℝ) / 2))‖ =
        (1 - Real.exp (-(t * a))) * (2 * t ^ (-(1 : ℝ) / 2)) := by
      have hr0 := Real.rpow_nonneg ht0.le (-(1 : ℝ) / 2)
      rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h1 (by linarith))]
      ring
    rw [hn]
    calc (1 - Real.exp (-(t * a))) * (2 * t ^ (-(1 : ℝ) / 2)) ≤ 1 * (2 * t ^ (-(1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = 2 * t ^ (-(1 : ℝ) / 2) := one_mul _
  have key := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h_zero h_infty
  have hswap : ∫ t in Set.Ioi (0 : ℝ), t ^ (-(3 : ℝ) / 2) * (1 - Real.exp (-(t * a))) =
      ∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-(t * a))) * t ^ (-(3 : ℝ) / 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    ring
  rw [hswap, key]
  have hG := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := a) (by norm_num) hpos
  have e3 : ∫ t in Set.Ioi (0 : ℝ), a * Real.exp (-(t * a)) * (-2 * t ^ (-(1 : ℝ) / 2)) =
      -2 * a * ∫ t in Set.Ioi (0 : ℝ), t ^ ((1 : ℝ) / 2 - 1) * Real.exp (-(a * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    rw [show (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 by norm_num, mul_comm a t]
    ring
  rw [e3, hG, Real.Gamma_one_half_eq]
  have e1 : (1 / a) ^ ((1 : ℝ) / 2) = 1 / √a := by
    rw [← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv, one_div]
  have e2 : a = √a * √a := (Real.mul_self_sqrt ha).symm
  have hsa : 0 < √a := Real.sqrt_pos.2 hpos
  rw [e1]
  calc 0 - 0 - -2 * a * (1 / √a * √Real.pi) = 2 * √Real.pi * (a / √a) := by ring
    _ = 2 * √Real.pi * √a := by rw [Real.div_sqrt]

end OMA.W3040.D

namespace OMA.W3040.D

open MeasureTheory OMA.S_mo_102857

theorem quad_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadForm M (c • x) = c ^ 2 * quadForm M x := by
  unfold quadForm
  simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

theorem quad_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ quadForm M x := by
  rw [quad_eq M hM x]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hM.eigenvalues_nonneg i) (sq_nonneg _))

theorem quad_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadForm M x ≤ (∑ i, hM.1.eigenvalues i) * ‖x‖ ^ 2 := by
  rw [quad_eq M hM x, Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => ?_)
  apply mul_le_mul_of_nonneg_left _ (hM.eigenvalues_nonneg i)
  rw [← hM.1.eigenvectorBasis.repr.norm_map x, EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (f := fun j => (hM.1.eigenvectorBasis.repr x j) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem quad_cont {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) => quadForm M x) := by
  unfold quadForm
  fun_prop

theorem radial_int (k : ℕ) (g : ℝ → ℝ) :
    ∫ r, g r.1 ∂(Measure.volumeIoiPow k) = ∫ r in Set.Ioi (0 : ℝ), r ^ k * g r := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi fun a => Real.toNNReal (a ^ k) • g a,
    setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_]
  · rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hx.out.le _), smul_eq_mul]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

theorem gamma_part (n : ℕ) (hn : 1 ≤ n) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ (n - 1) * (Real.exp (-r ^ 2) * r) =
      Real.Gamma (((n : ℝ) + 1) / 2) / 2 := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := (n : ℝ)) two_pos (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)
  have e : ∫ r in Set.Ioi (0 : ℝ), r ^ (n - 1) * (Real.exp (-r ^ 2) * r) =
      ∫ r in Set.Ioi (0 : ℝ), r ^ (n : ℝ) * Real.exp (-r ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
    rw [Real.rpow_natCast, Real.rpow_two]
    have : r ^ (n - 1) * r = r ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    calc r ^ (n - 1) * (Real.exp (-r ^ 2) * r) = r ^ (n - 1) * r * Real.exp (-r ^ 2) := by ring
      _ = r ^ n * Real.exp (-r ^ 2) := by rw [this]
  rw [e, h]
  ring

theorem polar {n : ℕ} (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef) :
    ∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-‖x‖ ^ 2) * √(quadForm M x) =
      sphereIntegral n M * (Real.Gamma (((n : ℝ) + 1) / 2) / 2) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hdim]; omega)
  set E := EuclideanSpace ℝ (Fin n)
  let F : E → ℝ := fun x => Real.exp (-‖x‖ ^ 2) * √(quadForm M x)
  let G : (Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ)) → ℝ :=
    fun p => √(quadForm M p.1.1) * (Real.exp (-(p.2.1) ^ 2) * p.2.1)
  have hFG : ∀ x : ({0}ᶜ : Set E), F x.1 = G (homeomorphUnitSphereProd E x) := by
    intro x
    have hx0 : x.1 ≠ 0 := x.2
    have hnx : 0 < ‖x.1‖ := norm_pos_iff.2 hx0
    simp only [F, G, homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
    rw [quad_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.2 hnx.le)]
    field_simp
  calc ∫ x : E, Real.exp (-‖x‖ ^ 2) * √(quadForm M x)
      = ∫ x : ({0}ᶜ : Set E), F x.1 ∂(volume.comap Subtype.val) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl, MeasureTheory.restrict_compl_singleton]
    _ = ∫ x : ({0}ᶜ : Set E), G (homeomorphUnitSphereProd E x) ∂(volume.comap Subtype.val) := by
        congr 1
        funext x
        exact hFG x
    _ = ∫ p, G p ∂((volume : Measure E).toSphere.prod
          (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) :=
        (Measure.measurePreserving_homeomorphUnitSphereProd volume).integral_comp
          (Homeomorph.measurableEmbedding _) G
    _ = (∫ u, √(quadForm M u.1) ∂(volume : Measure E).toSphere) *
          ∫ r, Real.exp (-(r.1) ^ 2) * r.1 ∂(Measure.volumeIoiPow (Module.finrank ℝ E - 1)) :=
        integral_prod_mul (fun u : Metric.sphere (0 : E) 1 => √(quadForm M u.1))
          (fun r : Set.Ioi (0 : ℝ) => Real.exp (-(r.1) ^ 2) * r.1)
    _ = sphereIntegral n M * (Real.Gamma (((n : ℝ) + 1) / 2) / 2) := by
        rw [radial_int (Module.finrank ℝ E - 1) (fun r => Real.exp (-r ^ 2) * r), hdim,
          gamma_part n hn]
        rfl

theorem integrable_F {n : ℕ} (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) => Real.exp (-‖x‖ ^ 2) * √(quadForm M x)) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hdim]; omega)
  have hrad : Integrable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ * Real.exp (-‖x‖ ^ 2)) := by
    have := (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (f := fun y : ℝ => y * Real.exp (-y ^ 2))).2
    apply this
    rw [hdim]
    have h2 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 2) (b := 1)
      (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith) two_pos one_pos
    refine h2.congr_fun (fun r hr => ?_) measurableSet_Ioi
    have hr0 : 0 < r := hr
    simp only [smul_eq_mul]
    rw [Real.rpow_natCast, Real.rpow_two]
    have : r ^ (n - 1) * r = r ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    calc r ^ n * Real.exp (-1 * r ^ 2) = r ^ (n - 1) * r * Real.exp (-r ^ 2) := by
          rw [this]; ring_nf
      _ = r ^ (n - 1) * (r * Real.exp (-r ^ 2)) := by ring
  set Λ := ∑ i, hM.1.eigenvalues i
  have hΛ : 0 ≤ Λ := Finset.sum_nonneg (fun i _ => hM.eigenvalues_nonneg i)
  refine Integrable.mono' (hrad.const_mul (√Λ)) ?_ (ae_of_all _ (fun x => ?_))
  · have := quad_cont M
    exact (by fun_prop : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
      Real.exp (-‖x‖ ^ 2) * √(quadForm M x))).aestronglyMeasurable
  · have hq := quad_le M hM x
    have hq0 := quad_nonneg M hM x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))]
    have hs : √(quadForm M x) ≤ √Λ * ‖x‖ := by
      rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul hΛ]
      exact Real.sqrt_le_sqrt hq
    calc Real.exp (-‖x‖ ^ 2) * √(quadForm M x) ≤ Real.exp (-‖x‖ ^ 2) * (√Λ * ‖x‖) :=
          mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
      _ = √Λ * (‖x‖ * Real.exp (-‖x‖ ^ 2)) := by ring

end OMA.W3040.D

namespace OMA.W3040.D

open MeasureTheory OMA.S_mo_102857

theorem gauss_ratio {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef) (t : ℝ)
    (ht : 0 ≤ t) :
    ∏ i, √(Real.pi / (1 + t * hM.1.eigenvalues i)) =
      √Real.pi ^ n * (1 + t • M).det ^ (-(1 : ℝ) / 2) := by
  rw [det_eq M hM.1 t, ← Real.finsetProd_rpow _ _ (fun i _ => by
    have := hM.eigenvalues_nonneg i
    positivity)]
  rw [show √Real.pi ^ n = ∏ _i : Fin n, √Real.pi by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have hl := hM.eigenvalues_nonneg i
  have ha : 0 < 1 + t * hM.1.eigenvalues i := by positivity
  rw [Real.sqrt_div' _ ha.le, Real.sqrt_eq_rpow (1 + t * hM.1.eigenvalues i), div_eq_mul_inv,
    ← Real.rpow_neg ha.le]
  norm_num

theorem gauss_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef) :
    ∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-‖x‖ ^ 2) = √Real.pi ^ n := by
  have h := gauss M hM 0 le_rfl
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, add_zero, div_one] at h
  rw [h]
  simp

theorem int_gauss {n : ℕ} (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef) (t : ℝ)
    (ht : 0 ≤ t) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      Real.exp (-‖x‖ ^ 2) * Real.exp (-(t * quadForm M x))) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hdim]; omega)
  have h0 : Integrable (fun x : EuclideanSpace ℝ (Fin n) => Real.exp (-‖x‖ ^ 2)) := by
    apply (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (f := fun y : ℝ => Real.exp (-y ^ 2))).2
    rw [hdim]
    have h2 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := ((n : ℝ) - 1)) (p := 2) (b := 1)
      (by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          linarith) two_pos one_pos
    refine h2.congr_fun (fun r _ => ?_) measurableSet_Ioi
    simp only [smul_eq_mul]
    rw [show ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hn, Nat.cast_one],
      Real.rpow_natCast, Real.rpow_two]
    ring_nf
  have hq := quad_cont M
  refine h0.mono' (by fun_prop : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
      Real.exp (-‖x‖ ^ 2) * Real.exp (-(t * quadForm M x)))).aestronglyMeasurable
    (ae_of_all _ (fun x => ?_))
  have hq0 := quad_nonneg M hM x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have : Real.exp (-(t * quadForm M x)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  calc Real.exp (-‖x‖ ^ 2) * Real.exp (-(t * quadForm M x)) ≤ Real.exp (-‖x‖ ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
    _ = Real.exp (-‖x‖ ^ 2) := mul_one _

theorem inner_x {n : ℕ} (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef) (t : ℝ)
    (ht : 0 < t) :
    ∫ x : EuclideanSpace ℝ (Fin n), t ^ (-(3 : ℝ) / 2) *
      (Real.exp (-‖x‖ ^ 2) * (1 - Real.exp (-(t * quadForm M x)))) =
      √Real.pi ^ n * radialIntegrand M t := by
  have i0 := int_gauss hn M hM 0 le_rfl
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at i0
  have i1 := int_gauss hn M hM t ht.le
  have e : (fun x : EuclideanSpace ℝ (Fin n) => t ^ (-(3 : ℝ) / 2) *
      (Real.exp (-‖x‖ ^ 2) * (1 - Real.exp (-(t * quadForm M x))))) =
      fun x => t ^ (-(3 : ℝ) / 2) * (Real.exp (-‖x‖ ^ 2) -
        Real.exp (-‖x‖ ^ 2) * Real.exp (-(t * quadForm M x))) := by
    funext x
    ring
  rw [e, integral_const_mul, integral_sub i0 i1, gauss_zero M hM, gauss M hM t ht.le,
    gauss_ratio M hM t ht.le]
  unfold radialIntegrand
  ring

theorem final : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ), M.PosSemidef →
    MeasureTheory.IntegrableOn (radialIntegrand M) (Set.Ioi 0) ∧
    sphereIntegral n M =
      Real.pi ^ (((n : ℝ) - 1) / 2) / Real.Gamma (((n : ℝ) + 1) / 2) *
        ∫ t in Set.Ioi (0 : ℝ), radialIntegrand M t := by
  intro n M hM
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    have hr : radialIntegrand M = fun _ => 0 := by
      funext t
      unfold radialIntegrand
      rw [Matrix.det_isEmpty, Real.one_rpow]
      ring
    have hs : sphereIntegral 0 M = 0 := by
      unfold sphereIntegral sphereMeasure
      have : (volume : Measure (EuclideanSpace ℝ (Fin 0))).toSphere = 0 := by
        rw [Measure.toSphere_eq_zero_iff_finrank, finrank_euclideanSpace_fin]
      rw [this, integral_zero_measure]
    refine ⟨?_, ?_⟩
    · rw [hr]
      exact integrableOn_zero
    · rw [hs, hr]
      simp
  have hn : 1 ≤ n := hnpos
  set μt : Measure ℝ := volume.restrict (Set.Ioi 0) with hμt
  let Φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p => p.1 ^ (-(3 : ℝ) / 2) *
    (Real.exp (-‖p.2‖ ^ 2) * (1 - Real.exp (-(p.1 * quadForm M p.2))))
  have hq := quad_cont M
  have hΦmeas : Measurable Φ := by
    simp only [Φ]
    fun_prop
  have hsec : ∀ x : EuclideanSpace ℝ (Fin n),
      Integrable (fun t => Φ (t, x)) μt ∧
      ∫ t, Φ (t, x) ∂μt = 2 * √Real.pi * (Real.exp (-‖x‖ ^ 2) * √(quadForm M x)) := by
    intro x
    have hq0 := quad_nonneg M hM x
    have hI := sqrt_int (quadForm M x) hq0
    have hV := sqrt_val (quadForm M x) hq0
    have e : (fun t => Φ (t, x)) = fun t => Real.exp (-‖x‖ ^ 2) *
        (t ^ (-(3 : ℝ) / 2) * (1 - Real.exp (-(t * quadForm M x)))) := by
      funext t
      simp only [Φ]
      ring
    rw [e]
    refine ⟨Integrable.const_mul hI _, ?_⟩
    rw [integral_const_mul, hV]
    ring
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin n),
      ∫ t, ‖Φ (t, x)‖ ∂μt = ∫ t, Φ (t, x) ∂μt := by
    intro x
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : 0 < t := ht
    have hq0 := quad_nonneg M hM x
    obtain ⟨h1, _, _⟩ := one_sub_exp_bounds t (quadForm M x) ht0.le hq0
    rw [Real.norm_eq_abs, abs_of_nonneg]
    simp only [Φ]
    have := Real.rpow_nonneg ht0.le (-(3 : ℝ) / 2)
    positivity
  have hΦint : Integrable Φ (μt.prod volume) := by
    rw [integrable_prod_iff' hΦmeas.aestronglyMeasurable]
    refine ⟨ae_of_all _ (fun x => (hsec x).1), ?_⟩
    have hF := (integrable_F hn M hM).const_mul (2 * √Real.pi)
    refine hF.congr (ae_of_all _ (fun x => ?_))
    simp only
    rw [hnorm x, (hsec x).2]
  have hswap := integral_integral_swap (f := fun t x => Φ (t, x)) hΦint
  have hR : ∫ x, ∫ t, Φ (t, x) ∂μt ∂volume =
      2 * √Real.pi * (sphereIntegral n M * (Real.Gamma (((n : ℝ) + 1) / 2) / 2)) := by
    rw [← polar hn M hM, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ (fun x => (hsec x).2))
  have hLfun : ∀ t ∈ Set.Ioi (0 : ℝ),
      ∫ x, Φ (t, x) ∂volume = √Real.pi ^ n * radialIntegrand M t := by
    intro t ht
    exact inner_x hn M hM t ht
  have hL : ∫ t, ∫ x, Φ (t, x) ∂volume ∂μt = √Real.pi ^ n * ∫ t in Set.Ioi (0 : ℝ), radialIntegrand M t := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi hLfun
  have hpi : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hpin : 0 < √Real.pi ^ n := pow_pos hpi n
  have hG : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  refine ⟨?_, ?_⟩
  · have h1 := hΦint.integral_prod_left
    have h2 : IntegrableOn (fun t => (√Real.pi ^ n)⁻¹ * ∫ x, Φ (t, x) ∂volume) (Set.Ioi 0) :=
      h1.const_mul _
    refine h2.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only
    rw [hLfun t ht]
    field_simp
  · have key : √Real.pi ^ n * ∫ t in Set.Ioi (0 : ℝ), radialIntegrand M t =
        2 * √Real.pi * (sphereIntegral n M * (Real.Gamma (((n : ℝ) + 1) / 2) / 2)) := by
      rw [← hL, hswap, hR]
    have hpow : Real.pi ^ (((n : ℝ) - 1) / 2) = √Real.pi ^ n / √Real.pi := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le,
        ← Real.rpow_sub Real.pi_pos]
      congr 1
      ring
    rw [hpow]
    rw [← hμt] at key
    field_simp
    linear_combination (-1 : ℝ) * key

end OMA.W3040.D

theorem OMA.solution : type_of% @OMA.S_mo_102857.main := OMA.W3040.D.final
