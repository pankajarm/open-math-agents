import OMAStatements.S_mo_492695
import Mathlib

namespace W201mo492695

open MeasureTheory Set OMA.S_mo_492695
open scoped RealInnerProductSpace

noncomputable def mono {N : ℕ} (d : Fin N →₀ ℕ) (y : Space N) : ℝ := ∏ i, y i ^ d i

lemma mono_smul {N : ℕ} (d : Fin N →₀ ℕ) (c : ℝ) (y : Space N) :
    mono d (c • y) = c ^ (∑ i, d i) * mono d y := by
  unfold mono
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

lemma J (q : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ q * Real.exp (-x ^ 2) = (1 / 2) * Real.Gamma (((q : ℝ) + 1) / 2) := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := (q : ℝ)) two_pos
    (by have : (0 : ℝ) ≤ q := Nat.cast_nonneg q; linarith)
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  rw [Real.rpow_natCast, Real.rpow_two]

lemma G1 (k : ℕ) : ∫ x : ℝ, x ^ k * Real.exp (-x ^ 2) = gaussianMoment k := by
  rcases Nat.even_or_odd k with hk | hk
  · have e : (fun x : ℝ => x ^ k * Real.exp (-x ^ 2)) =
        fun x => (fun y : ℝ => y ^ k * Real.exp (-y ^ 2)) |x| := by
      funext x
      simp only [hk.pow_abs, sq_abs]
    rw [e, integral_comp_abs (f := fun y : ℝ => y ^ k * Real.exp (-y ^ 2)), J k]
    unfold gaussianMoment
    rw [hk.neg_one_pow]
    ring
  · have h := integral_neg_eq_self (fun x : ℝ => x ^ k * Real.exp (-x ^ 2)) volume
    simp only [hk.neg_pow, neg_sq, neg_mul, integral_neg] at h
    unfold gaussianMoment
    rw [hk.neg_one_pow]
    linarith

lemma A {N : ℕ} (d : Fin N →₀ ℕ) :
    ∫ x : Space N, mono d x * Real.exp (-‖x‖ ^ 2) = ∏ i, gaussianMoment (d i) := by
  have e : (fun x : Space N => mono d x * Real.exp (-‖x‖ ^ 2)) =
      fun x => ∏ i, (x i ^ d i * Real.exp (-(x i) ^ 2)) := by
    funext x
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_neg_distrib, Real.exp_sum,
      Finset.prod_mul_distrib]
    rfl
  rw [e]
  calc ∫ x : Space N, ∏ i, (x i ^ d i * Real.exp (-(x i) ^ 2))
      = ∫ y : Fin N → ℝ, ∏ i, (y i ^ d i * Real.exp (-(y i) ^ 2)) :=
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin N)).integral_comp'
          (fun y : Fin N → ℝ => ∏ i, (y i ^ d i * Real.exp (-(y i) ^ 2)))
    _ = ∏ i, ∫ t : ℝ, t ^ d i * Real.exp (-t ^ 2) :=
        integral_fintype_prod_eq_prod (fun i (t : ℝ) => t ^ d i * Real.exp (-t ^ 2))
    _ = ∏ i, gaussianMoment (d i) := by simp only [G1]

lemma P {N : ℕ} (hN : 0 < N) (d : Fin N →₀ ℕ) :
    ∫ x : Space N, mono d x * Real.exp (-‖x‖ ^ 2) =
      (∫ u : UnitSphere N, mono d (u : Space N) ∂(volume : Measure (Space N)).toSphere) *
        ((1 / 2) * Real.Gamma (((N : ℝ) + ∑ i, (d i : ℝ)) / 2)) := by
  set k := ∑ i, d i with hk
  have hdim : Module.finrank ℝ (Space N) = N := finrank_euclideanSpace_fin
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : Nontrivial (Space N) := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hdim]; exact hN)
  calc ∫ x : Space N, mono d x * Real.exp (-‖x‖ ^ 2)
      = ∫ x : ({(0 : Space N)}ᶜ : Set (Space N)), mono d x * Real.exp (-‖(x : Space N)‖ ^ 2)
          ∂((volume : Measure (Space N)).comap Subtype.val) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl
          (fun x : Space N => mono d x * Real.exp (-‖x‖ ^ 2)), restrict_compl_singleton]
    _ = ∫ p : UnitSphere N × Ioi (0 : ℝ),
          mono d (p.1 : Space N) * ((p.2 : ℝ) ^ k * Real.exp (-(p.2 : ℝ) ^ 2))
          ∂((volume : Measure (Space N)).toSphere.prod
            (Measure.volumeIoiPow (Module.finrank ℝ (Space N) - 1))) := by
        rw [← ((volume : Measure (Space N)).measurePreserving_homeomorphUnitSphereProd).integral_comp
          (Homeomorph.measurableEmbedding _)]
        congr 1
        funext x
        have hx : ‖(x : Space N)‖ ≠ 0 := by
          have h0 : (x : Space N) ≠ 0 := x.2
          exact norm_ne_zero_iff.mpr h0
        simp only [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe,
          mono_smul, ← hk]
        rw [inv_pow]
        field_simp
    _ = (∫ u : UnitSphere N, mono d (u : Space N) ∂(volume : Measure (Space N)).toSphere) *
          ∫ r : Ioi (0 : ℝ), (r : ℝ) ^ k * Real.exp (-(r : ℝ) ^ 2)
            ∂(Measure.volumeIoiPow (Module.finrank ℝ (Space N) - 1)) :=
        integral_prod_mul (fun u : UnitSphere N => mono d (u : Space N))
          (fun r : Ioi (0 : ℝ) => (r : ℝ) ^ k * Real.exp (-(r : ℝ) ^ 2))
    _ = _ := by
        congr 1
        rw [hdim]
        simp only [Measure.volumeIoiPow, ENNReal.ofReal]
        rw [integral_withDensity_eq_integral_smul
            ((measurable_subtype_coe.pow_const _).real_toNNReal),
          integral_subtype_comap measurableSet_Ioi
            (fun a : ℝ => Real.toNNReal (a ^ (N - 1)) • (a ^ k * Real.exp (-a ^ 2)))]
        rw [setIntegral_congr_fun measurableSet_Ioi (g := fun a : ℝ => a ^ (N - 1 + k) *
          Real.exp (-a ^ 2)) (fun x hx => ?_)]
        · rw [J]
          congr 2
          push_cast [hk, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hN.ne')]
          ring
        · simp only
          rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hx) _), smul_eq_mul,
            pow_add]
          ring

end W201mo492695

open MeasureTheory in
open scoped RealInnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_492695.main := by
  intro N hN u v n m p
  have hint : ∀ x : OMA.S_mo_492695.UnitSphere N,
      (1 + ⟪(u : OMA.S_mo_492695.Space N), (x : OMA.S_mo_492695.Space N)⟫) ^ n *
        (1 + ⟪(v : OMA.S_mo_492695.Space N), (x : OMA.S_mo_492695.Space N)⟫) ^ m =
      ∑ d ∈ p.support, p.coeff d * W201mo492695.mono d (x : OMA.S_mo_492695.Space N) := by
    intro x
    unfold W201mo492695.mono
    rw [← MvPolynomial.eval_eq']
    simp only [p, OMA.S_mo_492695.integrandPolynomial, map_mul, map_pow, map_add, map_one,
      map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X, PiLp.inner_apply]
    simp [mul_comm]
  simp_rw [hint]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [integral_const_mul]
    congr 1
    have h1 := W201mo492695.P hN d
    rw [W201mo492695.A d] at h1
    have hpos : 0 < (1 / 2 : ℝ) * Real.Gamma (((N : ℝ) + ∑ i, (d i : ℝ)) / 2) := by
      apply mul_pos (by norm_num)
      apply Real.Gamma_pos_of_pos
      have : (0 : ℝ) < N := by exact_mod_cast hN
      have : (0 : ℝ) ≤ ∑ i, (d i : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
      linarith
    unfold OMA.S_mo_492695.sphereMoment
    rw [h1, mul_div_cancel_right₀ _ hpos.ne']
  · intro d _
    apply Integrable.const_mul
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold W201mo492695.mono
    fun_prop
