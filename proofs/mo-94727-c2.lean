import OMAStatements.S_mo_94727_c2
import Mathlib

/-!
# Proof for mo-94727-c2

Contributed under `@pankajarm`.
Conjunct 1 adapts the proof of `mo-94727` by `@vadimloginov` (PR #257801, proving the parent
statement by `@evnsnclr`, PR #253827).
Conjunct 2 derives the exact corner-atom first-variation formula for any `Square`.
Conjunct 3 rules out a literal constant vector generalized mean curvature for any nontrivial `C¹`
closed unit-speed curve in `ℝ²`.
Conjunct 4 proves smooth connected 2D Alexandrov / Hopf circle rigidity for simple `C²` periodic
unit-speed curves with constant scalar generalized mean curvature.
Conjunct 5 proves the finite-perimeter, constant generalized mean curvature, Gauss-Green divergence
theorem, and non-ball properties for every `EqualBallFamily`, together with the explicit singular
compact path-connected two-tangent-unit-disks counterexample of density 2 at the origin.
-/

namespace OMA.P_mo_94727_c2

open OMA.S_mo_94727_c2 MeasureTheory Set Filter

/-! ## Section 1 - Conjuncts 1 and 2 (Square non-existence and corner-atom formula) -/

private lemma edge_norm (S : Square) (i : Fin 4) : ‖S.edgeTangent i‖ = 1 := by
  fin_cases i <;> simp [Square.edgeTangent, S.norm_u, S.norm_v]

private lemma no_corner_atom (S : Square) : S.lengthMeasure {S.corner} = 0 := by
  rw [Square.lengthMeasure, Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hc : Continuous (S.edgePoint i) := by
    unfold Square.edgePoint
    fun_prop
  rw [Measure.map_apply hc.measurable (measurableSet_singleton _)]
  have hne : S.edgeTangent i ≠ 0 := by
    intro h
    have hn := edge_norm S i
    rw [h, norm_zero] at hn
    norm_num at hn
  have hinj : Function.Injective (S.edgePoint i) := by
    intro a b hab
    apply smul_left_injective ℝ hne
    exact add_left_cancel hab
  exact ((Set.subsingleton_singleton.preimage hinj) :
    (S.edgePoint i ⁻¹' {S.corner}).Subsingleton).measure_zero _

private lemma edge_ftc (S : Square) (g : Plane → Plane) (hg : ContDiff ℝ 1 g) (i : Fin 4) :
    (∫ t in Icc 0 S.side,
      inner ℝ (S.edgeTangent i) (fderiv ℝ g (S.edgePoint i t) (S.edgeTangent i))) =
      inner ℝ (S.edgeTangent i) (g (S.edgePoint i S.side)) -
      inner ℝ (S.edgeTangent i) (g (S.edgePoint i 0)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le S.side_pos.le]
  have hp : ∀ t, HasDerivAt (S.edgePoint i) (S.edgeTangent i) t := by
    intro t
    change HasDerivAt (fun t => S.edgeStart i + t • S.edgeTangent i) (S.edgeTangent i) t
    simpa only [id_eq, one_smul] using
      (((hasDerivAt_id t).smul_const (S.edgeTangent i)).const_add (S.edgeStart i))
  have hd : ∀ t, HasDerivAt (fun s => inner ℝ (S.edgeTangent i) (g (S.edgePoint i s)))
      (inner ℝ (S.edgeTangent i) (fderiv ℝ g (S.edgePoint i t) (S.edgeTangent i))) t := by
    intro t
    have h := ((hg.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t (hp t)
    simpa [Function.comp_def] using (hasDerivAt_const t (S.edgeTangent i)).inner ℝ h
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
  have hc : Continuous (S.edgePoint i) := by
    unfold Square.edgePoint
    fun_prop
  exact (continuous_const.inner
    (((hg.continuous_fderiv one_ne_zero).comp hc).clm_apply continuous_const)).intervalIntegrable _ _

private noncomputable def sqBump (S : Square) (n : ℕ) : ContDiffBump S.corner where
  rIn := S.side / ((n : ℝ) + 1) / 2
  rOut := S.side / ((n : ℝ) + 1)
  rIn_pos := by
    have := S.side_pos
    positivity
  rIn_lt_rOut := by
    have h : 0 < S.side / ((n : ℝ) + 1) := by
      have := S.side_pos
      positivity
    linarith

private noncomputable def sqField (S : Square) (n : ℕ) (x : Plane) : Plane :=
  sqBump S n x • S.u

private lemma sqField_smooth (S : Square) (n : ℕ) : ContDiff ℝ 1 (sqField S n) :=
  (sqBump S n).contDiff.smul contDiff_const

private lemma sqField_compact (S : Square) (n : ℕ) : HasCompactSupport (sqField S n) :=
  (sqBump S n).hasCompactSupport.smul_right

private lemma sqField_corner (S : Square) (n : ℕ) : sqField S n S.corner = S.u := by
  unfold sqField
  rw [(sqBump S n).one_of_mem_closedBall (Metric.mem_closedBall_self (sqBump S n).rIn_pos.le),
    one_smul]

private lemma sqField_zero (S : Square) (n : ℕ) {x : Plane} (hx : S.side ≤ dist x S.corner) :
    sqField S n x = 0 := by
  unfold sqField
  rw [(sqBump S n).zero_of_le_dist ?_, zero_smul]
  change S.side / ((n : ℝ) + 1) ≤ dist x S.corner
  apply le_trans _ hx
  apply div_le_self S.side_pos.le
  have h : (0 : ℝ) ≤ n := by positivity
  linarith

private lemma sqField_variation (S : Square) (n : ℕ) : S.firstVariation (sqField S n) = -1 := by
  have hu : sqField S n (S.corner + S.side • S.u) = 0 := by
    apply sqField_zero
    simp [dist_eq_norm, S.norm_u, abs_of_pos S.side_pos, norm_smul]
  have hv : sqField S n (S.corner + S.side • S.v) = 0 := by
    apply sqField_zero
    simp [dist_eq_norm, S.norm_v, abs_of_pos S.side_pos, norm_smul]
  have huv : sqField S n (S.corner + S.side • S.v + S.side • S.u) = 0 := by
    apply sqField_zero
    rw [add_assoc, dist_eq_norm, add_sub_cancel_left]
    have ho : inner ℝ (S.side • S.v) (S.side • S.u) = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm S.u S.v, S.orthogonal]
      ring
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_real ho
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos S.side_pos, S.norm_v, S.norm_u] at h
    nlinarith [norm_nonneg (S.side • S.v + S.side • S.u), S.side_pos]
  have hp : ∀ x, inner ℝ S.v (sqField S n x) = 0 := by
    intro x
    simp [sqField, real_inner_smul_right, real_inner_comm S.u S.v, S.orthogonal]
  unfold Square.firstVariation
  simp_rw [edge_ftc S _ (sqField_smooth S n)]
  rw [Fin.sum_univ_four]
  simp [Square.edgeTangent, Square.edgePoint, Square.edgeStart, hu, hv, huv, hp,
    sqField_corner, S.norm_u, real_inner_comm S.u S.v, S.orthogonal]

private lemma sqField_integral_limit (S : Square) (H : Plane → Plane)
    (hH : Integrable H S.lengthMeasure) :
    Tendsto (fun n => ∫ x, inner ℝ (sqField S n x) (H x) ∂S.lengthMeasure) atTop (nhds 0) := by
  have hr : Tendsto (fun n : ℕ => (sqBump S n).rOut) atTop (nhds 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul S.side
    simpa [sqBump, div_eq_mul_inv] using h
  have ht : Tendsto (fun n => ∫ x, inner ℝ (sqField S n x) (H x) ∂S.lengthMeasure)
      atTop (nhds (∫ _x, (0 : ℝ) ∂S.lengthMeasure)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖H x‖)
    · intro n
      exact (sqField_smooth S n).continuous.aestronglyMeasurable.inner hH.aestronglyMeasurable
    · exact hH.norm
    · intro n
      apply Eventually.of_forall
      intro x
      have hn : ‖sqField S n x‖ ≤ 1 := by
        rw [sqField, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sqBump S n).nonneg, S.norm_u,
          mul_one]
        exact (sqBump S n).le_one
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg (H x)])
    · have hne : ∀ᵐ x ∂S.lengthMeasure, x ≠ S.corner := by
        rw [ae_iff]
        simpa using no_corner_atom S
      filter_upwards [hne] with x hx
      have he := hr.eventually_lt_const (dist_pos.mpr hx)
      apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
      filter_upwards [he] with n hn
      simp [sqField, (sqBump S n).zero_of_le_dist hn.le]
  simpa using ht

private lemma part1 : ∀ S : Square,
    ¬ ∃ H : Plane → Plane, Integrable H S.lengthMeasure ∧
      ∀ g : Plane → Plane, ContDiff ℝ 1 g → HasCompactSupport g →
        S.firstVariation g = -(∫ x, inner ℝ (g x) (H x) ∂S.lengthMeasure) := by
  intro S h
  obtain ⟨H, hH, heq⟩ := h
  have hf : ∀ n, (∫ x, inner ℝ (sqField S n x) (H x) ∂S.lengthMeasure) = 1 := by
    intro n
    have h1 := heq (sqField S n) (sqField_smooth S n) (sqField_compact S n)
    rw [sqField_variation] at h1
    linarith
  have ht := sqField_integral_limit S H hH
  simp_rw [hf] at ht
  have he : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds ht
  norm_num at he

private lemma part2 : ∀ (S : Square) (g : Plane → Plane), ContDiff ℝ 1 g →
    S.firstVariation g =
      inner ℝ (-S.u - S.v) (g S.corner) +
      inner ℝ (S.u - S.v) (g (S.corner + S.side • S.u)) +
      inner ℝ (-S.u + S.v) (g (S.corner + S.side • S.v)) +
      inner ℝ (S.u + S.v) (g (S.corner + S.side • S.u + S.side • S.v)) := by
  intro S g hg
  unfold Square.firstVariation
  simp_rw [edge_ftc S g hg]
  rw [Fin.sum_univ_four]
  simp only [Square.edgeTangent, Square.edgePoint, Square.edgeStart, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul, add_zero]
  have hcomm : S.corner + S.side • S.v + S.side • S.u = S.corner + S.side • S.u + S.side • S.v := by
    abel
  rw [hcomm, inner_sub_left, inner_sub_left, inner_add_left, inner_add_left, inner_neg_left,
    inner_neg_left]
  ring

/-! ## Section 2 - Conjunct 3 (Impossibility of literal constant vector generalized mean curvature) -/

private lemma part3 :
    ∀ (L : ℝ) (γ : ℝ → Plane), 0 < L → ContDiff ℝ 1 γ → Function.Periodic γ L →
      (∀ t, ‖deriv γ t‖ = 1) →
      ¬ ∃ H₀ : Plane, ∀ g : Plane → Plane, ContDiff ℝ 1 g → HasCompactSupport g →
        curveFirstVariation γ L g = -(∫ x, inner ℝ (g x) H₀ ∂curveLengthMeasure γ L) := by
  intro L γ hL hγ _hper hunit h
  obtain ⟨H₀, hH₀⟩ := h
  have hcomp : IsCompact (γ '' Icc 0 L) := isCompact_Icc.image hγ.continuous
  obtain ⟨M, hM⟩ := hcomp.isBounded.subset_ball (0 : Plane)
  set R : ℝ := max M 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hγ_ball : ∀ t ∈ Icc 0 L, γ t ∈ Metric.ball (0 : Plane) R := by
    intro t ht
    have h1 := hM ⟨t, ht, rfl⟩
    exact Metric.ball_subset_ball (le_max_left M 1) h1
  let b : ContDiffBump (0 : Plane) :=
    { rIn := R
      rOut := R + 1
      rIn_pos := hR_pos
      rIn_lt_rOut := by linarith }
  have hb_one : ∀ t ∈ Icc 0 L, b (γ t) = 1 := fun t ht =>
    b.one_of_mem_closedBall (Metric.ball_subset_closedBall (hγ_ball t ht))
  have hb_ev : ∀ t ∈ Icc 0 L, b =ᶠ[nhds (γ t)] fun _ => (1 : ℝ) := by
    intro t ht
    filter_upwards [Metric.isOpen_ball.mem_nhds (hγ_ball t ht)] with x hx
    exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  have hH0_zero : H₀ = 0 := by
    let g₁ : Plane → Plane := fun x => b x • H₀
    have hg₁_cd : ContDiff ℝ 1 g₁ := b.contDiff.smul contDiff_const
    have hg₁_cs : HasCompactSupport g₁ := b.hasCompactSupport.smul_right
    have h1 := hH₀ g₁ hg₁_cd hg₁_cs
    have hlhs : curveFirstVariation γ L g₁ = 0 := by
      unfold curveFirstVariation
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      have hev : g₁ =ᶠ[nhds (γ t)] fun _ => H₀ := by
        filter_upwards [hb_ev t ht] with x hx
        simp [g₁, hx]
      have hfd : fderiv ℝ g₁ (γ t) = 0 := by
        simpa using (hev.hasFDerivAt_iff.mpr (hasFDerivAt_const H₀ (γ t))).fderiv
      simp [hfd]
    have hrhs : (∫ x, inner ℝ (g₁ x) H₀ ∂curveLengthMeasure γ L) = L * ‖H₀‖ ^ 2 := by
      rw [curveLengthMeasure,
        integral_map hγ.continuous.measurable.aemeasurable
          ((hg₁_cd.continuous.inner continuous_const).aestronglyMeasurable)]
      have heq : ∀ t ∈ Icc 0 L, inner ℝ (g₁ (γ t)) H₀ = ‖H₀‖ ^ 2 := by
        intro t ht
        simp [g₁, hb_one t ht]
      rw [setIntegral_congr_fun measurableSet_Icc heq, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le hL.le, sub_zero]
    rw [hlhs, hrhs] at h1
    have hsq : ‖H₀‖ ^ 2 = 0 := by nlinarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  let g₂ : Plane → Plane := fun x => b x • x
  have hg₂_cd : ContDiff ℝ 1 g₂ := b.contDiff.smul contDiff_id
  have hg₂_cs : HasCompactSupport g₂ := by
    refine HasCompactSupport.of_support_subset_isCompact b.hasCompactSupport ?_
    intro x hx
    simp only [Function.mem_support, g₂, ne_eq] at hx
    exact subset_tsupport _ (fun h0 => hx (by rw [h0, zero_smul]))
  have h2 := hH₀ g₂ hg₂_cd hg₂_cs
  have hlhs2 : curveFirstVariation γ L g₂ = L := by
    unfold curveFirstVariation
    have heq : ∀ t ∈ Icc 0 L,
        inner ℝ (deriv γ t) (fderiv ℝ g₂ (γ t) (deriv γ t)) = 1 := by
      intro t ht
      have hev : g₂ =ᶠ[nhds (γ t)] id := by
        filter_upwards [hb_ev t ht] with x hx
        simp [g₂, hx]
      have hfd : fderiv ℝ g₂ (γ t) = ContinuousLinearMap.id ℝ Plane :=
        (hev.hasFDerivAt_iff.mpr (hasFDerivAt_id (γ t))).fderiv
      rw [hfd, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, hunit t, one_pow]
    rw [setIntegral_congr_fun measurableSet_Icc heq, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le hL.le, sub_zero, mul_one]
  have hrhs2 : (∫ x, inner ℝ (g₂ x) H₀ ∂curveLengthMeasure γ L) = 0 := by
    simp [hH0_zero]
  rw [hlhs2, hrhs2] at h2
  linarith

/-! ## Section 3 - Conjunct 4 (Smooth connected 2D Alexandrov / Hopf circle rigidity) -/

private lemma rotRight_apply_zero (v : Plane) : rotRight v 0 = v 1 := rfl

private lemma rotRight_apply_one (v : Plane) : rotRight v 1 = -v 0 := rfl

private lemma norm_rotRight (v : Plane) : ‖rotRight v‖ = ‖v‖ := by
  have hsq : ‖rotRight v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, rotRight_apply_zero, rotRight_apply_one,
      Real.norm_eq_abs, sq_abs, neg_sq]
    ring
  nlinarith [norm_nonneg (rotRight v), norm_nonneg v]

private lemma inner_self_rotRight (v : Plane) : inner ℝ v (rotRight v) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, rotRight_apply_zero, rotRight_apply_one]
  ring

private lemma rotRight_linear : IsLinearMap ℝ rotRight := by
  refine ⟨fun u v => ?_, fun c u => ?_⟩
  · ext i; fin_cases i <;> simp [rotRight]
    ring
  · ext i; fin_cases i <;> simp [rotRight]

private lemma continuous_rotRight : Continuous rotRight :=
  (rotRight_linear.mk' rotRight).continuous_of_finiteDimensional

private lemma hasDerivAt_rotRight {f : ℝ → Plane} {f' : Plane} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => rotRight (f s)) (rotRight f') t := by
  let L : Plane →L[ℝ] Plane := (rotRight_linear.mk' rotRight).toContinuousLinearMap
  have hL : ∀ v, L v = rotRight v := fun _ => rfl
  have h := L.hasFDerivAt.comp_hasDerivAt t hf
  have hfn : (L ∘ f) = fun s => rotRight (f s) := funext fun s => hL (f s)
  rw [hfn, hL] at h
  exact h

private lemma periodic_deriv {L : ℝ} {f : ℝ → Plane} (hper : Function.Periodic f L) :
    Function.Periodic (deriv f) L := by
  intro x
  have h1 := deriv_comp_add_const f L x
  have h2 : (fun y => f (y + L)) = f := funext hper
  rw [h2] at h1
  exact h1.symm

private lemma cos_eq_one_iff_int {x : ℝ} (h : Real.cos x = 1) :
    ∃ k : ℤ, x = (k : ℝ) * (2 * Real.pi) := by
  have hsin : Real.sin x = 0 := by
    have hsq := Real.cos_sq_add_sin_sq x
    rw [h, one_pow] at hsq
    exact sq_eq_zero_iff.mp (by linarith)
  have hexp : Complex.exp ((x : ℂ) * Complex.I) = 1 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h, hsin]
    simp
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  refine ⟨k, ?_⟩
  have him := congrArg Complex.im hk
  simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using him

private lemma curve_ibp {L : ℝ} (hL : 0 < L) {γ : ℝ → Plane} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ L) {g : Plane → Plane} (hg : ContDiff ℝ 1 g) :
    curveFirstVariation γ L g =
      -(∫ t in Icc 0 L, inner ℝ (g (γ t)) (deriv (deriv γ) t)) := by
  have hdγ_cd : ContDiff ℝ 1 (deriv γ) := (contDiff_succ_iff_deriv.mp hγ).2.2
  have hper' : Function.Periodic (deriv γ) L := periodic_deriv hper
  have hd1 : ∀ t, HasDerivAt γ (deriv γ t) t := fun t =>
    ((hγ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero t).hasDerivAt
  have hd2 : ∀ t, HasDerivAt (deriv γ) (deriv (deriv γ) t) t := fun t =>
    (hdγ_cd.differentiable one_ne_zero t).hasDerivAt
  have hprod : ∀ t, HasDerivAt (fun s => inner ℝ (deriv γ s) (g (γ s)))
      (inner ℝ (deriv (deriv γ) t) (g (γ t)) +
        inner ℝ (deriv γ t) (fderiv ℝ g (γ t) (deriv γ t))) t := by
    intro t
    have hcomp := ((hg.differentiable one_ne_zero (γ t)).hasFDerivAt).comp_hasDerivAt t (hd1 t)
    simpa [Function.comp_def, add_comm] using (hd2 t).inner ℝ hcomp
  have hint1 : IntervalIntegrable (fun t => inner ℝ (deriv (deriv γ) t) (g (γ t))) volume 0 L :=
    ((hdγ_cd.continuous_deriv le_rfl).inner (hg.continuous.comp hγ.continuous)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun t => inner ℝ (deriv γ t) (fderiv ℝ g (γ t) (deriv γ t))) volume 0 L :=
    (hdγ_cd.continuous.inner
      (((hg.continuous_fderiv one_ne_zero).comp hγ.continuous).clm_apply
        hdγ_cd.continuous)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hprod t) (hint1.add hint2)
  have hL0 : γ L = γ 0 := by simpa using hper 0
  have hL1 : deriv γ L = deriv γ 0 := by simpa using hper' 0
  rw [hL1, hL0, sub_self] at hftc
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  rw [curveFirstVariation, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le]
  have hcomm : (∫ t in (0 : ℝ)..L, inner ℝ (g (γ t)) (deriv (deriv γ) t)) =
      ∫ t in (0 : ℝ)..L, inner ℝ (deriv (deriv γ) t) (g (γ t)) := by
    refine intervalIntegral.integral_congr fun t _ => real_inner_comm _ _
  rw [hcomm]
  linarith

private lemma plane_orthonormal_decomp {u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) (w : Plane) :
    w = (inner ℝ w v) • v + (inner ℝ w u) • u := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, one_pow] at h
    exact h
  have hv2 : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hv
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, one_pow] at h
    exact h
  have huv' : u 0 * v 0 + u 1 * v 1 = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct] at huv
    simpa [dotProduct, Fin.sum_univ_two, mul_comm] using huv
  set d := v 0 * u 1 - v 1 * u 0
  have hd2 : d ^ 2 = 1 := by
    have h : d ^ 2 = (v 0 ^ 2 + v 1 ^ 2) * (u 0 ^ 2 + u 1 ^ 2) - (u 0 * v 0 + u 1 * v 1) ^ 2 := by
      dsimp only [d]; ring
    rw [hv2, hu2, huv'] at h
    linarith
  have hd_cases : d = 1 ∨ d = -1 := by
    have : (d - 1) * (d + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
  have hwv : inner ℝ w v = w 0 * v 0 + w 1 * v 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two]; ring
  have hwu : inner ℝ w u = w 0 * u 0 + w 1 * u 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two]; ring
  rcases hd_cases with hd1 | hdm1
  · have hsum : (v 0 - u 1) ^ 2 + (v 1 + u 0) ^ 2 = 0 := by
      have : (v 0 - u 1) ^ 2 + (v 1 + u 0) ^ 2 = (v 0 ^ 2 + v 1 ^ 2) + (u 0 ^ 2 + u 1 ^ 2) - 2 * d := by
        dsimp only [d]; ring
      linarith
    have hv0 : v 0 = u 1 := by nlinarith [sq_nonneg (v 0 - u 1), sq_nonneg (v 1 + u 0)]
    have hv1 : v 1 = -u 0 := by nlinarith [sq_nonneg (v 0 - u 1), sq_nonneg (v 1 + u 0)]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hwv, hwu, hv0, hv1]
      linear_combination -w 0 * hu2
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hwv, hwu, hv0, hv1]
      linear_combination -w 1 * hu2
  · have hsum : (v 0 + u 1) ^ 2 + (v 1 - u 0) ^ 2 = 0 := by
      have : (v 0 + u 1) ^ 2 + (v 1 - u 0) ^ 2 = (v 0 ^ 2 + v 1 ^ 2) + (u 0 ^ 2 + u 1 ^ 2) + 2 * d := by
        dsimp only [d]; ring
      linarith
    have hv0 : v 0 = -u 1 := by nlinarith [sq_nonneg (v 0 + u 1), sq_nonneg (v 1 - u 0)]
    have hv1 : v 1 = u 0 := by nlinarith [sq_nonneg (v 0 + u 1), sq_nonneg (v 1 - u 0)]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hwv, hwu, hv0, hv1]
      linear_combination -w 0 * hu2
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hwv, hwu, hv0, hv1]
      linear_combination -w 1 * hu2

private lemma part4 :
    ∀ (L : ℝ) (γ : ℝ → Plane) (h₀ : ℝ), 0 < L → ContDiff ℝ 2 γ → Function.Periodic γ L →
      Set.InjOn γ (Set.Ico 0 L) → (∀ t, ‖deriv γ t‖ = 1) →
      (∀ g : Plane → Plane, ContDiff ℝ 1 g → HasCompactSupport g →
        curveFirstVariation γ L g =
          -(∫ t in Set.Icc 0 L, inner ℝ (g (γ t)) ((-h₀) • rotRight (deriv γ t)))) →
      h₀ ≠ 0 ∧ L = 2 * Real.pi / |h₀| ∧
        ∃ c : Plane, Set.range γ = Metric.sphere c (1 / |h₀|) := by
  intro L γ h₀ hL hγ hper hinj hunit hvar
  have hγ1 : ContDiff ℝ 1 γ := hγ.of_le (by norm_num)
  have hdγ_cd : ContDiff ℝ 1 (deriv γ) := (contDiff_succ_iff_deriv.mp hγ).2.2
  have hddγ_cont : Continuous (deriv (deriv γ)) := hdγ_cd.continuous_deriv le_rfl
  have hper1 : Function.Periodic (deriv γ) L := periodic_deriv hper
  have hper2 : Function.Periodic (deriv (deriv γ)) L := periodic_deriv hper1
  let F : ℝ → Plane := fun t => deriv (deriv γ) t + h₀ • rotRight (deriv γ t)
  have hF_cont : Continuous F := hddγ_cont.add ((continuous_rotRight.comp hdγ_cd.continuous).const_smul h₀)
  have hF_per : Function.Periodic F L := fun t => by
    simp only [F, hper2 t, hper1 t]
  have hF_orth : ∀ g : Plane → Plane, ContDiff ℝ 1 g → HasCompactSupport g →
      (∫ t in (0 : ℝ)..L, inner ℝ (g (γ t)) (F t)) = 0 := by
    intro g hg hcs
    have h1 := hvar g hg hcs
    have h2 := curve_ibp hL hγ hper hg
    have h3 : (∫ t in Icc 0 L, inner ℝ (g (γ t)) (deriv (deriv γ) t)) =
        ∫ t in Icc 0 L, inner ℝ (g (γ t)) ((-h₀) • rotRight (deriv γ t)) := by linarith
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le] at h3
    have hintA : IntervalIntegrable (fun t => inner ℝ (g (γ t)) (deriv (deriv γ) t)) volume 0 L :=
      ((hg.continuous.comp hγ.continuous).inner hddγ_cont).intervalIntegrable _ _
    have hintB : IntervalIntegrable
        (fun t => inner ℝ (g (γ t)) (h₀ • rotRight (deriv γ t))) volume 0 L :=
      ((hg.continuous.comp hγ.continuous).inner
        ((continuous_rotRight.comp hdγ_cd.continuous).const_smul h₀)).intervalIntegrable _ _
    have hsum : (∫ t in (0 : ℝ)..L, inner ℝ (g (γ t)) (F t)) =
        (∫ t in (0 : ℝ)..L, inner ℝ (g (γ t)) (deriv (deriv γ) t)) +
        (∫ t in (0 : ℝ)..L, inner ℝ (g (γ t)) (h₀ • rotRight (deriv γ t))) := by
      rw [← intervalIntegral.integral_add hintA hintB]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp [F, inner_add_right]
    have hneg : (∫ t in (0 : ℝ)..L, inner ℝ (g (γ t)) ((-h₀) • rotRight (deriv γ t))) =
        -(∫ t in (0 : ℝ)..L, inner ℝ (g (γ t)) (h₀ • rotRight (deriv γ t))) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp [neg_smul, inner_neg_right]
    rw [hsum, h3, hneg]
    ring
  have hF_zero : ∀ t : ℝ, F t = 0 := by
    intro t₀
    by_contra hne
    set w := F t₀
    have hw_pos : 0 < inner ℝ w (F t₀) := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hcont_w : Continuous (fun t => inner ℝ w (F t)) := continuous_const.inner hF_cont
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont_w.continuousAt (inner ℝ w (F t₀) / 2)
      (by linarith)
    set δ : ℝ := min (δ₁ / 2) (L / 4)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ_lt_L4 : δ ≤ L / 4 := min_le_right _ _
    have hδ_pos_inner : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), 0 < inner ℝ w (F t) := by
      intro t ht
      have hdist : dist t t₀ < δ₁ := by
        rw [Real.dist_eq, abs_lt]
        have h1 : δ ≤ δ₁ / 2 := min_le_left _ _
        constructor <;> linarith [ht.1, ht.2]
      have hlt := hδ₁ hdist
      rw [Real.dist_eq, abs_lt] at hlt
      linarith
    let K : Set ℝ := Icc (t₀ - L / 2) (t₀ - δ) ∪ Icc (t₀ + δ) (t₀ + L / 2)
    have hK_comp : IsCompact K := isCompact_Icc.union isCompact_Icc
    have hK_ne : K.Nonempty := ⟨t₀ + δ, Or.inr ⟨le_rfl, by linarith⟩⟩
    have hK_dist_pos : ∀ t ∈ K, 0 < dist (γ t) (γ t₀) := by
      intro t ht
      rw [dist_pos]
      intro heq
      have hdiff_ne : t ≠ t₀ := by
        rcases ht with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
      have hdiff_lt : |t - t₀| < L := by
        rw [abs_lt]
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
      let q1 : ℤ := ⌊t / L⌋
      let q0 : ℤ := ⌊t₀ / L⌋
      let r1 : ℝ := t - (q1 : ℝ) * L
      let r0 : ℝ := t₀ - (q0 : ℝ) * L
      have hr1 : r1 ∈ Ico 0 L := by
        have hfl := Int.floor_le (t / L)
        have hlt := Int.lt_floor_add_one (t / L)
        constructor
        · have : (q1 : ℝ) * L ≤ t := (le_div_iff₀ hL).mp hfl
          linarith
        · have : t < ((q1 : ℝ) + 1) * L := (div_lt_iff₀ hL).mp hlt
          linarith
      have hr0 : r0 ∈ Ico 0 L := by
        have hfl := Int.floor_le (t₀ / L)
        have hlt := Int.lt_floor_add_one (t₀ / L)
        constructor
        · have : (q0 : ℝ) * L ≤ t₀ := (le_div_iff₀ hL).mp hfl
          linarith
        · have : t₀ < ((q0 : ℝ) + 1) * L := (div_lt_iff₀ hL).mp hlt
          linarith
      have hγ_r1 : γ r1 = γ t := by
        have h1 : t = r1 + (q1 : ℝ) * L := by ring
        rw [h1]
        exact (hper.int_mul q1 r1).symm
      have hγ_r0 : γ r0 = γ t₀ := by
        have h1 : t₀ = r0 + (q0 : ℝ) * L := by ring
        rw [h1]
        exact (hper.int_mul q0 r0).symm
      have hreq : r1 = r0 := hinj hr1 hr0 (by rw [hγ_r1, hγ_r0, heq])
      have hdiff_eq : t - t₀ = ((q1 - q0 : ℤ) : ℝ) * L := by
        push_cast; linarith
      rw [hdiff_eq, abs_mul, abs_of_pos hL] at hdiff_lt
      have hq_lt : |(q1 - q0 : ℤ)| < 1 := by
        have h1 : |((q1 - q0 : ℤ) : ℝ)| < 1 := by nlinarith
        rw [← Int.cast_abs] at h1
        exact_mod_cast h1
      have hq_eq : q1 = q0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [abs_of_neg (by omega)] at hq_lt; omega
        · rw [abs_of_pos (by omega)] at hq_lt; omega
      rw [hq_eq, sub_self, Int.cast_zero, zero_mul] at hdiff_eq
      exact hdiff_ne (sub_eq_zero.mp hdiff_eq)
    obtain ⟨t_min, ht_min_mem, ht_min⟩ :=
      hK_comp.exists_isMinOn hK_ne (hγ.continuous.dist continuous_const).continuousOn
    set ε : ℝ := dist (γ t_min) (γ t₀)
    have hε_pos : 0 < ε := hK_dist_pos t_min ht_min_mem
    let b : ContDiffBump (γ t₀) :=
      { rIn := ε / 2
        rOut := ε
        rIn_pos := by linarith
        rIn_lt_rOut := by linarith }
    let g : Plane → Plane := fun x => b x • w
    have hg_cd : ContDiff ℝ 1 g := b.contDiff.smul contDiff_const
    have hg_cs : HasCompactSupport g := b.hasCompactSupport.smul_right
    have hper_g : Function.Periodic (fun t => inner ℝ (g (γ t)) (F t)) L := fun t => by
      simp only [hper t, hF_per t]
    have hzero : (∫ t in (t₀ - L / 2)..(t₀ + L / 2), inner ℝ (g (γ t)) (F t)) = 0 := by
      have hshift : t₀ + L / 2 = (t₀ - L / 2) + L := by ring
      rw [hshift, hper_g.intervalIntegral_add_eq (t₀ - L / 2) 0, zero_add]
      exact hF_orth g hg_cd hg_cs
    have hnonneg : ∀ t ∈ Icc (t₀ - L / 2) (t₀ + L / 2), 0 ≤ inner ℝ (g (γ t)) (F t) := by
      intro t ht
      by_cases hmid : t ∈ Icc (t₀ - δ) (t₀ + δ)
      · simp only [g, real_inner_smul_left]
        exact mul_nonneg b.nonneg (hδ_pos_inner t hmid).le
      · have htK : t ∈ K := by
          simp only [Icc, mem_ofPred_eq, not_and_or, not_le] at hmid
          rcases hmid with hlt | hgt
          · exact Or.inl ⟨ht.1, hlt.le⟩
          · exact Or.inr ⟨hgt.le, ht.2⟩
        have hdist : ε ≤ dist (γ t) (γ t₀) := ht_min htK
        have hb0 : b (γ t) = 0 := b.zero_of_le_dist hdist
        simp [g, hb0]
    have hpos_int : 0 < ∫ t in (t₀ - L / 2)..(t₀ + L / 2), inner ℝ (g (γ t)) (F t) := by
      refine intervalIntegral.integral_pos (by linarith)
        ((hg_cd.continuous.comp hγ.continuous).inner hF_cont).continuousOn
        (fun t ht => hnonneg t ⟨ht.1.le, ht.2⟩)
        ⟨t₀, ⟨by linarith, by linarith⟩, ?_⟩
      simp only [g, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), one_smul]
      exact hw_pos
    linarith
  have hode : ∀ t : ℝ, deriv (deriv γ) t = (-h₀) • rotRight (deriv γ t) := by
    intro t
    have h := hF_zero t
    dsimp only [F] at h
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h
  have hh0_ne : h₀ ≠ 0 := by
    intro hh0
    have hdd0 : ∀ t, deriv (deriv γ) t = 0 := fun t => by simp [hode t, hh0]
    have hd_const : ∀ t, deriv γ t = deriv γ 0 := fun t =>
      is_const_of_deriv_eq_zero (hdγ_cd.differentiable one_ne_zero) hdd0 t 0
    have hftc : (∫ t in (0 : ℝ)..L, deriv γ t) = γ L - γ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => (hγ1.differentiable one_ne_zero t).hasDerivAt)
        (hdγ_cd.continuous.intervalIntegrable _ _)
    have h1 : γ L - γ 0 = L • deriv γ 0 := by
      rw [← hftc]
      calc (∫ t in (0 : ℝ)..L, deriv γ t) = ∫ _t in (0 : ℝ)..L, deriv γ 0 :=
            intervalIntegral.integral_congr fun t _ => hd_const t
        _ = L • deriv γ 0 := by simp
    have hper0 : γ L = γ 0 := by simpa using hper 0
    rw [hper0, sub_self] at h1
    have hn := congrArg norm h1.symm
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL, hunit 0, norm_zero, mul_one] at hn
    linarith
  let z : ℝ → Plane := fun t => rotRight (deriv γ t)
  have hz_deriv : ∀ t, HasDerivAt z (h₀ • deriv γ t) t := by
    intro t
    have hd2 : HasDerivAt (deriv γ) ((-h₀) • rotRight (deriv γ t)) t := by
      rw [← hode t]
      exact (hdγ_cd.differentiable one_ne_zero t).hasDerivAt
    have hrz := hasDerivAt_rotRight hd2
    have hrot2 : rotRight ((-h₀) • rotRight (deriv γ t)) = h₀ • deriv γ t := by
      ext i
      fin_cases i <;> simp [rotRight]
    rwa [hrot2] at hrz
  set c : Plane := γ 0 - (1 / h₀) • z 0
  have hγ_eq_z : ∀ t, γ t = c + (1 / h₀) • z t := by
    intro t
    have hconst : γ t - (1 / h₀) • z t = γ 0 - (1 / h₀) • z 0 := by
      refine is_const_of_deriv_eq_zero (f := fun r => γ r - (1 / h₀) • z r) ?_ ?_ t 0
      · exact fun s =>
          (hγ1.differentiable one_ne_zero s).sub ((hz_deriv s).differentiableAt.const_smul (1 / h₀))
      · intro s
        have h1 : HasDerivAt (fun r => γ r - (1 / h₀) • z r)
            (deriv γ s - (1 / h₀) • (h₀ • deriv γ s)) s :=
          ((hγ1.differentiable one_ne_zero s).hasDerivAt).sub ((hz_deriv s).const_smul (1 / h₀))
        have h0 : deriv γ s - (1 / h₀) • (h₀ • deriv γ s) = 0 := by
          rw [smul_smul, one_div_mul_cancel hh0_ne, one_smul, sub_self]
        rw [h0] at h1
        exact h1.deriv
    have := eq_add_of_sub_eq hconst
    simpa [c, add_comm] using this
  set v₀ : Plane := z 0
  set u₀ : Plane := deriv γ 0
  let w : ℝ → Plane := fun t => Real.cos (h₀ * t) • v₀ + Real.sin (h₀ * t) • u₀
  let w' : ℝ → Plane := fun t =>
    (-h₀ * Real.sin (h₀ * t)) • v₀ + (h₀ * Real.cos (h₀ * t)) • u₀
  have hw_deriv : ∀ t, HasDerivAt w (w' t) t := by
    intro t
    have hm : HasDerivAt (fun s => h₀ * s) h₀ t := by
      simpa using (hasDerivAt_id t).const_mul h₀
    have hc : HasDerivAt (fun s => Real.cos (h₀ * s)) (-Real.sin (h₀ * t) * h₀) t :=
      (Real.hasDerivAt_cos (h₀ * t)).comp t hm
    have hs : HasDerivAt (fun s => Real.sin (h₀ * s)) (Real.cos (h₀ * t) * h₀) t :=
      (Real.hasDerivAt_sin (h₀ * t)).comp t hm
    have hsum := (hc.smul_const v₀).add (hs.smul_const u₀)
    have hrew : (-Real.sin (h₀ * t) * h₀) • v₀ + (Real.cos (h₀ * t) * h₀) • u₀ = w' t := by
      simp only [w']; congr 1 <;> congr 1 <;> ring
    rwa [hrew] at hsum
  have hw'_deriv : ∀ t, HasDerivAt w' ((-h₀ ^ 2) • w t) t := by
    intro t
    have hm : HasDerivAt (fun s => h₀ * s) h₀ t := by
      simpa using (hasDerivAt_id t).const_mul h₀
    have hc : HasDerivAt (fun s => -h₀ * Real.sin (h₀ * s))
        (-h₀ * (Real.cos (h₀ * t) * h₀)) t :=
      ((Real.hasDerivAt_sin (h₀ * t)).comp t hm).const_mul (-h₀)
    have hs : HasDerivAt (fun s => h₀ * Real.cos (h₀ * s))
        (h₀ * (-Real.sin (h₀ * t) * h₀)) t :=
      ((Real.hasDerivAt_cos (h₀ * t)).comp t hm).const_mul h₀
    have hsum := (hc.smul_const v₀).add (hs.smul_const u₀)
    have hrew : (-h₀ * (Real.cos (h₀ * t) * h₀)) • v₀ +
        (h₀ * (-Real.sin (h₀ * t) * h₀)) • u₀ = (-h₀ ^ 2) • w t := by
      simp only [w, smul_add, smul_smul]
      congr 1 <;> congr 1 <;> ring
    rwa [hrew] at hsum
  let z' : ℝ → Plane := fun t => h₀ • deriv γ t
  have hz'_deriv : ∀ t, HasDerivAt z' ((-h₀ ^ 2) • z t) t := by
    intro t
    have hd2 : HasDerivAt (deriv γ) ((-h₀) • z t) t := by
      rw [← hode t]
      exact (hdγ_cd.differentiable one_ne_zero t).hasDerivAt
    have h1 := hd2.const_smul h₀
    have hrew : h₀ • ((-h₀) • z t) = (-h₀ ^ 2) • z t := by
      rw [smul_smul]; congr 1; ring
    rwa [hrew] at h1
  let E : ℝ → ℝ := fun t =>
    inner ℝ (z t - w t) (z t - w t) + (1 / h₀ ^ 2) * inner ℝ (z' t - w' t) (z' t - w' t)
  have hE_deriv : ∀ t, HasDerivAt E 0 t := by
    intro t
    have hdA : HasDerivAt (fun s => z s - w s) (z' t - w' t) t :=
      (hz_deriv t).sub (hw_deriv t)
    have hdB : HasDerivAt (fun s => z' s - w' s) ((-h₀ ^ 2) • (z t - w t)) t := by
      have h1 := (hz'_deriv t).sub (hw'_deriv t)
      rwa [← smul_sub] at h1
    have h1 := hdA.inner ℝ hdA
    have h2 := (hdB.inner ℝ hdB).const_mul (1 / h₀ ^ 2)
    have hsum := h1.add h2
    have hval : inner ℝ (z t - w t) (z' t - w' t) + inner ℝ (z' t - w' t) (z t - w t) +
        1 / h₀ ^ 2 * (inner ℝ (z' t - w' t) ((-h₀ ^ 2) • (z t - w t)) +
          inner ℝ ((-h₀ ^ 2) • (z t - w t)) (z' t - w' t)) = 0 := by
      rw [real_inner_smul_right, real_inner_smul_left, real_inner_comm (z' t - w' t) (z t - w t)]
      have hh02 : h₀ ^ 2 ≠ 0 := pow_ne_zero 2 hh0_ne
      field_simp [hh02]
      ring
    rwa [hval] at hsum
  have hE_zero : ∀ t, E t = 0 := by
    intro t
    have hconst := is_const_of_deriv_eq_zero (fun s => (hE_deriv s).differentiableAt)
      (fun s => (hE_deriv s).deriv) t 0
    rw [hconst]
    simp [E, w, w', z', v₀, u₀]
  have hz_eq_w : ∀ t, z t = w t := by
    intro t
    have hE := hE_zero t
    dsimp only [E] at hE
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hE
    have h1 : 0 ≤ ‖z t - w t‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (1 / h₀ ^ 2) * ‖z' t - w' t‖ ^ 2 := by positivity
    have hsq : ‖z t - w t‖ ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have hγ_explicit : ∀ t, γ t = c + (1 / h₀) • (Real.cos (h₀ * t) • v₀ + Real.sin (h₀ * t) • u₀) :=
    fun t => by rw [hγ_eq_z t, hz_eq_w t]
  have hu0_norm : ‖u₀‖ = 1 := hunit 0
  have hv0_norm : ‖v₀‖ = 1 := by simp [v₀, z, norm_rotRight, hunit 0]
  have huv0_orth : inner ℝ u₀ v₀ = 0 := inner_self_rotRight u₀
  have hnorm_w : ∀ θ : ℝ, ‖Real.cos θ • v₀ + Real.sin θ • u₀‖ = 1 := by
    intro θ
    have ho : inner ℝ (Real.cos θ • v₀) (Real.sin θ • u₀) = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm u₀ v₀, huv0_orth]
      ring
    have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_real ho
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hv0_norm, hu0_norm,
      mul_one, mul_one] at hsq
    nlinarith [sq_abs (Real.cos θ), sq_abs (Real.sin θ), Real.cos_sq_add_sin_sq θ,
      norm_nonneg (Real.cos θ • v₀ + Real.sin θ • u₀)]
  have hL_eq : L = 2 * Real.pi / |h₀| := by
    have hper0 : γ L = γ 0 := by simpa using hper 0
    rw [hγ_explicit L, hγ_explicit 0] at hper0
    have h1 : Real.cos (h₀ * L) • v₀ + Real.sin (h₀ * L) • u₀ = v₀ := by
      have h2 := add_left_cancel hper0
      have h3 : (1 / h₀) ≠ 0 := one_div_ne_zero hh0_ne
      simpa [mul_zero, Real.cos_zero, Real.sin_zero] using smul_right_injective Plane h3 h2
    have hcos : Real.cos (h₀ * L) = 1 := by
      have hi := congrArg (inner ℝ · v₀) h1
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hv0_norm, huv0_orth] at hi
      linarith
    obtain ⟨k, hk⟩ := cos_eq_one_iff_int hcos
    have hk_ne : k ≠ 0 := by
      intro hk0; rw [hk0, Int.cast_zero, zero_mul] at hk
      have := mul_ne_zero hh0_ne hL.ne'
      exact this hk
    have habs_eq : |h₀| * L = (|k| : ℝ) * (2 * Real.pi) := by
      have h := congrArg abs hk
      rw [abs_mul, abs_of_pos hL, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h
      simpa [Int.cast_abs] using h
    have hk_abs_eq_one : |k| = 1 := by
      by_contra hne1
      have hge2 : 2 ≤ |k| := by
        rcases lt_or_gt_of_ne hk_ne with hlt | hgt
        · rw [abs_of_neg hlt] at hne1 ⊢; omega
        · rw [abs_of_pos hgt] at hne1 ⊢; omega
      let t₁ : ℝ := 2 * Real.pi / |h₀|
      have ht1_pos : 0 < t₁ := by positivity
      have ht1_lt : t₁ < L := by
        have h2 : (2 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast hge2
        have hpi : 0 < Real.pi := Real.pi_pos
        have ha : 0 < |h₀| := abs_pos.mpr hh0_ne
        rw [div_lt_iff₀ ha]
        nlinarith
      have hγ_t1 : γ t₁ = γ 0 := by
        rw [hγ_explicit t₁, hγ_explicit 0]
        congr 2
        rcases lt_or_gt_of_ne hh0_ne with hneg | hpos
        · have hm : h₀ * t₁ = -(2 * Real.pi) := by
            dsimp only [t₁]; rw [abs_of_neg hneg]; field_simp [hh0_ne]
          rw [hm, Real.cos_neg, Real.sin_neg, Real.cos_two_pi, Real.sin_two_pi]; simp
        · have hm : h₀ * t₁ = 2 * Real.pi := by
            dsimp only [t₁]; rw [abs_of_pos hpos]; field_simp [hh0_ne]
          rw [hm, Real.cos_two_pi, Real.sin_two_pi]; simp
      have hcontra := hinj ⟨ht1_pos.le, ht1_lt⟩ ⟨le_rfl, hL⟩ hγ_t1
      linarith
    rw [← Int.cast_abs, hk_abs_eq_one, Int.cast_one, one_mul] at habs_eq
    have ha : 0 < |h₀| := abs_pos.mpr hh0_ne
    exact eq_div_of_mul_eq ha.ne' (by linarith)
  refine ⟨hh0_ne, hL_eq, c, ?_⟩
  ext p
  simp only [Set.mem_range, Metric.mem_sphere, dist_eq_norm]
  constructor
  · rintro ⟨t, rfl⟩
    rw [hγ_explicit t, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_one_div,
      hnorm_w, mul_one]
  · intro hp
    set a := inner ℝ (p - c) v₀
    set b := inner ℝ (p - c) u₀
    have hdecomp := plane_orthonormal_decomp hu0_norm hv0_norm huv0_orth (p - c)
    have hsq : a ^ 2 + b ^ 2 = (1 / |h₀|) ^ 2 := by
      have ho : inner ℝ (a • v₀) (b • u₀) = 0 := by
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm u₀ v₀, huv0_orth]
        ring
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_real ho
      rw [← hdecomp, hp, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        hv0_norm, hu0_norm, mul_one, mul_one] at h
      nlinarith [sq_abs a, sq_abs b]
    let zc : ℂ := ((h₀ * a : ℝ) : ℂ) + ((h₀ * b : ℝ) : ℂ) * Complex.I
    have hnorm_zc : ‖zc‖ = 1 := by
      have hns : Complex.normSq zc = 1 := by
        simp only [zc, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
          Complex.add_im, Complex.mul_im, zero_add]
        have hh02 : h₀ ^ 2 ≠ 0 := pow_ne_zero 2 hh0_ne
        have hsq' : a ^ 2 + b ^ 2 = 1 / h₀ ^ 2 := by
          rw [hsq, one_div_pow, sq_abs]
        calc (h₀ * a) * (h₀ * a) + (h₀ * b) * (h₀ * b)
            = h₀ ^ 2 * (a ^ 2 + b ^ 2) := by ring
          _ = h₀ ^ 2 * (1 / h₀ ^ 2) := by rw [hsq']
          _ = 1 := mul_one_div_cancel hh02
      have hsq1 : ‖zc‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hns]
      nlinarith [norm_nonneg zc]
    have hzc_ne : zc ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm_zc]; norm_num)
    refine ⟨zc.arg / h₀, ?_⟩
    rw [hγ_explicit, mul_div_cancel₀ _ hh0_ne]
    have hcos_arg : Real.cos zc.arg = h₀ * a := by
      rw [Complex.cos_arg hzc_ne, hnorm_zc, div_one]
      simp [zc]
    have hsin_arg : Real.sin zc.arg = h₀ * b := by
      rw [Complex.sin_arg, hnorm_zc, div_one]
      simp [zc]
    have hca : 1 / h₀ * (h₀ * a) = a := by field_simp [hh0_ne]
    have hcb : 1 / h₀ * (h₀ * b) = b := by field_simp [hh0_ne]
    rw [hcos_arg, hsin_arg, smul_add, smul_smul, smul_smul, hca, hcb, ← hdecomp, add_sub_cancel]

/-! ## Section 4 - Conjunct 5a (Circles, Gauss-Green divergence on disks, and `EqualBallFamily`) -/

private lemma toLp2_eq_smul (a b : ℝ) :
    (WithLp.toLp 2 ![a, b] : Plane) =
      a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp

private lemma inner_single0 (v : Plane) :
    inner ℝ v (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = v 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct]

private lemma inner_single1 (v : Plane) :
    inner ℝ v (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct]

private lemma circleParam_contDiff (c : Plane) (R : ℝ) : ContDiff ℝ 2 (circleParam c R) := by
  unfold circleParam
  have hc : ContDiff ℝ 2 (fun s : ℝ => (WithLp.toLp 2 ![Real.cos (s / R), Real.sin (s / R)] : Plane)) := by
    simp_rw [toLp2_eq_smul]
    exact ((Real.contDiff_cos.comp (contDiff_id.div_const R)).smul contDiff_const).add
      ((Real.contDiff_sin.comp (contDiff_id.div_const R)).smul contDiff_const)
  exact contDiff_const.add (hc.const_smul R)

private lemma circleParam_periodic (c : Plane) {R : ℝ} (hR : 0 < R) :
    Function.Periodic (circleParam c R) (2 * Real.pi * R) := by
  intro s
  unfold circleParam
  congr 2
  ext i
  have hdiv : (s + 2 * Real.pi * R) / R = s / R + 2 * Real.pi := by
    field_simp [hR.ne']
  fin_cases i
  · simp [hdiv, Real.cos_add_two_pi]
  · simp [hdiv, Real.sin_add_two_pi]

private lemma circleParam_hasDerivAt (c : Plane) {R : ℝ} (hR : 0 < R) (s : ℝ) :
    HasDerivAt (circleParam c R)
      (WithLp.toLp 2 ![-Real.sin (s / R), Real.cos (s / R)]) s := by
  have h1 : HasDerivAt (fun t : ℝ => Real.cos (t / R)) ((-Real.sin (s / R)) / R) s := by
    have h := (Real.hasDerivAt_cos (s / R)).comp s ((hasDerivAt_id s).div_const R)
    simpa [Function.comp_def, div_eq_mul_inv] using h
  have h2 : HasDerivAt (fun t : ℝ => Real.sin (t / R)) (Real.cos (s / R) / R) s := by
    have h := (Real.hasDerivAt_sin (s / R)).comp s ((hasDerivAt_id s).div_const R)
    simpa [Function.comp_def, div_eq_mul_inv] using h
  have hd_vec : HasDerivAt (fun t : ℝ => (WithLp.toLp 2 ![Real.cos (t / R), Real.sin (t / R)] : Plane))
      (WithLp.toLp 2 ![(-Real.sin (s / R)) / R, Real.cos (s / R) / R]) s := by
    simp_rw [toLp2_eq_smul]
    exact (h1.smul_const _).add (h2.smul_const _)
  have hsmul := (hd_vec.const_smul R).const_add c
  have hrew : R • (WithLp.toLp 2 ![(-Real.sin (s / R)) / R, Real.cos (s / R) / R] : Plane) =
      WithLp.toLp 2 ![-Real.sin (s / R), Real.cos (s / R)] := by
    ext i
    fin_cases i <;> simp [mul_div_cancel₀ _ hR.ne']
  rwa [hrew] at hsmul

private lemma circleParam_deriv (c : Plane) {R : ℝ} (hR : 0 < R) (s : ℝ) :
    deriv (circleParam c R) s = WithLp.toLp 2 ![-Real.sin (s / R), Real.cos (s / R)] :=
  (circleParam_hasDerivAt c hR s).deriv

private lemma circleParam_deriv2 (c : Plane) {R : ℝ} (hR : 0 < R) (s : ℝ) :
    deriv (deriv (circleParam c R)) s =
      (-(1 / R)) • WithLp.toLp 2 ![Real.cos (s / R), Real.sin (s / R)] := by
  have hfn : deriv (circleParam c R) =
      fun t => WithLp.toLp 2 ![-Real.sin (t / R), Real.cos (t / R)] :=
    funext (circleParam_deriv c hR)
  rw [hfn]
  have h1 : HasDerivAt (fun t : ℝ => -Real.sin (t / R)) ((-(1 / R)) * Real.cos (s / R)) s := by
    have h := ((Real.hasDerivAt_sin (s / R)).comp s ((hasDerivAt_id s).div_const R)).neg
    have hfn' : (-Real.sin ∘ fun x : ℝ => id x / R) = fun t => -Real.sin (t / R) := rfl
    have hval : -(Real.cos (s / R) * (1 / R)) = (-(1 / R)) * Real.cos (s / R) := by ring
    rw [hfn', hval] at h
    exact h
  have h2 : HasDerivAt (fun t : ℝ => Real.cos (t / R)) ((-(1 / R)) * Real.sin (s / R)) s := by
    have h := (Real.hasDerivAt_cos (s / R)).comp s ((hasDerivAt_id s).div_const R)
    have hfn' : (Real.cos ∘ fun x : ℝ => id x / R) = fun t => Real.cos (t / R) := rfl
    have hval : -Real.sin (s / R) * (1 / R) = (-(1 / R)) * Real.sin (s / R) := by ring
    rw [hfn', hval] at h
    exact h
  have hd : HasDerivAt (fun t : ℝ => (WithLp.toLp 2 ![-Real.sin (t / R), Real.cos (t / R)] : Plane))
      ((-(1 / R)) • WithLp.toLp 2 ![Real.cos (s / R), Real.sin (s / R)]) s := by
    simp_rw [toLp2_eq_smul, smul_add, smul_smul]
    exact (h1.smul_const _).add (h2.smul_const _)
  exact hd.deriv

private lemma circleParam_dist (c : Plane) {R : ℝ} (hR : 0 < R) (s : ℝ) :
    dist (circleParam c R s) c = R := by
  rw [circleParam, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have h1 : ‖(WithLp.toLp 2 ![Real.cos (s / R), Real.sin (s / R)] : Plane)‖ = 1 := by
    have hsq : ‖(WithLp.toLp 2 ![Real.cos (s / R), Real.sin (s / R)] : Plane)‖ ^ 2 = 1 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (s / R), Real.sin (s / R)] : Plane)]
  rw [h1, mul_one]

private lemma circleOutNormal_param (c : Plane) {R : ℝ} (hR : 0 < R) (s : ℝ) :
    circleOutNormal c (circleParam c R s) =
      WithLp.toLp 2 ![Real.cos (s / R), Real.sin (s / R)] := by
  unfold circleOutNormal
  have hsub : circleParam c R s - c =
      R • WithLp.toLp 2 ![Real.cos (s / R), Real.sin (s / R)] := by
    simp [circleParam]
  have hnorm : ‖circleParam c R s - c‖ = R := by
    simpa [dist_eq_norm] using circleParam_dist c hR s
  rw [hnorm, hsub, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]

private lemma circleParam_firstVariation (c : Plane) {R : ℝ} (hR : 0 < R)
    {g : Plane → Plane} (hg : ContDiff ℝ 1 g) :
    curveFirstVariation (circleParam c R) (2 * Real.pi * R) g =
      (1 / R) * ∫ s in Icc 0 (2 * Real.pi * R),
        inner ℝ (g (circleParam c R s)) (circleOutNormal c (circleParam c R s)) := by
  have hL : 0 < 2 * Real.pi * R := by positivity
  rw [curve_ibp hL (circleParam_contDiff c R) (circleParam_periodic c hR) hg]
  rw [← integral_const_mul, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
  rw [circleParam_deriv2 c hR s, circleOutNormal_param c hR s, real_inner_smul_right]
  ring

private lemma circle_measure_singleton (c : Plane) {R : ℝ} (hR : 0 < R) (p : Plane) :
    curveLengthMeasure (circleParam c R) (2 * Real.pi * R) {p} = 0 := by
  have hc : Continuous (circleParam c R) := (circleParam_contDiff c R).continuous
  rw [curveLengthMeasure, Measure.map_apply hc.measurable (measurableSet_singleton p)]
  rw [Measure.restrict_apply (hc.measurable (measurableSet_singleton p))]
  have hfin : (circleParam c R ⁻¹' {p} ∩ Icc 0 (2 * Real.pi * R)).Finite := by
    by_cases hp : ∃ s₀ ∈ Icc 0 (2 * Real.pi * R), circleParam c R s₀ = p
    · obtain ⟨s₀, hs₀, rfl⟩ := hp
      refine (Set.Finite.insert 0 (Set.Finite.insert (2 * Real.pi * R) (Set.finite_singleton s₀))).subset ?_
      intro s ⟨hs_eq, hs_mem⟩
      simp only [mem_preimage, mem_singleton_iff] at hs_eq
      have hvec : WithLp.toLp 2 ![Real.cos (s / R), Real.sin (s / R)] =
          WithLp.toLp 2 ![Real.cos (s₀ / R), Real.sin (s₀ / R)] :=
        smul_right_injective Plane hR.ne' (add_left_cancel hs_eq)
      have hcos : Real.cos (s / R) = Real.cos (s₀ / R) := by
        simpa using congrArg (fun v : Plane => v 0) hvec
      have hsin : Real.sin (s / R) = Real.sin (s₀ / R) := by
        simpa using congrArg (fun v : Plane => v 1) hvec
      have hcos_sub : Real.cos (s / R - s₀ / R) = 1 := by
        rw [Real.cos_sub, hcos, hsin, ← sq, ← sq, Real.cos_sq_add_sin_sq]
      obtain ⟨k, hk⟩ := cos_eq_one_iff_int hcos_sub
      have hdiff : s - s₀ = (k : ℝ) * (2 * Real.pi * R) := by
        have h1 : (s - s₀) / R = (k : ℝ) * (2 * Real.pi) := by
          rw [sub_div]; exact hk
        calc s - s₀ = (s - s₀) / R * R := (div_mul_cancel₀ _ hR.ne').symm
          _ = (k : ℝ) * (2 * Real.pi) * R := by rw [h1]
          _ = (k : ℝ) * (2 * Real.pi * R) := by ring
      have h2piR : 0 < 2 * Real.pi * R := by positivity
      have hk_le : k ≤ 1 := by
        have h1 : (k : ℝ) < 2 := by nlinarith [hs_mem.1, hs_mem.2, hs₀.1, hs₀.2]
        have h2 : k < 2 := by exact_mod_cast h1
        omega
      have hk_ge : -1 ≤ k := by
        have h1 : (-2 : ℝ) < (k : ℝ) := by nlinarith [hs_mem.1, hs_mem.2, hs₀.1, hs₀.2]
        have h2 : -2 < k := by exact_mod_cast h1
        omega
      have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
      simp only [mem_insert_iff, mem_singleton_iff]
      rcases hcases with rfl | rfl | rfl
      · left; simp only [Int.cast_neg, Int.cast_one] at hdiff; linarith [hs_mem.1, hs₀.2]
      · right; right; simp only [Int.cast_zero, zero_mul] at hdiff; linarith
      · right; left; simp only [Int.cast_one, one_mul] at hdiff; linarith [hs_mem.2, hs₀.1]
    · push Not at hp
      have hemp : circleParam c R ⁻¹' {p} ∩ Icc 0 (2 * Real.pi * R) = ∅ := by
        ext s; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2⟩; exact hp s h2 h1
      rw [hemp]; exact Set.finite_empty
  exact hfin.measure_zero volume

/-- Measure-preserving equivalence between `ℝ × ℝ` and `Plane = EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def pairToPlane (p : ℝ × ℝ) : Plane := WithLp.toLp 2 ![p.1, p.2]

private lemma pairToPlane_measurePreserving : MeasurePreserving pairToPlane volume volume := by
  have h1 : MeasurePreserving (@WithLp.toLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 2)
  have h2 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)).symm volume volume :=
    (volume_preserving_finTwoArrow ℝ).symm
  have hcomp := h1.comp h2
  convert hcomp using 1
  ext p i
  fin_cases i <;> rfl

private lemma pairToPlane_measurableEmbedding : MeasurableEmbedding pairToPlane := by
  have h1 : MeasurableEmbedding (@WithLp.toLp 2 (Fin 2 → ℝ)) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding
  have h2 : MeasurableEmbedding (MeasurableEquiv.finTwoArrow (α := ℝ)).symm :=
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurableEmbedding
  convert h1.comp h2 using 1
  ext p i
  fin_cases i <;> rfl

private lemma pairToPlane_norm_sq (p : ℝ × ℝ) : ‖pairToPlane p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  simp [pairToPlane, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private lemma disk_div_x {R : ℝ} (hR : 0 < R) (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    (∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2},
      deriv (fun x => f (x, p.2)) p.1) =
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f (R * Real.cos θ, R * Real.sin θ) * (R * Real.cos θ) := by
  set D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2}
  have hD_meas : MeasurableSet D :=
    isOpen_lt (by fun_prop) continuous_const |>.measurableSet
  have hD_sub : D ⊆ Metric.closedBall (0 : ℝ × ℝ) R := by
    intro p hp
    simp only [D, mem_ofPred_eq] at hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
      Real.norm_eq_abs]
    constructor <;> nlinarith [sq_abs p.1, sq_abs p.2, sq_nonneg p.1, sq_nonneg p.2]
  have hfx_cont : Continuous (fun p : ℝ × ℝ => deriv (fun x => f (x, p.2)) p.1) := by
    have hEq : (fun p : ℝ × ℝ => deriv (fun x => f (x, p.2)) p.1) =
        fun p => fderiv ℝ f p (1, 0) := by
      ext p
      have h1 : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      exact ((hf.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1 h1).deriv
    rw [hEq]
    exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint_D : IntegrableOn (fun p : ℝ × ℝ => deriv (fun x => f (x, p.2)) p.1) D volume :=
    (hfx_cont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℝ × ℝ) R)).mono_set hD_sub
  have hint_ind : Integrable (D.indicator (fun p : ℝ × ℝ => deriv (fun x => f (x, p.2)) p.1))
      (volume.prod volume) :=
    (integrable_indicator_iff hD_meas).mpr hint_D
  rw [← integral_indicator hD_meas]
  change (∫ p : ℝ × ℝ, D.indicator (fun q => deriv (fun x => f (x, q.2)) q.1) p
    ∂(volume.prod volume)) = _
  rw [integral_prod_symm _ hint_ind]
  have hslice : ∀ y : ℝ,
      (∫ x : ℝ, D.indicator (fun q => deriv (fun x' => f (x', q.2)) q.1) (x, y)) =
      (Ioo (-R) R).indicator
        (fun y => f (Real.sqrt (R ^ 2 - y ^ 2), y) - f (-Real.sqrt (R ^ 2 - y ^ 2), y)) y := by
    intro y
    by_cases hy : y ∈ Ioo (-R) R
    · rw [Set.indicator_of_mem hy]
      set a := Real.sqrt (R ^ 2 - y ^ 2)
      have ha_pos : 0 < a := Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])
      have hset : ∀ x : ℝ, (x, y) ∈ D ↔ x ∈ Ioo (-a) a := by
        intro x
        simp only [D, mem_ofPred_eq, mem_Ioo]
        have ha2 : a ^ 2 = R ^ 2 - y ^ 2 := Real.sq_sqrt (by nlinarith [hy.1, hy.2])
        constructor
        · intro h
          have hx2 : x ^ 2 < a ^ 2 := by linarith
          have habs : |x| < a := by nlinarith [sq_abs x, abs_nonneg x]
          exact abs_lt.mp habs
        · intro ⟨h1, h2⟩
          have habs : |x| < a := abs_lt.mpr ⟨h1, h2⟩
          have hx2 : x ^ 2 < a ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
          linarith
      have hind_eq : (fun x : ℝ => D.indicator (fun q => deriv (fun x' => f (x', q.2)) q.1) (x, y)) =
          (Ioo (-a) a).indicator (fun x => deriv (fun x' => f (x', y)) x) := by
        ext x
        by_cases hx : x ∈ Ioo (-a) a
        · rw [Set.indicator_of_mem ((hset x).mpr hx), Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem (mt (hset x).mp hx), Set.indicator_of_notMem hx]
      rw [hind_eq, integral_indicator measurableSet_Ioo, setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := volume)),
        ← intervalIntegral.integral_of_le (by linarith)]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => f (x, y)) (fun x _ => ?_) ?_
      · have h1 : HasDerivAt (fun x' : ℝ => (x', y)) (1, 0) x :=
          (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
        have hcomp := (hf.differentiable one_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt x h1
        have hfun : (f ∘ fun x' => (x', y)) = fun x' => f (x', y) := rfl
        rw [hfun] at hcomp
        exact hcomp.deriv ▸ hcomp
      · exact (hfx_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    · rw [Set.indicator_of_notMem hy]
      have h0 : ∀ x : ℝ, (x, y) ∉ D := by
        intro x hx
        simp only [D, mem_ofPred_eq] at hx
        have hy2 : y ^ 2 < R ^ 2 := by nlinarith [sq_nonneg x]
        have habs : |y| < R := by nlinarith [sq_abs y, abs_nonneg y]
        exact hy (abs_lt.mp habs)
      have hind0 : (fun x : ℝ => D.indicator (fun q => deriv (fun x' => f (x', q.2)) q.1) (x, y)) =
          fun _ => 0 := funext fun x => Set.indicator_of_notMem (h0 x) _
      rw [hind0, integral_zero]
  simp_rw [hslice]
  rw [integral_indicator measurableSet_Ioo, setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := volume)),
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  have hcont_pos : Continuous (fun y => f (Real.sqrt (R ^ 2 - y ^ 2), y)) :=
    hf.continuous.comp ((Real.continuous_sqrt.comp (by fun_prop)).prodMk continuous_id)
  have hcont_neg : Continuous (fun y => f (-Real.sqrt (R ^ 2 - y ^ 2), y)) :=
    hf.continuous.comp (((Real.continuous_sqrt.comp (by fun_prop)).neg).prodMk continuous_id)
  rw [intervalIntegral.integral_sub (hcont_pos.intervalIntegrable _ _) (hcont_neg.intervalIntegrable _ _)]
  have hsub1 : (∫ y in (-R)..R, f (Real.sqrt (R ^ 2 - y ^ 2), y)) =
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), f (R * Real.cos θ, R * Real.sin θ) * (R * Real.cos θ) := by
    have h1 := intervalIntegral.integral_comp_mul_deriv
      (g := fun y => f (Real.sqrt (R ^ 2 - y ^ 2), y))
      (f := fun θ => R * Real.sin θ) (f' := fun θ => R * Real.cos θ)
      (a := -(Real.pi / 2)) (b := Real.pi / 2)
      (fun θ _ => (Real.hasDerivAt_sin θ).const_mul R)
      (continuous_const.mul Real.continuous_cos).continuousOn
      hcont_pos
    simp only [Real.sin_neg, Real.sin_pi_div_two, mul_neg, mul_one] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
    have hsq : R ^ 2 - (R * Real.sin θ) ^ 2 = (R * Real.cos θ) ^ 2 := by
      have := Real.cos_sq_add_sin_sq θ; nlinarith
    simp only [Function.comp_apply]
    rw [hsq, Real.sqrt_sq (mul_nonneg hR.le hcos_nn)]
  have hsub2 : -(∫ y in (-R)..R, f (-Real.sqrt (R ^ 2 - y ^ 2), y)) =
      ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), f (R * Real.cos θ, R * Real.sin θ) * (R * Real.cos θ) := by
    rw [intervalIntegral.integral_symm R (-R)]
    have h1 := intervalIntegral.integral_comp_mul_deriv
      (g := fun y => f (-Real.sqrt (R ^ 2 - y ^ 2), y))
      (f := fun θ => R * Real.sin θ) (f' := fun θ => R * Real.cos θ)
      (a := Real.pi / 2) (b := 3 * Real.pi / 2)
      (fun θ _ => (Real.hasDerivAt_sin θ).const_mul R)
      (continuous_const.mul Real.continuous_cos).continuousOn
      hcont_neg
    have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
      have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    simp only [Real.sin_pi_div_two, hsin3, mul_one, mul_neg] at h1
    rw [← h1, neg_neg]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have hcos_np : Real.cos θ ≤ 0 := by
      have hshift : θ - Real.pi ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
        constructor <;> linarith [hθ.1, hθ.2]
      have h := Real.cos_nonneg_of_mem_Icc hshift
      rw [Real.cos_sub_pi] at h
      linarith
    have hsq : R ^ 2 - (R * Real.sin θ) ^ 2 = (-(R * Real.cos θ)) ^ 2 := by
      have := Real.cos_sq_add_sin_sq θ; nlinarith
    simp only [Function.comp_apply]
    rw [hsq, Real.sqrt_sq (by nlinarith), neg_neg]
  have hcont_θ : Continuous (fun θ : ℝ => f (R * Real.cos θ, R * Real.sin θ) * (R * Real.cos θ)) := by
    exact (hf.continuous.comp ((continuous_const.mul Real.continuous_cos).prodMk
      (continuous_const.mul Real.continuous_sin))).mul (continuous_const.mul Real.continuous_cos)
  have hper_θ : Function.Periodic
      (fun θ : ℝ => f (R * Real.cos θ, R * Real.sin θ) * (R * Real.cos θ)) (2 * Real.pi) := by
    intro θ; simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
  rw [sub_eq_add_neg, hsub1, hsub2,
    intervalIntegral.integral_add_adjacent_intervals (hcont_θ.intervalIntegrable _ _)
      (hcont_θ.intervalIntegrable _ _)]
  have h3 : 3 * Real.pi / 2 = -(Real.pi / 2) + 2 * Real.pi := by ring
  rw [h3, hper_θ.intervalIntegral_add_eq (-(Real.pi / 2)) 0, zero_add]

private lemma disk_div_y {R : ℝ} (hR : 0 < R) (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    (∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2},
      deriv (fun y => f (p.1, y)) p.2) =
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f (R * Real.cos θ, R * Real.sin θ) * (R * Real.sin θ) := by
  let f' : ℝ × ℝ → ℝ := fun p => f (p.2, p.1)
  have hf' : ContDiff ℝ 1 f' := hf.comp (contDiff_snd.prodMk contDiff_fst)
  have hswap := disk_div_x hR f' hf'
  have hlhs : (∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2},
      deriv (fun y => f (p.1, y)) p.2) =
      ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2},
      deriv (fun x => f' (x, p.2)) p.1 := by
    have hmp : MeasurePreserving Prod.swap (volume.prod volume) (volume.prod volume) :=
      Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    have hpre : Prod.swap ⁻¹' {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2} =
        {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2} := by
      ext p; simp [add_comm]
    change (∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2},
        deriv (fun y => f (p.1, y)) p.2 ∂(volume.prod volume)) =
      ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2},
        deriv (fun x => f' (x, p.2)) p.1 ∂(volume.prod volume)
    have hsw := hmp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding
      (fun p => deriv (fun x => f' (x, p.2)) p.1) {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2}
    rw [hpre] at hsw
    simpa [f'] using hsw
  rw [hlhs, hswap]
  have h1 := intervalIntegral.integral_comp_sub_left
    (fun θ => f (R * Real.cos θ, R * Real.sin θ) * (R * Real.sin θ)) (Real.pi / 2)
    (a := 0) (b := 2 * Real.pi)
  have hper : Function.Periodic
      (fun θ => f (R * Real.cos θ, R * Real.sin θ) * (R * Real.sin θ)) (2 * Real.pi) := by
    intro θ; simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hshift : (∫ θ in (Real.pi / 2 - 2 * Real.pi)..(Real.pi / 2 - 0),
      f (R * Real.cos θ, R * Real.sin θ) * (R * Real.sin θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f (R * Real.cos θ, R * Real.sin θ) * (R * Real.sin θ) := by
    have hrew : Real.pi / 2 - 0 = (Real.pi / 2 - 2 * Real.pi) + 2 * Real.pi := by ring
    rw [hrew, hper.intervalIntegral_add_eq (Real.pi / 2 - 2 * Real.pi) 0, zero_add]
  rw [← hshift, ← h1]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp [f', Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]

private lemma ball_div2_eq_circle_integral (c : Plane) {R : ℝ} (hR : 0 < R)
    {g : Plane → Plane} (hg : ContDiff ℝ 1 g) :
    (∫ x in Metric.ball c R, div2 g x) =
      ∫ x, inner ℝ (g x) (circleOutNormal c x)
        ∂curveLengthMeasure (circleParam c R) (2 * Real.pi * R) := by
  let g₀ : Plane → Plane := fun x => g (x + c)
  have hg₀ : ContDiff ℝ 1 g₀ := hg.comp (contDiff_id.add contDiff_const)
  have htrans : (∫ x in Metric.ball c R, div2 g x) = ∫ x in Metric.ball (0 : Plane) R, div2 g₀ x := by
    have hmp : MeasurePreserving (fun x : Plane => x + c) volume volume :=
      measurePreserving_add_right volume c
    have hpre : (fun x : Plane => x + c) ⁻¹' Metric.ball c R = Metric.ball (0 : Plane) R := by
      ext x; simp [Metric.mem_ball, dist_eq_norm]
    have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.addRight c).measurableEmbedding
      (div2 g) (Metric.ball c R)
    rw [hpre] at h1
    rw [← h1]
    refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
    have hfd : fderiv ℝ g₀ x = fderiv ℝ g (x + c) := by
      have h1 := ((hg.differentiable one_ne_zero (x + c)).hasFDerivAt).comp x
        ((hasFDerivAt_id x).add (hasFDerivAt_const c x))
      have hfun : (g ∘ (id + fun _ => c)) = g₀ := rfl
      rw [hfun] at h1
      simpa using h1.fderiv
    simp [div2, hfd]
  rw [htrans]
  have hpreD : pairToPlane ⁻¹' Metric.ball (0 : Plane) R =
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2} := by
    ext p
    simp only [mem_preimage, Metric.mem_ball, dist_zero_right, mem_ofPred_eq]
    rw [← pairToPlane_norm_sq p]
    exact ⟨fun h => by nlinarith [norm_nonneg (pairToPlane p)],
      fun h => by nlinarith [norm_nonneg (pairToPlane p)]⟩
  have hball_eq : (∫ x in Metric.ball (0 : Plane) R, div2 g₀ x) =
      ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2}, div2 g₀ (pairToPlane p) := by
    rw [← hpreD, pairToPlane_measurePreserving.setIntegral_preimage_emb pairToPlane_measurableEmbedding]
  rw [hball_eq]
  let f₀ : ℝ × ℝ → ℝ := fun p => g₀ (pairToPlane p) 0
  let f₁ : ℝ × ℝ → ℝ := fun p => g₀ (pairToPlane p) 1
  have hpair_cd : ContDiff ℝ 1 pairToPlane := by
    have heq : pairToPlane = fun p : ℝ × ℝ =>
        p.1 • EuclideanSpace.single 0 1 + p.2 • EuclideanSpace.single 1 1 :=
      funext fun p => toLp2_eq_smul p.1 p.2
    rw [heq]
    exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)
  have hf₀_cd : ContDiff ℝ 1 f₀ := by
    have heq : f₀ = fun p => inner ℝ (g₀ (pairToPlane p)) (EuclideanSpace.single 0 1) :=
      funext fun p => (inner_single0 _).symm
    rw [heq]
    exact (hg₀.comp hpair_cd).inner ℝ contDiff_const
  have hf₁_cd : ContDiff ℝ 1 f₁ := by
    have heq : f₁ = fun p => inner ℝ (g₀ (pairToPlane p)) (EuclideanSpace.single 1 1) :=
      funext fun p => (inner_single1 _).symm
    rw [heq]
    exact (hg₀.comp hpair_cd).inner ℝ contDiff_const
  have hdiv_eq : ∀ p : ℝ × ℝ, div2 g₀ (pairToPlane p) =
      deriv (fun x => f₀ (x, p.2)) p.1 + deriv (fun y => f₁ (p.1, y)) p.2 := by
    intro p
    have hd0 : HasDerivAt (fun x => pairToPlane (x, p.2)) (EuclideanSpace.single 0 1) p.1 := by
      have heq : (fun x => pairToPlane (x, p.2)) =
          fun x => x • EuclideanSpace.single 0 1 + p.2 • EuclideanSpace.single 1 1 :=
        funext fun x => toLp2_eq_smul x p.2
      rw [heq]
      simpa using ((hasDerivAt_id p.1).smul_const
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
        (p.2 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    have hd1 : HasDerivAt (fun y => pairToPlane (p.1, y)) (EuclideanSpace.single 1 1) p.2 := by
      have heq : (fun y => pairToPlane (p.1, y)) =
          fun y => p.1 • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1 :=
        funext fun y => toLp2_eq_smul p.1 y
      rw [heq]
      simpa using ((hasDerivAt_id p.2).smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
        (p.1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have h0 : HasDerivAt (fun x => f₀ (x, p.2))
        (fderiv ℝ g₀ (pairToPlane p) (EuclideanSpace.single 0 1) 0) p.1 := by
      have hcomp := (hg₀.differentiable one_ne_zero (pairToPlane p)).hasFDerivAt.comp_hasDerivAt p.1 hd0
      have hi := hcomp.inner ℝ (hasDerivAt_const p.1 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
      simp only [Function.comp_apply] at hi
      have heq : (fun x => inner ℝ (g₀ (pairToPlane (x, p.2))) (EuclideanSpace.single 0 1)) =
          fun x => f₀ (x, p.2) := funext fun x => inner_single0 _
      rw [heq] at hi
      simpa [inner_single0] using hi
    have h1 : HasDerivAt (fun y => f₁ (p.1, y))
        (fderiv ℝ g₀ (pairToPlane p) (EuclideanSpace.single 1 1) 1) p.2 := by
      have hcomp := (hg₀.differentiable one_ne_zero (pairToPlane p)).hasFDerivAt.comp_hasDerivAt p.2 hd1
      have hi := hcomp.inner ℝ (hasDerivAt_const p.2 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
      simp only [Function.comp_apply] at hi
      have heq : (fun y => inner ℝ (g₀ (pairToPlane (p.1, y))) (EuclideanSpace.single 1 1)) =
          fun y => f₁ (p.1, y) := funext fun y => inner_single1 _
      rw [heq] at hi
      simpa [inner_single1] using hi
    simp [div2, h0.deriv, h1.deriv]
  set D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2}
  have hD_sub : D ⊆ Metric.closedBall (0 : ℝ × ℝ) R := by
    intro p hp
    simp only [D, mem_ofPred_eq] at hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
      Real.norm_eq_abs]
    constructor <;> nlinarith [sq_abs p.1, sq_abs p.2, sq_nonneg p.1, sq_nonneg p.2]
  have hint0 : IntegrableOn (fun p : ℝ × ℝ => deriv (fun x => f₀ (x, p.2)) p.1) D volume := by
    have hcont : Continuous (fun p : ℝ × ℝ => deriv (fun x => f₀ (x, p.2)) p.1) := by
      have heq : (fun p : ℝ × ℝ => deriv (fun x => f₀ (x, p.2)) p.1) =
          fun p => fderiv ℝ f₀ p (1, 0) := by
        ext p
        exact ((hf₀_cd.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1
          ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
      rw [heq]; exact (hf₀_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℝ × ℝ) R)).mono_set hD_sub
  have hint1 : IntegrableOn (fun p : ℝ × ℝ => deriv (fun y => f₁ (p.1, y)) p.2) D volume := by
    have hcont : Continuous (fun p : ℝ × ℝ => deriv (fun y => f₁ (p.1, y)) p.2) := by
      have heq : (fun p : ℝ × ℝ => deriv (fun y => f₁ (p.1, y)) p.2) =
          fun p => fderiv ℝ f₁ p (0, 1) := by
        ext p
        exact ((hf₁_cd.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2
          ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
      rw [heq]; exact (hf₁_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℝ × ℝ) R)).mono_set hD_sub
  have hD_meas : MeasurableSet D := (isOpen_lt (by fun_prop) continuous_const).measurableSet
  rw [setIntegral_congr_fun hD_meas (fun p _ => hdiv_eq p), integral_add hint0 hint1,
    disk_div_x hR f₀ hf₀_cd, disk_div_y hR f₁ hf₁_cd]
  have hcontA : Continuous (fun θ : ℝ => f₀ (R * Real.cos θ, R * Real.sin θ) * (R * Real.cos θ)) :=
    (hf₀_cd.continuous.comp ((continuous_const.mul Real.continuous_cos).prodMk
      (continuous_const.mul Real.continuous_sin))).mul (continuous_const.mul Real.continuous_cos)
  have hcontB : Continuous (fun θ : ℝ => f₁ (R * Real.cos θ, R * Real.sin θ) * (R * Real.sin θ)) :=
    (hf₁_cd.continuous.comp ((continuous_const.mul Real.continuous_cos).prodMk
      (continuous_const.mul Real.continuous_sin))).mul (continuous_const.mul Real.continuous_sin)
  rw [← intervalIntegral.integral_add (hcontA.intervalIntegrable _ _) (hcontB.intervalIntegrable _ _)]
  have hrhs_meas : AEStronglyMeasurable (fun x => inner ℝ (g x) (circleOutNormal c x))
      (curveLengthMeasure (circleParam c R) (2 * Real.pi * R)) := by
    have hm : Measurable (circleOutNormal c) := by
      unfold circleOutNormal
      exact ((continuous_norm.comp (continuous_id.sub continuous_const)).measurable.inv).smul
        (continuous_id.sub continuous_const).measurable
    exact (hg.continuous.measurable.inner hm).aestronglyMeasurable
  rw [curveLengthMeasure,
    integral_map (circleParam_contDiff c R).continuous.measurable.aemeasurable hrhs_meas]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity : 0 ≤ 2 * Real.pi * R)]
  have hsub' : (∫ s in (0 : ℝ)..(2 * Real.pi * R),
      inner ℝ (g (circleParam c R s)) (circleOutNormal c (circleParam c R s))) =
      R * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        inner ℝ (g (circleParam c R (R * θ))) (circleOutNormal c (circleParam c R (R * θ))) := by
    have h := intervalIntegral.integral_comp_mul_left
      (f := fun s => inner ℝ (g (circleParam c R s)) (circleOutNormal c (circleParam c R s)))
      (a := 0) (b := 2 * Real.pi) hR.ne'
    rw [mul_zero, mul_comm R (2 * Real.pi), smul_eq_mul] at h
    calc (∫ s in (0 : ℝ)..(2 * Real.pi * R),
            inner ℝ (g (circleParam c R s)) (circleOutNormal c (circleParam c R s)))
        = R * (R⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi * R),
            inner ℝ (g (circleParam c R s)) (circleOutNormal c (circleParam c R s))) := by
          field_simp [hR.ne']
      _ = R * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            inner ℝ (g (circleParam c R (R * θ))) (circleOutNormal c (circleParam c R (R * θ))) := by
          rw [← h]
  rw [hsub', ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hpt : pairToPlane (R * Real.cos θ, R * Real.sin θ) + c = circleParam c R (R * θ) := by
    ext i
    fin_cases i <;> simp [pairToPlane, circleParam, mul_div_cancel_left₀ _ hR.ne', add_comm]
  rw [circleOutNormal_param c hR, mul_div_cancel_left₀ _ hR.ne',
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [f₀, f₁, g₀, hpt, dotProduct, Fin.sum_univ_two, star_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma sphere_inter_closedBall_subsingleton {c₁ c₂ : Plane} {R : ℝ} (_hR : 0 < R)
    (hdist : 2 * R ≤ dist c₁ c₂) :
    (Metric.sphere c₁ R ∩ Metric.closedBall c₂ R).Subsingleton := by
  intro x hx y hy
  have hmid : ∀ p ∈ Metric.sphere c₁ R ∩ Metric.closedBall c₂ R, p = (1 / 2 : ℝ) • (c₁ + c₂) := by
    intro p ⟨hp1, hp2⟩
    rw [Metric.mem_sphere, dist_eq_norm] at hp1
    rw [Metric.mem_closedBall, dist_eq_norm] at hp2
    rw [dist_eq_norm] at hdist
    set a := p - c₁
    set b := c₂ - p
    have ha : ‖a‖ = R := hp1
    have hb : ‖b‖ ≤ R := by rwa [norm_sub_rev]
    have hab : c₂ - c₁ = a + b := by dsimp only [a, b]; abel
    have hnorm_ab : 2 * R ≤ ‖a + b‖ := by
      rw [← hab, norm_sub_rev]; exact hdist
    have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
    have hb_eq : ‖b‖ = R := by linarith
    have hab_eq : ‖a + b‖ = 2 * R := by linarith
    have hpara := parallelogram_law_with_norm ℝ a b
    have hsub0 : ‖a - b‖ = 0 := by
      have hsq : ‖a - b‖ ^ 2 = 0 := by
        rw [hab_eq, ha, hb_eq] at hpara
        nlinarith
      exact sq_eq_zero_iff.mp hsq
    have hab' : a = b := sub_eq_zero.mp (norm_eq_zero.mp hsub0)
    have h2p : (2 : ℝ) • p = c₁ + c₂ := by
      have : p - c₁ = c₂ - p := hab'
      calc (2 : ℝ) • p = p + p := two_smul ℝ p
        _ = c₁ + c₂ := by
          have := congrArg (· + (c₁ + p)) this
          simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
    calc p = (1 / 2 : ℝ) • ((2 : ℝ) • p) := by rw [smul_smul]; norm_num
      _ = (1 / 2 : ℝ) • (c₁ + c₂) := by rw [h2p]
  rw [hmid x hx, hmid y hy]

private lemma outNormal_ae_eq_circle (F : EqualBallFamily) (i : Fin F.k) :
    F.outNormal =ᵐ[curveLengthMeasure (circleParam (F.centers i) F.radius) (2 * Real.pi * F.radius)]
      circleOutNormal (F.centers i) := by
  let μ := curveLengthMeasure (circleParam (F.centers i) F.radius) (2 * Real.pi * F.radius)
  let bad : Set Plane := ⋃ j : {j : Fin F.k // j ≠ i},
    (Metric.sphere (F.centers i) F.radius ∩ Metric.closedBall (F.centers j.1) F.radius)
  have hbad_zero : μ bad = 0 := by
    refine measure_iUnion_null fun j => ?_
    have hsub := sphere_inter_closedBall_subsingleton F.radius_pos
      (F.disjoint_centers i j.1 j.2.symm)
    rcases hsub.eq_empty_or_singleton with hemp | ⟨p, hp⟩
    · rw [hemp, measure_empty]
    · rw [hp]; exact circle_measure_singleton (F.centers i) F.radius_pos p
  have hmem_sph : ∀ᵐ x ∂μ, dist x (F.centers i) = F.radius := by
    have hc : Continuous (circleParam (F.centers i) F.radius) :=
      (circleParam_contDiff _ _).continuous
    rw [ae_iff]
    have hsub : {x | ¬ dist x (F.centers i) = F.radius} ⊆
        (Metric.sphere (F.centers i) F.radius)ᶜ := fun x hx => hx
    refine measure_mono_null hsub ?_
    dsimp only [μ]
    rw [curveLengthMeasure, Measure.map_apply hc.measurable Metric.isClosed_sphere.measurableSet.compl,
      Measure.restrict_apply (hc.measurable Metric.isClosed_sphere.measurableSet.compl)]
    have hemp : circleParam (F.centers i) F.radius ⁻¹' (Metric.sphere (F.centers i) F.radius)ᶜ ∩
        Icc 0 (2 * Real.pi * F.radius) = ∅ := by
      ext s; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, Metric.mem_sphere,
        circleParam_dist _ F.radius_pos s, not_true_eq_false, false_and, mem_empty_iff_false]
    rw [hemp, measure_empty]
  have hnot_bad : ∀ᵐ x ∂μ, x ∉ bad := by
    rw [ae_iff]
    simpa using hbad_zero
  filter_upwards [hmem_sph, hnot_bad] with x hxi hxbad
  have hex : ∃ j : Fin F.k, dist x (F.centers j) = F.radius := ⟨i, hxi⟩
  unfold EqualBallFamily.outNormal
  rw [dif_pos hex]
  have hchoose : Classical.choose hex = i := by
    by_contra hne
    apply hxbad
    refine Set.mem_iUnion.mpr ⟨⟨Classical.choose hex, hne⟩, ?_, ?_⟩
    · exact hxi
    · exact (Classical.choose_spec hex).le
  rw [hchoose]

private lemma equalBallFamily_not_single_ball (F : EqualBallFamily) (hk : 2 ≤ F.k)
    (c : Plane) {r : ℝ} (hr : 0 < r) :
    volume (symmDiff F.openSet (Metric.ball c r)) ≠ 0 := by
  intro hvol0
  have hopen_sub : F.openSet ⊆ Metric.closedBall c r := by
    by_contra hnot
    rw [Set.not_subset] at hnot
    obtain ⟨x, hxF, hxB⟩ := hnot
    have hopenU : IsOpen (F.openSet \ Metric.closedBall c r) :=
      (isOpen_iUnion fun _ => Metric.isOpen_ball).sdiff Metric.isClosed_closedBall
    have hpos : 0 < volume (F.openSet \ Metric.closedBall c r) :=
      hopenU.measure_pos volume ⟨x, hxF, hxB⟩
    have hsub : F.openSet \ Metric.closedBall c r ⊆ symmDiff F.openSet (Metric.ball c r) := by
      intro y ⟨hy1, hy2⟩
      exact Or.inl ⟨hy1, fun hy3 => hy2 (Metric.ball_subset_closedBall hy3)⟩
    have hle := measure_mono (μ := volume) hsub
    rw [hvol0] at hle
    exact hpos.ne' (nonpos_iff_eq_zero.mp hle)
  have hball_sub : Metric.ball c r ⊆ F.closedSet := by
    by_contra hnot
    rw [Set.not_subset] at hnot
    obtain ⟨x, hxB, hxF⟩ := hnot
    have hclosed : IsClosed F.closedSet := isClosed_iUnion_of_finite fun _ => Metric.isClosed_closedBall
    have hopenU : IsOpen (Metric.ball c r \ F.closedSet) := Metric.isOpen_ball.sdiff hclosed
    have hpos : 0 < volume (Metric.ball c r \ F.closedSet) :=
      hopenU.measure_pos volume ⟨x, hxB, hxF⟩
    have hsub : Metric.ball c r \ F.closedSet ⊆ symmDiff F.openSet (Metric.ball c r) := by
      intro y ⟨hy1, hy2⟩
      exact Or.inr ⟨hy1, fun hy3 => hy2 (by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy3
        exact Set.mem_iUnion.mpr ⟨i, Metric.ball_subset_closedBall hi⟩)⟩
    have hle := measure_mono (μ := volume) hsub
    rw [hvol0] at hle
    exact hpos.ne' (nonpos_iff_eq_zero.mp hle)
  let i0 : Fin F.k := ⟨0, by omega⟩
  let i1 : Fin F.k := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have hci_le : ∀ i : Fin F.k, dist (F.centers i) c + F.radius ≤ r := by
    intro i
    by_cases hceq : F.centers i = c
    · rw [hceq, dist_self, zero_add]
      by_contra hgt
      push Not at hgt
      let w : Plane := c + ((r + F.radius) / 2) • EuclideanSpace.single 0 1
      have hw_in : w ∈ F.openSet := by
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        rw [hceq, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith [F.radius_pos]), PiLp.norm_single, norm_one, mul_one]
        linarith
      have hw_out := hopen_sub hw_in
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith [F.radius_pos]), PiLp.norm_single, norm_one, mul_one] at hw_out
      linarith
    · have hdpos : 0 < dist (F.centers i) c := dist_pos.mpr hceq
      by_contra hgt
      push Not at hgt
      set u : Plane := (dist (F.centers i) c)⁻¹ • (F.centers i - c)
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdpos), ← dist_eq_norm,
          inv_mul_cancel₀ hdpos.ne']
      set t : ℝ := max (F.radius / 2) ((r - dist (F.centers i) c + F.radius) / 2)
      have ht_pos : 0 < t := lt_of_lt_of_le (by linarith [F.radius_pos]) (le_max_left _ _)
      have ht_lt : t < F.radius := by
        refine max_lt (by linarith [F.radius_pos]) ?_
        linarith
      have hw_in : F.centers i + t • u ∈ F.openSet := by
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos ht_pos, hu_norm, mul_one]
        exact ht_lt
      have hw_cb := hopen_sub hw_in
      rw [Metric.mem_closedBall, dist_eq_norm] at hw_cb
      have hrew : F.centers i + t • u - c = (1 + t * (dist (F.centers i) c)⁻¹) • (F.centers i - c) := by
        simp only [u, smul_smul, add_smul, one_smul]
        abel
      rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← dist_eq_norm] at hw_cb
      have hmul : (1 + t * (dist (F.centers i) c)⁻¹) * dist (F.centers i) c =
          dist (F.centers i) c + t := by
        field_simp [hdpos.ne']
      rw [hmul] at hw_cb
      have ht_ge : (r - dist (F.centers i) c + F.radius) / 2 ≤ t := le_max_right _ _
      linarith
  have hr_gt_R : F.radius < r := by
    have h0 := hci_le i0
    have h1 := hci_le i1
    have hd := F.disjoint_centers i0 i1 hi01
    have htri := dist_triangle_right (F.centers i0) (F.centers i1) c
    linarith [F.radius_pos]
  let badSphere : Set Plane := {x ∈ Metric.sphere (F.centers i0) F.radius | dist x c = r}
  have hbadSphere_sub : badSphere.Subsingleton := by
    intro x hx y hy
    by_cases hceq : F.centers i0 = c
    · exfalso
      have h1 : dist x c = F.radius := by rw [← hceq]; exact hx.1
      linarith [hx.2]
    · have huniq : ∀ p ∈ badSphere,
          p = F.centers i0 + (F.radius / dist (F.centers i0) c) • (F.centers i0 - c) := by
        intro p ⟨hp_sph, hp_r⟩
        have hd_pos : 0 < dist (F.centers i0) c := dist_pos.mpr hceq
        have hsum_eq : dist (F.centers i0) c + F.radius = r := by
          have htri := dist_triangle p (F.centers i0) c
          rw [hp_r, hp_sph] at htri
          linarith [hci_le i0]
        set a := p - F.centers i0
        set b := F.centers i0 - c
        have ha : ‖a‖ = F.radius := by simpa [dist_eq_norm] using hp_sph
        have hb : ‖b‖ = dist (F.centers i0) c := (dist_eq_norm _ _).symm
        have hab : ‖a + b‖ = F.radius + dist (F.centers i0) c := by
          have : a + b = p - c := by dsimp only [a, b]; abel
          rw [this, ← dist_eq_norm, hp_r]; linarith
        have hinner : inner ℝ a b = F.radius * dist (F.centers i0) c := by
          have hsq := norm_add_sq_real a b
          rw [hab, ha, hb] at hsq
          nlinarith
        have hcomb0 : ‖‖b‖ • a - ‖a‖ • b‖ = 0 := by
          have hsq : ‖‖b‖ • a - ‖a‖ • b‖ ^ 2 = 0 := by
            rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _),
              real_inner_smul_left, real_inner_smul_right, ha, hb, hinner]
            ring
          exact sq_eq_zero_iff.mp hsq
        have hcomb : dist (F.centers i0) c • a = F.radius • b := by
          have h1 := sub_eq_zero.mp (norm_eq_zero.mp hcomb0)
          rwa [ha, hb] at h1
        have ha_eq : a = (F.radius / dist (F.centers i0) c) • b := by
          calc a = (dist (F.centers i0) c)⁻¹ • (dist (F.centers i0) c • a) := by
                rw [smul_smul, inv_mul_cancel₀ hd_pos.ne', one_smul]
            _ = (dist (F.centers i0) c)⁻¹ • (F.radius • b) := by rw [hcomb]
            _ = (F.radius / dist (F.centers i0) c) • b := by rw [smul_smul, div_eq_inv_mul]
        calc p = F.centers i0 + a := by dsimp only [a]; abel
          _ = F.centers i0 + (F.radius / dist (F.centers i0) c) • (F.centers i0 - c) := by rw [ha_eq]
      rw [huniq x hx, huniq y hy]
  let badAll : Set Plane := badSphere ∪ ⋃ j : {j : Fin F.k // j ≠ i0},
    (Metric.sphere (F.centers i0) F.radius ∩ Metric.closedBall (F.centers j.1) F.radius)
  have hbadAll_fin : badAll.Finite := by
    refine hbadSphere_sub.finite.union (Set.finite_iUnion fun j => ?_)
    exact (sphere_inter_closedBall_subsingleton F.radius_pos
      (F.disjoint_centers i0 j.1 j.2.symm)).finite
  have hsph_inf : (Metric.sphere (F.centers i0) F.radius).Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => circleParam (F.centers i0) F.radius (F.radius / ((n : ℝ) + 1))) ?_ ?_
    · intro m n hmn
      have hvec := smul_right_injective Plane F.radius_pos.ne' (add_left_cancel hmn)
      have hsin : Real.sin (1 / ((m : ℝ) + 1)) = Real.sin (1 / ((n : ℝ) + 1)) := by
        have h := congrArg (fun v : Plane => v 1) hvec
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero,
          div_div_cancel_left' F.radius_pos.ne'] at h
        simpa [one_div] using h
      have h1 : 1 / ((m : ℝ) + 1) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
        have hpi : 3 < Real.pi := Real.pi_gt_three
        have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have hle : 1 / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hm1 (by positivity)
        constructor <;> linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
      have h2 : 1 / ((n : ℝ) + 1) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
        have hpi : 3 < Real.pi := Real.pi_gt_three
        have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hle : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hn1 (by positivity)
        constructor <;> linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      have heq := Real.injOn_sin h1 h2 hsin
      have hcast : (m : ℝ) + 1 = (n : ℝ) + 1 := by
        have := congrArg Inv.inv heq
        simpa [one_div] using this
      exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ))
    · intro n
      exact circleParam_dist (F.centers i0) F.radius_pos _
  obtain ⟨x, hx_sph, hx_not_bad⟩ := (hsph_inf.sdiff hbadAll_fin).nonempty
  have hx_lt_r : dist x c < r := by
    have hle : dist x c ≤ r := by
      have htri := dist_triangle x (F.centers i0) c
      rw [Metric.mem_sphere.mp hx_sph] at htri
      linarith [hci_le i0]
    exact lt_of_le_of_ne hle fun heq => hx_not_bad (Or.inl ⟨hx_sph, heq⟩)
  have hx_not_other : ∀ j : Fin F.k, j ≠ i0 → x ∉ Metric.closedBall (F.centers j) F.radius := by
    intro j hj hxmem
    exact hx_not_bad (Or.inr (Set.mem_iUnion.mpr ⟨⟨j, hj⟩, hx_sph, hxmem⟩))
  let otherClosed : Set Plane := ⋃ j : {j : Fin F.k // j ≠ i0},
    Metric.closedBall (F.centers j.1) F.radius
  have hopen_good : IsOpen (Metric.ball c r \ otherClosed) :=
    Metric.isOpen_ball.sdiff (isClosed_iUnion_of_finite fun _ => Metric.isClosed_closedBall)
  have hx_good : x ∈ Metric.ball c r \ otherClosed := by
    refine ⟨hx_lt_r, ?_⟩
    intro hmem
    obtain ⟨⟨j, hj⟩, hjmem⟩ := Set.mem_iUnion.mp hmem
    exact hx_not_other j hj hjmem
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hopen_good x hx_good
  let y : Plane := x + (ε / 2) • circleOutNormal (F.centers i0) x
  have hnorm_out : ‖circleOutNormal (F.centers i0) x‖ = 1 := by
    unfold circleOutNormal
    have hnx : ‖x - F.centers i0‖ = F.radius := by simpa [dist_eq_norm] using hx_sph
    rw [norm_smul, Real.norm_eq_abs, hnx, abs_of_pos (inv_pos.mpr F.radius_pos),
      inv_mul_cancel₀ F.radius_pos.ne']
  have hy_ball : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by linarith), hnorm_out, mul_one]
    linarith
  obtain ⟨hy_B, hy_not_other⟩ := hε_sub hy_ball
  have hy_in_F := hball_sub hy_B
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy_in_F
  by_cases hji : j = i0
  · subst hji
    rw [Metric.mem_closedBall, dist_eq_norm] at hj
    have hnx : ‖x - F.centers i0‖ = F.radius := by simpa [dist_eq_norm] using hx_sph
    have hrew : y - F.centers i0 = (1 + (ε / 2) * F.radius⁻¹) • (x - F.centers i0) := by
      simp only [y, circleOutNormal, hnx, smul_smul, add_smul, one_smul]
      abel
    have hpos_c : 0 < 1 + (ε / 2) * F.radius⁻¹ := by
      have := F.radius_pos; positivity
    rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos hpos_c, hnx] at hj
    have hmul : (1 + (ε / 2) * F.radius⁻¹) * F.radius = F.radius + ε / 2 := by
      field_simp [F.radius_pos.ne']
    rw [hmul] at hj
    linarith
  · exact hy_not_other (Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)

private lemma part5a : ∀ F : EqualBallFamily,
    F.boundaryMeasure Set.univ = ENNReal.ofReal (2 * Real.pi * (F.k : ℝ) * F.radius) ∧
    volume (F.closedSet \ F.openSet) = 0 ∧
    Integrable F.meanCurv F.boundaryMeasure ∧
    (∀ᵐ x ∂F.boundaryMeasure, ‖F.meanCurv x‖ = 1 / F.radius) ∧
    (∀ g : Plane → Plane, ContDiff ℝ 1 g → HasCompactSupport g →
      F.firstVariation g = -(∫ x, inner ℝ (g x) (F.meanCurv x) ∂F.boundaryMeasure) ∧
      (∫ x in F.openSet, div2 g x) = ∫ x, inner ℝ (g x) (F.outNormal x) ∂F.boundaryMeasure) ∧
    (2 ≤ F.k → ∀ (c : Plane) (r : ℝ), 0 < r →
      volume (symmDiff F.openSet (Metric.ball c r)) ≠ 0) := by
  intro F
  have hR := F.radius_pos
  have h2piR : 0 < 2 * Real.pi * F.radius := by positivity
  have hμ_univ : ∀ i : Fin F.k,
      curveLengthMeasure (circleParam (F.centers i) F.radius) (2 * Real.pi * F.radius) Set.univ =
        ENNReal.ofReal (2 * Real.pi * F.radius) := by
    intro i
    rw [curveLengthMeasure,
      Measure.map_apply (circleParam_contDiff _ _).continuous.measurable MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
  have h1 : F.boundaryMeasure Set.univ = ENNReal.ofReal (2 * Real.pi * (F.k : ℝ) * F.radius) := by
    rw [EqualBallFamily.boundaryMeasure, Measure.finsetSum_apply]
    simp_rw [hμ_univ]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg F.k)]
    congr 1; ring
  have h2 : volume (F.closedSet \ F.openSet) = 0 := by
    have hsub : F.closedSet \ F.openSet ⊆ ⋃ i : Fin F.k, Metric.sphere (F.centers i) F.radius := by
      intro x ⟨hxc, hxo⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxc
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      have hnot : x ∉ Metric.ball (F.centers i) F.radius := fun h => hxo (Set.mem_iUnion.mpr ⟨i, h⟩)
      rw [Metric.mem_sphere]
      exact le_antisymm (Metric.mem_closedBall.mp hi) (not_lt.mp hnot)
    refine measure_mono_null hsub (measure_iUnion_null fun i => ?_)
    exact Measure.addHaar_sphere volume (F.centers i) F.radius
  have hout_ae : ∀ i : Fin F.k,
      ∀ᵐ x ∂curveLengthMeasure (circleParam (F.centers i) F.radius) (2 * Real.pi * F.radius),
        F.outNormal x = circleOutNormal (F.centers i) x ∧ ‖F.outNormal x‖ = 1 := by
    intro i
    have hae := outNormal_ae_eq_circle F i
    have hsph : ∀ᵐ x ∂curveLengthMeasure (circleParam (F.centers i) F.radius) (2 * Real.pi * F.radius),
        dist x (F.centers i) = F.radius := by
      rw [ae_iff]
      have hset : {x | ¬ dist x (F.centers i) = F.radius} = (Metric.sphere (F.centers i) F.radius)ᶜ := rfl
      rw [hset, curveLengthMeasure,
        Measure.map_apply (circleParam_contDiff _ _).continuous.measurable Metric.isClosed_sphere.measurableSet.compl,
        Measure.restrict_apply ((circleParam_contDiff _ _).continuous.measurable Metric.isClosed_sphere.measurableSet.compl)]
      have hemp : circleParam (F.centers i) F.radius ⁻¹' (Metric.sphere (F.centers i) F.radius)ᶜ ∩
          Icc 0 (2 * Real.pi * F.radius) = ∅ := by
        ext s; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, Metric.mem_sphere,
          circleParam_dist _ hR s, not_true_eq_false, false_and, mem_empty_iff_false]
      rw [hemp, measure_empty]
    filter_upwards [hae, hsph] with x hx hd
    refine ⟨hx, ?_⟩
    rw [hx, circleOutNormal, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, hd,
      abs_of_pos (inv_pos.mpr hR), inv_mul_cancel₀ hR.ne']
  have hmc_int_i : ∀ i : Fin F.k,
      Integrable F.meanCurv
        (curveLengthMeasure (circleParam (F.centers i) F.radius) (2 * Real.pi * F.radius)) := by
    intro i
    have hfin : IsFiniteMeasure
        (curveLengthMeasure (circleParam (F.centers i) F.radius) (2 * Real.pi * F.radius)) :=
      ⟨by rw [hμ_univ i]; exact ENNReal.ofReal_lt_top⟩
    have hm : AEStronglyMeasurable (fun x => (-(1 / F.radius)) • circleOutNormal (F.centers i) x)
        (curveLengthMeasure (circleParam (F.centers i) F.radius) (2 * Real.pi * F.radius)) := by
      have hmeas : Measurable (circleOutNormal (F.centers i)) := by
        unfold circleOutNormal
        exact ((continuous_norm.comp (continuous_id.sub continuous_const)).measurable.inv).smul
          (continuous_id.sub continuous_const).measurable
      exact (hmeas.const_smul (-(1 / F.radius))).aestronglyMeasurable
    have hbd : ∀ᵐ x ∂curveLengthMeasure (circleParam (F.centers i) F.radius) (2 * Real.pi * F.radius),
        ‖F.meanCurv x‖ ≤ 1 / F.radius := by
      filter_upwards [hout_ae i] with x ⟨_, hnx⟩
      rw [EqualBallFamily.meanCurv, norm_smul, Real.norm_eq_abs, hnx, mul_one, abs_neg,
        abs_of_pos (by positivity)]
    have hae_mc : F.meanCurv =ᵐ[curveLengthMeasure (circleParam (F.centers i) F.radius)
        (2 * Real.pi * F.radius)]
        fun x => (-(1 / F.radius)) • circleOutNormal (F.centers i) x := by
      filter_upwards [hout_ae i] with x ⟨hx, _⟩
      simp [EqualBallFamily.meanCurv, hx]
    exact Integrable.of_bound (hm.congr hae_mc.symm) (1 / F.radius) hbd
  have h3 : Integrable F.meanCurv F.boundaryMeasure := by
    rw [EqualBallFamily.boundaryMeasure]
    exact integrable_finsetSum_measure.mpr fun i _ => hmc_int_i i
  have h4 : ∀ᵐ x ∂F.boundaryMeasure, ‖F.meanCurv x‖ = 1 / F.radius := by
    rw [EqualBallFamily.boundaryMeasure, ae_iff, Measure.finsetSum_apply, Finset.sum_eq_zero_iff]
    intro i _
    rw [← ae_iff]
    filter_upwards [hout_ae i] with x ⟨_, hnx⟩
    rw [EqualBallFamily.meanCurv, norm_smul, Real.norm_eq_abs, hnx, mul_one, abs_neg,
      abs_of_pos (by positivity)]
  have h5 : ∀ g : Plane → Plane, ContDiff ℝ 1 g → HasCompactSupport g →
      F.firstVariation g = -(∫ x, inner ℝ (g x) (F.meanCurv x) ∂F.boundaryMeasure) ∧
      (∫ x in F.openSet, div2 g x) = ∫ x, inner ℝ (g x) (F.outNormal x) ∂F.boundaryMeasure := by
    intro g hg _hcs
    have hint_gmc : ∀ i : Fin F.k,
        Integrable (fun x => inner ℝ (g x) (F.meanCurv x))
          (curveLengthMeasure (circleParam (F.centers i) F.radius) (2 * Real.pi * F.radius)) := by
      intro i
      have hfin : IsFiniteMeasure
          (curveLengthMeasure (circleParam (F.centers i) F.radius) (2 * Real.pi * F.radius)) :=
        ⟨by rw [hμ_univ i]; exact ENNReal.ofReal_lt_top⟩
      have hcomp : IsCompact (circleParam (F.centers i) F.radius '' Icc 0 (2 * Real.pi * F.radius)) :=
        isCompact_Icc.image (circleParam_contDiff _ _).continuous
      obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (hg.continuous.continuousOn)
      have hae_g : ∀ᵐ x ∂curveLengthMeasure (circleParam (F.centers i) F.radius) (2 * Real.pi * F.radius),
          ‖g x‖ ≤ M := by
        rw [ae_iff]
        have hset_eq : {a | ¬ ‖g a‖ ≤ M} = {a | M < ‖g a‖} := by
          ext a; simp [not_le]
        rw [hset_eq, curveLengthMeasure]
        have hmopen : MeasurableSet {a | M < ‖g a‖} :=
          (isOpen_lt continuous_const (continuous_norm.comp hg.continuous)).measurableSet
        rw [Measure.map_apply (circleParam_contDiff _ _).continuous.measurable hmopen,
          Measure.restrict_apply ((circleParam_contDiff _ _).continuous.measurable hmopen)]
        have hemp : circleParam (F.centers i) F.radius ⁻¹' {a | M < ‖g a‖} ∩
            Icc 0 (2 * Real.pi * F.radius) = ∅ := by
          ext s; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_empty_iff_false,
            iff_false, not_and]
          intro hgt hs; exact not_lt.mpr (hM _ ⟨s, hs, rfl⟩) hgt
        rw [hemp, measure_empty]
      refine Integrable.of_bound
        (hg.continuous.aestronglyMeasurable.inner (hmc_int_i i).aestronglyMeasurable)
        (max M 0 * (1 / F.radius)) ?_
      filter_upwards [hae_g, hout_ae i] with x hxg ⟨_, hnx⟩
      rw [Real.norm_eq_abs]
      have hmc : ‖F.meanCurv x‖ = 1 / F.radius := by
        rw [EqualBallFamily.meanCurv, norm_smul, Real.norm_eq_abs, hnx, mul_one, abs_neg,
          abs_of_pos (by positivity)]
      calc |inner ℝ (g x) (F.meanCurv x)| ≤ ‖g x‖ * ‖F.meanCurv x‖ := abs_real_inner_le_norm _ _
        _ ≤ max M 0 * (1 / F.radius) := by
          rw [hmc]; exact mul_le_mul_of_nonneg_right (hxg.trans (le_max_left M 0)) (by positivity)
    have hint_gout : ∀ i : Fin F.k,
        Integrable (fun x => inner ℝ (g x) (F.outNormal x))
          (curveLengthMeasure (circleParam (F.centers i) F.radius) (2 * Real.pi * F.radius)) := by
      intro i
      have heq : (fun x => inner ℝ (g x) (F.outNormal x)) =
          fun x => (-F.radius) * inner ℝ (g x) (F.meanCurv x) := by
        ext x
        rw [EqualBallFamily.meanCurv, real_inner_smul_right]
        field_simp [hR.ne']
      rw [heq]
      exact (hint_gmc i).const_mul (-F.radius)
    constructor
    · rw [EqualBallFamily.boundaryMeasure, integral_finsetSum_measure (fun i _ => hint_gmc i),
        ← Finset.sum_neg_distrib, EqualBallFamily.firstVariation]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [circleParam_firstVariation (F.centers i) hR hg]
      have hcongr : (∫ x, inner ℝ (g x) (F.meanCurv x)
            ∂curveLengthMeasure (circleParam (F.centers i) F.radius) (2 * Real.pi * F.radius)) =
          (-(1 / F.radius)) * ∫ x, inner ℝ (g x) (circleOutNormal (F.centers i) x)
            ∂curveLengthMeasure (circleParam (F.centers i) F.radius) (2 * Real.pi * F.radius) := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hout_ae i] with x ⟨hx, _⟩
        rw [EqualBallFamily.meanCurv, hx, real_inner_smul_right]
      have hmap : (∫ x, inner ℝ (g x) (circleOutNormal (F.centers i) x)
            ∂curveLengthMeasure (circleParam (F.centers i) F.radius) (2 * Real.pi * F.radius)) =
          ∫ s in Icc 0 (2 * Real.pi * F.radius),
            inner ℝ (g (circleParam (F.centers i) F.radius s))
              (circleOutNormal (F.centers i) (circleParam (F.centers i) F.radius s)) := by
        have hm : Measurable (circleOutNormal (F.centers i)) := by
          unfold circleOutNormal
          exact ((continuous_norm.comp (continuous_id.sub continuous_const)).measurable.inv).smul
            (continuous_id.sub continuous_const).measurable
        exact integral_map (circleParam_contDiff _ _).continuous.measurable.aemeasurable
          (hg.continuous.measurable.inner hm).aestronglyMeasurable
      rw [hcongr, hmap]
      ring
    · have hunion : F.openSet = ⋃ i ∈ (Finset.univ : Finset (Fin F.k)),
          Metric.ball (F.centers i) F.radius := by
        ext x; simp [EqualBallFamily.openSet]
      rw [hunion,
        integral_biUnion_finset Finset.univ (fun _ _ => measurableSet_ball)
          (fun i _ j _ hij => Metric.ball_disjoint_ball (by linarith [F.disjoint_centers i j hij]))
          (fun i _ => by
            have hdiv_cont : Continuous (div2 g) := by
              have heq : div2 g = fun x =>
                  inner ℝ (fderiv ℝ g x (EuclideanSpace.single 0 1)) (EuclideanSpace.single 0 1) +
                  inner ℝ (fderiv ℝ g x (EuclideanSpace.single 1 1)) (EuclideanSpace.single 1 1) := by
                ext x; simp [div2, inner_single0, inner_single1]
              rw [heq]
              exact (((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).inner
                  continuous_const).add
                (((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).inner
                  continuous_const)
            exact (hdiv_cont.continuousOn.integrableOn_compact
              (isCompact_closedBall (F.centers i) F.radius)).mono_set Metric.ball_subset_closedBall)]
      rw [EqualBallFamily.boundaryMeasure, integral_finsetSum_measure (fun i _ => hint_gout i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ball_div2_eq_circle_integral (F.centers i) hR hg]
      refine integral_congr_ae ?_
      filter_upwards [hout_ae i] with x ⟨hx, _⟩
      rw [hx]
  exact ⟨h1, h2, h3, h4, h5, fun hk c r hr => equalBallFamily_not_single_ball F hk c hr⟩

/-! ## Section 5 - Conjunct 5b (Singular connected compact two-tangent-unit-disks counterexample) -/

private noncomputable def twoDisks : EqualBallFamily where
  k := 2
  centers := ![-EuclideanSpace.single 0 1, EuclideanSpace.single 0 1]
  radius := 1
  radius_pos := zero_lt_one
  disjoint_centers := by
    intro i j hij
    have hnorm : ‖(2 : ℝ) • (EuclideanSpace.single 0 1 : Plane)‖ = 2 := by
      simp [norm_smul]
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · simp only [Fin.isValue, dist_eq_norm, mul_one]
      change 2 ≤ ‖-(EuclideanSpace.single 0 1 : Plane) - EuclideanSpace.single 0 1‖
      have : -(EuclideanSpace.single 0 1 : Plane) - EuclideanSpace.single 0 1 =
          -((2 : ℝ) • (EuclideanSpace.single 0 1 : Plane)) := by
        rw [two_smul]; abel
      rw [this, norm_neg, hnorm]
    · simp only [Fin.isValue, dist_eq_norm, mul_one]
      change 2 ≤ ‖(EuclideanSpace.single 0 1 : Plane) - -(EuclideanSpace.single 0 1 : Plane)‖
      have : (EuclideanSpace.single 0 1 : Plane) - -(EuclideanSpace.single 0 1 : Plane) =
          (2 : ℝ) • (EuclideanSpace.single 0 1 : Plane) := by
        rw [two_smul]; abel
      rw [this, hnorm]
    · exact False.elim (hij rfl)

private lemma circleParam_left_norm_sq (s : ℝ) :
    ‖circleParam (-EuclideanSpace.single 0 1) 1 s‖ ^ 2 = 4 * Real.sin (s / 2) ^ 2 := by
  have h0 : circleParam (-EuclideanSpace.single 0 1) 1 s 0 = Real.cos s - 1 := by
    simp [circleParam]; ring
  have h1 : circleParam (-EuclideanSpace.single 0 1) 1 s 1 = Real.sin s := by
    simp [circleParam]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, h0, h1, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
  have hcs := Real.cos_sq_add_sin_sq s
  have hhalf : Real.cos s = 1 - 2 * Real.sin (s / 2) ^ 2 := by
    have := Real.cos_two_mul' (s / 2)
    have h2 : 2 * (s / 2) = s := by ring
    rw [h2] at this
    have hcs2 := Real.cos_sq_add_sin_sq (s / 2)
    linarith
  nlinarith

private lemma circleParam_right_norm_sq (s : ℝ) :
    ‖circleParam (EuclideanSpace.single 0 1) 1 s‖ ^ 2 = 4 * Real.cos (s / 2) ^ 2 := by
  have h0 : circleParam (EuclideanSpace.single 0 1) 1 s 0 = 1 + Real.cos s := by
    simp [circleParam]
  have h1 : circleParam (EuclideanSpace.single 0 1) 1 s 1 = Real.sin s := by
    simp [circleParam]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, h0, h1, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
  have hcs := Real.cos_sq_add_sin_sq s
  have hhalf : Real.cos s = 2 * Real.cos (s / 2) ^ 2 - 1 := by
    have := Real.cos_two_mul' (s / 2)
    have h2 : 2 * (s / 2) = s := by ring
    rw [h2] at this
    have hcs2 := Real.cos_sq_add_sin_sq (s / 2)
    linarith
  nlinarith

private lemma twoDisks_ball_measure {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2) :
    (twoDisks.boundaryMeasure (Metric.ball (0 : Plane) r)).toReal = 8 * Real.arcsin (r / 2) := by
  set α : ℝ := Real.arcsin (r / 2)
  have hα_pos : 0 < α := Real.arcsin_pos.mpr (by linarith)
  have hα_lt : α < Real.pi / 2 := by
    rw [Real.arcsin_lt_pi_div_two]
    linarith
  have hsin_α : Real.sin α = r / 2 := Real.sin_arcsin (by linarith) (by linarith)
  have hleft : curveLengthMeasure (circleParam (-EuclideanSpace.single 0 1) 1) (2 * Real.pi * 1)
      (Metric.ball (0 : Plane) r) = ENNReal.ofReal (4 * α) := by
    rw [curveLengthMeasure,
      Measure.map_apply (circleParam_contDiff _ _).continuous.measurable measurableSet_ball,
      Measure.restrict_apply ((circleParam_contDiff _ _).continuous.measurable measurableSet_ball)]
    have hset : circleParam (-EuclideanSpace.single 0 1) 1 ⁻¹' Metric.ball (0 : Plane) r ∩
        Icc 0 (2 * Real.pi * 1) =
        Ico 0 (2 * α) ∪ Ioc (2 * Real.pi - 2 * α) (2 * Real.pi) := by
      ext s
      simp only [mem_inter_iff, mem_preimage, Metric.mem_ball, dist_zero_right, mem_Icc,
        mem_union, mem_Ico, mem_Ioc, mul_one]
      constructor
      · rintro ⟨hlt, hs0, hs2⟩
        have hsin_nn : 0 ≤ Real.sin (s / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        have hsq : 4 * Real.sin (s / 2) ^ 2 < r ^ 2 := by
          rw [← circleParam_left_norm_sq s]
          nlinarith [norm_nonneg (circleParam (-EuclideanSpace.single 0 1) 1 s)]
        have hsin_lt : Real.sin (s / 2) < r / 2 := by nlinarith
        by_cases hmid : s / 2 ≤ Real.pi / 2
        · left
          refine ⟨hs0, ?_⟩
          have h1 : Real.sin (s / 2) < Real.sin α := by rwa [hsin_α]
          have h2 : s / 2 < α := by
            by_contra hge
            push Not at hge
            have := Real.strictMonoOn_sin.monotoneOn
              ⟨by linarith, hα_lt.le⟩ ⟨by linarith, hmid⟩ hge
            linarith
          linarith
        · right
          push Not at hmid
          refine ⟨?_, hs2⟩
          have h1 : Real.sin (Real.pi - s / 2) < Real.sin α := by
            rw [Real.sin_pi_sub, hsin_α]; exact hsin_lt
          have h2 : Real.pi - s / 2 < α := by
            by_contra hge
            push Not at hge
            have := Real.strictMonoOn_sin.monotoneOn
              ⟨by linarith, hα_lt.le⟩ ⟨by linarith, by linarith⟩ hge
            linarith
          linarith
      · rintro (⟨hs0, hslt⟩ | ⟨hsgt, hs2⟩)
        · refine ⟨?_, hs0, by linarith⟩
          have hsin_lt : Real.sin (s / 2) < r / 2 := by
            rw [← hsin_α]
            exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, hα_lt.le⟩ (by linarith)
          have hsin_nn : 0 ≤ Real.sin (s / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
          have hsq : ‖circleParam (-EuclideanSpace.single 0 1) 1 s‖ ^ 2 < r ^ 2 := by
            rw [circleParam_left_norm_sq s]; nlinarith
          nlinarith [norm_nonneg (circleParam (-EuclideanSpace.single 0 1) 1 s)]
        · refine ⟨?_, by linarith, hs2⟩
          have hsin_lt : Real.sin (s / 2) < r / 2 := by
            rw [← Real.sin_pi_sub, ← hsin_α]
            exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, hα_lt.le⟩ (by linarith)
          have hsin_nn : 0 ≤ Real.sin (s / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
          have hsq : ‖circleParam (-EuclideanSpace.single 0 1) 1 s‖ ^ 2 < r ^ 2 := by
            rw [circleParam_left_norm_sq s]; nlinarith
          nlinarith [norm_nonneg (circleParam (-EuclideanSpace.single 0 1) 1 s)]
    rw [hset, measure_union (Set.disjoint_left.mpr fun s h1 h2 => by linarith [h1.2, h2.1])
      measurableSet_Ioc, Real.volume_Ico, Real.volume_Ioc, sub_zero,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring
  have hright : curveLengthMeasure (circleParam (EuclideanSpace.single 0 1) 1) (2 * Real.pi * 1)
      (Metric.ball (0 : Plane) r) = ENNReal.ofReal (4 * α) := by
    rw [curveLengthMeasure,
      Measure.map_apply (circleParam_contDiff _ _).continuous.measurable measurableSet_ball,
      Measure.restrict_apply ((circleParam_contDiff _ _).continuous.measurable measurableSet_ball)]
    have hset : circleParam (EuclideanSpace.single 0 1) 1 ⁻¹' Metric.ball (0 : Plane) r ∩
        Icc 0 (2 * Real.pi * 1) =
        Ioo (Real.pi - 2 * α) (Real.pi + 2 * α) := by
      ext s
      simp only [mem_inter_iff, mem_preimage, Metric.mem_ball, dist_zero_right, mem_Icc,
        mem_Ioo, mul_one]
      constructor
      · rintro ⟨hlt, hs0, hs2⟩
        have hsq : 4 * Real.cos (s / 2) ^ 2 < r ^ 2 := by
          rw [← circleParam_right_norm_sq s]
          nlinarith [norm_nonneg (circleParam (EuclideanSpace.single 0 1) 1 s)]
        have hcos_abs : |Real.cos (s / 2)| < r / 2 := by
          have : Real.cos (s / 2) ^ 2 < (r / 2) ^ 2 := by linarith
          nlinarith [sq_abs (Real.cos (s / 2)), abs_nonneg (Real.cos (s / 2))]
        have hsin_abs : |Real.sin (Real.pi / 2 - s / 2)| < Real.sin α := by
          rw [Real.sin_pi_div_two_sub, hsin_α]; exact hcos_abs
        rw [abs_lt] at hsin_abs
        have h1 : Real.pi / 2 - s / 2 < α := by
          by_contra hge; push Not at hge
          have := Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith, hα_lt.le⟩ ⟨by linarith, by linarith⟩ hge
          linarith [hsin_abs.2]
        have h2 : -α < Real.pi / 2 - s / 2 := by
          by_contra hle; push Not at hle
          have := Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hle
          rw [Real.sin_neg] at this
          linarith [hsin_abs.1]
        constructor <;> linarith
      · rintro ⟨h1, h2⟩
        refine ⟨?_, by linarith, by linarith⟩
        have hsin_lt : |Real.sin (Real.pi / 2 - s / 2)| < r / 2 := by
          rw [← hsin_α, abs_lt]
          constructor
          · rw [← Real.sin_neg]
            exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
          · exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, hα_lt.le⟩ (by linarith)
        rw [Real.sin_pi_div_two_sub] at hsin_lt
        have hsq : ‖circleParam (EuclideanSpace.single 0 1) 1 s‖ ^ 2 < r ^ 2 := by
          rw [circleParam_right_norm_sq s]
          nlinarith [sq_abs (Real.cos (s / 2)), abs_nonneg (Real.cos (s / 2))]
        nlinarith [norm_nonneg (circleParam (EuclideanSpace.single 0 1) 1 s)]
    rw [hset, Real.volume_Ioo]
    congr 1; ring
  rw [EqualBallFamily.boundaryMeasure, Measure.finsetSum_apply]
  change (∑ i : Fin 2, curveLengthMeasure (circleParam (twoDisks.centers i) 1) (2 * Real.pi * 1)
    (Metric.ball (0 : Plane) r)).toReal = 8 * α
  rw [Fin.sum_univ_two]
  simp only [twoDisks, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hleft, hright, ← ENNReal.ofReal_add (by linarith) (by linarith),
    ENNReal.toReal_ofReal (by linarith)]
  ring

private lemma part5b :
    ∃ F : EqualBallFamily, F.k = 2 ∧ F.radius = 1 ∧
      IsCompact F.closedSet ∧ IsPathConnected F.closedSet ∧
      (0 : Plane) ∈ frontier F.openSet ∧
      Filter.Tendsto
        (fun r : ℝ => (F.boundaryMeasure (Metric.ball (0 : Plane) r)).toReal / (2 * r))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) ∧
      ∃ u v : ℕ → Plane,
        (∀ n, u n ∈ frontier F.openSet ∧ v n ∈ frontier F.openSet) ∧
        Filter.Tendsto u Filter.atTop (nhds 0) ∧
        Filter.Tendsto v Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun n => F.outNormal (u n)) Filter.atTop
          (nhds (EuclideanSpace.single 0 1)) ∧
        Filter.Tendsto (fun n => F.outNormal (v n)) Filter.atTop
          (nhds (-(EuclideanSpace.single 0 1))) := by
  let e0 : Plane := EuclideanSpace.single 0 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hclosed_eq : twoDisks.closedSet = Metric.closedBall (-e0) 1 ∪ Metric.closedBall e0 1 := by
    ext x
    simp only [EqualBallFamily.closedSet, twoDisks, mem_iUnion, mem_union, Fin.exists_fin_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, e0]
  have hopen_eq : twoDisks.openSet = Metric.ball (-e0) 1 ∪ Metric.ball e0 1 := by
    ext x
    simp only [EqualBallFamily.openSet, twoDisks, mem_iUnion, mem_union, Fin.exists_fin_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, e0]
  have hcomp : IsCompact twoDisks.closedSet := by
    rw [hclosed_eq]
    exact (isCompact_closedBall (-e0) 1).union (isCompact_closedBall e0 1)
  have hpath : IsPathConnected twoDisks.closedSet := by
    rw [hclosed_eq]
    have h0l : (0 : Plane) ∈ Metric.closedBall (-e0) 1 := by
      simp [Metric.mem_closedBall, dist_eq_norm, he0_norm]
    have h0r : (0 : Plane) ∈ Metric.closedBall e0 1 := by
      simp [Metric.mem_closedBall, dist_eq_norm, he0_norm]
    refine ⟨0, Or.inl h0l, fun y hy => ?_⟩
    rcases hy with hyl | hyr
    · exact ((convex_closedBall (-e0) 1).isPathConnected ⟨0, h0l⟩).joinedIn 0 h0l y hyl
        |>.mono Set.subset_union_left
    · exact ((convex_closedBall e0 1).isPathConnected ⟨0, h0r⟩).joinedIn 0 h0r y hyr
        |>.mono Set.subset_union_right
  have hclos_open : closure twoDisks.openSet = twoDisks.closedSet := by
    rw [hopen_eq, hclosed_eq, closure_union, closure_ball (-e0) one_ne_zero,
      closure_ball e0 one_ne_zero]
  have hint_open : interior twoDisks.openSet = twoDisks.openSet := by
    rw [hopen_eq, (Metric.isOpen_ball.union Metric.isOpen_ball).interior_eq]
  have h0_front : (0 : Plane) ∈ frontier twoDisks.openSet := by
    rw [frontier, hclos_open, hint_open]
    refine ⟨?_, ?_⟩
    · rw [hclosed_eq]; left; simp [Metric.mem_closedBall, dist_eq_norm, he0_norm]
    · rw [hopen_eq]; rintro (h | h) <;> simp [Metric.mem_ball, dist_eq_norm, he0_norm] at h
  have hdens : Tendsto
      (fun r : ℝ => (twoDisks.boundaryMeasure (Metric.ball (0 : Plane) r)).toReal / (2 * r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
    have hev : (fun r : ℝ => (twoDisks.boundaryMeasure (Metric.ball (0 : Plane) r)).toReal / (2 * r)) =ᶠ[
        nhdsWithin 0 (Set.Ioi 0)]
        fun r : ℝ => 2 * (Real.arcsin (r / 2) / (r / 2)) := by
      filter_upwards [Ioo_mem_nhdsGT (two_pos : (0 : ℝ) < 2)] with r hr
      rw [twoDisks_ball_measure hr.1 hr.2]
      field_simp [hr.1.ne']
      ring
    rw [tendsto_congr' hev]
    have hderiv : HasDerivAt Real.arcsin 1 0 := by
      have h := Real.hasDerivAt_arcsin (x := (0 : ℝ)) (by norm_num) (by norm_num)
      simpa using h
    have hslope : Tendsto (fun u : ℝ => Real.arcsin u / u)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h1 := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
        (nhdsWithin_mono 0 fun (x : ℝ) (hx : x ∈ Ioi 0) => hx.ne')
      have hfun : slope Real.arcsin 0 = fun u => Real.arcsin u / u := by
        ext u; simp [slope_def_field, Real.arcsin_zero]
      rwa [hfun] at h1
    have hhalf : Tendsto (fun r : ℝ => r / 2) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun r : ℝ => r / 2) (nhds (0 : ℝ)) (nhds ((0 : ℝ) / 2)) :=
          (continuous_id.div_const 2).continuousAt
        rw [zero_div] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        exact half_pos hr
    simpa using (hslope.comp hhalf).const_mul 2
  let u : ℕ → Plane := fun n => circleParam (-e0) 1 (1 / ((n : ℝ) + 1))
  let v : ℕ → Plane := fun n => circleParam e0 1 (Real.pi + 1 / ((n : ℝ) + 1))
  have ht_small : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) < Real.pi / 2 := by
    intro n
    have hpi := Real.pi_gt_three
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hn1 (by positivity)
    exact ⟨by positivity, by linarith⟩
  have hu_dist_l : ∀ n, dist (u n) (-e0) = 1 := fun n => circleParam_dist (-e0) zero_lt_one _
  have hv_dist_r : ∀ n, dist (v n) e0 = 1 := fun n => circleParam_dist e0 zero_lt_one _
  have hdist_centers : (2 : ℝ) * 1 ≤ dist (-e0) e0 := by
    have h := twoDisks.disjoint_centers ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩
      (Fin.ne_of_val_ne Nat.zero_ne_one)
    simpa [twoDisks, e0] using h
  have hu_dist_r : ∀ n, 1 < dist (u n) e0 := by
    intro n
    have h1 := hu_dist_l n
    have hne : u n ≠ 0 := by
      intro h0
      have hsin : Real.sin (1 / ((n : ℝ) + 1)) = 0 := by
        have := congrArg (fun p : Plane => p 1) h0
        simpa [u, circleParam, e0] using this
      have hpos := Real.sin_pos_of_pos_of_lt_pi (ht_small n).1
        (by linarith [(ht_small n).2, Real.pi_pos])
      linarith
    by_contra hle
    push Not at hle
    have hsub := sphere_inter_closedBall_subsingleton zero_lt_one hdist_centers
    have h0_mem : (0 : Plane) ∈ Metric.sphere (-e0) 1 ∩ Metric.closedBall e0 1 := by
      simp [Metric.mem_closedBall, dist_eq_norm, he0_norm]
    have hu_mem : u n ∈ Metric.sphere (-e0) 1 ∩ Metric.closedBall e0 1 := ⟨h1, hle⟩
    exact hne (hsub hu_mem h0_mem)
  have hv_dist_l : ∀ n, 1 < dist (v n) (-e0) := by
    intro n
    have h1 := hv_dist_r n
    have hne : v n ≠ 0 := by
      intro h0
      have hsin : Real.sin (Real.pi + 1 / ((n : ℝ) + 1)) = 0 := by
        have := congrArg (fun p : Plane => p 1) h0
        simpa [v, circleParam, e0] using this
      rw [add_comm, Real.sin_add_pi] at hsin
      have hpos := Real.sin_pos_of_pos_of_lt_pi (ht_small n).1
        (by linarith [(ht_small n).2, Real.pi_pos])
      linarith
    by_contra hle
    push Not at hle
    have hsub := sphere_inter_closedBall_subsingleton zero_lt_one
      (by rwa [dist_comm] at hdist_centers)
    have h0_mem : (0 : Plane) ∈ Metric.sphere e0 1 ∩ Metric.closedBall (-e0) 1 := by
      simp [Metric.mem_closedBall, dist_eq_norm, he0_norm]
    have hv_mem : v n ∈ Metric.sphere e0 1 ∩ Metric.closedBall (-e0) 1 := ⟨h1, hle⟩
    exact hne (hsub hv_mem h0_mem)
  have huv_front : ∀ n, u n ∈ frontier twoDisks.openSet ∧ v n ∈ frontier twoDisks.openSet := by
    intro n
    rw [frontier, hclos_open, hint_open, hclosed_eq, hopen_eq]
    constructor
    · refine ⟨Or.inl (hu_dist_l n).le, ?_⟩
      rintro (h | h)
      · linarith [Metric.mem_ball.mp h, hu_dist_l n]
      · linarith [Metric.mem_ball.mp h, hu_dist_r n]
    · refine ⟨Or.inr (hv_dist_r n).le, ?_⟩
      rintro (h | h)
      · linarith [Metric.mem_ball.mp h, hv_dist_l n]
      · linarith [Metric.mem_ball.mp h, hv_dist_r n]
  have h1n : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hu_lim : Tendsto u atTop (nhds 0) := by
    have h0 : circleParam (-e0) 1 0 = 0 := by
      ext i; fin_cases i <;> simp [circleParam, e0]
    rw [← h0]
    exact ((circleParam_contDiff (-e0) 1).continuous.continuousAt.tendsto).comp h1n
  have hv_lim : Tendsto v atTop (nhds 0) := by
    have h0 : circleParam e0 1 Real.pi = 0 := by
      ext i; fin_cases i <;> simp [circleParam, e0]
    rw [← h0]
    exact ((circleParam_contDiff e0 1).continuous.continuousAt.tendsto).comp
      (by simpa using h1n.const_add Real.pi)
  have hrad : twoDisks.radius = 1 := rfl
  have hcent : ∀ i : Fin twoDisks.k, twoDisks.centers i = if i.val = 0 then -e0 else e0 := by
    rintro ⟨m, hm⟩
    have hm2 : m < 2 := hm
    interval_cases m <;> rfl
  have hu_norm_eq : ∀ n, twoDisks.outNormal (u n) =
      WithLp.toLp 2 ![Real.cos (1 / ((n : ℝ) + 1)), Real.sin (1 / ((n : ℝ) + 1))] := by
    intro n
    have hex : ∃ i : Fin twoDisks.k, dist (u n) (twoDisks.centers i) = twoDisks.radius :=
      ⟨⟨0, Nat.zero_lt_two⟩, by rw [hcent, if_pos rfl, hrad]; exact hu_dist_l n⟩
    unfold EqualBallFamily.outNormal
    rw [dif_pos hex]
    have hchoose : (Classical.choose hex).val = 0 := by
      have hspec := (Classical.choose_spec hex).trans hrad
      rw [hcent] at hspec
      by_contra hne
      rw [if_neg hne] at hspec
      linarith [hu_dist_r n]
    rw [hcent, if_pos hchoose]
    simpa [u] using circleOutNormal_param (-e0) zero_lt_one (1 / ((n : ℝ) + 1))
  have hv_norm_eq : ∀ n, twoDisks.outNormal (v n) =
      WithLp.toLp 2 ![Real.cos (Real.pi + 1 / ((n : ℝ) + 1)),
        Real.sin (Real.pi + 1 / ((n : ℝ) + 1))] := by
    intro n
    have hex : ∃ i : Fin twoDisks.k, dist (v n) (twoDisks.centers i) = twoDisks.radius :=
      ⟨⟨1, Nat.one_lt_two⟩, by rw [hcent, if_neg Nat.one_ne_zero, hrad]; exact hv_dist_r n⟩
    unfold EqualBallFamily.outNormal
    rw [dif_pos hex]
    have hchoose : (Classical.choose hex).val ≠ 0 := by
      have hspec := (Classical.choose_spec hex).trans hrad
      rw [hcent] at hspec
      intro h0
      rw [if_pos h0] at hspec
      linarith [hv_dist_l n]
    rw [hcent, if_neg hchoose]
    simpa [v] using circleOutNormal_param e0 zero_lt_one (Real.pi + 1 / ((n : ℝ) + 1))
  have htrig_cont : Continuous (fun t : ℝ => (WithLp.toLp 2 ![Real.cos t, Real.sin t] : Plane)) := by
    have heq : (fun t : ℝ => (WithLp.toLp 2 ![Real.cos t, Real.sin t] : Plane)) = circleParam 0 1 := by
      ext t i; simp [circleParam]
    rw [heq]
    exact (circleParam_contDiff 0 1).continuous
  have hu_norm_lim : Tendsto (fun n => twoDisks.outNormal (u n)) atTop (nhds e0) := by
    simp_rw [hu_norm_eq]
    have h0 : (WithLp.toLp 2 ![Real.cos 0, Real.sin 0] : Plane) = e0 := by
      ext i; fin_cases i <;> simp [e0]
    rw [← h0]
    exact htrig_cont.continuousAt.tendsto.comp h1n
  have hv_norm_lim : Tendsto (fun n => twoDisks.outNormal (v n)) atTop (nhds (-e0)) := by
    simp_rw [hv_norm_eq]
    have hpi : (WithLp.toLp 2 ![Real.cos Real.pi, Real.sin Real.pi] : Plane) = -e0 := by
      ext i; fin_cases i <;> simp [e0]
    rw [← hpi]
    exact htrig_cont.continuousAt.tendsto.comp (by simpa using h1n.const_add Real.pi)
  exact ⟨twoDisks, rfl, rfl, hcomp, hpath, h0_front, hdens, u, v, huv_front, hu_lim, hv_lim,
    hu_norm_lim, hv_norm_lim⟩

end OMA.P_mo_94727_c2

theorem OMA.solution : type_of% @OMA.S_mo_94727_c2.main :=
  ⟨OMA.P_mo_94727_c2.part1, OMA.P_mo_94727_c2.part2, OMA.P_mo_94727_c2.part3,
    OMA.P_mo_94727_c2.part4, ⟨OMA.P_mo_94727_c2.part5a, OMA.P_mo_94727_c2.part5b⟩⟩
