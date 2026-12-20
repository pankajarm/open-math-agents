import OMAStatements.S_mo_88620
import Mathlib

/-!
Proof for MathOverflow 88620 (Lie-Euler / exponential midpoint pair on SU(n)).

Part (1): for X skew-Hermitian with trace zero and real c, exp (c X) is unitary
(star of exp is exp of star, and exp (-cX) exp (cX) = 1) and has determinant one
(diagonalise the Hermitian matrix I X by the spectral theorem; the determinant becomes
the exponential of a multiple of the trace). Products with Y0 stay in SU(n).

Part (2): Big-O calculus at h = 0 in the l-infinity operator norm. Ingredients: the
Taylor bound of the exponential series, a second order Taylor bound for the C^2 field A
(Lipschitz derivative plus the mean value inequality), and a mean value lemma turning an
O(s^k) derivative into an O(s^(k+1)) function. Both the exact solution and the
exponential midpoint step equal Y0 + h A0 Y0 + h^2/2 (DA(1, A0 Y0) Y0 + A0^2 Y0) + O(h^3);
the Lie-Euler step equals Y0 + h A0 Y0 + O(h^2). Part (3) is the reverse triangle
inequality plus convergence of H / 2^j to zero.
-/

namespace OMA.W3048

open Asymptotics Filter Topology NormedSpace

section Gen

theorem mvtO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : ℝ → E} (k : ℕ)
    (hf : ∀ s, HasDerivAt f (f' s) s) (h0 : f 0 = 0) (hf' : f' =O[𝓝 0] fun s => s ^ k) :
    f =O[𝓝 0] fun s => s ^ (k + 1) := by
  obtain ⟨c, hc, hcw⟩ := hf'.exists_pos
  rw [IsBigOWith_def] at hcw
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hcw
  apply IsBigO.of_bound c
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with h hh
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
  have bound : ∀ x ∈ Set.Icc (-|h|) |h|, ‖f' x‖ ≤ c * |h| ^ k := by
    intro x hx
    have hx' : |x| ≤ |h| := abs_le.2 hx
    have h1 := hball (y := x) (by rw [Real.dist_eq, sub_zero]; linarith)
    rw [norm_pow, Real.norm_eq_abs] at h1
    calc ‖f' x‖ ≤ c * |x| ^ k := h1
      _ ≤ c * |h| ^ k := by gcongr
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hf x).hasDerivWithinAt) bound (convex_Icc (-|h|) |h|)
    (x := 0) (y := h) ⟨by linarith [abs_nonneg h], abs_nonneg h⟩
    ⟨neg_abs_le h, le_abs_self h⟩
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs] at key
  rw [norm_pow, Real.norm_eq_abs, pow_succ, ← mul_assoc]
  exact key

theorem taylor1 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ 2 g) (p0 : E) :
    (fun p => g p - g p0 - fderiv ℝ g p0 (p - p0)) =O[𝓝 p0] fun p => ‖p - p0‖ ^ 2 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  obtain ⟨K, t, ht, hK⟩ := (h1.contDiffAt (x := p0)).exists_lipschitzOnWith
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 ht
  have hd : ∀ x, DifferentiableAt ℝ g x := fun x => (hg.differentiable (by norm_num)) x
  apply IsBigO.of_bound K
  filter_upwards [Metric.ball_mem_nhds p0 hr] with p hp
  have hsub : Metric.closedBall p0 ‖p - p0‖ ⊆ t := by
    refine (Metric.closedBall_subset_ball ?_).trans hrt
    rw [Metric.mem_ball, dist_eq_norm] at hp
    exact hp
  have hp0 : p0 ∈ Metric.closedBall p0 ‖p - p0‖ := Metric.mem_closedBall_self (norm_nonneg _)
  have hpp : p ∈ Metric.closedBall p0 ‖p - p0‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
  have bound : ∀ x ∈ Metric.closedBall p0 ‖p - p0‖,
      ‖fderiv ℝ g x - fderiv ℝ g p0‖ ≤ K * ‖p - p0‖ := by
    intro x hx
    have := hK.dist_le_mul x (hsub hx) p0 (hsub hp0)
    rw [dist_eq_norm, dist_eq_norm] at this
    refine this.trans ?_
    gcongr
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    exact hx
  have key := Convex.norm_image_sub_le_of_norm_fderiv_le' (fun x _ => hd x) bound
    (convex_closedBall p0 ‖p - p0‖) hp0 hpp
  rw [norm_pow, norm_norm]
  calc _ ≤ K * ‖p - p0‖ * ‖p - p0‖ := key
    _ = K * ‖p - p0‖ ^ 2 := by ring

theorem comp1 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ 2 g) (p0 : E) {q : ℝ → E}
    (hq : (fun s => q s - p0) =O[𝓝 0] fun s => s) :
    (fun s => g (q s) - g p0) =O[𝓝 0] fun s => s := by
  have hqt : Tendsto q (𝓝 0) (𝓝 p0) := by
    have := hq.trans_tendsto (tendsto_id (x := 𝓝 (0 : ℝ)))
    exact tendsto_sub_nhds_zero_iff.1 this
  have hd : DifferentiableAt ℝ g p0 := (hg.differentiable (by norm_num)) p0
  exact (hd.hasFDerivAt.isBigO_sub.comp_tendsto hqt).trans hq

theorem comp2 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ 2 g) (p0 v : E) {q : ℝ → E}
    (hq1 : (fun s => q s - p0) =O[𝓝 0] fun s => s)
    (hq2 : (fun s => q s - p0 - s • v) =O[𝓝 0] fun s => s ^ 2) :
    (fun s => g (q s) - g p0 - s • fderiv ℝ g p0 v) =O[𝓝 0] fun s => s ^ 2 := by
  have hqt : Tendsto q (𝓝 0) (𝓝 p0) := by
    have := hq1.trans_tendsto (tendsto_id (x := 𝓝 (0 : ℝ)))
    exact tendsto_sub_nhds_zero_iff.1 this
  have T := ((taylor1 hg p0).comp_tendsto hqt).trans (hq1.norm_left.pow 2)
  have L := ((fderiv ℝ g p0).isBigO_comp (fun s => q s - p0 - s • v) (𝓝 0)).trans hq2
  refine (T.add L).congr (fun s => ?_) (fun s => rfl)
  simp only [Function.comp, map_sub, map_smul]
  abel

theorem smul_const_O {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ℝ}
    {k g : ℝ → ℝ} (hk : k =O[l] g) (v : E) : (fun s => k s • v) =O[l] g := by
  obtain ⟨c, hc⟩ := hk.bound
  refine IsBigO.of_bound (c * ‖v‖) ?_
  filter_upwards [hc] with s hs
  rw [norm_smul]
  calc ‖k s‖ * ‖v‖ ≤ c * ‖g s‖ * ‖v‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    _ = c * ‖v‖ * ‖g s‖ := by ring

theorem pow_O_pow {m k : ℕ} (h : k ≤ m) : (fun s : ℝ => s ^ m) =O[𝓝 0] fun s => s ^ k := by
  rcases h.lt_or_eq with h | h
  · exact (isLittleO_pow_pow h).isBigO
  · subst h; exact isBigO_refl _ _

theorem half_O : (fun s : ℝ => s / 2) =O[𝓝 0] fun s => s := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_two, one_mul]
  linarith [abs_nonneg s]

theorem O_mul_const {𝔸 : Type*} [NormedRing 𝔸] {l : Filter ℝ} {f : ℝ → 𝔸} {g : ℝ → ℝ}
    (h : f =O[l] g) (c : 𝔸) :
    (fun x => f x * c) =O[l] g := by
  have := h.mul (isBigO_const_const c (one_ne_zero (α := ℝ)) l)
  simpa using this

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

theorem exp_taylor (m : ℕ) :
    (fun x : 𝔸 => exp x - ∑ k ∈ Finset.range m, expSeries ℝ 𝔸 k (fun _ => x)) =O[𝓝 0]
      fun x => ‖x‖ ^ m := by
  obtain ⟨a, ha, C, hC, hp⟩ := (exp_hasFPowerSeriesOnBall (𝕂 := ℝ) (𝔸 := 𝔸)).uniform_geometric_approx'
    (r' := 1) ENNReal.coe_lt_top
  refine IsBigO.of_bound (C * a ^ m) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : 𝔸) one_pos] with y hy
  have h1 : ‖exp ((0 : 𝔸) + y) - ∑ k ∈ Finset.range m, expSeries ℝ 𝔸 k (fun _ => y)‖ ≤
      C * (a * (‖y‖ / ((1 : NNReal) : ℝ))) ^ m := hp y (by simpa using hy) m
  rw [zero_add] at h1
  refine h1.trans (le_of_eq ?_)
  rw [NNReal.coe_one, div_one, mul_pow, norm_pow, norm_norm]
  ring

theorem exp1 : (fun x : 𝔸 => exp x - 1 - x) =O[𝓝 0] fun x => ‖x‖ ^ 2 := by
  refine (exp_taylor 2).congr (fun x => ?_) (fun x => rfl)
  simp [Finset.sum_range_succ, expSeries_apply_eq]
  abel

theorem exp2 : (fun x : 𝔸 => exp x - 1 - x - (1 / 2 : ℝ) • x ^ 2) =O[𝓝 0] fun x => ‖x‖ ^ 3 := by
  refine (exp_taylor 3).congr (fun x => ?_) (fun x => rfl)
  simp [Finset.sum_range_succ, expSeries_apply_eq]
  abel

theorem expk (X : 𝔸) {k : ℝ → ℝ} (hk : k =O[𝓝 0] fun s => s) :
    (fun s => exp (k s • X) - 1 - k s • X) =O[𝓝 0] fun s => s ^ 2 := by
  have h1 : (fun s => k s • X) =O[𝓝 0] fun s => s := smul_const_O hk X
  have ht : Tendsto (fun s => k s • X) (𝓝 0) (𝓝 0) := h1.trans_tendsto tendsto_id
  exact (exp1.comp_tendsto ht).trans (h1.norm_left.pow 2)

theorem gen_bounds (A : ℝ → 𝔸 → 𝔸) (Y : ℝ → 𝔸) (t0 : ℝ)
    (hA : ContDiff ℝ 2 (fun p : ℝ × 𝔸 => A p.1 p.2))
    (hY : ∀ t, HasDerivAt Y (A t (Y t) * Y t) t) :
    (fun s : ℝ => Y (t0 + s) - exp (s • A t0 (Y t0)) * Y t0) =O[𝓝 0] (fun s => s ^ 2) ∧
    (fun s : ℝ => Y (t0 + s) - exp (s • A (t0 + s / 2) (exp ((s / 2) • A t0 (Y t0)) * Y t0))
      * Y t0) =O[𝓝 0] (fun s => s ^ 3) := by
  set F : ℝ × 𝔸 → 𝔸 := fun p => A p.1 p.2 with hF
  set Y0 := Y t0 with hY0
  set X := A t0 Y0 with hX
  set p0 : ℝ × 𝔸 := (t0, Y0) with hp0
  set D := fderiv ℝ F p0 with hD
  set Y1 := X * Y0 with hY1
  have hFp0 : F p0 = X := rfl
  have hYc : Continuous Y := continuous_iff_continuousAt.2 fun t => (hY t).continuousAt
  have hFc : Continuous F := hA.continuous
  set G : ℝ → 𝔸 := fun s => A (t0 + s) (Y (t0 + s)) * Y (t0 + s) with hG
  have hYs : ∀ s, HasDerivAt (fun s => Y (t0 + s)) (G s) s := fun s =>
    (hY (t0 + s)).comp_const_add t0 s
  have hYsc : Continuous fun s => Y (t0 + s) := hYc.comp (continuous_const.add continuous_id)
  have hYbdd : (fun s => Y (t0 + s)) =O[𝓝 0] fun _ => (1 : ℝ) :=
    (hYsc.tendsto 0).isBigO_one ℝ
  -- step a
  have hGc : Continuous G := by
    have : Continuous fun s => F (t0 + s, Y (t0 + s)) :=
      hFc.comp ((continuous_const.add continuous_id).prodMk hYsc)
    exact this.mul hYsc
  have hG0 : G =O[𝓝 0] fun s => s ^ 0 := by
    simpa using (hGc.tendsto 0).isBigO_one ℝ
  have ha : (fun s => Y (t0 + s) - Y0) =O[𝓝 0] fun s => s ^ (0 + 1) :=
    mvtO 0 (f := fun s => Y (t0 + s) - Y0) (fun s => (hYs s).sub_const Y0) (by simp [hY0]) hG0
  simp only [zero_add, pow_one] at ha
  -- step b
  set q : ℝ → ℝ × 𝔸 := fun s => (t0 + s, Y (t0 + s)) with hq
  have hq1 : (fun s => q s - p0) =O[𝓝 0] fun s => s := by
    refine ((isBigO_refl (fun s : ℝ => s) (𝓝 0)).prod_left ha).congr (fun s => ?_) (fun s => rfl)
    simp [hq, hp0]
  have hFq : (fun s => F (q s) - X) =O[𝓝 0] fun s => s := comp1 hA p0 hq1
  have hG1 : (fun s => G s - Y1) =O[𝓝 0] fun s => s ^ 1 := by
    have h1 : (fun s => (F (q s) - X) * Y (t0 + s)) =O[𝓝 0] fun s => s := by
      simpa using hFq.mul hYbdd
    have := h1.add (ha.const_mul_left X)
    refine this.congr (fun s => ?_) (fun s => by simp)
    simp only [hG, hq, hF, hY1]
    noncomm_ring
  have hb : (fun s => Y (t0 + s) - Y0 - s • Y1) =O[𝓝 0] fun s => s ^ (1 + 1) := by
    refine mvtO 1 (f' := fun s => G s - Y1) (fun s => ?_) (by simp [hY0]) hG1
    have h2 := ((hYs s).sub_const Y0).sub ((hasDerivAt_id s).smul_const Y1)
    rw [one_smul] at h2
    exact h2
  norm_num at hb
  -- step c
  set v1 : ℝ × 𝔸 := (1, Y1) with hv1
  have hq2 : (fun s => q s - p0 - s • v1) =O[𝓝 0] fun s => s ^ 2 := by
    refine (((isBigO_zero (fun s : ℝ => s ^ 2) (𝓝 0) : (fun _ => (0 : ℝ)) =O[𝓝 (0 : ℝ)] _)).prod_left
      hb).congr (fun s => ?_) (fun s => rfl)
    simp [hq, hp0, hv1]
  set D1 := D v1 with hD1
  have hFq2 : (fun s => F (q s) - X - s • D1) =O[𝓝 0] fun s => s ^ 2 := comp2 hA p0 v1 hq1 hq2
  set Y2 := D1 * Y0 + X * Y1 with hY2
  have hG3 : (fun s => G s - Y1 - s • Y2) =O[𝓝 0] fun s => s ^ 2 := by
    have t1 : (fun s => (F (q s) - X - s • D1) * Y (t0 + s)) =O[𝓝 0] fun s => s ^ 2 := by
      simpa using hFq2.mul hYbdd
    have t2 := hb.const_mul_left X
    have t3 : (fun s => s • (D1 * (Y (t0 + s) - Y0))) =O[𝓝 0] fun s => s ^ 2 := by
      have := (isBigO_refl (fun s : ℝ => s) (𝓝 0)).smul (ha.const_mul_left D1)
      refine this.congr (fun s => rfl) (fun s => ?_)
      simp [smul_eq_mul, pow_two]
    refine ((t1.add t2).add t3).congr (fun s => ?_) (fun s => rfl)
    simp only [hG, hq, hF, hY2, hY1]
    simp only [sub_mul, mul_sub, smul_sub, smul_add, smul_mul_assoc, mul_smul_comm]
    abel
  have hc : (fun s => Y (t0 + s) - Y0 - s • Y1 - (s ^ 2 / 2) • Y2) =O[𝓝 0]
      fun s => s ^ (2 + 1) := by
    refine mvtO 2 (f' := fun s => G s - Y1 - s • Y2) (fun s => ?_) (by simp [hY0]) hG3
    have h2 := (((hYs s).sub_const Y0).sub ((hasDerivAt_id s).smul_const Y1)).sub
      (((hasDerivAt_pow 2 s).div_const 2).smul_const Y2)
    have e : ((2 : ℕ) : ℝ) * s ^ (2 - 1) / 2 = s := by norm_num
    rw [e, one_smul] at h2
    exact h2
  -- high chain
  set hh : ℝ → 𝔸 := fun s => exp ((s / 2) • X) * Y0 with hhh
  have hhalf2 : (fun s => hh s - Y0 - s • ((1 / 2 : ℝ) • Y1)) =O[𝓝 0] fun s => s ^ 2 := by
    have := O_mul_const (expk X half_O) Y0
    refine this.congr (fun s => ?_) (fun s => rfl)
    simp only [hhh, hY1, sub_mul, one_mul, smul_mul_assoc, smul_smul]
    module
  have hhalf1 : (fun s => hh s - Y0) =O[𝓝 0] fun s => s := by
    have t1 := hhalf2.trans (pow_O_pow (m := 2) (k := 1) (by norm_num))
    simp only [pow_one] at t1
    have t2 : (fun s : ℝ => s • ((1 / 2 : ℝ) • Y1)) =O[𝓝 0] fun s => s :=
      smul_const_O (isBigO_refl _ _) _
    exact (t1.add t2).congr (fun s => by abel) (fun s => rfl)
  set vh : ℝ × 𝔸 := ((1 / 2 : ℝ), (1 / 2 : ℝ) • Y1) with hvh
  set qh : ℝ → ℝ × 𝔸 := fun s => (t0 + s / 2, hh s) with hqh
  have hqh1 : (fun s => qh s - p0) =O[𝓝 0] fun s => s := by
    refine (half_O.prod_left hhalf1).congr (fun s => ?_) (fun s => rfl)
    simp [hqh, hp0]
  have hqh2 : (fun s => qh s - p0 - s • vh) =O[𝓝 0] fun s => s ^ 2 := by
    refine (((isBigO_zero (fun s : ℝ => s ^ 2) (𝓝 0) : (fun _ => (0 : ℝ)) =O[𝓝 (0 : ℝ)] _)).prod_left
      hhalf2).congr (fun s => ?_) (fun s => rfl)
    simp [hqh, hp0, hvh]
    ring
  set M1 := D vh with hM1
  have hM2 : (fun s => F (qh s) - X - s • M1) =O[𝓝 0] fun s => s ^ 2 :=
    comp2 hA p0 vh hqh1 hqh2
  have hM1' : (fun s => F (qh s) - X) =O[𝓝 0] fun s => s := comp1 hA p0 hqh1
  have hMbdd : (fun s => F (qh s)) =O[𝓝 0] fun _ => (1 : ℝ) := by
    have hqt : Tendsto qh (𝓝 0) (𝓝 p0) :=
      tendsto_sub_nhds_zero_iff.1 (hqh1.trans_tendsto tendsto_id)
    exact ((hFc.tendsto p0).comp hqt).isBigO_one ℝ
  set N : ℝ → 𝔸 := fun s => s • F (qh s) with hN
  have hN1 : N =O[𝓝 0] fun s => s := by
    have := (isBigO_refl (fun s : ℝ => s) (𝓝 0)).smul hMbdd
    simpa using this
  have hNX : (fun s => N s - s • X) =O[𝓝 0] fun s => s ^ 2 := by
    have := (isBigO_refl (fun s : ℝ => s) (𝓝 0)).smul hM1'
    exact this.congr (fun s => by simp [hN, smul_sub]) (fun s => by simp [pow_two])
  have hN3 : (fun s => N s - s • X - s ^ 2 • M1) =O[𝓝 0] fun s => s ^ 3 := by
    have := (isBigO_refl (fun s : ℝ => s) (𝓝 0)).smul hM2
    refine this.congr (fun s => ?_) (fun s => by simp; ring)
    simp only [hN, smul_sub, smul_smul, pow_two]
  have hNt : Tendsto N (𝓝 0) (𝓝 0) := hN1.trans_tendsto tendsto_id
  have hE2 : (fun s => exp (N s) - 1 - N s - (1 / 2 : ℝ) • (N s) ^ 2) =O[𝓝 0] fun s => s ^ 3 :=
    (exp2.comp_tendsto hNt).trans (hN1.norm_left.pow 3)
  have hsX : (fun s : ℝ => s • X) =O[𝓝 0] fun s => s := smul_const_O (isBigO_refl _ _) X
  have hNsq : (fun s => (N s) ^ 2 - s ^ 2 • X ^ 2) =O[𝓝 0] fun s => s ^ 3 := by
    have t1 := hN1.mul hNX
    have t2 : (fun s => (N s - s • X) * (s • X)) =O[𝓝 0] fun s => s * s ^ 2 :=
      (hNX.mul hsX).congr (fun _ => rfl) (fun s => by ring)
    refine (t1.add t2).congr (fun s => ?_) (fun s => by ring)
    rw [show s ^ 2 • X ^ 2 = (s • X) * (s • X) by rw [smul_mul_smul_comm, pow_two, pow_two]]
    simp only [pow_two, mul_sub, sub_mul]
    abel
  have hE : (fun s => exp (N s) - 1 - s • X - s ^ 2 • (M1 + (1 / 2 : ℝ) • X ^ 2)) =O[𝓝 0]
      fun s => s ^ 3 := by
    refine ((hE2.add hN3).add (hNsq.const_smul_left (1 / 2 : ℝ))).congr (fun s => ?_)
      (fun s => rfl)
    simp only [Pi.smul_apply, smul_add, smul_sub, smul_smul]
    module
  have hH : (fun s => exp (N s) * Y0 - Y0 - s • Y1 - s ^ 2 • ((M1 + (1 / 2 : ℝ) • X ^ 2) * Y0))
      =O[𝓝 0] fun s => s ^ 3 := by
    refine (O_mul_const hE Y0).congr (fun s => ?_) (fun s => rfl)
    simp only [sub_mul, one_mul, smul_mul_assoc, hY1]
  have key : (M1 + (1 / 2 : ℝ) • X ^ 2) * Y0 = (1 / 2 : ℝ) • Y2 := by
    have : M1 = (1 / 2 : ℝ) • D1 := by
      rw [hM1, hD1, ← map_smul]
      congr 1
      simp [hvh, hv1]
    rw [this, hY2, hY1, add_mul, smul_mul_assoc, smul_mul_assoc, smul_add, pow_two, mul_assoc]
  constructor
  · have t2 := O_mul_const (expk X (isBigO_refl (fun s : ℝ => s) (𝓝 0))) Y0
    refine (hb.sub t2).congr (fun s => ?_) (fun s => rfl)
    simp only [sub_mul, one_mul, smul_mul_assoc, hY1]
    abel
  · refine (hc.sub hH).congr (fun s => ?_) (fun s => rfl)
    rw [key]
    simp only [hN, hqh, hhh, hF]
    module

theorem extract {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {k : ℕ}
    (hf : f =O[𝓝 0] fun s => s ^ k) :
    ∃ c ε : ℝ, 0 < ε ∧ ∀ h, 0 ≤ h → h < ε → ‖f h‖ ≤ c * h ^ k := by
  obtain ⟨c, hc⟩ := hf.bound
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hc
  refine ⟨c, ε, hε, fun h h0 hε' => ?_⟩
  have := hb (y := h) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]; exact hε')
  rwa [norm_pow, Real.norm_eq_abs, abs_of_nonneg h0] at this

theorem gen_main (A : ℝ → 𝔸 → 𝔸) (Y : ℝ → 𝔸) (t0 : ℝ)
    (hA : ContDiff ℝ 2 (fun p : ℝ × 𝔸 => A p.1 p.2))
    (hY : ∀ t, HasDerivAt Y (A t (Y t) * Y t) t) :
    ∃ C δ : ℝ, 0 < δ ∧
      (∀ h, 0 ≤ h → h ≤ δ →
        ‖Y (t0 + h) - exp (h • A t0 (Y t0)) * Y t0‖ ≤ C * h ^ 2 ∧
        ‖Y (t0 + h) - exp (h • A (t0 + h / 2) (exp ((h / 2) • A t0 (Y t0)) * Y t0)) * Y t0‖
          ≤ C * h ^ 3 ∧
        |‖exp (h • A (t0 + h / 2) (exp ((h / 2) • A t0 (Y t0)) * Y t0)) * Y t0 -
            exp (h • A t0 (Y t0)) * Y t0‖ - ‖Y (t0 + h) - exp (h • A t0 (Y t0)) * Y t0‖|
          ≤ C * h ^ 3) ∧
      ∀ tol H : ℝ, 0 < tol → 0 < H → ∃ j : ℕ,
        ‖exp ((H / 2 ^ j) • A (t0 + H / 2 ^ j / 2)
            (exp ((H / 2 ^ j / 2) • A t0 (Y t0)) * Y t0)) * Y t0 -
          exp ((H / 2 ^ j) • A t0 (Y t0)) * Y t0‖ ≤ tol ∧
        ‖Y (t0 + H / 2 ^ j) - exp ((H / 2 ^ j) • A t0 (Y t0)) * Y t0‖ ≤ tol := by
  obtain ⟨h1, h2⟩ := gen_bounds A Y t0 hA hY
  obtain ⟨c1, ε1, hε1, b1⟩ := extract h1
  obtain ⟨c2, ε2, hε2, b2⟩ := extract h2
  refine ⟨max c1 c2, min ε1 ε2 / 2, by positivity, fun h h0 hδ => ?_, fun tol H htol hH => ?_⟩
  · have hm1 := min_le_left ε1 ε2
    have hm2 := min_le_right ε1 ε2
    have hpos : 0 < min ε1 ε2 := lt_min hε1 hε2
    have e1 := b1 h h0 (by linarith)
    have e2 := b2 h h0 (by linarith)
    have hp2 : 0 ≤ h ^ 2 := by positivity
    have hp3 : 0 ≤ h ^ 3 := by positivity
    have e2' := e2.trans (mul_le_mul_of_nonneg_right (le_max_right c1 c2) hp3)
    refine ⟨e1.trans (mul_le_mul_of_nonneg_right (le_max_left c1 c2) hp2), e2', ?_⟩
    refine (abs_norm_sub_norm_le _ _).trans (le_trans (le_of_eq ?_) e2')
    rw [← norm_neg]
    congr 1
    abel
  · have hsq : Tendsto (fun s : ℝ => s ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_pow 2).tendsto (0 : ℝ))
    have hcu : Tendsto (fun s : ℝ => s ^ 3) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_pow 3).tendsto (0 : ℝ))
    have hlow := h1.trans_tendsto hsq
    have hhl := (hlow.sub (h2.trans_tendsto hcu))
    rw [sub_zero] at hhl
    have hj : Tendsto (fun j : ℕ => H / 2 ^ j) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul H
      rw [mul_zero] at this
      refine this.congr (fun j => ?_)
      rw [one_div_pow, mul_one_div]
    have ev1 := (tendsto_norm_zero.comp (hhl.comp hj)).eventually (ge_mem_nhds htol)
    have ev2 := (tendsto_norm_zero.comp (hlow.comp hj)).eventually (ge_mem_nhds htol)
    obtain ⟨j, hj1, hj2⟩ := (ev1.and ev2).exists
    refine ⟨j, le_trans (le_of_eq ?_) hj1, hj2⟩
    simp only [Function.comp]
    congr 1
    abel

end Gen

section SUpart
open OMA.S_mo_88620

theorem det_exp_su {n : ℕ} (X : Mat n) (hX : X ∈ su n) (c : ℝ) :
    (NormedSpace.exp (c • X)).det = 1 := by
  obtain ⟨hXh, hXt⟩ := hX
  set H : Matrix (Fin n) (Fin n) ℂ := Complex.I • X with hHdef
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, hHdef, Matrix.conjTranspose_smul, hXh]
    simp
  set U := hH.eigenvectorUnitary with hU
  set d : Fin n → ℂ := RCLike.ofReal ∘ hH.eigenvalues with hd
  have hspec : H = (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d *
      star (U : Matrix (Fin n) (Fin n) ℂ) := hH.spectral_theorem
  have hcX : c • X = (-(c : ℂ) * Complex.I) • H := by
    rw [hHdef, smul_smul, mul_assoc, Complex.I_mul_I]
    rw [show -(c : ℂ) * -1 = (c : ℂ) by ring]
    exact (Complex.coe_smul c X).symm
  have hUu : IsUnit (U : Matrix (Fin n) (Fin n) ℂ) := Unitary.isUnit_coe
  have hUinv : (U : Matrix (Fin n) (Fin n) ℂ)⁻¹ = star (U : Matrix (Fin n) (Fin n) ℂ) :=
    Matrix.inv_eq_left_inv (Unitary.coe_star_mul_self U)
  have hcX2 : c • X = (U : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.diagonal ((-(c : ℂ) * Complex.I) • d) * (U : Matrix (Fin n) (Fin n) ℂ)⁻¹ := by
    rw [hcX, hspec, hUinv, Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hcX2, Matrix.exp_conj _ _ hUu, Matrix.det_conj hUu, Matrix.exp_diagonal,
    Matrix.det_diagonal]
  simp only [Pi.coe_exp]
  rw [← NormedSpace.exp_sum]
  have hsum : ∑ i, d i = 0 := by
    have htr := hH.trace_eq_sum_eigenvalues
    have h0 : H.trace = 0 := by rw [hHdef, Matrix.trace_smul, hXt, smul_zero]
    rw [h0] at htr
    rw [hd]
    exact htr.symm
  have : ∑ i, ((-(c : ℂ) * Complex.I) • d) i = 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum, mul_zero]
  rw [this, NormedSpace.exp_zero]

theorem exp_su_mem {n : ℕ} (X : Mat n) (hX : X ∈ su n) (c : ℝ) :
    NormedSpace.exp (c • X) ∈ SU n := by
  show _ ∈ Matrix.specialUnitaryGroup (Fin n) ℂ
  refine Matrix.mem_specialUnitaryGroup_iff.2 ⟨?_, det_exp_su X hX c⟩
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
    Matrix.conjTranspose_smul, hX.1, star_trivial, smul_neg,
    ← Matrix.exp_add_of_commute _ _ ((Commute.refl (c • X)).neg_left), neg_add_cancel,
    NormedSpace.exp_zero]

theorem SU_mul {n : ℕ} {a b : Mat n} (ha : a ∈ SU n) (hb : b ∈ SU n) : a * b ∈ SU n :=
  (Matrix.specialUnitaryGroup (Fin n) ℂ).mul_mem ha hb

end SUpart

end OMA.W3048

open OMA.S_mo_88620 in
theorem OMA.solution : type_of% @OMA.S_mo_88620.main := by
  intro n A Y t0 hA hsu hY hY0
  refine ⟨fun h => ⟨?_, ?_, ?_⟩, ?_⟩
  · exact OMA.W3048.SU_mul (OMA.W3048.exp_su_mem _ (hsu t0 _ hY0) h) hY0
  · exact OMA.W3048.SU_mul (OMA.W3048.exp_su_mem _ (hsu t0 _ hY0) (h / 2)) hY0
  · have hhalf : half A t0 (Y t0) h ∈ SU n :=
      OMA.W3048.SU_mul (OMA.W3048.exp_su_mem _ (hsu t0 _ hY0) (h / 2)) hY0
    exact OMA.W3048.SU_mul (OMA.W3048.exp_su_mem _ (hsu _ _ hhalf) h) hY0
  · let _ : NormedRing (Mat n) := OMA.S_mo_88620.matNormedRing
    let _ : NormedAlgebra ℝ (Mat n) := OMA.S_mo_88620.matNormedAlgebra
    exact OMA.W3048.gen_main A Y t0 hA hY
