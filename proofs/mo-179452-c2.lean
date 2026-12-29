import OMAStatements.S_mo_179452_c2
import Mathlib

namespace OMA.P179452c2

open Set Metric Filter Topology
open scoped ContDiff NNReal RealInnerProductSpace
open OMA.S_mo_179452_c2

/-!
Proof of mo-179452-c2.

Part 1: the vector field is cut off outside the ball of radius 3, which makes it bounded and
globally Lipschitz, so the Picard-Lindelöf theorem of Mathlib gives a solution on every [0, T];
the closed unit ball is forward invariant (a comparison with 1 + ε exp ((6K+1) t)), so the cut
is never felt; uniqueness is Grönwall on the ball; the solutions on [0, N+2] are glued.
Part 2: a scalar solution is constant if it ever meets a zero of the field (two-sided
uniqueness), and is monotone and bounded otherwise.
Part 3: the example and the explicit solution are those of the merged disproof of mo-179452
by xor2k (upstream pull requests 75690 and 75719); the lemmas u_ge to r_deriv are taken from
that file, and the example is placed in a coordinate plane of Euclidean n-space.
-/

section general

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]



theorem lip_ball (f : E → E) (hf : ContDiff ℝ 1 f) :
    ∃ K : ℝ≥0, LipschitzOnWith K f (closedBall (0 : E) 3) := by
  have hc : ContinuousOn (fun x => fderiv ℝ f x) (closedBall (0 : E) 3) :=
    (hf.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 3).exists_bound_of_continuousOn hc
  refine ⟨(max C 0).toNNReal, ?_⟩
  refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le (fun x _ => hf.differentiable one_ne_zero x) ?_
    (convex_closedBall _ _)
  intro x hx
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (le_max_right _ _), coe_nnnorm]
  exact (hC x hx).trans (le_max_left _ _)

noncomputable def cut (x : E) : ℝ := max (min 1 (3 - ‖x‖)) 0

theorem cut_nonneg (x : E) : 0 ≤ cut x := le_max_right _ _
theorem cut_le_one (x : E) : cut x ≤ 1 := max_le (min_le_left _ _) zero_le_one
theorem cut_eq_one (x : E) (hx : ‖x‖ ≤ 2) : cut x = 1 := by
  unfold cut
  rw [min_eq_left (by linarith), max_eq_left zero_le_one]
theorem cut_eq_zero (x : E) (hx : 3 ≤ ‖x‖) : cut x = 0 := by
  unfold cut
  rw [max_eq_right]
  exact (min_le_right _ _).trans (by linarith)
theorem cut_lip (x y : E) : |cut x - cut y| ≤ ‖x - y‖ := by
  have h1 : |(3 - ‖x‖) - (3 - ‖y‖)| ≤ ‖x - y‖ := by
    have := abs_norm_sub_norm_le x y
    rw [abs_sub_comm] at this
    calc |(3 - ‖x‖) - (3 - ‖y‖)| = |‖y‖ - ‖x‖| := by ring_nf
      _ ≤ ‖x - y‖ := this
  have h2 : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := by
    intro a b
    obtain ⟨g1, g2⟩ := abs_le.mp (le_refl |a - b|)
    rw [abs_le]
    rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
    · rw [min_eq_left ha, min_eq_left hb]; constructor <;> linarith [abs_nonneg (a - b)]
    · rw [min_eq_left ha, min_eq_right hb]; constructor <;> linarith
    · rw [min_eq_right ha, min_eq_left hb]; constructor <;> linarith
    · rw [min_eq_right ha, min_eq_right hb]; constructor <;> linarith
  unfold cut
  exact (abs_max_sub_max_le_abs _ _ _).trans ((h2 _ _).trans h1)

noncomputable def vf (f : E → E) (x : E) : E := cut x • (f x - x)

theorem vf_bound (f : E → E) (M : ℝ) (hM : ∀ x ∈ closedBall (0 : E) 3, ‖f x - x‖ ≤ M) (x : E) :
    ‖vf f x‖ ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  unfold vf
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cut_nonneg x)]
  by_cases hx : ‖x‖ ≤ 3
  · have := hM x (by simpa using hx)
    have h1 := cut_le_one x
    have h0 := cut_nonneg x
    nlinarith [norm_nonneg (f x - x)]
  · rw [cut_eq_zero x (by linarith)]; simpa using hM0

theorem vf_lip_aux (f : E → E) (K : ℝ≥0) (hK : LipschitzOnWith K f (closedBall (0 : E) 3))
    (M : ℝ) (hM : ∀ x ∈ closedBall (0 : E) 3, ‖f x - x‖ ≤ M) (x y : E) (hx : ‖x‖ ≤ 3) :
    ‖vf f x - vf f y‖ ≤ (M + K + 1) * ‖x - y‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  have hxm : x ∈ closedBall (0 : E) 3 := by simpa using hx
  have hux := hM x hxm
  have hcl := cut_lip x y
  by_cases hy : ‖y‖ ≤ 3
  · have hym : y ∈ closedBall (0 : E) 3 := by simpa using hy
    have e : vf f x - vf f y = (cut x - cut y) • (f x - x) + cut y • ((f x - x) - (f y - y)) := by
      unfold vf; module
    have h2 : ‖(f x - x) - (f y - y)‖ ≤ (K + 1) * ‖x - y‖ := by
      have := hK.norm_sub_le hxm hym
      calc ‖(f x - x) - (f y - y)‖ = ‖(f x - f y) - (x - y)‖ := by congr 1; abel
        _ ≤ ‖f x - f y‖ + ‖x - y‖ := norm_sub_le _ _
        _ ≤ (K + 1) * ‖x - y‖ := by linarith
    rw [e]
    calc ‖(cut x - cut y) • (f x - x) + cut y • ((f x - x) - (f y - y))‖
        ≤ |cut x - cut y| * ‖f x - x‖ + cut y * ‖(f x - x) - (f y - y)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (cut_nonneg y)]
      _ ≤ ‖x - y‖ * M + 1 * ((K + 1) * ‖x - y‖) := by
          gcongr
          · exact cut_le_one y
      _ = (M + K + 1) * ‖x - y‖ := by ring
  · have hy0 : cut y = 0 := cut_eq_zero y (by linarith)
    have e : vf f y = 0 := by unfold vf; rw [hy0, zero_smul]
    rw [e, sub_zero]
    unfold vf
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cut_nonneg x)]
    have h3 : cut x ≤ ‖x - y‖ := by
      have := hcl; rw [hy0, sub_zero, abs_of_nonneg (cut_nonneg x)] at this; exact this
    have hK0 : (0 : ℝ) ≤ K := K.2
    nlinarith [norm_nonneg (f x - x), norm_nonneg (x - y), cut_nonneg x]

theorem vf_lip (f : E → E) (K : ℝ≥0) (hK : LipschitzOnWith K f (closedBall (0 : E) 3))
    (M : ℝ) (hM : ∀ x ∈ closedBall (0 : E) 3, ‖f x - x‖ ≤ M) :
    LipschitzWith (M + K + 1).toNNReal (vf f) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  have hK0 : (0 : ℝ) ≤ K := K.2
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ (by linarith), dist_eq_norm, dist_eq_norm]
  by_cases hx : ‖x‖ ≤ 3
  · exact vf_lip_aux f K hK M hM x y hx
  by_cases hy : ‖y‖ ≤ 3
  · have := vf_lip_aux f K hK M hM y x hy
    rw [norm_sub_rev, norm_sub_rev x y]; exact this
  · have e1 : vf f x = 0 := by unfold vf; rw [cut_eq_zero x (by linarith), zero_smul]
    have e2 : vf f y = 0 := by unfold vf; rw [cut_eq_zero y (by linarith), zero_smul]
    rw [e1, e2, sub_zero, norm_zero]
    positivity

/-- Bound for the inner product with the cut field outside the unit ball. -/
theorem inner_vf_le (f : E → E) (hB : MapsTo f (closedBall (0 : E) 1) (closedBall 0 1))
    (K : ℝ≥0) (hK : LipschitzOnWith K f (closedBall (0 : E) 3)) (x : E) (hx : 1 ≤ ‖x‖) :
    ⟪x, vf f x⟫ ≤ 3 * K * (‖x‖ ^ 2 - 1) := by
  have hK0 : (0 : ℝ) ≤ K := K.2
  have hpos : 0 ≤ 3 * (K : ℝ) * (‖x‖ ^ 2 - 1) := by
    have : 0 ≤ ‖x‖ ^ 2 - 1 := by nlinarith
    positivity
  unfold vf
  rw [inner_smul_right]
  by_cases h3 : ‖x‖ ≤ 3
  · have hxm : x ∈ closedBall (0 : E) 3 := by simpa using h3
    set y : E := ‖x‖⁻¹ • x with hy
    have hx0 : 0 < ‖x‖ := by linarith
    have hyn : ‖y‖ = 1 := by
      rw [hy, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
    have hy1 : y ∈ closedBall (0 : E) 1 := by simp [hyn]
    have hy3 : y ∈ closedBall (0 : E) 3 := by simp [hyn]
    have hfy : ‖f y‖ ≤ 1 := by simpa using hB hy1
    have hxy : ‖x - y‖ = ‖x‖ - 1 := by
      have e : x - y = (1 - ‖x‖⁻¹) • x := by rw [hy, sub_smul, one_smul]
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg, sub_mul, one_mul,
        inv_mul_cancel₀ hx0.ne']
      rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hx
    have hl := hK.norm_sub_le hxm hy3
    have h1 : ⟪x, f x⟫ ≤ ‖x‖ + ‖x‖ * (K * (‖x‖ - 1)) := by
      have e : ⟪x, f x⟫ = ⟪x, f y⟫ + ⟪x, f x - f y⟫ := by rw [← inner_add_right]; congr 1; abel
      rw [e]
      have a1 := real_inner_le_norm x (f y)
      have a2 := real_inner_le_norm x (f x - f y)
      rw [hxy] at hl
      nlinarith [norm_nonneg x, norm_nonneg (f x - f y)]
    have h2 : ⟪x, f x - x⟫ ≤ 3 * K * (‖x‖ ^ 2 - 1) := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
      nlinarith [norm_nonneg x]
    have c0 := cut_nonneg x
    have c1 := cut_le_one x
    by_cases hs : 0 ≤ ⟪x, f x - x⟫
    · nlinarith
    · push Not at hs; nlinarith
  · rw [cut_eq_zero x (by linarith), zero_mul]; exact hpos

/-- Forward invariance of the unit ball for the cut field. -/
theorem invariant (f : E → E) (hB : MapsTo f (closedBall (0 : E) 1) (closedBall 0 1))
    (K : ℝ≥0) (hK : LipschitzOnWith K f (closedBall (0 : E) 3)) (T : ℝ) (α : ℝ → E)
    (hα : ∀ t ∈ Icc 0 T, HasDerivWithinAt α (vf f (α t)) (Icc 0 T) t) (h0 : ‖α 0‖ ≤ 1) :
    ∀ t ∈ Icc 0 T, ‖α t‖ ≤ 1 := by
  have hK0 : (0 : ℝ) ≤ K := K.2
  have hc : ContinuousOn (fun t => ‖α t‖ ^ 2) (Icc 0 T) := fun t ht =>
    ((hα t ht).continuousWithinAt.norm).pow 2
  have hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun t => ‖α t‖ ^ 2)
      (2 * ⟪α t, vf f (α t)⟫) (Ici t) t := by
    intro t ht
    have h1 := (hα t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
    exact h1.norm_sq
  have key : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Icc 0 T,
      ‖α t‖ ^ 2 ≤ 1 + ε * Real.exp ((6 * K + 1) * t) := by
    intro ε hε
    refine image_le_of_deriv_right_lt_deriv_boundary' hc hd
      (B' := fun t => ε * (Real.exp ((6 * K + 1) * t) * (6 * K + 1))) ?_ ?_ ?_ ?_
    · have : ‖α 0‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (α 0)]
      simp only [mul_zero, Real.exp_zero, mul_one]
      linarith
    · fun_prop
    · intro t _
      have h1 : HasDerivAt (fun t : ℝ => (6 * (K : ℝ) + 1) * t) (6 * K + 1) t := by
        simpa using (hasDerivAt_id t).const_mul (6 * (K : ℝ) + 1)
      exact ((h1.exp.const_mul ε).const_add 1).hasDerivWithinAt
    · intro t ht heq
      have he := Real.exp_pos ((6 * (K : ℝ) + 1) * t)
      have hn : 1 ≤ ‖α t‖ := by
        by_contra hlt
        push Not at hlt
        have : ‖α t‖ ^ 2 < 1 := by nlinarith [norm_nonneg (α t)]
        nlinarith
      have hi := inner_vf_le f hB K hK (α t) hn
      rw [heq] at hi
      nlinarith
  intro t ht
  have hle : ‖α t‖ ^ 2 ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have he := Real.exp_pos ((6 * (K : ℝ) + 1) * t)
    have := key ((‖α t‖ ^ 2 - 1) / (2 * Real.exp ((6 * K + 1) * t))) (by positivity) t ht
    rw [div_mul_eq_mul_div, mul_div_assoc] at this
    have e : Real.exp ((6 * (K : ℝ) + 1) * t) / (2 * Real.exp ((6 * K + 1) * t)) = 1 / 2 := by
      field_simp
    rw [e] at this
    linarith
  nlinarith [norm_nonneg (α t)]

/-- A solution up to time `T`, in the unit ball. -/
def SolUpTo (f : E → E) (p : E) (T : ℝ) (y : ℝ → E) : Prop :=
  y 0 = p ∧ ContinuousOn y (Icc 0 T) ∧
    (∀ t ∈ Ioo 0 T, HasDerivAt y (f (y t) - y t) t) ∧
    ∀ t ∈ Icc 0 T, y t ∈ closedBall (0 : E) 1

theorem exists_upTo (f : E → E) (hf : ContDiff ℝ 1 f)
    (hB : MapsTo f (closedBall (0 : E) 1) (closedBall 0 1)) (p : E) (hp : ‖p‖ ≤ 1)
    (T : ℝ) (hT : 0 < T) : ∃ y, SolUpTo f p T y := by
  obtain ⟨K, hK⟩ := lip_ball f hf
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ∈ closedBall (0 : E) 3, ‖f x - x‖ ≤ M := by
    have hc : ContinuousOn (fun x => f x - x) (closedBall (0 : E) 3) :=
      (hf.continuous.sub continuous_id).continuousOn
    exact (isCompact_closedBall (0 : E) 3).exists_bound_of_continuousOn hc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  have hlip := vf_lip f K hK M hM
  have hpl : IsPicardLindelof (fun _ : ℝ => vf f) (tmin := 0) (tmax := T)
      ⟨0, le_rfl, hT.le⟩ p (M * T).toNNReal 0 M.toNNReal (M + K + 1).toNNReal := by
    refine IsPicardLindelof.of_time_independent (fun x _ => ?_) hlip.lipschitzOnWith ?_
    · rw [Real.coe_toNNReal _ hM0]; exact vf_bound f M hM x
    · simp only [sub_zero, sub_self, NNReal.coe_zero]
      rw [max_eq_left hT.le, Real.coe_toNNReal _ hM0, Real.coe_toNNReal _ (by positivity)]
  obtain ⟨α, hα0, hα⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hα0' : α 0 = p := hα0
  have hinv := invariant f hB K hK T α hα (by rw [hα0']; exact hp)
  have hveq : ∀ t ∈ Icc 0 T, vf f (α t) = f (α t) - α t := by
    intro t ht
    unfold vf
    rw [cut_eq_one _ (by linarith [hinv t ht]), one_smul]
  refine ⟨α, hα0', fun t ht => (hα t ht).continuousWithinAt, fun t ht => ?_, fun t ht => ?_⟩
  · have h1 := (hα t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    rwa [hveq t ⟨ht.1.le, ht.2.le⟩] at h1
  · simpa using hinv t ht

theorem unique_upTo (f : E → E) (hf : ContDiff ℝ 1 f) (p : E) (T : ℝ) (y z : ℝ → E)
    (hy : SolUpTo f p T y) (hz : SolUpTo f p T z) : ∀ t ∈ Icc 0 T, y t = z t := by
  obtain ⟨K, hK⟩ := lip_ball f hf
  have hK1 : LipschitzOnWith (K + 1) (fun x => f x - x) (closedBall (0 : E) 1) := by
    have h1 : LipschitzOnWith K f (closedBall (0 : E) 1) :=
      hK.mono (closedBall_subset_closedBall (by norm_num))
    exact h1.sub (LipschitzWith.id.lipschitzOnWith)
  obtain ⟨y0, yc, yd, yB⟩ := hy
  obtain ⟨z0, zc, zd, zB⟩ := hz
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0, y0, z0]
  -- compare from a small positive time on
  have hbound : ∀ ε ∈ Ioo 0 t, dist (y t) (z t) ≤ dist (y ε) (z ε) * Real.exp ((K + 1 : ℝ≥0) * t) := by
    intro ε hε
    have hsub : Icc ε t ⊆ Icc 0 T := Icc_subset_Icc hε.1.le ht.2
    have := dist_le_of_trajectories_ODE_of_mem (v := fun _ x => f x - x)
      (s := fun _ => closedBall (0 : E) 1) (K := K + 1) (a := ε) (b := t) (δ := dist (y ε) (z ε))
      (fun _ _ => hK1) (yc.mono hsub)
      (fun s hs => (yd s ⟨hε.1.trans_le hs.1, hs.2.trans_le ht.2⟩).hasDerivWithinAt)
      (fun s hs => yB s (hsub ⟨hs.1, hs.2.le⟩))
      (zc.mono hsub)
      (fun s hs => (zd s ⟨hε.1.trans_le hs.1, hs.2.trans_le ht.2⟩).hasDerivWithinAt)
      (fun s hs => zB s (hsub ⟨hs.1, hs.2.le⟩)) le_rfl t ⟨hε.2.le, le_rfl⟩
    refine this.trans ?_
    have hd : 0 ≤ dist (y ε) (z ε) := dist_nonneg
    gcongr
    linarith [hε.1]
  have hlim : Tendsto (fun ε => dist (y ε) (z ε) * Real.exp ((K + 1 : ℝ≥0) * t)) (𝓝[>] 0)
      (𝓝 (dist (y 0) (z 0) * Real.exp ((K + 1 : ℝ≥0) * t))) := by
    have hy0 : ContinuousWithinAt y (Ioi 0) 0 := by
      have := yc 0 ⟨le_rfl, h0.le.trans ht.2⟩
      exact this.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem ⟨le_rfl, h0.trans_le ht.2⟩)
    have hz0 : ContinuousWithinAt z (Ioi 0) 0 := by
      have := zc 0 ⟨le_rfl, h0.le.trans ht.2⟩
      exact this.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem ⟨le_rfl, h0.trans_le ht.2⟩)
    exact (hy0.dist hz0).mul_const _
  rw [y0, z0, dist_self, zero_mul] at hlim
  have hle : dist (y t) (z t) ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT h0] with ε hε using hbound ε hε
  exact dist_le_zero.mp hle

theorem SolUpTo.restrict {f : E → E} {p : E} {T T' : ℝ} {y : ℝ → E} (h : SolUpTo f p T y)
    (hT : T' ≤ T) : SolUpTo f p T' y :=
  ⟨h.1, h.2.1.mono (Icc_subset_Icc le_rfl hT), fun t ht => h.2.2.1 t ⟨ht.1, ht.2.trans_le hT⟩,
    fun t ht => h.2.2.2 t ⟨ht.1, ht.2.trans hT⟩⟩

theorem exists_global (f : E → E) (hf : ContDiff ℝ 1 f)
    (hB : MapsTo f (closedBall (0 : E) 1) (closedBall 0 1)) (p : E) (hp : ‖p‖ ≤ 1) :
    ∃ x : ℝ → E, (x 0 = p ∧ ContinuousOn x (Ici 0) ∧
      (∀ t : ℝ, 0 < t → HasDerivAt x (f (x t) - x t) t) ∧
      ∀ t : ℝ, 0 ≤ t → x t ∈ closedBall (0 : E) 1) ∧
      ∀ T : ℝ, 0 < T → ∀ y : ℝ → E, SolUpTo f p T y → ∀ t ∈ Icc 0 T, y t = x t := by
  have hex : ∀ N : ℕ, ∃ y, SolUpTo f p ((N : ℝ) + 2) y := fun N =>
    exists_upTo f hf hB p hp _ (by positivity)
  choose ys hys using hex
  have agree : ∀ T : ℝ, 0 < T → ∀ y : ℝ → E, SolUpTo f p T y → ∀ t ∈ Icc 0 T,
      y t = ys ⌊t⌋₊ t := by
    intro T hT y hy t ht
    have h1 : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
    have hm : t ≤ min T ((⌊t⌋₊ : ℝ) + 2) := le_min ht.2 (by linarith)
    exact unique_upTo f hf p _ y (ys ⌊t⌋₊) (hy.restrict (min_le_left _ _))
      ((hys ⌊t⌋₊).restrict (min_le_right _ _)) t ⟨ht.1, hm⟩
  refine ⟨fun t => ys ⌊t⌋₊ t, ⟨?_, ?_, ?_, ?_⟩, agree⟩
  · simpa using (hys 0).1
  · intro t ht
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht) with h0 | h0
    · subst h0
      have hc : ContinuousWithinAt (ys 0) (Icc 0 ((0 : ℕ) + 2 : ℝ)) 0 :=
        (hys 0).2.1 0 ⟨le_rfl, by norm_num⟩
      have hc2 : ContinuousWithinAt (fun t => ys ⌊t⌋₊ t) (Icc 0 ((0 : ℕ) + 2 : ℝ)) 0 := by
        refine hc.congr (fun s hs => (agree _ (by norm_num) _ (hys 0) s hs).symm) ?_
        simp
      exact hc2.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨le_rfl, by norm_num⟩)
    · have hlt : t < (⌊t⌋₊ : ℝ) + 2 := by linarith [Nat.lt_floor_add_one t]
      have hd := (hys ⌊t⌋₊).2.2.1 t ⟨h0, hlt⟩
      have hev : (fun s => ys ⌊s⌋₊ s) =ᶠ[𝓝 t] ys ⌊t⌋₊ := by
        filter_upwards [Ioo_mem_nhds h0 hlt] with s hs
        exact (agree _ (by positivity) _ (hys ⌊t⌋₊) s ⟨hs.1.le, hs.2.le⟩).symm
      exact (hd.congr_of_eventuallyEq hev).continuousAt.continuousWithinAt
  · intro t h0
    have hlt : t < (⌊t⌋₊ : ℝ) + 2 := by linarith [Nat.lt_floor_add_one t]
    have hd := (hys ⌊t⌋₊).2.2.1 t ⟨h0, hlt⟩
    have hev : (fun s => ys ⌊s⌋₊ s) =ᶠ[𝓝 t] ys ⌊t⌋₊ := by
      filter_upwards [Ioo_mem_nhds h0 hlt] with s hs
      exact (agree _ (by positivity) _ (hys ⌊t⌋₊) s ⟨hs.1.le, hs.2.le⟩).symm
    exact hd.congr_of_eventuallyEq hev
  · intro t h0
    have hlt : t < (⌊t⌋₊ : ℝ) + 2 := by linarith [Nat.lt_floor_add_one t]
    exact (hys ⌊t⌋₊).2.2.2 t ⟨h0, hlt.le⟩


end general

section scalar


theorem inc (g x : ℝ → ℝ) (hg : ContinuousOn g (Icc (-1) 1))
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt x (g (x t)) t)
    (hb : ∀ t : ℝ, 0 < t → x t ∈ Icc (-1 : ℝ) 1)
    (hpos : ∀ t : ℝ, 0 < t → 0 ≤ g (x t)) :
    ∃ q ∈ Icc (-1 : ℝ) 1, g q = 0 ∧ Tendsto x atTop (𝓝 q) := by
  have hmono : MonotoneOn x (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (HasDerivAt.continuousOn fun t ht => hd t (lt_of_lt_of_le one_pos ht)) ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht
      exact (hd t (one_pos.trans ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hd t (one_pos.trans ht)).deriv]
      exact hpos t (one_pos.trans ht)
  have hy : Monotone (fun t => x (max t 1)) := fun s t hst =>
    hmono (mem_Ici.2 (le_max_right _ _)) (mem_Ici.2 (le_max_right _ _)) (max_le_max hst le_rfl)
  obtain ⟨q, hq⟩ : ∃ q, Tendsto (fun t => x (max t 1)) atTop (𝓝 q) := by
    rcases tendsto_atTop_of_monotone hy with h | h
    · obtain ⟨t, ht⟩ := (h.eventually_gt_atTop 1).exists
      have := (hb (max t 1) (lt_of_lt_of_le one_pos (le_max_right _ _))).2
      exact absurd ht (not_lt.2 this)
    · exact h
  have hx : Tendsto x atTop (𝓝 q) := by
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [max_eq_left ht]
  have hqm : q ∈ Icc (-1 : ℝ) 1 := by
    refine isClosed_Icc.mem_of_tendsto hx ?_
    filter_upwards [eventually_gt_atTop 0] with t ht using hb t ht
  have hgx : Tendsto (fun t => g (x t)) atTop (𝓝 (g q)) := by
    have h1 : Tendsto x atTop (𝓝[Icc (-1 : ℝ) 1] q) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx ?_
      filter_upwards [eventually_gt_atTop 0] with t ht using hb t ht
    exact (hg q hqm).tendsto.comp h1
  refine ⟨q, hqm, ?_, hx⟩
  by_contra hne
  have hge : 0 ≤ g q := by
    refine ge_of_tendsto hgx ?_
    filter_upwards [eventually_gt_atTop 0] with t ht using hpos t ht
  have hgt : 0 < g q := lt_of_le_of_ne hge (Ne.symm hne)
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 (hgx.eventually (lt_mem_nhds (half_lt_self hgt)))
  set a := max T0 1 with ha
  have ha1 : 1 ≤ a := le_max_right _ _
  set b := a + 4 / g q + 1 with hbdef
  have hab : a < b := by
    have : 0 < 4 / g q := by positivity
    linarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope x (fun t => g (x t)) hab
    (HasDerivAt.continuousOn fun t ht => hd t (lt_of_lt_of_le one_pos (ha1.trans ht.1)))
    (fun t ht => hd t (lt_of_lt_of_le one_pos (ha1.trans ht.1.le)))
  have h1 : g q / 2 < g (x c) := hT0 c ((le_max_left _ _).trans hc.1.le)
  have h2 := (hb a (lt_of_lt_of_le one_pos ha1)).1
  have h3 := (hb b (lt_of_lt_of_le one_pos (ha1.trans hab.le))).2
  rw [hslope, lt_div_iff₀ (sub_pos.2 hab)] at h1
  have h4 : b - a = 4 / g q + 1 := by rw [hbdef]; ring
  rw [h4] at h1
  have h5 : g q / 2 * (4 / g q + 1) = 2 + g q / 2 := by field_simp; ring
  rw [h5] at h1
  linarith

theorem dim1 (g x : ℝ → ℝ) (K : ℝ≥0) (hK : LipschitzOnWith K g (Icc (-1) 1))
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt x (g (x t)) t)
    (hb : ∀ t : ℝ, 0 < t → x t ∈ Icc (-1 : ℝ) 1) :
    ∃ q ∈ Icc (-1 : ℝ) 1, g q = 0 ∧ Tendsto x atTop (𝓝 q) := by
  have hg : ContinuousOn g (Icc (-1) 1) := hK.continuousOn
  by_cases h : ∃ t0 : ℝ, 0 < t0 ∧ g (x t0) = 0
  · obtain ⟨t0, ht0, hz⟩ := h
    have hconst : ∀ t : ℝ, 0 < t → x t = x t0 := by
      intro t ht
      have := ODE_solution_unique_of_mem_Ioo (v := fun _ => g) (s := fun _ => Icc (-1 : ℝ) 1)
        (K := K) (a := 0) (b := max t t0 + 1) (t₀ := t0) (f := x) (g := fun _ => x t0)
        (fun _ _ => hK) ⟨ht0, by linarith [le_max_right t t0]⟩
        (fun s hs => ⟨hd s hs.1, hb s hs.1⟩)
        (fun s _ => ⟨by rw [hz]; exact hasDerivAt_const s (x t0), hb t0 ht0⟩) rfl
      exact this ⟨ht, by linarith [le_max_left t t0]⟩
    refine ⟨x t0, hb t0 ht0, hz, ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht using (hconst t ht).symm
  · push Not at h
    have hcont : ContinuousOn (fun t => g (x t)) (Ioi 0) :=
      hg.comp (HasDerivAt.continuousOn fun t ht => hd t ht) (fun t ht => hb t ht)
    have hsign : ∀ t : ℝ, 0 < t → (0 < g (x 1) ↔ 0 < g (x t)) := by
      intro t ht
      by_contra hcon
      have hsub : uIcc 1 t ⊆ Ioi (0 : ℝ) := by
        intro s hs
        have := hs.1
        exact lt_of_lt_of_le (lt_min one_pos ht) this
      have hz : (0 : ℝ) ∈ uIcc (g (x 1)) (g (x t)) := by
        rw [mem_uIcc]
        have hA := h 1 one_pos
        have hB := h t ht
        rcases lt_or_gt_of_ne hA with a | a <;> rcases lt_or_gt_of_ne hB with b | b
        · exfalso; apply hcon; constructor <;> intro h' <;> linarith
        · left; exact ⟨a.le, b.le⟩
        · right; exact ⟨b.le, a.le⟩
        · exfalso; exact hcon ⟨fun _ => b, fun _ => a⟩
      obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc (hcont.mono hsub) hz
      exact h c (hsub hc) hc0
    by_cases h1 : 0 < g (x 1)
    · exact inc g x hg hd hb (fun t ht => ((hsign t ht).1 h1).le)
    · have hneg : ∀ t : ℝ, 0 < t → g (x t) ≤ 0 := fun t ht =>
        not_lt.1 (fun h' => h1 ((hsign t ht).2 h'))
      have hg' : ContinuousOn (fun y => -g (-y)) (Icc (-1 : ℝ) 1) := by
        refine (hg.comp continuous_neg.continuousOn ?_).neg
        intro y hy
        exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
      obtain ⟨q, hq, hq0, hqt⟩ := inc (fun y => -g (-y)) (fun t => -x t) hg'
        (fun t ht => by
          have h := (hd t ht).neg
          simp only [neg_neg]
          exact h)
        (fun t ht => ⟨by linarith [(hb t ht).2], by linarith [(hb t ht).1]⟩)
        (fun t ht => by simpa using hneg t ht)
      refine ⟨-q, ⟨by linarith [hq.2], by linarith [hq.1]⟩, by simpa using hq0, ?_⟩
      simpa using hqt.neg


end scalar

section planeExample


/-- u(t) = 4 - 3 e^(-t/2). -/
noncomputable def u (t : ℝ) : ℝ := 4 - 3 * Real.exp (-t / 2)

/-- r(t) = u(t)^(-1/2). -/
noncomputable def r (t : ℝ) : ℝ := (Real.sqrt (u t))⁻¹

theorem u_ge (t : ℝ) (ht : 0 ≤ t) : 1 ≤ u t := by
  unfold u
  have : Real.exp (-t / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  linarith

theorem u_le (t : ℝ) : u t ≤ 4 := by
  unfold u; linarith [Real.exp_pos (-t / 2)]

theorem r_pos (t : ℝ) (ht : 0 ≤ t) : 0 < r t := by
  unfold r; have := u_ge t ht; positivity

theorem r_le (t : ℝ) (ht : 0 ≤ t) : r t ≤ 1 := by
  unfold r
  have h1 : 1 ≤ Real.sqrt (u t) := by rw [Real.one_le_sqrt]; exact u_ge t ht
  exact inv_le_one_of_one_le₀ h1

theorem r_ge (t : ℝ) (ht : 0 ≤ t) : 1 / 2 ≤ r t := by
  unfold r
  have h1 : Real.sqrt (u t) ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (u_le t)
  have h0 : 0 < Real.sqrt (u t) := Real.sqrt_pos.2 (by linarith [u_ge t ht])
  rw [one_div]
  exact inv_anti₀ h0 h1

theorem r_deriv (t : ℝ) (ht : 0 ≤ t) : HasDerivAt r (r t * (1 / 4 - r t ^ 2)) t := by
  have hu : HasDerivAt u (3 / 2 * Real.exp (-t / 2)) t := by
    have h2 := (hasDerivAt_const t (4 : ℝ)).sub
      ((((hasDerivAt_neg t).div_const 2).exp).const_mul 3)
    show HasDerivAt (fun s => 4 - 3 * Real.exp (-s / 2)) _ t
    exact h2.congr_deriv (by ring)
  have hu1 := u_ge t ht
  have hsq := hu.sqrt (by linarith)
  have hinv := hsq.inv (Real.sqrt_pos.2 (by linarith)).ne'
  show HasDerivAt (fun y => (Real.sqrt (u y))⁻¹) _ t
  refine hinv.congr_deriv ?_
  have hs0 : 0 < Real.sqrt (u t) := Real.sqrt_pos.2 (by linarith)
  have hss : Real.sqrt (u t) ^ 2 = u t := Real.sq_sqrt (by linarith)
  have he : 3 * Real.exp (-t / 2) = 4 - u t := by unfold u; ring
  unfold r
  field_simp
  rw [hss]
  have he2 : Real.exp (-(t / 2)) = Real.exp (-t / 2) := by rw [neg_div]
  rw [he2]
  nlinarith [he]

theorem r_zero : r 0 = 1 := by
  simp [r, u]; norm_num

variable {n : ℕ}


/-- The map: on the plane of the coordinates `i0`, `i1` it is xor2k's example
`z ↦ z + (1/4 - |z|^2) z + (i/10) z`, and it forgets the other coordinates. -/
noncomputable def F (i0 i1 : Fin n) (x : Sp n) : Sp n :=
  ((5 / 4 - (x i0 ^ 2 + x i1 ^ 2)) * x i0 - 1 / 10 * x i1) • EuclideanSpace.single i0 (1 : ℝ) +
    (1 / 10 * x i0 + (5 / 4 - (x i0 ^ 2 + x i1 ^ 2)) * x i1) • EuclideanSpace.single i1 (1 : ℝ)

theorem F_smooth (i0 i1 : Fin n) : ContDiff ℝ ω (F i0 i1) := by
  have hp : ∀ i : Fin n, ContDiff ℝ ω (fun x : Sp n => x i) := fun i => contDiff_piLp_apply 2
  unfold F
  have h0 := hp i0
  have h1 := hp i1
  exact ((((contDiff_const.sub ((h0.pow 2).add (h1.pow 2))).mul h0).sub
      (contDiff_const.mul h1)).smul contDiff_const).add
    (((contDiff_const.mul h0).add ((contDiff_const.sub ((h0.pow 2).add (h1.pow 2))).mul h1)).smul
      contDiff_const)

theorem norm_comb (i0 i1 : Fin n) (hne : i0 ≠ i1) (a b : ℝ) :
    ‖a • EuclideanSpace.single i0 (1 : ℝ) + b • EuclideanSpace.single i1 (1 : ℝ)‖ ^ 2
      = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_add i0 i1 hne]
  · simp [hne, hne.symm]
  · intro c _ hc
    simp [hc.1, hc.2]
  · simp
  · simp

theorem coord_sq_le (i0 i1 : Fin n) (hne : i0 ≠ i1) (x : Sp n) :
    x i0 ^ 2 + x i1 ^ 2 ≤ ‖x‖ ^ 2 := by
  have e : x i0 ^ 2 + x i1 ^ 2 = ∑ i ∈ ({i0, i1} : Finset (Fin n)), (x i : ℝ) ^ 2 := by
    rw [Finset.sum_pair hne]
  rw [EuclideanSpace.real_norm_sq_eq, e]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)

theorem F_maps (i0 i1 : Fin n) (hne : i0 ≠ i1) :
    MapsTo (F i0 i1) (closedBall (0 : Sp n) 1) (closedBall 0 1) := by
  intro x hx
  simp only [mem_closedBall, dist_zero_right] at hx ⊢
  have hs1 : x i0 ^ 2 + x i1 ^ 2 ≤ 1 := (coord_sq_le i0 i1 hne x).trans (by nlinarith [norm_nonneg x])
  have hs0 : 0 ≤ x i0 ^ 2 + x i1 ^ 2 := by positivity
  have h : ‖F i0 i1 x‖ ^ 2 ≤ 1 := by
    unfold F
    rw [norm_comb i0 i1 hne]
    set s := x i0 ^ 2 + x i1 ^ 2 with hs
    have e : ((5 / 4 - s) * x i0 - 1 / 10 * x i1) ^ 2 + (1 / 10 * x i0 + (5 / 4 - s) * x i1) ^ 2
        = s * ((5 / 4 - s) ^ 2 + 1 / 100) := by rw [hs]; ring
    rw [e]
    nlinarith [mul_nonneg (mul_nonneg hs0 hs0) (sub_nonneg.2 hs1), sq_nonneg (s - 1 / 2)]
  nlinarith [norm_nonneg (F i0 i1 x)]

/-- The explicit solution from the point with coordinate 1 at `i0`. -/
noncomputable def X (i0 i1 : Fin n) (t : ℝ) : Sp n :=
  (r t * Real.cos (t / 10)) • EuclideanSpace.single i0 (1 : ℝ) +
    (r t * Real.sin (t / 10)) • EuclideanSpace.single i1 (1 : ℝ)

theorem X_i0 (i0 i1 : Fin n) (hne : i0 ≠ i1) (t : ℝ) : X i0 i1 t i0 = r t * Real.cos (t / 10) := by
  simp [X, hne]

theorem X_i1 (i0 i1 : Fin n) (hne : i0 ≠ i1) (t : ℝ) : X i0 i1 t i1 = r t * Real.sin (t / 10) := by
  simp [X, hne.symm]

theorem X_norm (i0 i1 : Fin n) (hne : i0 ≠ i1) (t : ℝ) (ht : 0 ≤ t) : ‖X i0 i1 t‖ ≤ 1 := by
  have h : ‖X i0 i1 t‖ ^ 2 = r t ^ 2 := by
    unfold X
    rw [norm_comb i0 i1 hne]
    have := Real.sin_sq_add_cos_sq (t / 10)
    linear_combination r t ^ 2 * this
  have h1 := r_le t ht
  have h0 := r_pos t ht
  nlinarith [norm_nonneg (X i0 i1 t)]

theorem X_deriv (i0 i1 : Fin n) (hne : i0 ≠ i1) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (X i0 i1) (F i0 i1 (X i0 i1 t) - X i0 i1 t) t := by
  have hr := r_deriv t ht
  have hc : HasDerivAt (fun s : ℝ => Real.cos (s / 10)) (-Real.sin (t / 10) * (1 / 10)) t := by
    have h : HasDerivAt (fun s : ℝ => s / 10) (1 / 10) t := by
      simpa using (hasDerivAt_id t).div_const 10
    exact h.cos
  have hs : HasDerivAt (fun s : ℝ => Real.sin (s / 10)) (Real.cos (t / 10) * (1 / 10)) t := by
    have h : HasDerivAt (fun s : ℝ => s / 10) (1 / 10) t := by
      simpa using (hasDerivAt_id t).div_const 10
    exact h.sin
  have h := ((hr.mul hc).smul_const (EuclideanSpace.single i0 (1 : ℝ))).add
    ((hr.mul hs).smul_const (EuclideanSpace.single i1 (1 : ℝ)))
  refine h.congr_deriv ?_
  have e : (r t * Real.cos (t / 10)) ^ 2 + (r t * Real.sin (t / 10)) ^ 2 = r t ^ 2 := by
    have := Real.sin_sq_add_cos_sq (t / 10)
    linear_combination r t ^ 2 * this
  unfold F
  rw [X_i0 i0 i1 hne, X_i1 i0 i1 hne, e]
  unfold X
  module

theorem X_zero (i0 i1 : Fin n) : X i0 i1 0 = EuclideanSpace.single i0 (1 : ℝ) := by
  simp [X, r_zero]

theorem X_no_limit (i0 i1 : Fin n) (hne : i0 ≠ i1) :
    ¬ ∃ q : Sp n, Tendsto (X i0 i1) atTop (𝓝 q) := by
  rintro ⟨q, hX⟩
  have hre : Tendsto (fun t => X i0 i1 t i0) atTop (𝓝 (q i0)) :=
    ((EuclideanSpace.proj i0 : Sp n →L[ℝ] ℝ).continuous.tendsto q).comp hX
  have ha : Tendsto (fun k : ℕ => (k : ℝ) * (20 * Real.pi)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have hb : Tendsto (fun k : ℕ => (k : ℝ) * (20 * Real.pi) + 10 * Real.pi) atTop atTop :=
    tendsto_atTop_add_const_right _ _ ha
  have h1 : 1 / 2 ≤ q i0 := by
    refine ge_of_tendsto (hre.comp ha) (Eventually.of_forall fun k => ?_)
    have hk : (0 : ℝ) ≤ (k : ℝ) * (20 * Real.pi) := by positivity
    simp only [Function.comp]
    rw [X_i0 i0 i1 hne, show (k : ℝ) * (20 * Real.pi) / 10 = (k : ℝ) * (2 * Real.pi) by ring,
      Real.cos_nat_mul_two_pi, mul_one]
    exact r_ge _ hk
  have h2 : q i0 ≤ -(1 / 2) := by
    refine le_of_tendsto (hre.comp hb) (Eventually.of_forall fun k => ?_)
    have hk : (0 : ℝ) ≤ (k : ℝ) * (20 * Real.pi) + 10 * Real.pi := by positivity
    simp only [Function.comp]
    rw [X_i0 i0 i1 hne, show ((k : ℝ) * (20 * Real.pi) + 10 * Real.pi) / 10
        = (k : ℝ) * (2 * Real.pi) + Real.pi by ring,
      Real.cos_add_pi, Real.cos_nat_mul_two_pi]
    have := r_ge _ hk
    linarith
  linarith


end planeExample

section dimOne

/-- In dimension one a vector is determined by its coordinate. -/
theorem eq_single (v : Sp 1) : v = EuclideanSpace.single (0 : Fin 1) (v 0) := by
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  simp

theorem norm_one (v : Sp 1) : ‖v‖ = |v 0| := by
  have h := EuclideanSpace.norm_single (0 : Fin 1) (v 0)
  rw [← eq_single v] at h
  rw [h, Real.norm_eq_abs]

theorem part_two (f : Sp 1 → Sp 1) (hf : ContDiff ℝ 1 f)
    (x : ℝ → Sp 1)
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt x (f (x t) - x t) t)
    (hb : ∀ t : ℝ, 0 ≤ t → x t ∈ closedBall (0 : Sp 1) 1) :
    ∃ q : Sp 1, f q = q ∧ Tendsto x atTop (𝓝 q) := by
  obtain ⟨K, hK⟩ := lip_ball f hf
  set e : ℝ → Sp 1 := fun y => EuclideanSpace.single (0 : Fin 1) y with he
  have he0 : ∀ y : ℝ, e y 0 = y := fun y => by simp [he]
  have hen : ∀ y : ℝ, ‖e y‖ = |y| := fun y => by rw [norm_one, he0]
  have hlip : LipschitzOnWith (K + 1) (fun y : ℝ => f (e y) 0 - y) (Icc (-1 : ℝ) 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy y' hy' => ?_
    have m : e y ∈ closedBall (0 : Sp 1) 3 := by
      rw [mem_closedBall, dist_zero_right, hen, abs_le]; constructor <;> linarith [hy.1, hy.2]
    have m' : e y' ∈ closedBall (0 : Sp 1) 3 := by
      rw [mem_closedBall, dist_zero_right, hen, abs_le]; constructor <;> linarith [hy'.1, hy'.2]
    have h1 := hK.norm_sub_le m m'
    have h2 : ‖e y - e y'‖ = |y - y'| := by
      rw [norm_one]; simp [he0]
    have h3 : |f (e y) 0 - f (e y') 0| = ‖f (e y) - f (e y')‖ := by
      rw [norm_one]; simp
    rw [Real.dist_eq, Real.dist_eq]
    push_cast
    calc |f (e y) 0 - y - (f (e y') 0 - y')|
        = |(f (e y) 0 - f (e y') 0) - (y - y')| := by ring_nf
      _ ≤ |f (e y) 0 - f (e y') 0| + |y - y'| := abs_sub _ _
      _ ≤ (K + 1) * |y - y'| := by rw [h3]; rw [h2] at h1; linarith
  have hξd : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun t => x t 0) (f (e (x t 0)) 0 - x t 0) t := by
    intro t ht
    have h := (EuclideanSpace.proj (0 : Fin 1) : Sp 1 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hd t ht)
    have e1 : e (x t 0) = x t := (eq_single (x t)).symm
    rw [e1]
    exact h
  have hξb : ∀ t : ℝ, 0 < t → x t 0 ∈ Icc (-1 : ℝ) 1 := by
    intro t ht
    have := hb t ht.le
    rw [mem_closedBall, dist_zero_right, norm_one] at this
    exact abs_le.1 this
  obtain ⟨q, _, hq0, hqt⟩ := dim1 (fun y : ℝ => f (e y) 0 - y) (fun t => x t 0) (K + 1) hlip hξd hξb
  refine ⟨e q, ?_, ?_⟩
  · rw [eq_single (f (e q))]
    have : f (e q) 0 = q := by linarith
    rw [this]
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun t => |x t 0 - q|) atTop (𝓝 0) := by
      have := (tendsto_iff_norm_sub_tendsto_zero.1 hqt)
      simpa [Real.norm_eq_abs] using this
    refine h1.congr fun t => ?_
    rw [norm_one]
    simp [he0]

end dimOne

end OMA.P179452c2

open OMA.P179452c2 OMA.S_mo_179452_c2 Set Metric Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_179452_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n f hf hB p hp
    have hp' : ‖p‖ ≤ 1 := by simpa [unitBall] using hp
    obtain ⟨x, hx, hu⟩ := exists_global f hf hB p hp'
    exact ⟨x, hx, hu⟩
  · intro f hf _ p _ x hx
    exact part_two f hf x hx.2.2.1 hx.2.2.2
  · intro n hn
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro h; simp [Fin.ext_iff] at h
    refine ⟨F ⟨0, by omega⟩ ⟨1, by omega⟩, F_smooth _ _, F_maps _ _ hne,
      EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), by simp, X ⟨0, by omega⟩ ⟨1, by omega⟩,
      ⟨X_zero _ _, ?_, fun t ht => X_deriv _ _ hne t ht.le, fun t ht => ?_⟩, X_no_limit _ _ hne⟩
    · exact HasDerivAt.continuousOn fun t ht => X_deriv _ _ hne t ht
    · simpa [unitBall] using X_norm _ _ hne t ht
