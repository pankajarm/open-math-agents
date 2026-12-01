import OMAStatements.S_mo_359303
import Mathlib

namespace OMA.P359303
open MeasureTheory

noncomputable def bu : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
noncomputable def bW : ContDiffBump (0 : ℝ) := ⟨3, 4, by norm_num, by norm_num⟩

noncomputable def u (x : ℝ) : ℝ := bu x
noncomputable def W (x : ℝ) : ℝ := bW x
noncomputable def v (x : ℝ) : ℝ := 2 * u x - 3 * W x
noncomputable def φ (x : ℝ) : ℝ := max x 0

lemma u_smooth : ContDiff ℝ 2 u := bu.contDiff
lemma W_smooth : ContDiff ℝ 2 W := bW.contDiff
lemma v_smooth : ContDiff ℝ 2 v := by
  unfold v; exact (contDiff_const.mul u_smooth).sub (contDiff_const.mul W_smooth)

lemma u_cs : HasCompactSupport u := bu.hasCompactSupport
lemma W_cs : HasCompactSupport W := bW.hasCompactSupport
lemma v_cs : HasCompactSupport v := by
  unfold v; exact (u_cs.mul_left).sub (W_cs.mul_left)

lemma inH1_of_smooth (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F) (hc : HasCompactSupport F) :
    OMA.S_mo_359303.InH1 F (deriv F) := by
  have hd : Continuous (deriv F) := hF.continuous_deriv (by norm_num)
  refine ⟨hF.continuous.memLp_of_hasCompactSupport hc,
    hd.memLp_of_hasCompactSupport hc.deriv, fun a b => ?_⟩
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun x _ => (hF.differentiable (by norm_num)) x) (hd.intervalIntegrable _ _)]

lemma inH1_zero : OMA.S_mo_359303.InH1 (fun _ => 0) (fun _ => 0) := by
  refine ⟨MemLp.zero, MemLp.zero, fun a b => by simp⟩

lemma u_nonneg (x : ℝ) : 0 ≤ u x := bu.nonneg

lemma phi_u : φ ∘ u = u := by
  funext x; simp [φ, u_nonneg x]

lemma v_nonpos (x : ℝ) : v x ≤ 0 := by
  unfold v
  by_cases hx : |x| ≤ 3
  · have : W x = 1 := bW.one_of_mem_closedBall (by
      simpa [Metric.mem_closedBall, Real.dist_eq, bW] using hx)
    have : u x ≤ 1 := bu.le_one
    linarith
  · have : u x = 0 := bu.zero_of_le_dist (by simp [Real.dist_eq, bu]; linarith)
    have : 0 ≤ W x := bW.nonneg
    linarith

lemma phi_v : φ ∘ v = fun _ => 0 := by
  funext x; simp [φ, v_nonpos x]

lemma deriv_v (x : ℝ) : deriv v x = 2 * deriv u x - 3 * deriv W x := by
  have hu : DifferentiableAt ℝ u x := (u_smooth.differentiable (by norm_num)) x
  have hW : DifferentiableAt ℝ W x := (W_smooth.differentiable (by norm_num)) x
  have : v = fun y => 2 * u y - 3 * W y := rfl
  rw [this, deriv_fun_sub (hu.const_mul 2) (hW.const_mul 3), deriv_const_mul _ hu,
    deriv_const_mul _ hW]

lemma prod_zero (x : ℝ) : deriv u x * deriv W x = 0 := by
  by_cases hx : |x| < 3
  · have : deriv W x = 0 := by
      have hev : W =ᶠ[nhds x] fun _ => 1 := bW.eventuallyEq_one_of_mem_ball (by
        simpa [Metric.mem_ball, Real.dist_eq, bW] using hx)
      rw [hev.deriv_eq]; simp
    rw [this, mul_zero]
  · have : deriv u x = 0 := by
      by_contra hne
      have hmem := support_deriv_subset (f := u) hne
      have : tsupport u = Metric.closedBall 0 2 := bu.tsupport_eq
      rw [this] at hmem
      simp [Metric.mem_closedBall] at hmem
      linarith
    rw [this, zero_mul]

lemma int_pos : 0 < ∫ x, deriv u x * deriv u x := by
  have hd : Continuous (deriv u) := u_smooth.continuous_deriv (by norm_num)
  have hne : ∃ x, deriv u x ≠ 0 := by
    by_contra h
    push_neg at h
    have hconst := is_const_of_deriv_eq_zero (u_smooth.differentiable (by norm_num)) h 0 5
    have h0 : u 0 = 1 := bu.one_of_mem_closedBall (by simp [bu])
    have h5 : u 5 = 0 := bu.zero_of_le_dist (by simp [bu]; norm_num)
    rw [h0, h5] at hconst; norm_num at hconst
  obtain ⟨x, hx⟩ := hne
  exact (hd.mul hd).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (u_cs.deriv.mul_right) (fun y => mul_self_nonneg _) (x := x) (mul_self_ne_zero.mpr hx)

end OMA.P359303

open OMA.P359303 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359303.main) := by
  intro H
  have hmono : Monotone φ := fun a b hab => max_le_max hab le_rfl
  have hlip : ∃ K, LipschitzWith K φ := ⟨1, LipschitzWith.id.max_const 0⟩
  have hu := inH1_of_smooth u u_smooth u_cs
  have hv := inH1_of_smooth v v_smooth v_cs
  have hpu : OMA.S_mo_359303.InH1 (φ ∘ u) (deriv u) := by rw [phi_u]; exact hu
  have hpv : OMA.S_mo_359303.InH1 (φ ∘ v) (fun _ => 0) := by rw [phi_v]; exact inH1_zero
  have hp0 : OMA.S_mo_359303.InH1 (φ ∘ (fun _ : ℝ => (0:ℝ))) (fun _ => 0) := by
    have : φ ∘ (fun _ : ℝ => (0:ℝ)) = fun _ => 0 := by funext x; simp [φ]
    rw [this]; exact inH1_zero
  rcases H φ hmono hlip (by simp [φ]) with h1 | h2
  · have := h1 u (deriv u) (fun _ => 0) (fun _ => 0) (deriv u) (fun _ => 0) hu inH1_zero hpu hp0
    unfold OMA.S_mo_359303.pairing at this
    simp only [sub_zero] at this
    linarith [int_pos]
  · have := h2 u (deriv u) v (deriv v) (deriv u) (fun _ => 0) hu hv hpu hpv
    unfold OMA.S_mo_359303.pairing at this
    have heq : (fun x => (deriv u x - 0) * (deriv u x - deriv v x)) =
        fun x => -(deriv u x * deriv u x) := by
      funext x
      rw [deriv_v]
      have := prod_zero x
      linear_combination 3 * this
    rw [heq, MeasureTheory.integral_neg] at this
    linarith [int_pos]
