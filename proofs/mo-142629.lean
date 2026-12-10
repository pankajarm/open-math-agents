import OMAStatements.S_mo_142629
import Mathlib

namespace W203eta
open Filter Topology

theorem pb (w : ℂ) (hw : 0 < w.re) (a : ℝ) (ha : 1 ≤ a) :
    ‖((a : ℂ)) ^ (-w) - (((a + 1 : ℝ)) : ℂ) ^ (-w)‖ ≤ ‖w‖ * a ^ (-w.re - 1) := by
  have hw0 : -w ≠ 0 := by
    intro h; rw [neg_eq_zero] at h; rw [h] at hw; simp at hw
  have key := norm_image_sub_le_of_norm_deriv_le_segment' (a := a) (b := a + 1)
    (f := fun y : ℝ => (y : ℂ) ^ (-w)) (f' := fun y : ℝ => -w * (y : ℂ) ^ (-w - 1))
    (C := ‖w‖ * a ^ (-w.re - 1)) ?_ ?_ (a + 1) ⟨by linarith, le_refl _⟩
  · rw [norm_sub_rev]; simpa using key
  · intro y hy
    have hy0 : y ≠ 0 := by have := hy.1; intro h; rw [h] at this; linarith
    exact (hasDerivAt_ofReal_cpow_const hy0 hw0).hasDerivWithinAt
  · intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hy.1 (by linarith)

/-- paired term -/
noncomputable def b (w : ℂ) (k : ℕ) : ℂ :=
  ((2 * (k : ℂ) + 1)) ^ (-w) - ((2 * (k : ℂ) + 2)) ^ (-w)

theorem b_bound (w : ℂ) (hw : 0 < w.re) (k : ℕ) :
    ‖b w k‖ ≤ ‖w‖ * ((k : ℝ) + 1) ^ (-w.re - 1) := by
  have h := pb w hw (2 * (k : ℝ) + 1) (by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  have e1 : (((2 * (k : ℝ) + 1 : ℝ)) : ℂ) = 2 * (k : ℂ) + 1 := by push_cast; ring
  have e2 : (((2 * (k : ℝ) + 1 + 1 : ℝ)) : ℂ) = 2 * (k : ℂ) + 2 := by push_cast; ring
  rw [e1, e2] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)

theorem summable_aux (p : ℝ) (hp : p < -1) : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ p) := by
  have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 hp)
  simpa using this

theorem b_summable (w : ℂ) (hw : 0 < w.re) : Summable (b w) := by
  refine Summable.of_norm_bounded ((summable_aux (-w.re - 1) (by linarith)).mul_left ‖w‖) ?_
  exact b_bound w hw

noncomputable def E (w : ℂ) : ℂ := ∑' k, b w k

theorem b_diff (k : ℕ) : Differentiable ℂ (fun w => b w k) := by
  intro w
  have h1 : (2 * (k : ℂ) + 1) ≠ 0 := by
    have : (2 * (k : ℂ) + 1) = ((2 * k + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
  have h2 : (2 * (k : ℂ) + 2) ≠ 0 := by
    have : (2 * (k : ℂ) + 2) = ((2 * k + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast (by omega : 2 * k + 2 ≠ 0)
  exact (((hasDerivAt_neg w).const_cpow (Or.inl h1)).sub
    ((hasDerivAt_neg w).const_cpow (Or.inl h2))).differentiableAt

theorem E_diff : DifferentiableOn ℂ E {w | 0 < w.re} := by
  intro w0 hw0
  replace hw0 : 0 < w0.re := hw0
  set V : Set ℂ := {w | w0.re / 2 < w.re} ∩ Metric.ball w0 1 with hV
  have hVo : IsOpen V := (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hw0V : w0 ∈ V := ⟨show w0.re / 2 < w0.re by linarith, Metric.mem_ball_self one_pos⟩
  have hd : DifferentiableOn ℂ (fun w => ∑' k, b w k) V := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      ((summable_aux (-(w0.re / 2) - 1) (by linarith)).mul_left (‖w0‖ + 1))
      (fun k => (b_diff k).differentiableOn) hVo ?_
    intro k w hw
    have hre : w0.re / 2 < w.re := hw.1
    have hn : ‖w‖ ≤ ‖w0‖ + 1 := by
      have := hw.2; rw [Metric.mem_ball, dist_eq_norm] at this
      have := norm_le_norm_add_norm_sub' w w0
      linarith [norm_sub_rev w w0]
    refine (b_bound w (by linarith) k).trans ?_
    have hk : (1:ℝ) ≤ (k : ℝ) + 1 := by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith
    exact mul_le_mul hn (Real.rpow_le_rpow_of_exponent_le hk (by linarith))
      (by positivity) (by positivity)
  exact (hd.differentiableAt (hVo.mem_nhds hw0V)).differentiableWithinAt

end W203eta

namespace W203eta
open Filter Topology

noncomputable def t (w : ℂ) (n : ℕ) : ℂ := ((n : ℂ) + 1) ^ (-w)

noncomputable def P (w : ℂ) (N : ℕ) : ℂ := ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * t w n

theorem t_norm (w : ℂ) (n : ℕ) : ‖t w n‖ = ((n : ℝ) + 1) ^ (-w.re) := by
  have h : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [t, h, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
  push_cast; rfl

theorem t_tendsto (w : ℂ) (hw : 0 < w.re) : Tendsto (t w) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [t_norm]
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_neg_atTop hw).comp h1

theorem b_eq (w : ℂ) (k : ℕ) : b w k = t w (2 * k) - t w (2 * k + 1) := by
  simp only [b, t]; push_cast; ring_nf

theorem P_even (w : ℂ) (K : ℕ) : P w (2 * K) = ∑ k ∈ Finset.range K, b w k := by
  induction K with
  | zero => simp [P]
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, P, Finset.sum_range_succ, Finset.sum_range_succ,
      ← P, ih, Finset.sum_range_succ, b_eq, pow_succ, pow_mul]
    simp
    ring

theorem P_decomp (w : ℂ) (N : ℕ) :
    P w N = ∑ k ∈ Finset.range (N / 2), b w k + ((N % 2 : ℕ) : ℂ) * t w (2 * (N / 2)) := by
  rcases Nat.even_or_odd' N with ⟨K, rfl | rfl⟩
  · rw [show 2 * K / 2 = K by omega, show 2 * K % 2 = 0 by omega, P_even]; simp
  · rw [show (2 * K + 1) / 2 = K by omega, show (2 * K + 1) % 2 = 1 by omega, P,
      Finset.sum_range_succ, ← P, P_even, pow_mul]
    simp

theorem P_tendsto (w : ℂ) (hw : 0 < w.re) : Tendsto (P w) atTop (𝓝 (E w)) := by
  have hd : Tendsto (fun N : ℕ => N / 2) atTop atTop := Nat.tendsto_div_const_atTop two_ne_zero
  have h1 : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N / 2), b w k) atTop (𝓝 (E w)) :=
    (b_summable w hw).hasSum.tendsto_sum_nat.comp hd
  have h2 : Tendsto (fun N : ℕ => ((N % 2 : ℕ) : ℂ) * t w (2 * (N / 2))) atTop (𝓝 0) := by
    have h3 : Tendsto (fun N : ℕ => t w (2 * (N / 2))) atTop (𝓝 0) :=
      (t_tendsto w hw).comp ((tendsto_id.const_mul_atTop' (by norm_num : 0 < 2)).comp hd)
    refine squeeze_zero_norm (fun N => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 h3)
    rw [norm_mul]
    have : ‖((N % 2 : ℕ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_natCast]; exact_mod_cast (by omega : N % 2 ≤ 1)
    simpa using mul_le_mul_of_nonneg_right this (norm_nonneg (t w (2 * (N / 2))))
  have := h1.add h2
  rw [add_zero] at this
  exact this.congr (fun N => (P_decomp w N).symm)

theorem t_summable (w : ℂ) (hw : 1 < w.re) : Summable (t w) := by
  refine Summable.of_norm ?_
  simp_rw [t_norm]
  exact summable_aux _ (by linarith)

theorem E_eq_of_one_lt (w : ℂ) (hw : 1 < w.re) : E w = (1 - 2 ^ (1 - w)) * riemannZeta w := by
  have hs := t_summable w hw
  have hz : riemannZeta w = ∑' n, t w n := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hw]
    congr 1; funext n; rw [t, Complex.cpow_neg, one_div]
  have he : Summable (fun k => t w (2 * k)) :=
    hs.comp_injective (fun a b h => by omega)
  have ho : Summable (fun k => t w (2 * k + 1)) :=
    hs.comp_injective (fun a b h => by omega)
  have hodd : ∀ k : ℕ, t w (2 * k + 1) = 2 ^ (-w) * t w k := by
    intro k
    have : ((2 * k + 1 : ℕ) : ℂ) + 1 = ((2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [t, this, Complex.natCast_mul_natCast_cpow, t]
    push_cast; rfl
  have hsplit := tsum_even_add_odd he ho
  have hE : E w = ∑' k, t w (2 * k) - ∑' k, t w (2 * k + 1) := by
    rw [E, ← he.tsum_sub ho]
    congr 1; funext k; exact b_eq w k
  have hO : ∑' k, t w (2 * k + 1) = 2 ^ (-w) * ∑' k, t w k := by
    simp_rw [hodd]; exact tsum_mul_left
  have h2 : (2 : ℂ) ^ (1 - w) = 2 * 2 ^ (-w) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
  rw [hO] at hsplit
  rw [hE, hz, hO, h2]
  linear_combination hsplit

end W203eta

namespace W203eta
open Filter Topology

noncomputable def Hf (w : ℂ) : ℂ := (1 - (2 : ℂ) ^ (1 - w)) * riemannZeta₁ w

theorem Hf_diff : Differentiable ℂ Hf := by
  intro w
  exact ((differentiableAt_const _).sub ((((differentiableAt_const _).sub differentiableAt_id)
    ).const_cpow (Or.inl two_ne_zero))).mul (differentiable_riemannZeta₁ w)

theorem eqOn_main : Set.EqOn (fun w => (w - 1) * E w) Hf {w : ℂ | 0 < w.re} := by
  have hU : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hΦ : DifferentiableOn ℂ (fun w => (w - 1) * E w) {w : ℂ | 0 < w.re} :=
    ((differentiable_id.sub_const 1).differentiableOn).mul E_diff
  refine (hΦ.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
    (Hf_diff.differentiableOn.analyticOnNhd hU) (convex_halfSpace_re_gt 0).isPreconnected
    (z₀ := 2) (by show (0:ℝ) < (2:ℂ).re; norm_num) ?_
  have hV : {w : ℂ | 1 < w.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (1:ℝ) < (2:ℂ).re by norm_num)
  filter_upwards [hV] with w hw
  have hw1 : w ≠ 1 := by intro h; rw [h] at hw; simp at hw
  have hw1' : w - 1 ≠ 0 := sub_ne_zero.2 hw1
  rw [E_eq_of_one_lt w hw, riemannZeta_eq_inv_sub_mul hw1, Hf]
  field_simp

theorem E_ne_one (w : ℂ) (hw : 0 < w.re) (hw1 : w ≠ 1) :
    E w = (1 - 2 ^ (1 - w)) * riemannZeta w := by
  have h := eqOn_main (show w ∈ {w : ℂ | 0 < w.re} from hw)
  have hw1' : w - 1 ≠ 0 := sub_ne_zero.2 hw1
  simp only [Hf] at h
  rw [riemannZeta_eq_inv_sub_mul hw1]
  field_simp
  linear_combination h

theorem E_one : E 1 = (Real.log 2 : ℂ) := by
  have hU : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have h1U : (1 : ℂ) ∈ {w : ℂ | 0 < w.re} := show (0:ℝ) < (1:ℂ).re by norm_num
  have hEd : DifferentiableAt ℂ E 1 := E_diff.differentiableAt (hU.mem_nhds h1U)
  have hΦ : HasDerivAt (fun w => (w - 1) * E w) (1 * E 1 + (1 - 1) * deriv E 1) 1 :=
    ((hasDerivAt_id (1 : ℂ)).sub_const 1).mul hEd.hasDerivAt
  have hc : HasDerivAt (fun w : ℂ => (2 : ℂ) ^ (1 - w)) ((2 : ℂ) ^ ((1 : ℂ) - 1) * Complex.log 2 * (-1)) 1 :=
    ((hasDerivAt_id' (1 : ℂ)).const_sub 1).const_cpow (Or.inl two_ne_zero)
  have hH : HasDerivAt (fun w : ℂ => (1 - (2 : ℂ) ^ (1 - w)) * riemannZeta₁ w)
      ((-((2 : ℂ) ^ ((1 : ℂ) - 1) * Complex.log 2 * (-1))) * riemannZeta₁ 1
      + (1 - (2 : ℂ) ^ ((1 : ℂ) - 1)) * deriv riemannZeta₁ 1) 1 :=
    (hc.const_sub 1).mul (differentiable_riemannZeta₁ 1).hasDerivAt
  have hev : (fun w : ℂ => (1 - (2 : ℂ) ^ (1 - w)) * riemannZeta₁ w) =ᶠ[𝓝 1]
      (fun w => (w - 1) * E w) :=
    Filter.eventually_of_mem (hU.mem_nhds h1U) (fun w hw => (eqOn_main hw).symm)
  have huniq := hH.unique (hΦ.congr_of_eventuallyEq hev)
  simp at huniq
  rw [← huniq, Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 2)]
  simp

end W203eta

namespace W203eta
open Filter Topology

theorem cpow_norm' (s : ℂ) (n : ℕ) : ‖((n : ℂ) + 1) ^ s‖ = ((n : ℝ) + 1) ^ s.re := by
  have h : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [h, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
  push_cast; rfl

theorem norm_summable_iff (s : ℂ) (c : ℕ → ℂ) (K : ℝ) (hup : ∀ n, ‖c n‖ ≤ K * ((n : ℝ) + 1))
    (hlow : ∀ᶠ n : ℕ in atTop, (n : ℝ) + 1 ≤ ‖c n‖) :
    Summable (fun n => ‖c n / ((n : ℂ) + 1) ^ s‖) ↔ 2 < s.re := by
  have hrw : ∀ n : ℕ, ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ s.re = ((n : ℝ) + 1) ^ (1 - s.re) := by
    intro n
    have hp : (0:ℝ) < (n : ℝ) + 1 := by positivity
    rw [Real.rpow_sub hp, Real.rpow_one]
  constructor
  · intro h
    have h2 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (1 - s.re)) := by
      refine Summable.of_norm_bounded_eventually_nat h ?_
      filter_upwards [hlow] with n hn
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_div, cpow_norm', ← hrw]
      exact div_le_div_of_nonneg_right hn (by positivity)
    have h3 : Summable (fun n : ℕ => (n : ℝ) ^ (1 - s.re)) := by
      rw [← summable_nat_add_iff 1]; simpa using h2
    have := Real.summable_nat_rpow.1 h3
    linarith
  · intro h
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      ((summable_aux (1 - s.re) (by linarith)).mul_left K)
    rw [norm_div, cpow_norm', ← hrw, mul_div_assoc']
    exact div_le_div_of_nonneg_right (hup n) (by positivity)

end W203eta

namespace W203eta
open Filter Topology

theorem left_eq (s : ℂ) (n : ℕ) : OMA.S_mo_142629.leftTerm s n =
    s * t s n - 2 * ((-1 : ℂ) ^ n * t (s - 1) n) - (-1 : ℂ) ^ n * t s n := by
  have hx : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have ht1 : t (s - 1) n = ((n : ℂ) + 1) * (((n : ℂ) + 1) ^ s)⁻¹ := by
    rw [t, neg_sub, sub_eq_add_neg, Complex.cpow_add _ _ hx, Complex.cpow_one, Complex.cpow_neg]
  have ht2 : t s n = (((n : ℂ) + 1) ^ s)⁻¹ := Complex.cpow_neg _ _
  rw [OMA.S_mo_142629.leftTerm, ht1, ht2, div_eq_mul_inv, pow_succ]
  ring

theorem right_eq (s : ℂ) (n : ℕ) : OMA.S_mo_142629.rightTerm s n =
    s * t s n + 2 * ((-1 : ℂ) ^ n * t (s - 1) n) - (-1 : ℂ) ^ n * t s n := by
  have hx : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have ht1 : t (s - 1) n = ((n : ℂ) + 1) * (((n : ℂ) + 1) ^ s)⁻¹ := by
    rw [t, neg_sub, sub_eq_add_neg, Complex.cpow_add _ _ hx, Complex.cpow_one, Complex.cpow_neg]
  have ht2 : t s n = (((n : ℂ) + 1) ^ s)⁻¹ := Complex.cpow_neg _ _
  rw [OMA.S_mo_142629.rightTerm, ht1, ht2, div_eq_mul_inv]
  ring

theorem alt_norm (n : ℕ) (z : ℂ) : ‖(-1 : ℂ) ^ n * z‖ = ‖z‖ := by
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

theorem low_ev (s : ℂ) : ∀ᶠ n : ℕ in atTop, ‖s‖ ≤ (n : ℝ) :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ‖s‖

end W203eta

open W203eta Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_142629.main := by
  intro s hs
  have hw : 0 < (s - 1).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have hts := t_summable s hs
  have hats : Summable (fun n : ℕ => (-1 : ℂ) ^ n * t s n) := by
    refine Summable.of_norm ?_
    simp_rw [alt_norm]
    exact hts.norm
  have hP := P_tendsto (s - 1) hw
  refine ⟨s * ∑' n, t s n - 2 * E (s - 1) - ∑' n, (-1 : ℂ) ^ n * t s n,
    s * ∑' n, t s n + 2 * E (s - 1) - ∑' n, (-1 : ℂ) ^ n * t s n, ?_, ?_, ?_, ?_, ?_⟩
  · have := ((hts.hasSum.tendsto_sum_nat.const_mul s).sub (hP.const_mul 2)).sub
      hats.hasSum.tendsto_sum_nat
    refine this.congr (fun N => ?_)
    simp only [P, left_eq, Finset.sum_sub_distrib, Finset.mul_sum]
  · have := ((hts.hasSum.tendsto_sum_nat.const_mul s).add (hP.const_mul 2)).sub
      hats.hasSum.tendsto_sum_nat
    refine this.congr (fun N => ?_)
    simp only [P, right_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  · have hEta : E (s - 1) = OMA.S_mo_142629.dirichletEta (s - 1) := by
      by_cases h1 : s - 1 = 1
      · rw [OMA.S_mo_142629.dirichletEta, if_pos h1, h1, E_one]
      · rw [OMA.S_mo_142629.dirichletEta, if_neg h1, E_ne_one _ hw h1]
    have hs1 : s - 1 ≠ 0 := by
      intro h; rw [h] at hw; simp at hw
    have hs1' : 1 - s ≠ 0 := by
      intro h; apply hs1; linear_combination -h
    rw [← hEta]
    field_simp
    ring
  · refine norm_summable_iff s (fun n => s + (-1 : ℂ) ^ (n + 1) * (1 + 2 * ((n : ℂ) + 1)))
      (‖s‖ + 3) (fun n => ?_) ?_
    · have h3 : ‖(1 + 2 * ((n : ℂ) + 1))‖ = 2 * (n : ℝ) + 3 := by
        have : (1 + 2 * ((n : ℂ) + 1)) = ((2 * n + 3 : ℕ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_natCast]; push_cast; ring
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      calc ‖s + (-1 : ℂ) ^ (n + 1) * (1 + 2 * ((n : ℂ) + 1))‖
          ≤ ‖s‖ + ‖(-1 : ℂ) ^ (n + 1) * (1 + 2 * ((n : ℂ) + 1))‖ := norm_add_le _ _
        _ = ‖s‖ + (2 * (n : ℝ) + 3) := by rw [alt_norm, h3]
        _ ≤ (‖s‖ + 3) * ((n : ℝ) + 1) := by nlinarith [norm_nonneg s]
    · filter_upwards [low_ev s] with n hn
      have h3 : ‖(1 + 2 * ((n : ℂ) + 1))‖ = 2 * (n : ℝ) + 3 := by
        have : (1 + 2 * ((n : ℂ) + 1)) = ((2 * n + 3 : ℕ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_natCast]; push_cast; ring
      have := norm_sub_norm_le ((-1 : ℂ) ^ (n + 1) * (1 + 2 * ((n : ℂ) + 1))) (-s)
      rw [alt_norm, h3, norm_neg, sub_neg_eq_add, add_comm _ s] at this
      linarith
  · refine norm_summable_iff s (fun n => s + (-1 : ℂ) ^ n * (1 + 2 * (n : ℂ)))
      (‖s‖ + 3) (fun n => ?_) ?_
    · have h3 : ‖(1 + 2 * (n : ℂ))‖ = 2 * (n : ℝ) + 1 := by
        have : (1 + 2 * (n : ℂ)) = ((2 * n + 1 : ℕ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_natCast]; push_cast; ring
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      calc ‖s + (-1 : ℂ) ^ n * (1 + 2 * (n : ℂ))‖
          ≤ ‖s‖ + ‖(-1 : ℂ) ^ n * (1 + 2 * (n : ℂ))‖ := norm_add_le _ _
        _ = ‖s‖ + (2 * (n : ℝ) + 1) := by rw [alt_norm, h3]
        _ ≤ (‖s‖ + 3) * ((n : ℝ) + 1) := by nlinarith [norm_nonneg s]
    · filter_upwards [low_ev s] with n hn
      have h3 : ‖(1 + 2 * (n : ℂ))‖ = 2 * (n : ℝ) + 1 := by
        have : (1 + 2 * (n : ℂ)) = ((2 * n + 1 : ℕ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_natCast]; push_cast; ring
      have := norm_sub_norm_le ((-1 : ℂ) ^ n * (1 + 2 * (n : ℂ))) (-s)
      rw [alt_norm, h3, norm_neg, sub_neg_eq_add, add_comm _ s] at this
      linarith

