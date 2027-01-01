import OMAStatements.S_mo_173492_c2
import Mathlib

open OMA.S_mo_173492_c2 Set

namespace W6Landen

/-- `g x = ∑ x^n / (n+1)`, the derivative of `Li2`. -/
noncomputable def g (x : ℝ) : ℝ := ∑' n : ℕ, x ^ n / ((n : ℝ) + 1)

lemma x_mul_g {x : ℝ} (hx : |x| < 1) : x * g x = -Real.log (1 - x) := by
  rw [g, ← tsum_mul_left, ← (Real.hasSum_pow_div_log_of_abs_lt_one hx).tsum_eq]
  congr 1; funext n; rw [pow_succ]; ring

lemma Li2_deriv {x : ℝ} (hx : |x| < 1) : HasDerivAt Li2 (g x) x := by
  set r : ℝ := (1 + |x|) / 2 with hr
  have hxr : |x| < r := by linarith
  have hr1 : r < 1 := by linarith
  have hr0 : 0 ≤ r := by linarith [abs_nonneg x]
  have hsr : Summable fun n : ℕ => r ^ n := summable_geometric_of_lt_one hr0 hr1
  have hg : ∀ (n : ℕ) (y : ℝ), y ∈ Metric.ball (0 : ℝ) r →
      HasDerivAt (fun z : ℝ => z ^ (n + 1) / ((n : ℝ) + 1) ^ 2) (y ^ n / ((n : ℝ) + 1)) y := fun n y _ => by
    refine ((hasDerivAt_pow (n + 1) y).div_const (((n : ℝ) + 1) ^ 2)).congr_deriv ?_
    have : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp; field_simp
  have hg' : ∀ (n : ℕ) (y : ℝ), y ∈ Metric.ball (0 : ℝ) r → ‖y ^ n / ((n : ℝ) + 1)‖ ≤ r ^ n := fun n y hy => by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
    exact (div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans
      (pow_le_pow_left₀ (abs_nonneg _) hy.le n)
  have hx0 : x ∈ Metric.ball (0 : ℝ) r := by rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
  have hs0 : Summable fun n : ℕ => (0 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := by simp
  have key := hasDerivAt_tsum_of_isPreconnected (g := fun (n : ℕ) (z : ℝ) => z ^ (n + 1) / ((n : ℝ) + 1) ^ 2)
    (g' := fun (n : ℕ) (y : ℝ) => y ^ n / ((n : ℝ) + 1)) (u := fun n : ℕ => r ^ n) (t := Metric.ball (0 : ℝ) r)
    (y₀ := 0) (y := x) hsr Metric.isOpen_ball (convex_ball _ _).isPreconnected hg hg'
    (Metric.mem_ball_self (by linarith [abs_nonneg x])) hs0 hx0
  exact key

lemma abs_y {x : ℝ} (_h1 : -1 < x) (h2 : x < 1 / 2) : |x / (x - 1)| < 1 := by
  have hx1 : x - 1 < 0 := by linarith
  rw [abs_lt]; constructor
  · rw [lt_div_iff_of_neg hx1]; linarith
  · rw [div_lt_iff_of_neg hx1]; linarith

lemma landen {x : ℝ} (h1 : -1 < x) (h2 : x < 1 / 2) :
    Li2 x + Li2 (x / (x - 1)) = -Real.log (1 - x) ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t => Li2 t + Li2 (t / (t - 1)) + Real.log (1 - t) ^ 2 / 2
  have hd : ∀ t ∈ Ioo (-1 : ℝ) (1 / 2), HasDerivAt f 0 t := by
    intro t ⟨ht1, ht2⟩
    have hta : |t| < 1 := abs_lt.2 ⟨ht1, by linarith⟩
    have hyt := abs_y ht1 ht2
    have hne : t - 1 ≠ 0 := by linarith
    have hpos : 0 < 1 - t := by linarith
    have hq : HasDerivAt (fun s : ℝ => s / (s - 1)) ((1 * (t - 1) - t * 1) / (t - 1) ^ 2) t :=
      (hasDerivAt_id t).div ((hasDerivAt_id t).sub_const 1) hne
    have hl : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
      have := ((hasDerivAt_id t).const_sub 1).log hpos.ne'
      simpa using this
    have hall := ((Li2_deriv hta).add ((Li2_deriv hyt).comp t hq)).add ((hl.pow 2).div_const 2)
    refine hall.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    have hly : Real.log (1 - t / (t - 1)) = -Real.log (1 - t) := by
      have : 1 - t / (t - 1) = (1 - t)⁻¹ := by field_simp; ring
      rw [this, Real.log_inv]
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    · have ex := x_mul_g hta
      have ey := x_mul_g hyt
      rw [hly, neg_neg] at ey
      have gx : g t = -Real.log (1 - t) / t := by field_simp; linarith
      have gy : g (t / (t - 1)) = Real.log (1 - t) * (t - 1) / t := by
        field_simp at ey ⊢; linarith
      rw [gx, gy]
      have : (1 - t) ≠ 0 := hpos.ne'
      field_simp; ring
  have hc := isOpen_Ioo.is_const_of_deriv_eq_zero (f := f) isPreconnected_Ioo
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hd y hy).deriv) (x := x) (y := 0) ⟨h1, h2⟩ ⟨by norm_num, by norm_num⟩
  have h0 : f 0 = 0 := by simp [f, Li2]
  have : f x = 0 := hc.trans h0
  simp only [f] at this; linarith

end W6Landen

theorem OMA.solution : type_of% @OMA.S_mo_173492_c2.main := by
  refine ⟨fun x h1 h2 => W6Landen.landen h1 h2, ?_⟩
  have h := W6Landen.landen (x := -1 / 2) (by norm_num) (by norm_num)
  have e1 : (-1 / 2 : ℝ) / (-1 / 2 - 1) = 1 / 3 := by norm_num
  have e2 : (1 : ℝ) - -1 / 2 = 3 / 2 := by norm_num
  rw [e1, e2] at h; linarith
