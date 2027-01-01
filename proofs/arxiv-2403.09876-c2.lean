import OMAStatements.S_arxiv_2403_09876_c2
import Mathlib

namespace LoopU

open Filter Topology OMA.S_arxiv_2403_09876_c2

/-- The bound for the lower order terms of the heat polynomial. -/
noncomputable def Q (m : ℕ) (q : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m / 2), (m.descFactorial (2 * (k + 1)) : ℝ) / ((k + 1).factorial : ℝ) * 2 ^ m * q ^ (k + 1)

lemma Q_lim (m : ℕ) {l : Filter ℝ} {q : ℝ → ℝ} (h : Tendsto q l (𝓝 0)) :
    Tendsto (fun t => Q m (q t)) l (𝓝 0) := by
  have hc : Continuous (Q m) := by unfold Q; fun_prop
  have h0 : Q m 0 = 0 := by simp [Q]
  have := (hc.tendsto 0).comp h
  rwa [h0] at this

lemma heat_near (m : ℕ) {A tau x : ℝ} (hA : 0 < A) (ht : 0 < tau) (hx : |x| ≤ 2 * A) :
    |heatPoly m (-tau) x - x ^ m| ≤ Q m (tau / A ^ 2) * A ^ m := by
  have e : heatPoly m (-tau) x - x ^ m = ∑ k ∈ Finset.range (m / 2),
      (m.descFactorial (2 * (k + 1)) : ℝ) / ((k + 1).factorial : ℝ) * x ^ (m - 2 * (k + 1)) *
        (-tau) ^ (k + 1) := by
    rw [heatPoly, Finset.sum_range_succ']; simp
  rw [e, Q, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk' : 2 * (k + 1) ≤ m := by have := Finset.mem_range.1 hk; omega
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_of_pos ht,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m.descFactorial (2 * (k + 1)) : ℝ) / ((k + 1).factorial : ℝ))]
  have h1 : |x| ^ (m - 2 * (k + 1)) ≤ 2 ^ m * A ^ (m - 2 * (k + 1)) := by
    calc |x| ^ (m - 2 * (k + 1)) ≤ (2 * A) ^ (m - 2 * (k + 1)) :=
          pow_le_pow_left₀ (abs_nonneg _) hx _
      _ = 2 ^ (m - 2 * (k + 1)) * A ^ (m - 2 * (k + 1)) := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have h2 : (tau / A ^ 2) ^ (k + 1) * A ^ m = tau ^ (k + 1) * A ^ (m - 2 * (k + 1)) := by
    have : A ^ m = A ^ (2 * (k + 1)) * A ^ (m - 2 * (k + 1)) := by rw [← pow_add]; congr 1; omega
    rw [this, div_pow, ← pow_mul]
    field_simp
  calc _ ≤ (m.descFactorial (2 * (k + 1)) : ℝ) / ((k + 1).factorial : ℝ) *
        (2 ^ m * A ^ (m - 2 * (k + 1))) * tau ^ (k + 1) := by gcongr
    _ = (m.descFactorial (2 * (k + 1)) : ℝ) / ((k + 1).factorial : ℝ) * 2 ^ m *
        (tau ^ (k + 1) * A ^ (m - 2 * (k + 1))) := by ring
    _ = _ := by rw [← h2]; ring

lemma before (T : ℝ) : ∀ᶠ t in 𝓝[<] T, t < T := self_mem_nhdsWithin

lemma near {n : ℕ} {T K : ℝ} {a b : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hK : 0 < K) (ha : ∀ t, t < T → 0 < a t)
    (h1 : HeatApprox n T K a b u) (h2 : Tendsto (fun t => b t / a t) (𝓝[<] T) (𝓝 1))
    (h3 : Tendsto (fun t => (T - t) / a t ^ 2) (𝓝[<] T) (𝓝 0)) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ t in 𝓝[<] T, ∀ x : ℝ, |x| ≤ b t → |u t x - K * x ^ (n - 1)| ≤ d * a t ^ (n - 1) := by
  have hQ := (Q_lim (n - 1) h3).const_mul K
  rw [mul_zero] at hQ
  filter_upwards [before T, h1 (d / 2) (by positivity), h2.eventually_lt_const one_lt_two,
    hQ.eventually_lt_const (half_pos hd)] with t ht e1 e2 e3 x hx
  have hA := ha t ht
  rw [div_lt_iff₀ hA] at e2
  have h := heat_near (n - 1) hA (sub_pos.2 ht) (hx.trans e2.le)
  rw [neg_sub] at h
  have h' := mul_le_mul_of_nonneg_left h hK.le
  have hP : 0 < a t ^ (n - 1) := pow_pos hA _
  have h4 : |K * (heatPoly (n - 1) (t - T) x - x ^ (n - 1))| ≤ d / 2 * a t ^ (n - 1) := by
    rw [abs_mul, abs_of_pos hK]
    refine h'.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right e3.le hP.le
  have h5 := abs_add_le (u t x - K * heatPoly (n - 1) (t - T) x)
    (K * (heatPoly (n - 1) (t - T) x - x ^ (n - 1)))
  have e : u t x - K * heatPoly (n - 1) (t - T) x + K * (heatPoly (n - 1) (t - T) x - x ^ (n - 1)) =
      u t x - K * x ^ (n - 1) := by ring
  rw [e] at h5
  have := e1 x hx
  linarith

lemma unif {n : ℕ} {T K : ℝ} {a b : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hK : 0 < K) (ha : ∀ t, t < T → 0 < a t)
    (h1 : HeatApprox n T K a b u) (h2 : Tendsto (fun t => b t / a t) (𝓝[<] T) (𝓝 1))
    (h3 : Tendsto (fun t => (T - t) / a t ^ 2) (𝓝[<] T) (𝓝 0)) {e : ℝ} (he : 0 < e) :
    ∀ᶠ t in 𝓝[<] T, ∀ xi : ℝ, |xi| * a t ≤ b t →
        |u t (xi * a t) / |u t (b t)| - xi ^ (n - 1)| ≤ e := by
  set m := n - 1 with hm
  set d : ℝ := min (e * K / 4) (min (K / 4) (e * K / (8 * 2 ^ m))) with hd
  have hd0 : 0 < d := by positivity
  have d1 : d ≤ e * K / 4 := min_le_left _ _
  have d2 : d ≤ K / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : d ≤ e * K / (8 * 2 ^ m) := (min_le_right _ _).trans (min_le_right _ _)
  have hbm : Tendsto (fun t => |K * (b t / a t) ^ m - K|) (𝓝[<] T) (𝓝 0) := by
    have := (((h2.pow m).const_mul K).sub_const K).abs
    simpa using this
  filter_upwards [before T, near hK ha h1 h2 h3 hd0, h2.eventually_lt_const one_lt_two,
    h2.eventually_const_lt one_half_lt_one, hbm.eventually_lt_const hd0] with t ht c1 c2 c3 c4 xi hxi
  have hA := ha t ht
  rw [div_lt_iff₀ hA] at c2
  rw [lt_div_iff₀ hA] at c3
  have hb : 0 < b t := by linarith
  have hP : 0 < a t ^ m := pow_pos hA _
  have hxi2 : |xi| ≤ 2 := by
    have : |xi| * a t ≤ 2 * a t := by linarith
    exact le_of_mul_le_mul_right this hA
  -- the height of the bounding box
  have g1 := c1 (b t) (abs_of_pos hb).le
  set w := |u t (b t)| / a t ^ m with hw
  have hwK : |w - K| ≤ 2 * d := by
    have q1 : |u t (b t) / a t ^ m - K * (b t / a t) ^ m| ≤ d := by
      have : u t (b t) / a t ^ m - K * (b t / a t) ^ m = (u t (b t) - K * b t ^ m) / a t ^ m := by
        rw [div_pow]; field_simp
      rw [this, abs_div, abs_of_pos hP, div_le_iff₀ hP]; exact g1
    have q2 : |u t (b t) / a t ^ m - K| ≤ 2 * d := by
      have := abs_add_le (u t (b t) / a t ^ m - K * (b t / a t) ^ m) (K * (b t / a t) ^ m - K)
      rw [sub_add_sub_cancel] at this
      linarith
    have q3 : w = |u t (b t) / a t ^ m| := by rw [abs_div, abs_of_pos hP]
    have q4 := abs_abs_sub_abs_le (u t (b t) / a t ^ m) K
    rw [abs_of_pos hK] at q4
    rw [q3]; exact q4.trans q2
  have hwpos : K / 2 ≤ w := by have := (abs_le.1 hwK).1; linarith
  have g2 := c1 (xi * a t) (by rw [abs_mul, abs_of_pos hA]; exact hxi)
  have g3 : |u t (xi * a t) / a t ^ m - K * xi ^ m| ≤ d := by
    have : u t (xi * a t) / a t ^ m - K * xi ^ m = (u t (xi * a t) - K * (xi * a t) ^ m) / a t ^ m := by
      rw [mul_pow]; field_simp
    rw [this, abs_div, abs_of_pos hP, div_le_iff₀ hP]; exact g2
  have hw0 : 0 < w := by linarith
  have e1 : u t (xi * a t) / |u t (b t)| = u t (xi * a t) / a t ^ m / w := by
    rw [hw, div_div_div_cancel_right₀ hP.ne']
  have e2 : u t (xi * a t) / a t ^ m / w - xi ^ m =
      ((u t (xi * a t) / a t ^ m - K * xi ^ m) + (K - w) * xi ^ m) / w := by field_simp; ring
  rw [e1, e2, abs_div, abs_of_pos hw0, div_le_iff₀ hw0]
  refine (abs_add_le _ _).trans ?_
  have hx : |(K - w) * xi ^ m| ≤ 2 * d * 2 ^ m := by
    rw [abs_mul, abs_pow, abs_sub_comm]
    exact mul_le_mul hwK (pow_le_pow_left₀ (abs_nonneg _) hxi2 _) (by positivity) (by positivity)
  have hx2 : 2 * d * 2 ^ m ≤ e * K / 4 := by
    rw [le_div_iff₀ (by positivity)] at d3; linarith
  have : e * (K / 2) ≤ e * w := mul_le_mul_of_nonneg_left hwpos he.le
  linarith

lemma scale {n : ℕ} {T K : ℝ} {a : ℝ → ℝ} (hn : 3 ≤ n) (hK : 0 < K)
    (h : Tendsto (fun t => a t / (n * Real.pi / (2 * K) * (T - t)) ^ (1 / (n : ℝ))) (𝓝[<] T) (𝓝 1)) :
    Tendsto (fun t => (T - t) / a t ^ 2) (𝓝[<] T) (𝓝 0) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set c : ℝ := n * Real.pi / (2 * K) with hc
  have hc0 : 0 < c := by have := Real.pi_pos; positivity
  have hex : 0 < 1 - 2 * (1 / (n : ℝ)) := by
    have : 1 / (n : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hn'
    linarith
  have h1 : Tendsto (fun t => c * (T - t)) (𝓝[<] T) (𝓝 0) := by
    have hcont : Continuous fun t : ℝ => c * (T - t) := by fun_prop
    have := (hcont.tendsto T).mono_left (nhdsWithin_le_nhds (s := Set.Iio T))
    simpa using this
  have h2 : Tendsto (fun t => (c * (T - t)) ^ (1 - 2 * (1 / (n : ℝ)))) (𝓝[<] T) (𝓝 0) := by
    have := h1.rpow_const (p := 1 - 2 * (1 / (n : ℝ))) (Or.inr hex.le)
    rwa [Real.zero_rpow hex.ne'] at this
  have h3 := ((h.inv₀ one_ne_zero).pow 2).mul (h2.const_mul c⁻¹)
  simp only [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [before T] with t ht
  have hy : 0 < c * (T - t) := mul_pos hc0 (sub_pos.2 ht)
  have e : (c * (T - t)) ^ (1 - 2 * (1 / (n : ℝ))) =
      c * (T - t) / ((c * (T - t)) ^ (1 / (n : ℝ))) ^ 2 := by
    rw [Real.rpow_sub hy, Real.rpow_one, mul_comm (2 : ℝ), Real.rpow_mul hy.le]
    norm_num
  rw [e, inv_div, div_pow]
  have hp : 0 < (c * (T - t)) ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hy _
  field_simp

end LoopU

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_09876_c2.main := by
  intro n T K a b u hn hK ha
  refine ⟨fun h1 h2 h3 => ⟨fun e he => LoopU.unif hK ha h1 h2 h3 he, fun xi hxi => ?_⟩,
    fun h => LoopU.scale hn hK h⟩
  rw [Metric.tendsto_nhds]
  intro e he
  have hx : |xi| < 1 := abs_lt.2 hxi
  filter_upwards [LoopU.before T, LoopU.unif hK ha h1 h2 h3 (half_pos he),
    h2.eventually_const_lt hx] with t ht c1 c2
  rw [lt_div_iff₀ (ha t ht)] at c2
  rw [Real.dist_eq]
  exact (c1 xi c2.le).trans_lt (half_lt_self he)
