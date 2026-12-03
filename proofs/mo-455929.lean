import OMAStatements.S_mo_455929
import Mathlib

namespace W242

noncomputable def cc (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma cc_pos (n : ℕ) : 0 < cc n := by unfold cc; positivity

noncomputable def bb (n : ℕ) (y : ℝ) : ℝ :=
  Real.sqrt (cc n ^ 2 + 4 * |y|) - (if Even n then 0 else cc n)

noncomputable def YY (n : ℕ) (t : ℝ) : ℝ := if Even n then t ^ 2 + cc n * t else 0

lemma sqrt_lip (c : ℝ) (hc : 0 < c) (x y : ℝ) :
    |Real.sqrt (c ^ 2 + 4 * |x|) - Real.sqrt (c ^ 2 + 4 * |y|)| ≤ (4 / c) * |x - y| := by
  have ha : c ≤ Real.sqrt (c ^ 2 + 4 * |x|) := by
    rw [Real.le_sqrt' hc]; nlinarith [abs_nonneg x, abs_nonneg y]
  have hb : c ≤ Real.sqrt (c ^ 2 + 4 * |y|) := by
    rw [Real.le_sqrt' hc]; nlinarith [abs_nonneg x, abs_nonneg y]
  set a := Real.sqrt (c ^ 2 + 4 * |x|)
  set b := Real.sqrt (c ^ 2 + 4 * |y|)
  have hsq : a ^ 2 - b ^ 2 = 4 * (|x| - |y|) := by
    simp only [a, b]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
  have h1 : |a - b| * (a + b) = 4 * |(|x| - |y|)| := by
    rw [← abs_of_pos (show 0 < a + b by linarith), ← abs_mul]
    rw [show (a - b) * (a + b) = a ^ 2 - b ^ 2 by ring, hsq, abs_mul]; norm_num
  have h2 : |(|x| - |y|)| ≤ |x - y| := abs_abs_sub_abs_le_abs_sub x y
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  have : |a - b| * c ≤ |a - b| * (a + b) / 2 := by
    have := abs_nonneg (a - b); nlinarith
  nlinarith [abs_nonneg (x - y)]

lemma sqrt_close (c : ℝ) (hc : 0 ≤ c) (y : ℝ) :
    |Real.sqrt (c ^ 2 + 4 * |y|) - Real.sqrt (4 * |y|)| ≤ c := by
  have h1 : Real.sqrt (4 * |y|) ≤ Real.sqrt (c ^ 2 + 4 * |y|) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have h2 : Real.sqrt (c ^ 2 + 4 * |y|) ≤ c + Real.sqrt (4 * |y|) := by
    rw [Real.sqrt_le_left]
    · have := Real.sq_sqrt (show (0:ℝ) ≤ 4 * |y| by positivity)
      have := Real.sqrt_nonneg (4 * |y|)
      nlinarith
    · positivity
  rw [abs_le]; constructor <;> linarith

end W242

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_455929.main := by
  refine ⟨fun y => Real.sqrt (4 * |y|), W242.bb, W242.YY, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨⟨4 / W242.cc n, by have := W242.cc_pos n; positivity⟩, ?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, W242.bb]
    have := W242.sqrt_lip (W242.cc n) (W242.cc_pos n) x y
    convert this using 2
    all_goals first | rfl | ring
  · intro K _
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    filter_upwards [eventually_ge_atTop N] with n hn y _
    rw [Real.dist_eq]
    have hc := W242.cc_pos n
    have hsmall : W242.cc n < ε / 2 := by
      unfold W242.cc
      rw [div_lt_iff₀ (by positivity)]
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      rw [div_lt_iff₀ hε] at hN
      nlinarith
    have := W242.sqrt_close (W242.cc n) hc.le y
    unfold W242.bb
    split_ifs
    · rw [abs_sub_comm]; simp only [sub_zero]; linarith
    · rw [abs_sub_comm]
      have : |Real.sqrt (W242.cc n ^ 2 + 4 * |y|) - W242.cc n - Real.sqrt (4 * |y|)| ≤
          |Real.sqrt (W242.cc n ^ 2 + 4 * |y|) - Real.sqrt (4 * |y|)| + |W242.cc n| := by
        rw [show Real.sqrt (W242.cc n ^ 2 + 4 * |y|) - W242.cc n - Real.sqrt (4 * |y|) =
          (Real.sqrt (W242.cc n ^ 2 + 4 * |y|) - Real.sqrt (4 * |y|)) + (- W242.cc n) by ring]
        exact (abs_add_le _ _).trans (by rw [abs_neg])
      rw [abs_of_pos hc] at this
      linarith
  · intro n
    refine ⟨by simp [W242.YY], ?_⟩
    intro t ht
    have hc := W242.cc_pos n
    unfold W242.YY W242.bb
    split_ifs with he
    · have hd : HasDerivAt (fun t : ℝ => t ^ 2 + W242.cc n * t) (2 * t + W242.cc n) t := by
        refine HasDerivAt.congr_deriv ((hasDerivAt_pow 2 t).add ((hasDerivAt_id' t).const_mul _)) ?_
        norm_num
      refine hd.hasDerivWithinAt.congr_deriv ?_
      have h0 : 0 ≤ t ^ 2 + W242.cc n * t := by nlinarith [ht.1]
      rw [abs_of_nonneg h0, show W242.cc n ^ 2 + 4 * (t ^ 2 + W242.cc n * t) =
        (2 * t + W242.cc n) ^ 2 by ring, Real.sqrt_sq (by linarith [ht.1])]
      ring
    · simp only [abs_zero, mul_zero, add_zero, Real.sqrt_sq hc.le, sub_self]
      exact hasDerivWithinAt_const _ _ _
  · rintro ⟨y, hy⟩
    have he : Tendsto (fun n : ℕ => W242.YY (2 * n) 1) atTop (𝓝 y) :=
      hy.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
    have ho : Tendsto (fun n : ℕ => W242.YY (2 * n + 1) 1) atTop (𝓝 y) :=
      hy.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
    have ho' : y = 0 := by
      have : (fun n : ℕ => W242.YY (2 * n + 1) 1) = fun _ => 0 := by
        funext n; simp [W242.YY]
      rw [this] at ho
      exact tendsto_nhds_unique ho tendsto_const_nhds
    have he' : ∀ n : ℕ, 1 ≤ W242.YY (2 * n) 1 := by
      intro n; have := W242.cc_pos (2 * n); simp [W242.YY]; linarith
    have := ge_of_tendsto' he he'
    linarith
