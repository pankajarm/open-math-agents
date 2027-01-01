import OMAStatements.S_arxiv_2008_11470_c2
import Mathlib

namespace W27Ker
open OMA.S_arxiv_2008_11470_c2
open Filter Topology

private lemma geo {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    HasSum (fun m : ℤ => if m = 0 then 0 else q ^ (m.natAbs - 1)) (2 / (1 - q)) := by
  have g := hasSum_geometric_of_lt_one h0 h1
  have h2 : HasSum (fun n : ℕ => if (n : ℤ) = 0 then 0 else q ^ ((n : ℤ).natAbs - 1)) (1 - q)⁻¹ := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, Nat.cast_zero, if_pos rfl, sub_zero]
    have e : (fun n : ℕ => if ((n + 1 : ℕ) : ℤ) = 0 then 0 else q ^ (((n + 1 : ℕ) : ℤ).natAbs - 1)) = fun n => q ^ n := by
      funext n
      rw [if_neg (by omega), show (((n + 1 : ℕ) : ℤ)).natAbs - 1 = n by omega]
    rw [e]; exact g
  have h3 : HasSum (fun n : ℕ => if (-((n : ℤ) + 1)) = 0 then 0 else q ^ ((-((n : ℤ) + 1)).natAbs - 1)) (1 - q)⁻¹ := by
    have e : (fun n : ℕ => if (-((n : ℤ) + 1)) = 0 then 0 else q ^ ((-((n : ℤ) + 1)).natAbs - 1)) = fun n => q ^ n := by
      funext n
      rw [if_neg (by omega), show (-((n : ℤ) + 1)).natAbs - 1 = n by omega]
    rw [e]; exact g
  have := HasSum.of_nat_of_neg_add_one (f := fun m : ℤ => if m = 0 then 0 else q ^ (m.natAbs - 1)) h2 h3
  convert this using 1
  rw [div_eq_mul_inv, two_mul]

private lemma term_le {a : ℝ} (ha : 0 < a) (ν x y : ℝ) {m : ℤ} (hm : m ≠ 0) :
    ‖term a ν x y m‖ ≤ 1 / (2 * Real.pi * a) * Real.exp (-2 * Real.pi ^ 2 * a) ^ (m.natAbs - 1) := by
  have hπ := Real.pi_pos
  have h1 : 1 ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  rw [term, norm_div, Complex.norm_exp, div_eq_mul_inv, mul_comm, one_div]
  gcongr
  · have := Complex.abs_re_le_norm (2 * Real.pi * m * a + Complex.I * (x - y))
    have e : (2 * (Real.pi : ℂ) * m * a + Complex.I * (x - y)).re = 2 * Real.pi * m * a := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [e, show 2 * Real.pi * (m : ℝ) * a = (2 * Real.pi * a) * m by ring, abs_mul, abs_of_pos (by positivity)] at this
    exact (le_mul_of_one_le_right (by positivity) h1).trans this
  · rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have e : (-2 * (Real.pi : ℂ) ^ 2 * a * m * (m - 1) + Complex.I * Real.pi * ((ν - y) + (2 * m - 1) * (ν - x))).re
        = -2 * Real.pi ^ 2 * a * ((m * (m - 1) : ℤ) : ℝ) := by
      have : (-2 * (Real.pi : ℂ) ^ 2 * a * m * (m - 1) + Complex.I * Real.pi * ((ν - y) + (2 * m - 1) * (ν - x)))
        = ((-2 * Real.pi ^ 2 * a * ((m * (m - 1) : ℤ) : ℝ) : ℝ) : ℂ)
          + ((Real.pi * ((ν - y) + (2 * m - 1) * (ν - x)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
    rw [e]
    have h2 : ((m.natAbs - 1 : ℕ) : ℤ) ≤ m * (m - 1) := by
      rcases lt_or_gt_of_ne hm with h | h
      · have : ((m.natAbs - 1 : ℕ) : ℤ) = -m - 1 := by omega
        rw [this]; nlinarith
      · have : ((m.natAbs - 1 : ℕ) : ℤ) = m - 1 := by omega
        rw [this]; nlinarith
    have h3 : ((m.natAbs - 1 : ℕ) : ℝ) ≤ ((m * (m - 1) : ℤ) : ℝ) := by exact_mod_cast h2
    nlinarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * Real.pi ^ 2 * a by positivity)]

private lemma q_lt {a : ℝ} (ha : 0 < a) : Real.exp (-2 * Real.pi ^ 2 * a) < 1 := by
  rw [Real.exp_lt_one_iff]
  have : 0 < Real.pi ^ 2 * a := by positivity
  linarith

private lemma bd {a : ℝ} (ha : 0 < a) (ν x y : ℝ) (m : ℤ) : ‖(if m = 0 then 0 else term a ν x y m : ℂ)‖ ≤
    1 / (2 * Real.pi * a) * (if m = 0 then 0 else Real.exp (-2 * Real.pi ^ 2 * a) ^ (m.natAbs - 1)) := by
  by_cases h : m = 0
  · simp [h]
  · simpa [h] using term_le ha ν x y h

private lemma summ {a : ℝ} (ha : 0 < a) (ν x y : ℝ) :
    Summable (fun m : ℤ => (if m = 0 then 0 else term a ν x y m : ℂ)) :=
  Summable.of_norm_bounded ((geo (Real.exp_pos _).le (q_lt ha)).summable.mul_left _) (bd ha ν x y)

private lemma summ' {a : ℝ} (ha : 0 < a) (ν x y : ℝ) : Summable (term a ν x y) := by
  refine (summ ha ν x y).congr_cofinite ?_
  filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with m hm
  have : m ≠ 0 := hm
  simp [this]

private lemma dist_sine {a : ℝ} (ha : 0 < a) (ν x y : ℝ) : |kernel a ν x y - Real.sinc (Real.pi * (x - y))| ≤
    1 / (Real.pi ^ 2 * a * (1 - Real.exp (-2 * Real.pi ^ 2 * a))) := by
  have hq := q_lt ha
  have hπ := Real.pi_pos
  have h1 := tsum_of_norm_bounded ((geo (Real.exp_pos _).le hq).mul_left (1 / (2 * Real.pi * a))) (bd ha ν x y)
  have h2 := (Complex.abs_re_le_norm _).trans h1
  rw [kernel, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  have : 1 - Real.exp (-2 * Real.pi ^ 2 * a) ≠ 0 := by linarith
  field_simp

private lemma lim (ν x y : ℝ) : Tendsto (fun b => kernel b ν x y) atTop (𝓝 (Real.sinc (Real.pi * (x - y)))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hπ := Real.pi_pos
  have hc : 0 < 1 - Real.exp (-2 * Real.pi ^ 2 * 1) := sub_pos.2 (q_lt one_pos)
  have h0 : Tendsto (fun b : ℝ => 1 / (Real.pi ^ 2 * (1 - Real.exp (-2 * Real.pi ^ 2 * 1))) * b⁻¹) atTop (𝓝 0) := by
    generalize 1 / (Real.pi ^ 2 * (1 - Real.exp (-2 * Real.pi ^ 2 * 1))) = c
    simpa using tendsto_inv_atTop_zero.const_mul c
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
  have hb0 : 0 < b := by linarith
  refine (dist_sine hb0 ν x y).trans ?_
  rw [← one_div, ← one_div_mul_one_div_rev, ← one_div_mul_one_div_rev, ← one_div_mul_one_div_rev]
  have h3 : Real.exp (-2 * Real.pi ^ 2 * b) ≤ Real.exp (-2 * Real.pi ^ 2 * 1) := by
    apply Real.exp_le_exp.2; nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg Real.pi)]
  calc _ ≤ 1 / (1 - Real.exp (-2 * Real.pi ^ 2 * 1)) * (1 / b * (1 / Real.pi ^ 2)) := by gcongr
    _ = _ := by ring

private lemma zero_term (a ν x y : ℝ) (h : x ≠ y) :
    1 / Real.pi * (term a ν x y 0).re = Real.sinc (Real.pi * (x - y)) := by
  have hπ := Real.pi_pos.ne'
  have hxy : x - y ≠ 0 := sub_ne_zero.2 h
  have hxy' : (x : ℂ) - y ≠ 0 := by exact_mod_cast hxy
  rw [Real.sinc_of_ne_zero (mul_ne_zero hπ hxy)]
  have e : term a ν x y 0 = ((Real.sin (Real.pi * (x - y)) / (x - y) : ℝ) : ℂ)
      + ((-(Real.cos (Real.pi * (x - y)) / (x - y)) : ℝ) : ℂ) * Complex.I := by
    have e1 : (-2 * (Real.pi : ℂ) ^ 2 * a * (0 : ℤ) * ((0 : ℤ) - 1) + Complex.I * Real.pi * ((ν - y)
        + (2 * (0 : ℤ) - 1) * (ν - x))) = ((Real.pi * (x - y) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have e2 : (2 * (Real.pi : ℂ) * (0 : ℤ) * a + Complex.I * (x - y)) = Complex.I * (x - y) := by push_cast; ring
    rw [term, e1, e2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, div_eq_iff
      (mul_ne_zero Complex.I_ne_zero hxy')]
    push_cast
    field_simp
    linear_combination (Complex.cos (Real.pi * (x - y))) * Complex.I_sq
  rw [e, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  field_simp

private lemma shift (a ν x y : ℝ) (m : ℤ) : term a ν (x + 1) (y + 1) m = term a ν x y m := by
  have e : (-2 * (Real.pi : ℂ) ^ 2 * a * m * (m - 1) + Complex.I * Real.pi * ((ν - (y + 1)) + (2 * m - 1) * (ν - (x + 1))))
      = (-2 * (Real.pi : ℂ) ^ 2 * a * m * (m - 1) + Complex.I * Real.pi * ((ν - y) + (2 * m - 1) * (ν - x)))
        - m * (2 * Real.pi * Complex.I) := by ring
  simp only [term]
  push_cast
  rw [e, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one, add_sub_add_right_eq_sub]

end W27Ker

open W27Ker OMA.S_arxiv_2008_11470_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2008_11470_c2.main := by
  intro a ν ha
  refine ⟨fun x y => ⟨summ' ha ν x y, fun h => ?_⟩, fun x y => ?_, dist_sine ha ν, fun n x => ?_⟩
  · rw [(summ' ha ν x y).tsum_eq_add_tsum_ite 0, Complex.add_re, mul_add, zero_term a ν x y h, kernel]
  · simp only [kernel, shift, add_sub_add_right_eq_sub]
  · have hc : Continuous fun A : Matrix (Fin n) (Fin n) ℝ => A.det := continuous_id.matrix_det
    refine (hc.tendsto _).comp ?_
    exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => lim ν (x i) (x j)
