import OMAStatements.S_arxiv_2211_00570_c2
import Mathlib

namespace KnotStateProof
open Filter Topology OMA.S_arxiv_2211_00570_c2

lemma qPow_norm (r : ℕ) (x : ℝ) : ‖qPow r x‖ = 1 := by
  unfold qPow; exact Complex.norm_exp_ofReal_mul_I _

lemma qPow_sub (r n : ℕ) : ‖qPow r (n / 2) - qPow r (-(n / 2))‖ =
    2 * |Real.sin (2 * Real.pi * n / (2 * r + 1))| := by
  have h : qPow r (n / 2) - qPow r (-(n / 2)) =
      ((2 * Real.sin (2 * Real.pi * n / (2 * r + 1)) : ℝ) : ℂ) * Complex.I := by
    have e : 2 * Real.pi / ((r : ℝ) + 1 / 2) * (n / 2) = 2 * Real.pi * n / (2 * r + 1) := by field_simp
    unfold qPow
    rw [mul_neg, e, Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]; ring
  rw [h, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]

lemma eta_mul (r n : ℕ) (hr : 2 ≤ r) : eta r * quantumInt r n =
    2 * Real.sin (2 * Real.pi * n / (2 * r + 1)) / Real.sqrt (2 * r + 1) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have : 0 < Real.sin (2 * Real.pi / (2 * r + 1)) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  unfold eta quantumInt; field_simp

lemma term_le (a b r n : ℕ) (hr : 2 ≤ r) :
    (eta r * quantumInt r n) ^ 2 * ‖torusJones a b r n‖ ^ 2 ≤ 4 * (n : ℝ) ^ 2 / (2 * r + 1) := by
  rw [eta_mul r n hr]
  set S := Real.sin (2 * Real.pi * n / (2 * r + 1)) with hS
  by_cases h0 : S = 0
  · rw [h0]; simp; positivity
  have hsum : ‖∑ j ∈ Finset.range n,
      (qPow r (a * b * (j - ((n : ℝ) - 1) / 2) ^ 2 - (a + b) * (j - ((n : ℝ) - 1) / 2) + 1 / 2) -
        qPow r (a * b * (j - ((n : ℝ) - 1) / 2) ^ 2 - ((a : ℝ) - b) * (j - ((n : ℝ) - 1) / 2) - 1 / 2))‖
      ≤ 2 * n := by
    refine (norm_sum_le_of_le _ (fun j _ => (norm_sub_le _ _).trans_eq ?_)).trans_eq
      (show ∑ _j ∈ Finset.range n, (2 : ℝ) = _ by simp [mul_comm])
    rw [qPow_norm, qPow_norm]; norm_num
  have hJ : ‖torusJones a b r n‖ ≤ n / |S| := by
    unfold torusJones
    rw [norm_mul, norm_div, qPow_norm, qPow_sub, ← hS]
    have : 0 < |S| := abs_pos.2 h0
    calc 1 / (2 * |S|) * _ ≤ 1 / (2 * |S|) * (2 * n) := by gcongr
      _ = _ := by field_simp
  have hsq : Real.sqrt (2 * r + 1) ^ 2 = 2 * (r : ℝ) + 1 := Real.sq_sqrt (by positivity)
  calc (2 * S / Real.sqrt (2 * r + 1)) ^ 2 * ‖torusJones a b r n‖ ^ 2
      ≤ (2 * S / Real.sqrt (2 * r + 1)) ^ 2 * (n / |S|) ^ 2 := by gcongr
    _ = _ := by rw [div_pow, div_pow, hsq, sq_abs]; field_simp; ring

lemma jones_one (a b r : ℕ) (hr : 2 ≤ r) : torusJones a b r 1 = 1 := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hne : qPow r (1 / 2) - qPow r (-(1 / 2)) ≠ 0 := by
    have h := qPow_sub r 1
    have : 0 < Real.sin (2 * Real.pi / (2 * r + 1)) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
    intro h0
    simp only [Nat.cast_one, mul_one] at h
    rw [h0, norm_zero, abs_of_pos this] at h; linarith
  have h1 : qPow r 0 = 1 := by simp [qPow]
  unfold torusJones
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_one, Nat.cast_zero]
  norm_num
  norm_num at hne
  rw [h1]; field_simp

lemma upper (a b r : ℕ) (hr : 2 ≤ r) : stateNorm r (torusJones a b r) ≤ 2 * r := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc _ ≤ ∑ n ∈ Finset.Icc 1 r, 4 * (r : ℝ) ^ 2 / (2 * r + 1) := by
        refine Finset.sum_le_sum fun n hn => (term_le a b r n hr).trans ?_
        have : (n : ℝ) ≤ r := by exact_mod_cast (Finset.mem_Icc.1 hn).2
        gcongr
    _ = r * (4 * (r : ℝ) ^ 2 / (2 * r + 1)) := by simp
    _ ≤ _ := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith [pow_pos (show (0 : ℝ) < r by linarith) 2,
          pow_pos (show (0 : ℝ) < r by linarith) 3]

lemma lower (a b r : ℕ) (hr : 2 ≤ r) : 8 / (2 * r + 1 : ℝ) ^ 2 ≤ stateNorm r (torusJones a b r) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hN : (1 : ℝ) ≤ 2 * r + 1 := by linarith
  have hsq : Real.sqrt (2 * r + 1) ^ 2 = 2 * (r : ℝ) + 1 := Real.sq_sqrt (by positivity)
  refine Real.le_sqrt_of_sq_le ?_
  have h1 := Finset.single_le_sum (f := fun n => (eta r * quantumInt r n) ^ 2 * ‖torusJones a b r n‖ ^ 2)
    (s := Finset.Icc 1 r) (fun n _ => by positivity) (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩ : 1 ∈ Finset.Icc 1 r)
  refine le_trans ?_ h1
  rw [jones_one a b r hr, eta_mul r 1 hr, norm_one, one_pow, mul_one, Nat.cast_one, mul_one, div_pow _ (Real.sqrt _), hsq]
  have hs : 4 / (2 * r + 1 : ℝ) ≤ Real.sin (2 * Real.pi / (2 * r + 1)) := by
    have := Real.mul_le_sin (x := 2 * Real.pi / (2 * r + 1)) (by positivity)
      (by rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos])
    refine le_trans (le_of_eq ?_) this
    have := Real.pi_pos
    field_simp; norm_num
  calc (8 / (2 * r + 1 : ℝ) ^ 2) ^ 2 = (2 * (4 / (2 * r + 1 : ℝ))) ^ 2 / (2 * r + 1 : ℝ) ^ 2 := by
        field_simp; norm_num
    _ ≤ (2 * (4 / (2 * r + 1 : ℝ))) ^ 2 / (2 * r + 1 : ℝ) := by
        gcongr; nlinarith
    _ ≤ _ := by gcongr

end KnotStateProof

open KnotStateProof Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2211_00570_c2.main := by
  intro a b _ _ _
  refine ⟨fun r hr => ⟨lower a b r hr, upper a b r hr⟩, ?_⟩
  have hlog : Tendsto (fun r : ℕ => Real.log r / (r : ℝ)) atTop (𝓝 0) := by
    have := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    exact this
  have hinv : Tendsto (fun r : ℕ => 1 / (r : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hb : Tendsto (fun r : ℕ => 2 * Real.pi * (2 * (Real.log 3 * (1 / (r : ℝ)) + Real.log r / (r : ℝ)))) atTop (𝓝 0) := by
    have := (((hinv.const_mul (Real.log 3)).add hlog).const_mul 2).const_mul (2 * Real.pi)
    simpa using this
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_ge_atTop 2] with r hr
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have h1 := lower a b r hr
  have h2 := upper a b r hr
  have hp : 0 < 8 / (2 * r + 1 : ℝ) ^ 2 := by positivity
  have l1 := Real.log_le_log hp h1
  have l2 := Real.log_le_log (hp.trans_le h1) h2
  have hlr : Real.log (3 * r) = Real.log 3 + Real.log r := Real.log_mul (by norm_num) hr0.ne'
  have l3 : -(2 * Real.log (3 * r)) ≤ Real.log (8 / (2 * r + 1 : ℝ) ^ 2) := by
    have : Real.log (((3 * r : ℝ) ^ 2)⁻¹) ≤ Real.log (8 / (2 * r + 1 : ℝ) ^ 2) := by
      apply Real.log_le_log (by positivity)
      rw [← one_div]
      apply div_le_div₀ (by norm_num) (by norm_num) (by positivity)
      gcongr; linarith
    rwa [Real.log_inv, Real.log_pow] at this
  have l4 : Real.log (2 * r : ℝ) ≤ 2 * Real.log (3 * r) := by
    have h3 : Real.log (2 * r : ℝ) ≤ Real.log (3 * r) := Real.log_le_log (by positivity) (by linarith)
    have h4 : 0 ≤ Real.log (3 * r : ℝ) := Real.log_nonneg (by linarith)
    linarith
  rw [hlr] at l3 l4
  have habs := abs_le.2 ⟨l3.trans l1, l2.trans l4⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < 2 * Real.pi / (r : ℝ) by positivity)]
  calc _ ≤ 2 * Real.pi / (r : ℝ) * (2 * (Real.log 3 + Real.log r)) := by gcongr
    _ = _ := by ring
