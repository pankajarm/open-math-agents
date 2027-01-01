import OMAStatements.S_arxiv_2610_37520_c2
import Mathlib

namespace HeatFisher

open OMA.S_arxiv_2610_37520_c2 Real Set

def a (z : ℝ) : ℝ := 2 * z ^ 4 + 2 * z ^ 3 + 2 * z ^ 2 + 4 * z + 1
def b (z : ℝ) : ℝ := 2 * z ^ 3 - 4 * z ^ 2 + 2 * z + 1

lemma b_pos {z : ℝ} (hz : 0 ≤ z) : 0 < b z := by
  have : b z = 2 * z * (z - 1) ^ 2 + 1 := by unfold b; ring
  rw [this]; positivity

lemma p_ge {z : ℝ} (hz : 0 ≤ z) : 2 ≤ p z := by
  have : p z = z * ((z - 1 / 2) ^ 2 + 7 / 4) + 2 := by unfold p; ring
  rw [this]
  have : 0 ≤ z * ((z - 1 / 2) ^ 2 + 7 / 4) := by positivity
  linarith

lemma hasDeriv_p (z : ℝ) : HasDerivAt p (3 * z ^ 2 - 2 * z + 2) z := by
  unfold p
  have := ((((hasDerivAt_id z).pow 3).sub ((hasDerivAt_id z).pow 2)).add ((hasDerivAt_id z).const_mul 2)).add_const 2
  refine this.congr_deriv ?_
  simp

/-- the continuous version of `sinh s / s` -/
noncomputable def g : ℝ → ℝ := dslope sinh 0

lemma g_cont : Continuous g := by
  rw [← continuousOn_univ]
  exact (continuousOn_dslope (by simp)).2 ⟨continuous_sinh.continuousOn, differentiable_sinh 0⟩

lemma g_eq {s : ℝ} (hs : s ≠ 0) : g s = sinh s / s := by
  unfold g; rw [dslope_of_ne _ hs, slope_def_field]; simp

lemma Shi_eq (z : ℝ) : Shi z = ∫ s in (0 : ℝ)..z, g s := by
  unfold Shi
  refine intervalIntegral.integral_congr_ae ?_
  have : ∀ᵐ s : ℝ ∂MeasureTheory.volume, s ≠ 0 := by
    simp [MeasureTheory.ae_iff]
  filter_upwards [this] with s hs _
  exact (g_eq hs).symm

lemma Shi_deriv {z : ℝ} (hz : 0 < z) : HasDerivAt Shi (sinh z / z) z := by
  have h : Shi = fun z => ∫ s in (0 : ℝ)..z, g s := funext Shi_eq
  rw [h, ← g_eq hz.ne']
  exact intervalIntegral.integral_hasDerivAt_right (g_cont.intervalIntegrable _ _)
    g_cont.stronglyMeasurable.stronglyMeasurableAtFilter g_cont.continuousAt

lemma Shi_cont : Continuous Shi := by
  have h : Shi = fun z => ∫ s in (0 : ℝ)..z, g s := funext Shi_eq
  rw [h]
  exact intervalIntegral.continuous_primitive (fun _ _ => g_cont.intervalIntegrable _ _) 0

/-- `Ω = e^z Υ / p` -/
noncomputable def Om (z : ℝ) : ℝ :=
  (exp z * (z ^ 2 + 3) + exp (-z) * ((z - 3) * (z + 1))) / (2 * p z) - Shi z

lemma Ups_eq {z : ℝ} (hz : 0 ≤ z) : Upsilon z = exp (-z) * p z * Om z := by
  have hp : p z ≠ 0 := by have := p_ge hz; positivity
  have h1 : exp (-z) * exp z = 1 := by rw [← exp_add]; simp
  have h2 : exp (-2 * z) = exp (-z) * exp (-z) := by rw [← exp_add]; congr 1; ring
  unfold Upsilon Om
  rw [h2]
  field_simp
  linear_combination (-(z ^ 2 + 3)) * h1

noncomputable def V (z : ℝ) : ℝ := a z - exp (2 * z) * b z

lemma Om_deriv {z : ℝ} (hz : 0 < z) :
    HasDerivAt Om (2 * exp (-z) * V z / (z * p z ^ 2)) z := by
  have hp : p z ≠ 0 := by have := p_ge hz.le; positivity
  have hz' := hz.ne'
  have e1 : HasDerivAt (fun z : ℝ => exp (-z)) (-exp (-z)) z := by
    simpa using (hasDerivAt_neg z).exp
  have h1 : HasDerivAt (fun z : ℝ => z ^ 2 + 3) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).add_const 3
  have h2 : HasDerivAt (fun z : ℝ => (z - 3) * (z + 1)) (1 * (z + 1) + (z - 3) * 1) z :=
    ((hasDerivAt_id z).sub_const 3).mul ((hasDerivAt_id z).add_const 1)
  have h := ((((hasDerivAt_exp z).mul h1).add (e1.mul h2)).div ((hasDeriv_p z).const_mul 2)
    (by positivity)).sub (Shi_deriv hz)
  have E1 : exp (-z) * exp z = 1 := by rw [← exp_add]; simp
  have E2 : exp (2 * z) = exp z * exp z := by rw [← exp_add]; congr 1; ring
  refine h.congr_deriv ?_
  symm
  unfold V a b
  rw [E2, sinh_eq]
  have E3 : 2 * exp (-z) * (2 * z ^ 4 + 2 * z ^ 3 + 2 * z ^ 2 + 4 * z + 1 -
      exp z * exp z * (2 * z ^ 3 - 4 * z ^ 2 + 2 * z + 1)) =
      2 * exp (-z) * (2 * z ^ 4 + 2 * z ^ 3 + 2 * z ^ 2 + 4 * z + 1) -
      2 * exp z * (2 * z ^ 3 - 4 * z ^ 2 + 2 * z + 1) := by
    linear_combination (-2 * exp z * (2 * z ^ 3 - 4 * z ^ 2 + 2 * z + 1)) * E1
  rw [E3]
  simp only [Pi.add_apply, Pi.mul_apply]
  field_simp
  unfold p
  ring

lemma Om_cont : ContinuousOn Om (Ici 0) := by
  unfold Om
  refine ContinuousOn.sub (ContinuousOn.div (by fun_prop) ?_ ?_) Shi_cont.continuousOn
  · unfold p; fun_prop
  · intro x hx; have := p_ge hx; positivity

lemma Om_zero : Om 0 = 0 := by
  unfold Om Shi p; norm_num

/-- `W = e^(-2z) a / b`; `V > 0` iff `W > 1`. -/
noncomputable def W (z : ℝ) : ℝ := exp (-2 * z) * a z / b z

lemma W_deriv {z : ℝ} (hz : 0 ≤ z) :
    HasDerivAt W (exp (-2 * z) * (4 * z ^ 2 * (1 - z) * (2 * z + 1) * p z) / b z ^ 2) z := by
  have hb := (b_pos hz).ne'
  have e1 : HasDerivAt (fun z : ℝ => exp (-2 * z)) (exp (-2 * z) * (-2)) z := by
    simpa using ((hasDerivAt_id z).const_mul (-2)).exp
  have ha : HasDerivAt a (8 * z ^ 3 + 6 * z ^ 2 + 4 * z + 4) z := by
    unfold a
    refine HasDerivAt.congr_deriv (((((((hasDerivAt_id z).pow 4).const_mul 2).add (((hasDerivAt_id z).pow 3).const_mul 2)).add
      (((hasDerivAt_id z).pow 2).const_mul 2)).add ((hasDerivAt_id z).const_mul 4)).add_const 1) ?_
    simp; ring
  have hb' : HasDerivAt b (6 * z ^ 2 - 8 * z + 2) z := by
    unfold b
    refine HasDerivAt.congr_deriv (((((((hasDerivAt_id z).pow 3).const_mul 2).sub
      (((hasDerivAt_id z).pow 2).const_mul 4)).add ((hasDerivAt_id z).const_mul 2)).add_const 1)) ?_
    simp; ring
  refine ((e1.mul ha).div hb' hb).congr_deriv ?_
  simp only [Pi.mul_apply]
  congr 1
  unfold a b p
  ring

lemma W_cont : ContinuousOn W (Ici 0) := fun _ hx => (W_deriv hx).continuousAt.continuousWithinAt

lemma W_mono : StrictMonoOn W (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (W_cont.mono Icc_subset_Ici_self) ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(W_deriv hx.1.le).deriv]
  have := p_ge hx.1.le
  have := b_pos hx.1.le
  have := hx.1
  have : 0 < 1 - x := by linarith [hx.2]
  positivity

lemma W_anti : StrictAntiOn W (Ici 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 1) (W_cont.mono (Ici_subset_Ici.2 zero_le_one)) ?_
  intro x hx
  rw [interior_Ici] at hx
  have hx1 : 1 < x := hx
  have h0 : 0 < x := by linarith
  rw [(W_deriv h0.le).deriv]
  have := p_ge h0.le
  have := b_pos h0.le
  have h3 : 0 < x - 1 := by linarith
  have : 0 < exp (-2 * x) * (4 * x ^ 2 * (x - 1) * (2 * x + 1) * p x) / b x ^ 2 := by positivity
  have e : exp (-2 * x) * (4 * x ^ 2 * (1 - x) * (2 * x + 1) * p x) / b x ^ 2
    = -(exp (-2 * x) * (4 * x ^ 2 * (x - 1) * (2 * x + 1) * p x) / b x ^ 2) := by ring
  rw [e]; linarith

lemma V_eq {z : ℝ} (hz : 0 ≤ z) : V z = exp (2 * z) * b z * (W z - 1) := by
  have hb := (b_pos hz).ne'
  have h1 : exp (2 * z) * exp (-2 * z) = 1 := by rw [← exp_add]; simp
  have h2 : W z * b z = exp (-2 * z) * a z := by unfold W; rw [div_mul_cancel₀ _ hb]
  unfold V
  linear_combination (-(a z)) * h1 - exp (2 * z) * h2

lemma W_zero : W 0 = 1 := by unfold W a b; norm_num

lemma exp_lt : exp (27 / 10) < 16 := by
  have h : exp (27 / 10) = exp (9 / 10) ^ 3 := by rw [← exp_nat_mul]; norm_num
  have h2 := Real.exp_bound' (x := 9 / 10) (by norm_num) (by norm_num) (n := 5) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  rw [h]
  calc exp (9 / 10) ^ 3 ≤ (2.47 : ℝ) ^ 3 := by gcongr; linarith
    _ < 16 := by norm_num

lemma W_a : 1 < W (27 / 20) := by
  have hb : b (27 / 20) = 5323 / 4000 := by unfold b; norm_num
  have ha : a (27 / 20) = 1728701 / 80000 := by unfold a; norm_num
  unfold W
  rw [hb, ha]
  have h1 : exp (-2 * (27 / 20)) * exp (27 / 10) = 1 := by rw [← exp_add]; norm_num
  have h2 := exp_lt
  have h3 := exp_pos (-2 * (27 / 20) : ℝ)
  rw [lt_div_iff₀ (by norm_num)]
  nlinarith

lemma W_b : W (3 / 2) < 1 := by
  have hb : b (3 / 2) = 7 / 4 := by unfold b; norm_num
  have ha : a (3 / 2) = 227 / 8 := by unfold a; norm_num
  unfold W
  rw [hb, ha]
  have h1 : exp (-2 * (3 / 2)) * exp 3 = 1 := by rw [← exp_add]; norm_num
  have h2 : (19 : ℝ) < exp 3 := by
    have h : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
    rw [h]
    calc (19 : ℝ) < 2.7 ^ 3 := by norm_num
      _ ≤ exp 1 ^ 3 := by gcongr; linarith [exp_one_gt_d9]
  have h3 := exp_pos (-2 * (3 / 2) : ℝ)
  rw [div_lt_iff₀ (by norm_num)]
  nlinarith

/-- the turning point `z₁` -/
lemma turning : ∃ c : ℝ, 27 / 20 < c ∧ c < 3 / 2 ∧ (∀ z, 0 < z → z < c → 0 < V z) ∧ (∀ z, c < z → V z < 0) := by
  obtain ⟨c, hc, hc1⟩ := intermediate_value_Ioo' (by norm_num : (27 / 20 : ℝ) ≤ 3 / 2)
    (W_cont.mono (fun x hx => by simp only [mem_Ici]; linarith [hx.1])) ⟨W_b, W_a⟩
  refine ⟨c, hc.1, hc.2, ?_, ?_⟩
  · intro z h0 hz
    have hW : 1 < W z := by
      rcases le_or_gt z 1 with h | h
      · rw [← W_zero]; exact W_mono ⟨le_rfl, zero_le_one⟩ ⟨h0.le, h⟩ h0
      · rw [← hc1]; exact W_anti h.le (by simp only [mem_Ici]; linarith [hc.1]) hz
    rw [V_eq h0.le]
    have := b_pos h0.le
    have : 0 < W z - 1 := by linarith
    positivity
  · intro z hz
    have h0 : 0 < z := by linarith [hc.1]
    have hW : W z < 1 := by
      rw [← hc1]; exact W_anti (by simp only [mem_Ici]; linarith [hc.1]) (by simp only [mem_Ici]; linarith [hc.1]) hz
    rw [V_eq h0.le]
    have := b_pos h0.le
    have h4 : 0 < exp (2 * z) * b z := by positivity
    nlinarith

lemma sinh_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    sinh y ≤ y * (1 + y ^ 2 / 6 + y ^ 4 / 100) ∧ cosh y ≤ 1 + y ^ 2 / 2 + y ^ 4 / 20 := by
  have A := abs_le.1 (Real.exp_bound (x := y) (by rw [abs_of_nonneg h0]; exact h1) (n := 7) (by norm_num))
  have B := abs_le.1 (Real.exp_bound (x := -y) (by rw [abs_neg, abs_of_nonneg h0]; exact h1) (n := 7) (by norm_num))
  rw [abs_of_nonneg h0] at A
  rw [abs_neg, abs_of_nonneg h0] at B
  norm_num [Finset.sum_range_succ, Nat.factorial] at A B
  have h5 : 0 ≤ y ^ 5 := by positivity
  have h4 : 0 ≤ y ^ 4 := by positivity
  have h75 : y ^ 7 ≤ y ^ 5 := pow_le_pow_of_le_one h0 h1 (by norm_num)
  have h74 : y ^ 7 ≤ y ^ 4 := pow_le_pow_of_le_one h0 h1 (by norm_num)
  have h64 : y ^ 6 ≤ y ^ 4 := pow_le_pow_of_le_one h0 h1 (by norm_num)
  have e5 : (-y) ^ 5 = -y ^ 5 := by ring
  have e3 : (-y) ^ 3 = -y ^ 3 := by ring
  rw [sinh_eq, cosh_eq]
  ring_nf at A B ⊢
  constructor <;> linarith [A.1, A.2, B.1, B.2]

lemma g_le {x : ℝ} (h0 : 0 < x) (h2 : x ≤ 2) :
    g x ≤ 1 + x ^ 2 / 6 + x ^ 4 * (43 / 300) / 16 + x ^ 6 * (1 / 75) / 64 + x ^ 8 * (1 / 2000) / 256 := by
  obtain ⟨hs, hc⟩ := sinh_le (y := x / 2) (by linarith) (by linarith)
  have hx : sinh x = 2 * sinh (x / 2) * cosh (x / 2) := by rw [← sinh_two_mul]; congr 1; ring
  rw [g_eq h0.ne', div_le_iff₀ h0, hx]
  have h3 : 0 ≤ cosh (x / 2) := (cosh_pos _).le
  have := mul_le_mul hs hc h3 (by positivity)
  nlinarith

lemma g_ge {x : ℝ} (h0 : 0 < x) : 1 + x ^ 2 / 6 + x ^ 4 / 120 + x ^ 6 / 5040 ≤ g x := by
  rw [g_eq h0.ne', le_div_iff₀ h0]
  have h := (Real.hasSum_sinh x).summable.sum_le_tsum (Finset.range 4) (fun i _ => by positivity)
  rw [(Real.hasSum_sinh x).tsum_eq] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  nlinarith

lemma Shi_two : Shi 2 ≤ 2.506 := by
  rw [Shi_eq]
  calc ∫ s in (0 : ℝ)..2, g s ≤ ∫ x in (0 : ℝ)..2, (1 + x ^ 2 / 6 + x ^ 4 * (43 / 300) / 16
        + x ^ 6 * (1 / 75) / 64 + x ^ 8 * (1 / 2000) / 256) := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) (g_cont.intervalIntegrable _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
        intro x hx; exact g_le hx.1 hx.2.le
    _ = ((2:ℝ) + 2 ^ 3 / 18 + 2 ^ 5 * (43 / 300) / 80 + 2 ^ 7 * (1 / 75) / 448 + 2 ^ 9 * (1 / 2000) / 2304) := by
        have h : ∀ x ∈ uIcc (0 : ℝ) 2, HasDerivAt (fun x : ℝ => x + x ^ 3 / 18 + x ^ 5 * (43 / 300) / 80
          + x ^ 7 * (1 / 75) / 448 + x ^ 9 * (1 / 2000) / 2304) (1 + x ^ 2 / 6 + x ^ 4 * (43 / 300) / 16
        + x ^ 6 * (1 / 75) / 64 + x ^ 8 * (1 / 2000) / 256) x := by
          intro x _
          refine HasDerivAt.congr_deriv (((((hasDerivAt_id x).add ((hasDerivAt_pow 3 x).div_const 18)).add
            (((hasDerivAt_pow 5 x).mul_const (43 / 300)).div_const 80)).add
            (((hasDerivAt_pow 7 x).mul_const (1 / 75)).div_const 448)).add
            (((hasDerivAt_pow 9 x).mul_const (1 / 2000)).div_const 2304)) ?_
          norm_num <;> ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable (by fun_prop) _ _)]
        norm_num
    _ ≤ 2.506 := by norm_num

lemma Shi_five : 3.54 ≤ Shi (5 / 2) := by
  rw [Shi_eq]
  calc (3.54 : ℝ) ≤ (5 / 2 : ℝ) + (5 / 2) ^ 3 / 18 + (5 / 2) ^ 5 / 600 + (5 / 2) ^ 7 / 35280 := by norm_num
    _ = ∫ x in (0 : ℝ)..(5 / 2), (1 + x ^ 2 / 6 + x ^ 4 / 120 + x ^ 6 / 5040) := by
        have h : ∀ x ∈ uIcc (0 : ℝ) (5 / 2), HasDerivAt (fun x : ℝ => x + x ^ 3 / 18 + x ^ 5 / 600
          + x ^ 7 / 35280) (1 + x ^ 2 / 6 + x ^ 4 / 120 + x ^ 6 / 5040) x := by
          intro x _
          refine HasDerivAt.congr_deriv (((((hasDerivAt_id x).add ((hasDerivAt_pow 3 x).div_const 18)).add
            ((hasDerivAt_pow 5 x).div_const 600)).add
            ((hasDerivAt_pow 7 x).div_const 35280))) ?_
          norm_num <;> ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable (by fun_prop) _ _)]
        norm_num
    _ ≤ _ := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
          (Continuous.intervalIntegrable (by fun_prop) _ _) (g_cont.intervalIntegrable _ _) ?_
        intro x hx; exact g_ge hx.1

lemma Om_two : 0 < Om 2 := by
  have h := Shi_two
  have hp : p 2 = 10 := by unfold p; norm_num
  have h1 : (7.38 : ℝ) < exp 2 := by
    have h : exp 2 = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num
    rw [h]
    calc (7.38 : ℝ) < 2.718 ^ 2 := by norm_num
      _ ≤ exp 1 ^ 2 := by gcongr; linarith [exp_one_gt_d9]
  have h2 : exp (-2) < 0.14 := by
    have h3 : exp (-2) * exp 2 = 1 := by rw [← exp_add]; norm_num
    nlinarith [exp_pos (-2)]
  unfold Om
  rw [hp]
  norm_num at h h1 h2 ⊢
  linarith

lemma Om_five : Om (5 / 2) < 0 := by
  have h := Shi_five
  have hp : p (5 / 2) = 131 / 8 := by unfold p; norm_num
  have h1 : exp (5 / 2) < 12.3 := by
    have h : exp (5 / 2) = exp 1 ^ 2 * exp (1 / 2) := by rw [← exp_nat_mul, ← exp_add]; norm_num
    have h2 := Real.exp_bound' (x := 1 / 2) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h2
    have h3 : exp 1 ^ 2 ≤ 2.7183 ^ 2 := by gcongr; linarith [exp_one_lt_d9]
    rw [h]
    calc exp 1 ^ 2 * exp (1 / 2) ≤ 2.7183 ^ 2 * 1.65 := by gcongr; norm_num; linarith
      _ < 12.3 := by norm_num
  have h2 := exp_pos (-(5 / 2) : ℝ)
  unfold Om
  rw [hp]
  norm_num at h h1 h2 ⊢
  linarith

lemma exists_zero : ∃ c : ℝ, 2 < c ∧ c < 5 / 2 ∧ Om c = 0 ∧ (∀ z, 0 < z → z < c → 0 < Om z) ∧
    (∀ z, c < z → Om z < 0) := by
  obtain ⟨m, hm1, hm2, hpos, hneg⟩ := turning
  have inc : StrictMonoOn Om (Icc 0 m) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 m) (Om_cont.mono Icc_subset_Ici_self) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(Om_deriv hx.1).deriv]
    have := p_ge hx.1.le
    have := hpos x hx.1 hx.2
    have := hx.1
    positivity
  have dec : StrictAntiOn Om (Ici m) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici m) (Om_cont.mono (Ici_subset_Ici.2 (by linarith))) ?_
    intro x hx
    rw [interior_Ici] at hx
    have hx1 : m < x := hx
    have h0 : 0 < x := by linarith
    rw [(Om_deriv h0).deriv]
    have := p_ge h0.le
    have h3 := hneg x hx
    refine div_neg_of_neg_of_pos ?_ (by positivity)
    exact mul_neg_of_pos_of_neg (by positivity) h3
  obtain ⟨c, hc, hc1⟩ := intermediate_value_Ioo' (by norm_num : (2 : ℝ) ≤ 5 / 2)
    (Om_cont.mono (fun x hx => by simp only [mem_Ici]; linarith [hx.1])) ⟨Om_five, Om_two⟩
  refine ⟨c, hc.1, hc.2, hc1, ?_, ?_⟩
  · intro z h0 hz
    rcases le_or_gt z m with h | h
    · rw [← Om_zero]; exact inc ⟨le_rfl, by linarith⟩ ⟨h0.le, h⟩ h0
    · rw [← hc1]; exact dec h.le (by simp only [mem_Ici]; linarith [hc.1]) hz
  · intro z hz
    rw [← hc1]; exact dec (by simp only [mem_Ici]; linarith [hc.1]) (by simp only [mem_Ici]; linarith [hc.1]) hz

lemma V_le {z : ℝ} (hz : 0 ≤ z) : V z ≤ 8 / 3 * z ^ 3 * (1 + z) := by
  have h := Real.sum_le_exp_of_nonneg (x := 2 * z) (by linarith) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have h2 := mul_le_mul_of_nonneg_right h (b_pos hz).le
  have h3 : 0 ≤ 4 * z ^ 5 * (4 * z ^ 5 + 6 * z ^ 4 + 18 * z ^ 3 + 37 * z ^ 2 + 49 * z + 21) / 315 := by positivity
  unfold V
  refine le_trans (sub_le_sub_left h2 _) ?_
  unfold a b
  linarith

lemma Om_le {z : ℝ} (hz : 0 ≤ z) : Om z ≤ 4 / 9 * z ^ 3 := by
  have hm : MonotoneOn (fun z => 4 / 9 * z ^ 3 - Om z) (Ici 0) := by
    have hd : ∀ x, 0 < x → HasDerivAt (fun z => 4 / 9 * z ^ 3 - Om z)
        (4 / 9 * (3 * x ^ 2) - 2 * exp (-x) * V x / (x * p x ^ 2)) x := fun x hx => by
      refine HasDerivAt.congr_deriv (((hasDerivAt_pow 3 x).const_mul (4 / 9)).sub (Om_deriv hx)) ?_
      norm_num
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (ContinuousOn.sub (by fun_prop) Om_cont) ?_ ?_
    · intro x hx
      rw [interior_Ici] at hx
      exact (hd x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have h0 : 0 < x := hx
      rw [(hd x hx).deriv, sub_nonneg]
      have hp := p_ge h0.le
      have hp4 : 4 ≤ p x ^ 2 := by nlinarith
      rw [div_le_iff₀ (by positivity)]
      have he : exp (-x) * (1 + x) ≤ 1 := by
        have h1 : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
        have := mul_le_mul_of_nonneg_left (add_one_le_exp x) (exp_pos (-x)).le
        linarith
      calc 2 * exp (-x) * V x ≤ 2 * exp (-x) * (8 / 3 * x ^ 3 * (1 + x)) := by
            gcongr; exact V_le h0.le
        _ = 16 / 3 * x ^ 3 * (exp (-x) * (1 + x)) := by ring
        _ ≤ 16 / 3 * x ^ 3 * 1 := by gcongr
        _ = 4 / 9 * (3 * x ^ 2) * (x * 4) := by ring
        _ ≤ _ := by gcongr
  have := hm (mem_Ici.2 le_rfl) hz hz
  simp only [Om_zero] at this
  linarith

lemma beta_le {z : ℝ} (hz : 27 / 20 ≤ z) : b z ≤ 8 / 225 * (z * p z ^ 2) := by
  obtain ⟨t, rfl⟩ : ∃ t, z = 27 / 20 + t := ⟨z - 27 / 20, by ring⟩
  have ht : 0 ≤ t := by linarith
  have : 8 / 225 * ((27 / 20 + t) * p (27 / 20 + t) ^ 2) - b (27 / 20 + t) =
    (8/225 * t ^ 7 + 298/1125 * t ^ 6 + 10829/11250 * t ^ 5 + 11589/5000 * t ^ 4 + 187423/100000 * t ^ 3 + 32722447/90000000 * t ^ 2 + 2378015743/1800000000 * t ^ 1 + 147638627/4000000000 * t ^ 0 : ℝ) := by unfold b p; ring
  have h2 : 0 ≤ (8/225 * t ^ 7 + 298/1125 * t ^ 6 + 10829/11250 * t ^ 5 + 11589/5000 * t ^ 4 + 187423/100000 * t ^ 3 + 32722447/90000000 * t ^ 2 + 2378015743/1800000000 * t ^ 1 + 147638627/4000000000 * t ^ 0 : ℝ) := by positivity
  linarith

lemma Om_ge {z : ℝ} (hz : 27 / 20 ≤ z) (h0 : 0 < Om (27 / 20)) : -(16 / 225 * exp z) ≤ Om z := by
  have hm : MonotoneOn (fun z => Om z + 16 / 225 * exp z) (Ici (27 / 20)) := by
    have hd : ∀ x, 0 < x → HasDerivAt (fun z => Om z + 16 / 225 * exp z)
        (2 * exp (-x) * V x / (x * p x ^ 2) + 16 / 225 * exp x) x := fun x hx =>
      (Om_deriv hx).add ((hasDerivAt_exp x).const_mul _)
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (ContinuousOn.add (Om_cont.mono (Ici_subset_Ici.2 (by norm_num))) (by fun_prop)) ?_ ?_
    · intro x hx
      rw [interior_Ici] at hx
      have hx' : 27 / 20 < x := hx
      exact (hd x (by linarith)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx' : 27 / 20 < x := hx
      have h0 : 0 < x := by linarith
      rw [(hd x h0).deriv]
      have hp := p_ge h0.le
      have hV : -(exp (2 * x) * b x) ≤ V x := by
        have : 0 ≤ a x := by unfold a; positivity
        unfold V; linarith
      have hE : exp (-x) * exp (2 * x) = exp x := by rw [← exp_add]; congr 1; ring
      have : -(16 / 225 * exp x) ≤ 2 * exp (-x) * V x / (x * p x ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 := mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ 2 * exp (-x))
        have h2 := mul_le_mul_of_nonneg_left (beta_le hx'.le) (by positivity : 0 ≤ 2 * exp x)
        have h3 : 2 * exp (-x) * -(exp (2 * x) * b x) = -(2 * exp x * b x) := by rw [← hE]; ring
        rw [h3] at h1
        linarith
      linarith
  have := hm (mem_Ici.2 le_rfl) hz hz
  simp only at this
  have := exp_pos (27 / 20 : ℝ)
  linarith

lemma q_eq {τ : ℝ} (h : 0 < τ) :
    q τ = 9 * (exp (-(τ / 2)) * p (τ / 2)) / (32 * (τ / 2) ^ 3) * Om (τ / 2) := by
  unfold q; rw [Ups_eq (by linarith)]; ring

lemma ep_le {z : ℝ} (hz : 0 ≤ z) : exp (-z) * p z ≤ 2 := by
  have h := Real.sum_le_exp_of_nonneg (x := z) hz 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have h1 : exp (-z) * exp z = 1 := by rw [← exp_add]; simp
  have h2 : p z ≤ 2 * exp z := by unfold p; nlinarith [mul_nonneg (sq_nonneg z) (sq_nonneg (z - 4)), sq_nonneg z]
  have := mul_le_mul_of_nonneg_left h2 (exp_pos (-z)).le
  linarith

end HeatFisher

open HeatFisher OMA.S_arxiv_2610_37520_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_37520_c2.main := by
  obtain ⟨c, hc1, hc2, hc0, hpos, hneg⟩ := exists_zero
  have key : ∀ τ : ℝ, 0 < τ → 0 < 9 * (Real.exp (-(τ / 2)) * p (τ / 2)) / (32 * (τ / 2) ^ 3) := by
    intro τ h
    have := p_ge (z := τ / 2) (by linarith)
    positivity
  have qpos : ∀ τ : ℝ, 0 < τ → τ < 2 * c → 0 < q τ := fun τ h h' => by
    rw [q_eq h]; exact mul_pos (key τ h) (hpos _ (by linarith) (by linarith))
  refine ⟨⟨2 * c, by linarith, by linarith, ?_, qpos, ?_⟩, ?_⟩
  · rw [q_eq (by linarith), show 2 * c / 2 = c by ring, hc0, mul_zero]
  · intro τ h
    have h0 : 0 < τ := by linarith
    rw [q_eq h0]; exact mul_neg_of_pos_of_neg (key τ h0) (hneg _ (by linarith))
  · intro τ h
    constructor
    · rcases lt_or_ge τ (2 * c) with h' | h'
      · linarith [qpos τ h h']
      · have hz : 2 ≤ τ / 2 := by linarith
        have h1 := Om_ge (z := τ / 2) (by linarith) (hpos _ (by norm_num) (by linarith))
        have h2 := mul_le_mul_of_nonneg_left h1 (key τ h).le
        rw [q_eq h]
        refine le_trans ?_ h2
        have h3 : Real.exp (-(τ / 2)) * Real.exp (τ / 2) = 1 := by rw [← Real.exp_add]; simp
        generalize τ / 2 = z at *
        have h4 : p z ≤ 5 / 4 * z ^ 3 := by
          unfold p; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ z - 2) (by positivity : 0 ≤ z ^ 2)]
        have hz0 : 0 < z := by linarith
        have e : 9 * (Real.exp (-z) * p z) / (32 * z ^ 3) * -(16 / 225 * Real.exp z) =
            -(p z / (50 * z ^ 3)) := by
          field_simp
          linear_combination (-(9 * 16 * 50 * p z)) * h3
        rw [e, neg_le_neg_iff, div_le_iff₀ (by positivity)]
        linarith
    · rw [q_eq h]
      have h1 := Om_le (z := τ / 2) (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 (key τ h).le
      refine le_trans h2 ?_
      have h3 := ep_le (z := τ / 2) (by linarith)
      have hz0 : 0 < τ / 2 := by linarith
      generalize τ / 2 = z at *
      have e : 9 * (Real.exp (-z) * p z) / (32 * z ^ 3) * (4 / 9 * z ^ 3) = (Real.exp (-z) * p z) / 8 := by
        field_simp; ring
      rw [e]; linarith
