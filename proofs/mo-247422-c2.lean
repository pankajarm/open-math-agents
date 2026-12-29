import OMAStatements.S_mo_247422_c2
import Mathlib

namespace WA247422

open Filter Topology
open OMA.S_mo_247422_c2

/-- `d x = log Γ(x+1) - (x log x - x)`. -/
noncomputable def d (x : ℝ) : ℝ := Real.log (Real.Gamma (x + 1)) - (x * Real.log x - x)

lemma feq {y : ℝ} (hy : 0 < y) :
    (Real.log ∘ Real.Gamma) (y + 1) = (Real.log ∘ Real.Gamma) y + Real.log y := by
  simp only [Function.comp_apply]
  rw [Real.Gamma_add_one hy.ne', Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne']
  ring

lemma fnat (n : ℕ) : (Real.log ∘ Real.Gamma) ((n + 1 : ℕ) : ℝ) = Real.log (n.factorial : ℝ) := by
  simp only [Function.comp_apply]
  rw [Nat.cast_succ, Real.Gamma_nat_eq_factorial]

lemma gamma_lower (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht0 : 0 ≤ t) :
    Real.log (n.factorial : ℝ) + t * Real.log n ≤ Real.log (Real.Gamma (n + 1 + t)) := by
  rcases ht0.eq_or_lt with h | h
  · subst h
    rw [add_zero, Real.Gamma_nat_eq_factorial]
    simp
  · have := Real.BohrMollerup.f_add_nat_ge Real.convexOn_log_Gamma (fun {y} hy => feq hy)
      (n := n + 1) (by omega) h
    rw [fnat] at this
    simpa using this

lemma gamma_upper (n : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.log (Real.Gamma (n + 1 + t)) ≤ Real.log (n.factorial : ℝ) + t * Real.log (n + 1) := by
  rcases ht0.eq_or_lt with h | h
  · subst h
    rw [add_zero, Real.Gamma_nat_eq_factorial]
    simp
  · have := Real.BohrMollerup.f_add_nat_le Real.convexOn_log_Gamma (fun {y} hy => feq hy)
      (n := n + 1) (by omega) h ht1
    rw [fnat] at this
    simpa using this

lemma fact_lower (n : ℕ) (hn : 1 ≤ n) :
    n * Real.log n - n + Real.log n / 2 ≤ Real.log (n.factorial : ℝ) := by
  have h := Stirling.le_log_factorial_stirling (n := n) (by omega)
  have : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  linarith

lemma fact_upper (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤ n * Real.log n - n + Real.log n / 2 + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h
  rw [Stirling.log_stirlingSeq_formula] at h
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  rw [Real.log_div (Real.exp_pos 1).ne' (by positivity), Real.log_exp,
    Real.log_sqrt (by norm_num), Real.log_mul (by norm_num) hk.ne',
    Real.log_div hk.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  nlinarith [h]

lemma d_bounds (x : ℝ) (hx : 1 ≤ x) :
    Real.log x / 2 - 3 ≤ d x ∧ d x ≤ Real.log x / 2 + 3 := by
  set n : ℕ := ⌊x⌋₊ with hn
  have hx0 : (0 : ℝ) < x := by linarith
  have hn1 : 1 ≤ n := Nat.le_floor (by simpa using hx)
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxn : x < n + 1 := Nat.lt_floor_add_one x
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set t : ℝ := x - n with ht
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t ≤ 1 := by linarith
  have hxe : x + 1 = n + 1 + t := by rw [ht]; ring
  have hlo := gamma_lower n hn1 t ht0
  have hup := gamma_upper n t ht0 ht1
  rw [← hxe] at hlo hup
  have fl := fact_lower n hn1
  have fu := fact_upper n hn1
  -- s = log x - log n in [0, t / n]
  have hs0 : Real.log n ≤ Real.log x := Real.log_le_log hnpos hnx
  have hs1 : Real.log x - Real.log n ≤ x / n - 1 := by
    rw [← Real.log_div hx0.ne' hnpos.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  have hs2 : n * (Real.log x - Real.log n) ≤ t := by
    have : n * (x / n - 1) = t := by rw [ht]; field_simp
    nlinarith
  have hs3 : Real.log x - Real.log n ≤ 1 := by nlinarith
  -- u = log (n+1) - log x ≤ 1
  have hu1 : Real.log ((n : ℝ) + 1) - Real.log x ≤ 1 := by
    rw [← Real.log_div (by positivity) hx0.ne']
    have h1 := Real.log_le_sub_one_of_pos (x := ((n : ℝ) + 1) / x) (by positivity)
    have h2 : ((n : ℝ) + 1) / x ≤ 2 := by
      rw [div_le_iff₀ hx0]; linarith
    linarith
  unfold d
  have hxt : x = n + t := by rw [ht]; ring
  constructor
  · have e1 : x * (Real.log x - Real.log n) ≤ 2 := by
      have : x * (Real.log x - Real.log n)
          = n * (Real.log x - Real.log n) + t * (Real.log x - Real.log n) := by
        rw [ht]; ring
      have h4 : t * (Real.log x - Real.log n) ≤ 1 := by nlinarith
      linarith
    have e2 : x * Real.log x = x * (Real.log x - Real.log n) + n * Real.log n + t * Real.log n := by
      rw [ht]; ring
    linarith
  · have e1 : t * Real.log ((n : ℝ) + 1) ≤ t * Real.log x + 1 := by nlinarith
    have e2 : n * Real.log n ≤ n * Real.log x := by nlinarith
    have e3 : x * Real.log x = n * Real.log x + t * Real.log x := by rw [ht]; ring
    linarith

lemma G_eq (x : ℝ) (hx : 0 < x) : G x = Real.exp (-1) * x * Real.exp (d x / x) := by
  have hg : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  unfold G
  rw [Real.rpow_def_of_pos hg]
  have : Real.log (Real.Gamma (x + 1)) * (1 / x) = -1 + Real.log x + d x / x := by
    unfold d; field_simp; ring
  rw [this, Real.exp_add, Real.exp_add, Real.exp_log hx]

lemma tendsto_d_div : Tendsto (fun x => d x / x) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h3 : Tendsto (fun x : ℝ => (3 : ℝ) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have lo : Tendsto (fun x : ℝ => (1 / 2) * (Real.log x / x) - 3 / x) atTop (𝓝 0) := by
    have := (h0.const_mul (1 / 2)).sub h3
    rwa [show ((1 : ℝ) / 2) * 0 - 0 = 0 by norm_num] at this
  have hi : Tendsto (fun x : ℝ => (1 / 2) * (Real.log x / x) + 3 / x) atTop (𝓝 0) := by
    have := (h0.const_mul (1 / 2)).add h3
    rwa [show ((1 : ℝ) / 2) * 0 + 0 = 0 by norm_num] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have := (d_bounds x hx).1
    have e : (1 / 2) * (Real.log x / x) - 3 / x = (Real.log x / 2 - 3) / x := by ring
    rw [e]
    exact div_le_div_of_nonneg_right this hx0.le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have := (d_bounds x hx).2
    have e : (1 / 2) * (Real.log x / x) + 3 / x = (Real.log x / 2 + 3) / x := by ring
    rw [e]
    exact div_le_div_of_nonneg_right this hx0.le

lemma tendsto_G_div : Tendsto (fun x => G x / x) atTop (𝓝 (Real.exp (-1))) := by
  have h : Tendsto (fun x => Real.exp (-1) * Real.exp (d x / x)) atTop
      (𝓝 (Real.exp (-1) * Real.exp 0)) :=
    ((Real.continuous_exp.tendsto 0).comp tendsto_d_div).const_mul _
  rw [Real.exp_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [G_eq x hx]
  field_simp

lemma tendsto_L_div : Tendsto (fun x => L x / x) atTop
    (𝓝 (1 - Real.exp (-Real.eulerMascheroniConstant))) := by
  have h : Tendsto (fun x : ℝ => (1 - Real.exp (-Real.eulerMascheroniConstant))
      + Real.exp (-Real.eulerMascheroniConstant) / x) atTop
      (𝓝 ((1 - Real.exp (-Real.eulerMascheroniConstant)) + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  unfold L
  field_simp

lemma key : Real.exp (-1) + Real.exp (-Real.eulerMascheroniConstant) < 1 := by
  have h1 : Real.exp (-1) < 0.368 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    exact lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2 : Real.exp (-(1 / 2)) < 0.607 := by
    have hsq : Real.exp (-(1 / 2)) ^ 2 = Real.exp (-1) := by
      rw [← Real.exp_nat_mul]; norm_num
    have : Real.exp (-(1 / 2)) ^ 2 < (0.607 : ℝ) ^ 2 := by
      rw [hsq]; exact lt_trans h1 (by norm_num)
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) this
  have h3 : Real.exp (-Real.eulerMascheroniConstant) < Real.exp (-(1 / 2)) :=
    Real.exp_lt_exp.2 (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  linarith

lemma tendsto_G_sub : Tendsto (fun x => G x - x / Real.exp 1) atTop atTop := by
  have hlog : Tendsto (fun x : ℝ => Real.exp (-1) * (Real.log x / 2 - 3)) atTop atTop := by
    refine Tendsto.const_mul_atTop (Real.exp_pos _) ?_
    have : Tendsto (fun x : ℝ => (1 / 2) * Real.log x + (-3)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (Real.tendsto_log_atTop.const_mul_atTop (by norm_num))
    refine this.congr (fun x => by ring)
  refine tendsto_atTop_mono' _ ?_ hlog
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hd := (d_bounds x hx).1
  have he : d x / x + 1 ≤ Real.exp (d x / x) := Real.add_one_le_exp _
  have hpos : 0 < Real.exp (-1) * x := mul_pos (Real.exp_pos _) hx0
  have h1 : Real.exp (-1) * x * (d x / x + 1) ≤ G x := by
    rw [G_eq x hx0]
    exact mul_le_mul_of_nonneg_left he hpos.le
  have h2 : Real.exp (-1) * x * (d x / x + 1) = Real.exp (-1) * d x + x / Real.exp 1 := by
    rw [Real.exp_neg]; field_simp
  have h3 : Real.exp (-1) * (Real.log x / 2 - 3) ≤ Real.exp (-1) * d x :=
    mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le
  linarith

lemma tendsto_G_zero :
    Tendsto G (𝓝[>] 0) (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  have hG1 : HasDerivAt Real.Gamma (-Real.eulerMascheroniConstant) ((0 : ℝ) + 1) := by
    have hd : DifferentiableAt ℝ Real.Gamma 1 :=
      Real.differentiableAt_Gamma (fun m => by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith)
    have := hd.hasDerivAt
    rw [zero_add]
    have e : deriv Real.Gamma 1 = -Real.eulerMascheroniConstant := by
      linarith [Real.eulerMascheroniConstant_eq_neg_deriv]
    rwa [e] at this
  have h2 : HasDerivAt (fun x : ℝ => Real.Gamma (x + 1)) (-Real.eulerMascheroniConstant) 0 :=
    hG1.comp_add_const 0 1
  have h3 : HasDerivAt (fun x : ℝ => Real.log (Real.Gamma (x + 1)))
      (-Real.eulerMascheroniConstant) 0 := by
    have := h2.log (by simp)
    simpa using this
  have h4 := (hasDerivAt_iff_tendsto_slope.1 h3).mono_left
    (nhdsWithin_mono (0 : ℝ) (fun x (hx : x ∈ Set.Ioi (0 : ℝ)) => ne_of_gt hx))
  have h5 := (Real.continuous_exp.tendsto _).comp h4
  refine h5.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : (0 : ℝ) < x := hx
  have hg : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  simp only [Function.comp_apply, slope_def_field]
  unfold G
  rw [Real.rpow_def_of_pos hg]
  congr 1
  simp
  ring

end WA247422

theorem OMA.solution : type_of% @OMA.S_mo_247422_c2.main := by
  have hc : 0 < 1 - Real.exp (-Real.eulerMascheroniConstant) := by
    linarith [WA247422.key, Real.exp_pos (-1)]
  refine ⟨WA247422.tendsto_G_zero, ?_, ?_, ?_, ?_, WA247422.tendsto_G_sub, ?_⟩
  · have h2 : Real.Gamma (1 + 1) = 1 := by rw [one_add_one_eq_two, Real.Gamma_two]
    simp [OMA.S_mo_247422_c2.G, OMA.S_mo_247422_c2.L, h2]
  · have h := WA247422.tendsto_G_div.div WA247422.tendsto_L_div hc.ne'
    refine h.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ hx.ne']
  · rw [div_lt_one hc]
    linarith [WA247422.key]
  · have hpos : 0 < (1 - Real.exp (-Real.eulerMascheroniConstant)) - Real.exp (-1) := by
      linarith [WA247422.key]
    have h := Filter.Tendsto.atTop_mul_pos hpos Filter.tendsto_id
      (WA247422.tendsto_L_div.sub WA247422.tendsto_G_div)
    refine h.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [id]
    field_simp
  · rintro a b ⟨C, hC⟩
    have hlo : Filter.Tendsto (fun x : ℝ => a + (b - C) / x) Filter.atTop (nhds a) := by
      simpa using (tendsto_const_nhds (x := a)).add
        ((tendsto_const_nhds (x := b - C)).div_atTop Filter.tendsto_id)
    have hhi : Filter.Tendsto (fun x : ℝ => a + (b + C) / x) Filter.atTop (nhds a) := by
      simpa using (tendsto_const_nhds (x := a)).add
        ((tendsto_const_nhds (x := b + C)).div_atTop Filter.tendsto_id)
    have h1 : a ≤ Real.exp (-1) := by
      refine le_of_tendsto_of_tendsto hlo WA247422.tendsto_G_div ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      have := abs_le.1 (hC x hx)
      rw [le_div_iff₀ hx]
      have e : (a + (b - C) / x) * x = a * x + b - C := by field_simp; ring
      linarith [this.1]
    have h2 : Real.exp (-1) ≤ a := by
      refine le_of_tendsto_of_tendsto WA247422.tendsto_G_div hhi ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      have := abs_le.1 (hC x hx)
      rw [div_le_iff₀ hx]
      have e : (a + (b + C) / x) * x = a * x + b + C := by field_simp; ring
      linarith [this.2]
    have ha : a = Real.exp (-1) := le_antisymm h1 h2
    obtain ⟨x, hx1, hx2⟩ := ((Filter.tendsto_atTop.1 WA247422.tendsto_G_sub (b + C + 1)).and
      (Filter.eventually_gt_atTop (0 : ℝ))).exists
    have := abs_le.1 (hC x hx2)
    have e : x / Real.exp 1 = a * x := by rw [ha, Real.exp_neg]; ring
    linarith [this.2]
