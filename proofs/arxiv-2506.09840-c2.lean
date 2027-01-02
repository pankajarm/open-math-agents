import OMAStatements.S_arxiv_2506_09840_c2
import Mathlib

namespace CapGauge

open OMA.S_arxiv_2506_09840_c2
open scoped InnerProductSpace ContDiff

variable {n : ℕ} {e : Space n} {θ : ℝ}

lemma cs (he : ‖e‖ = 1) (x : Space n) : |⟪e, x⟫_ℝ| ≤ ‖x‖ := by
  simpa [he] using abs_real_inner_le_norm e x

lemma cos_lt (h0 : 0 < θ) (h1 : θ < Real.pi) : |Real.cos θ| < 1 := by
  have := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have := Real.sin_sq_add_cos_sq θ
  rw [← sq_lt_one_iff_abs_lt_one]; nlinarith

lemma gauge_pos (he : ‖e‖ = 1) (h0 : 0 < θ) (h1 : θ < Real.pi) {x : Space n} (hx : x ≠ 0) : 0 < capGauge e θ x := by
  have h2 := cs he x
  have h3 := cos_lt h0 h1
  have h4 := norm_pos_iff.2 hx
  have h5 : |Real.cos θ * ⟪e, x⟫_ℝ| < ‖x‖ := by
    rw [abs_mul]
    calc _ ≤ |Real.cos θ| * ‖x‖ := by gcongr
      _ < 1 * ‖x‖ := by gcongr
      _ = _ := one_mul _
  unfold capGauge
  linarith [(abs_lt.1 h5).1]

lemma gauge_smul {c : ℝ} (hc : 0 ≤ c) (x : Space n) : capGauge e θ (c • x) = c * capGauge e θ x := by
  unfold capGauge; rw [norm_smul, Real.norm_of_nonneg hc, real_inner_smul_right]; ring

lemma norm_sub_sq' (he : ‖e‖ = 1) (x : Space n) (a : ℝ) :
    ‖x - a • e‖ ^ 2 = ‖x‖ ^ 2 - 2 * a * ⟪e, x⟫_ℝ + a ^ 2 := by
  rw [@norm_sub_sq_real, real_inner_smul_right, norm_smul, he, real_inner_comm, mul_one, Real.norm_eq_abs, sq_abs]; ring

lemma cot_sin (h0 : 0 < θ) (h1 : θ < Real.pi) : Real.sin θ * Real.cot θ = Real.cos θ := by
  rw [Real.cot_eq_cos_div_sin]; field_simp [(Real.sin_pos_of_pos_of_lt_pi h0 h1).ne']

lemma dual_nonneg (h0 : 0 < θ) (h1 : θ < Real.pi) (x : Space n) : 0 ≤ dualGauge e θ x := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 h1
  unfold dualGauge
  refine mul_nonneg (by positivity) (sub_nonneg.2 (Real.le_sqrt_of_sq_le ?_))
  nlinarith [sq_nonneg ‖x‖]

lemma dual_norm (he : ‖e‖ = 1) (h0 : 0 < θ) (h1 : θ < Real.pi) (x : Space n) :
    ‖x - (dualGauge e θ x * Real.cos θ) • e‖ = dualGauge e θ x := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have hr := dual_nonneg (e := e) h0 h1 x
  have h2 : Real.sin θ * dualGauge e θ x + Real.cot θ * ⟪e, x⟫_ℝ = √(‖x‖ ^ 2 + Real.cot θ ^ 2 * ⟪e, x⟫_ℝ ^ 2) := by
    unfold dualGauge; field_simp; ring
  have h3 := congrArg (fun z : ℝ => z ^ 2) h2
  beta_reduce at h3
  rw [Real.sq_sqrt (by positivity)] at h3
  have h4 := cot_sin h0 h1
  have h5 := Real.sin_sq_add_cos_sq θ
  rw [← sq_eq_sq₀ (norm_nonneg _) hr, norm_sub_sq' he]
  generalize dualGauge e θ x = r at *
  linear_combination (-1) * h3 + 2 * r * ⟪e, x⟫_ℝ * h4 + r ^ 2 * h5

lemma dual_greatest (he : ‖e‖ = 1) (h0 : 0 < θ) (h1 : θ < Real.pi) (x : Space n) :
    IsGreatest {a : ℝ | ∃ η : Space n, capGauge e θ η ≤ 1 ∧ a = ⟪x, η⟫_ℝ} (dualGauge e θ x) := by
  have hr := dual_nonneg (e := e) h0 h1 x
  have hw := dual_norm he h0 h1 x
  have hx : ∀ η, ⟪x, η⟫_ℝ = ⟪x - (dualGauge e θ x * Real.cos θ) • e, η⟫_ℝ
      + dualGauge e θ x * Real.cos θ * ⟪e, η⟫_ℝ := by
    intro η; rw [inner_sub_left, real_inner_smul_left]; ring
  generalize hrr : dualGauge e θ x = r at *
  generalize hww : x - (r * Real.cos θ) • e = w at *
  constructor
  · rcases hr.eq_or_lt with h | h
    · refine ⟨0, by simp [capGauge], by simp [← h]⟩
    · have hw0 : w ≠ 0 := by rw [← norm_pos_iff, hw]; exact h
      have hg := gauge_pos he h0 h1 hw0
      refine ⟨(capGauge e θ w)⁻¹ • w, ?_, ?_⟩
      · rw [gauge_smul (by positivity), inv_mul_cancel₀ hg.ne']
      · rw [hx, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        have : ‖w‖ ^ 2 + r * Real.cos θ * ⟪e, w⟫_ℝ = r * capGauge e θ w := by unfold capGauge; rw [hw]; ring
        have e1 : (capGauge e θ w)⁻¹ * ‖w‖ ^ 2 + r * Real.cos θ * ((capGauge e θ w)⁻¹ * ⟪e, w⟫_ℝ) =
          (capGauge e θ w)⁻¹ * (‖w‖ ^ 2 + r * Real.cos θ * ⟪e, w⟫_ℝ) := by ring
        rw [e1, this]; field_simp
  · rintro _ ⟨η, hη, rfl⟩
    rw [hx]
    have h2 := real_inner_le_norm w η
    rw [hw] at h2
    calc _ ≤ r * ‖η‖ + r * Real.cos θ * ⟪e, η⟫_ℝ := by linarith
      _ = r * capGauge e θ η := by unfold capGauge; ring
      _ ≤ r * 1 := by gcongr
      _ = r := mul_one r

lemma cap_gauge (he : ‖e‖ = 1) {ξ : Space n} (h : ‖ξ - Real.cos θ • e‖ = 1) :
    capGauge e θ (ξ - Real.cos θ • e) = Real.sin θ ^ 2 + Real.cos θ * ⟪e, ξ⟫_ℝ := by
  unfold capGauge
  rw [h, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
  linear_combination (-1) * Real.sin_sq_add_cos_sq θ

lemma ne_zero_of_norm {x : Space n} (h : ‖x‖ = 1) : x ≠ 0 := by
  rw [← norm_pos_iff, h]; exact one_pos

lemma grad (he : ‖e‖ = 1) (h0 : 0 < θ) (h1 : θ < Real.pi) {ξ : Space n} (h : ‖ξ - Real.cos θ • e‖ = 1) :
    HasGradientAt (dualGauge e θ) (Psi e θ ξ) ξ := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have hg := gauge_pos he h0 h1 (ne_zero_of_norm h)
  have hg' := cap_gauge he h
  have hq := cot_sin h0 h1
  have h2 := norm_sub_sq' he ξ (Real.cos θ)
  rw [h] at h2
  have h5 := Real.sin_sq_add_cos_sq θ
  have hA : √(‖ξ‖ ^ 2 + Real.cot θ ^ 2 * ⟪e, ξ⟫_ℝ ^ 2) = Real.sin θ + Real.cot θ * ⟪e, ξ⟫_ℝ := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos]
    · linear_combination h2 + h5 + 2 * ⟪e, ξ⟫_ℝ * hq
    · have : 0 < Real.sin θ * (Real.sin θ + Real.cot θ * ⟪e, ξ⟫_ℝ) := by
        have e1 : Real.sin θ * (Real.sin θ + Real.cot θ * ⟪e, ξ⟫_ℝ) = Real.sin θ ^ 2 + Real.cos θ * ⟪e, ξ⟫_ℝ := by
          rw [← hq]; ring
        rw [e1, ← hg']; exact hg
      exact pos_of_mul_pos_right this hs.le
  have hA0 : 0 < Real.sin θ + Real.cot θ * ⟪e, ξ⟫_ℝ := by
    have : 0 < Real.sin θ * (Real.sin θ + Real.cot θ * ⟪e, ξ⟫_ℝ) := by
      have e1 : Real.sin θ * (Real.sin θ + Real.cot θ * ⟪e, ξ⟫_ℝ) = Real.sin θ ^ 2 + Real.cos θ * ⟪e, ξ⟫_ℝ := by
        rw [← hq]; ring
      rw [e1, ← hg']; exact hg
    exact pos_of_mul_pos_right this hs.le
  have hne : ‖ξ‖ ^ 2 + Real.cot θ ^ 2 * ⟪e, ξ⟫_ℝ ^ 2 ≠ 0 := by
    intro h; rw [h, Real.sqrt_zero] at hA; linarith
  have d1 : HasFDerivAt (fun x : Space n => ⟪e, x⟫_ℝ) (innerSL ℝ e) ξ := (innerSL ℝ e).hasFDerivAt
  have d2 : HasFDerivAt (fun x : Space n => ‖x‖ ^ 2) (2 • innerSL ℝ ξ) ξ := (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt
  have d := (((d2.add ((d1.pow 2).const_mul (Real.cot θ ^ 2))).sqrt hne).sub (d1.const_mul (Real.cot θ))).const_mul
    (1 / Real.sin θ)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine HasFDerivAt.congr_fderiv d ?_
  ext y
  simp only [Pi.add_apply]
  rw [hA]
  have hg2 : capGauge e θ (ξ - Real.cos θ • e) = Real.sin θ * (Real.sin θ + Real.cot θ * ⟪e, ξ⟫_ℝ) := by
    rw [hg', ← hq]; ring
  simp only [Psi, hg2, InnerProductSpace.toDual_apply_apply, real_inner_smul_left, inner_sub_left]
  simp
  field_simp
  rw [← hq]
  ring

lemma psi_maps (he : ‖e‖ = 1) (h0 : 0 < θ) (h1 : θ < Real.pi) : Set.MapsTo (Psi e θ) (cap e θ) (dualCap e θ 1) := by
  rintro ξ ⟨hξ, h⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have hg := gauge_pos he h0 h1 (ne_zero_of_norm h)
  have hg' := cap_gauge he h
  refine ⟨?_, ?_⟩
  · unfold Psi; rw [gauge_smul (by positivity), inv_mul_cancel₀ hg.ne']
  · unfold Psi
    rw [real_inner_smul_right, hg', inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
    rw [hg'] at hg
    have h5 := Real.sin_sq_add_cos_sq θ
    have e1 : -((Real.sin θ ^ 2 + Real.cos θ * ⟪e, ξ⟫_ℝ)⁻¹ * (⟪e, ξ⟫_ℝ - Real.cos θ * 1 ^ 2)) =
      (Real.cos θ - ⟪e, ξ⟫_ℝ) / (Real.sin θ ^ 2 + Real.cos θ * ⟪e, ξ⟫_ℝ) := by ring
    rw [e1, one_mul, div_le_div_iff₀ (by positivity) hg]
    have : (Real.cos θ - ⟪e, ξ⟫_ℝ) * Real.sin θ ^ 2 - Real.cos θ * (Real.sin θ ^ 2 + Real.cos θ * ⟪e, ξ⟫_ℝ)
      = -⟪e, ξ⟫_ℝ := by linear_combination (-⟪e, ξ⟫_ℝ) * h5
    linarith

lemma ne_of_dual {η : Space n} (h : capGauge e θ η = 1) : η ≠ 0 := by
  rintro rfl; simp [capGauge] at h

lemma inv_maps (he : ‖e‖ = 1) (h0 : 0 < θ) (h1 : θ < Real.pi) :
    Set.MapsTo (PsiInv e θ) (dualCap e θ 1) (cap e θ) := by
  rintro η ⟨hη, h⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have hn := norm_pos_iff.2 (ne_of_dual hη)
  refine ⟨?_, ?_⟩
  · unfold PsiInv
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
    unfold capGauge at hη
    rw [one_mul, div_le_iff₀ (by positivity)] at h
    have h5 := Real.sin_sq_add_cos_sq θ
    have : ⟪e, η⟫_ℝ + Real.cos θ * ‖η‖ ≤ 0 := by
      have : ‖η‖ = 1 - Real.cos θ * ⟪e, η⟫_ℝ := by linarith
      rw [this]
      have : ⟪e, η⟫_ℝ + Real.cos θ * (1 - Real.cos θ * ⟪e, η⟫_ℝ) = Real.cos θ + ⟪e, η⟫_ℝ * Real.sin θ ^ 2 := by
        linear_combination (-⟪e, η⟫_ℝ) * h5
      linarith
    have e1 : ‖η‖⁻¹ * ⟪e, η⟫_ℝ + Real.cos θ * 1 ^ 2 = ‖η‖⁻¹ * (⟪e, η⟫_ℝ + Real.cos θ * ‖η‖) := by
      field_simp
    rw [e1]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this
  · unfold PsiInv
    rw [add_sub_cancel_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']

lemma invOn (he : ‖e‖ = 1) (h0 : 0 < θ) (h1 : θ < Real.pi) :
    Set.InvOn (PsiInv e θ) (Psi e θ) (cap e θ) (dualCap e θ 1) := by
  constructor
  · rintro ξ ⟨hξ, h⟩
    have hg := gauge_pos he h0 h1 (ne_zero_of_norm h)
    unfold PsiInv Psi
    rw [norm_smul, h, mul_one, norm_inv, Real.norm_of_nonneg hg.le, smul_smul, inv_inv, mul_inv_cancel₀ hg.ne', one_smul]
    abel
  · rintro η ⟨hη, h⟩
    have hn := norm_pos_iff.2 (ne_of_dual hη)
    unfold PsiInv Psi
    rw [add_sub_cancel_right, gauge_smul (by positivity), hη, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

lemma ellipsoid (h0 : 0 < θ) (h1 : θ < Real.pi) {r : ℝ} (hr : 0 < r) (he : ‖e‖ = 1) (η : Space n)
    (h : r * (Real.cos θ / Real.sin θ ^ 2) ≤ -⟪e, η⟫_ℝ) :
    capGauge e θ η = r ↔ (‖η‖ ^ 2 - ⟪e, η⟫_ℝ ^ 2) / (r ^ 2 / Real.sin θ ^ 2) +
          (-⟪e, η⟫_ℝ - r * Real.cos θ / Real.sin θ ^ 2) ^ 2 / (r ^ 2 / Real.sin θ ^ 4) = 1 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have h5 := Real.sin_sq_add_cos_sq θ
  have hc := abs_lt.1 (cos_lt h0 h1)
  have hcs := cs he η
  have hN := norm_nonneg η
  unfold capGauge
  generalize ⟪e, η⟫_ℝ = t at *
  generalize ‖η‖ = N at *
  generalize Real.cos θ = c at *
  generalize Real.sin θ = s at *
  have key : (N ^ 2 - t ^ 2) / (r ^ 2 / s ^ 2) + (-t - r * c / s ^ 2) ^ 2 / (r ^ 2 / s ^ 4) = 1 ↔
      s ^ 2 * (N ^ 2 - t ^ 2) + (s ^ 2 * t + r * c) ^ 2 = r ^ 2 := by
    have : (N ^ 2 - t ^ 2) / (r ^ 2 / s ^ 2) + (-t - r * c / s ^ 2) ^ 2 / (r ^ 2 / s ^ 4) =
        (s ^ 2 * (N ^ 2 - t ^ 2) + (s ^ 2 * t + r * c) ^ 2) / r ^ 2 := by field_simp; ring
    rw [this, div_eq_one_iff_eq (by positivity)]
  have key2 : s ^ 2 * (N ^ 2 - t ^ 2) + (s ^ 2 * t + r * c) ^ 2 - r ^ 2 = s ^ 2 * (N ^ 2 - (r - c * t) ^ 2) := by
    have h6 : c ^ 2 = 1 - s ^ 2 := by linarith
    ring_nf
    rw [h6]
    ring
  rw [key]
  constructor
  · intro hN
    have : N = r - c * t := by linarith
    rw [this, sub_self, mul_zero] at key2
    rw [this]
    linarith [key2]
  · intro hE
    have h7 : N ^ 2 = (r - c * t) ^ 2 := by
      have : s ^ 2 * (N ^ 2 - (r - c * t) ^ 2) = 0 := by rw [← key2]; linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (by positivity)
      · linarith
    have h8 : 0 ≤ r - c * t := by
      have ha : 0 ≤ N ^ 2 - t ^ 2 := by
        have := sq_le_sq.2 (by rwa [abs_of_nonneg hN] : |t| ≤ |N|)
        linarith
      have hb : (s ^ 2 * t + r * c) ^ 2 ≤ r ^ 2 := by nlinarith [mul_nonneg (sq_nonneg s) ha]
      have hb' := abs_le_of_sq_le_sq' hb hr.le
      have hh : r * c ≤ -t * s ^ 2 := by
        have := mul_le_mul_of_nonneg_right h (sq_nonneg s)
        field_simp at this
        linarith
      have : 0 ≤ s ^ 2 * (r - c * t) := by
        rcases le_or_gt 0 c with hc0 | hc0
        · nlinarith [mul_nonneg hr.le (sq_nonneg s), mul_nonneg hc0 (mul_nonneg hr.le hc0)]
        · nlinarith [mul_pos hr (by linarith : 0 < 1 + c), mul_nonneg (by linarith : 0 ≤ -c)
            (by linarith [hb'.1] : 0 ≤ s ^ 2 * t + r * c + r)]
      exact nonneg_of_mul_nonneg_right this (by positivity)
    have := (sq_eq_sq₀ hN h8).1 h7
    linarith

lemma soliton (he : ‖e‖ = 1) (h0 : 0 < θ) (h1 : θ < Real.pi) (a : Space n) (r : ℝ) (hr : 0 < r)
    (hb : ∃ X : Space n, ⟪e, X⟫_ℝ = 0 ∧ ‖X - a‖ = r) : SolitonCap e θ a r ↔ a = Real.cos θ • e ∧ r = 1 := by
  have hc := abs_lt.1 (cos_lt h0 h1)
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have hsc := Real.sin_sq_add_cos_sq θ
  have ee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  constructor
  · intro H
    obtain ⟨X₀, hX, hX'⟩ := hb
    have b := (H X₀ hX.le hX').2 hX
    rw [real_inner_smul_left, inner_sub_left, real_inner_comm, hX, real_inner_comm] at b
    have ea : ⟪e, a⟫_ℝ = r * Real.cos θ := by
      field_simp at b; linarith
    have r1 : r = 1 := by
      have t := (H (a - r • e) (by rw [inner_sub_right, inner_smul_right, ee, ea]; nlinarith)
        (by rw [sub_sub_cancel_left, norm_neg, norm_smul, he, Real.norm_of_nonneg hr.le, mul_one])).1
      have e1 : r⁻¹ • (a - r • e - a) = -e := by
        rw [sub_sub_cancel_left, smul_neg, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      rw [e1, inner_neg_right, inner_neg_right, ee, inner_sub_left, real_inner_smul_left, ee, real_inner_comm, ea] at t
      have e2 : (1 + Real.cos θ * -1)⁻¹ * -(r * Real.cos θ - r * 1) = r := by
        have : 1 + Real.cos θ * -1 ≠ 0 := by linarith
        rw [inv_mul_eq_div, div_eq_iff this]; ring
      rw [e2] at t
      have t' : r ^ (n + 1) = 1 := by
        rw [pow_succ]; nth_rw 2 [← t]; exact mul_inv_cancel₀ (pow_pos hr n).ne'
      exact (pow_eq_one_iff_of_nonneg hr.le (Nat.succ_ne_zero n)).1 t'
    subst r1
    refine ⟨?_, rfl⟩
    by_contra hne
    set c : Space n := a - Real.cos θ • e with hcd
    have hc0 : 0 < ‖c‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have ec : ⟪e, c⟫_ℝ = 0 := by rw [hcd, inner_sub_right, inner_smul_right, ee, ea]; ring
    have cc : ⟪c, c⟫_ℝ = ‖c‖ ^ 2 := real_inner_self_eq_norm_sq c
    have ac : a = Real.cos θ • e + c := by rw [hcd]; abel
    set v : Space n := -(Real.cos θ • e) + (Real.sin θ / ‖c‖) • c with hv
    have ev : ⟪e, v⟫_ℝ = -Real.cos θ := by
      rw [hv, inner_add_right, inner_neg_right, inner_smul_right, inner_smul_right, ee, ec]; ring
    have cv : ⟪c, v⟫_ℝ = Real.sin θ * ‖c‖ := by
      rw [hv, inner_add_right, inner_neg_right, inner_smul_right, inner_smul_right, real_inner_comm, ec, cc]
      field_simp; ring
    have vv : ⟪v, v⟫_ℝ = 1 := by
      conv_lhs => rw [hv, inner_add_left, inner_neg_left, real_inner_smul_left, real_inner_smul_left, ← hv, ev, cv]
      field_simp; linarith
    have nv : ‖v‖ = 1 := by
      rw [real_inner_self_eq_norm_sq] at vv
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero).1 vv
    have t := (H (a + v) (by rw [inner_add_right, ea, ev]; linarith) (by rw [add_sub_cancel_left, nv])).1
    rw [add_sub_cancel_left, inv_one, one_smul, inner_add_left, vv, ev, ac, inner_add_left, real_inner_smul_left, ev, cv,
      one_pow, inv_one] at t
    have p : 0 < 1 + Real.cos θ * -Real.cos θ := by nlinarith
    rw [inv_mul_eq_div, eq_div_iff p.ne'] at t
    have := mul_pos hs hc0
    linarith
  · rintro ⟨rfl, rfl⟩ X hX hX'
    set v : Space n := X - Real.cos θ • e with hv
    have Xv : X = v + Real.cos θ • e := by rw [hv]; abel
    have vv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hX']; norm_num
    have hl := cs he v
    rw [hX'] at hl
    have hl' := abs_le.1 hl
    have p : 1 + Real.cos θ * ⟪e, v⟫_ℝ ≠ 0 := by
      have : |Real.cos θ * ⟪e, v⟫_ℝ| < 1 := by
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hl).trans_lt (cos_lt h0 h1)
      have := (abs_lt.1 this).1
      linarith
    rw [inv_one, one_smul]
    constructor
    · have : ⟪X, v⟫_ℝ = 1 + Real.cos θ * ⟪e, v⟫_ℝ := by
        conv_lhs => rw [Xv, inner_add_left, real_inner_smul_left, vv]
      rw [this, inv_mul_cancel₀ p]; simp
    · intro h
      rw [real_inner_comm, hv, inner_sub_right, inner_smul_right, ee, h]; ring

end CapGauge

open CapGauge OMA.S_arxiv_2506_09840_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_09840_c2.main := by
  intro n e he θ h0 h1
  refine ⟨dual_greatest he h0 h1, fun ξ h => grad he h0 h1 h.2,
    ⟨(invOn he h0 h1).bijOn (psi_maps he h0 h1) (inv_maps he h0 h1), invOn he h0 h1, ?_, ?_⟩, ?_, soliton he h0 h1⟩
  · intro ξ h
    have h2 := ne_zero_of_norm h.2
    have hg := gauge_pos he h0 h1 h2
    refine ContDiffAt.contDiffWithinAt ?_
    have d1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Space n => x - Real.cos θ • e) ξ := contDiffAt_id.sub contDiffAt_const
    have d2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Space n => capGauge e θ (x - Real.cos θ • e)) ξ :=
      (d1.norm ℝ h2).add (contDiffAt_const.mul (contDiffAt_const.inner ℝ d1))
    exact (d2.inv hg.ne').smul d1
  · intro η h
    have h2 := ne_of_dual h.1
    refine ContDiffAt.contDiffWithinAt ?_
    exact (((contDiffAt_id.norm ℝ h2).inv (norm_pos_iff.2 h2).ne').smul contDiffAt_id).add contDiffAt_const
  · intro r hr
    ext η
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨(ellipsoid h0 h1 hr he η h').1 h, h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨(ellipsoid h0 h1 hr he η h').2 h, h'⟩
