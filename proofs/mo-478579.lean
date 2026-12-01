import OMAStatements.S_mo_478579
import Mathlib

namespace OMA.S_mo_478579

private noncomputable def g1 (t : ℝ) : ℝ :=
  if |t| ≤ Real.exp (-1) then 2 * t * Real.log |t|
  else if 0 ≤ t then -2 * Real.exp (-1)
  else 2 * Real.exp (-1)

private noncomputable def G1 (t : ℝ) : ℝ :=
  if |t| ≤ Real.exp (-1) then t ^ 2 * (Real.log |t| - 1 / 2)
  else -2 * Real.exp (-1) * |t| + Real.exp (-2) / 2

private noncomputable def phi (u : ℝ) : ℝ :=
  -2 * u * Real.log u

private lemma exp_neg_one_lt_one : Real.exp (-1) < 1 := by
  rw [Real.exp_lt_one_iff]
  norm_num

private lemma exp_neg_one_sq : Real.exp (-1) ^ 2 = Real.exp (-2) := by
  rw [sq, ← Real.exp_add]
  norm_num

private lemma G1_even (t : ℝ) : G1 (-t) = G1 t := by
  simp [G1, abs_neg]

private lemma g1_odd (t : ℝ) : g1 (-t) = -g1 t := by
  unfold g1
  rw [abs_neg]
  split_ifs with h1c h2c h3c
  · ring
  · have hpos : |t| > Real.exp (-1) := lt_of_not_ge h1c
    have ht0 : t ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hpos; linarith [Real.exp_pos (-1)]
    exact absurd (by linarith : t = 0) ht0
  · ring
  · ring
  · have hpos : |t| > Real.exp (-1) := lt_of_not_ge h1c
    have ht0 : t ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hpos; linarith [Real.exp_pos (-1)]
    exact absurd (by linarith : t = 0) ht0

private lemma neg_mul_log_le_exp_neg_one {u : ℝ} (hu : 0 < u) :
    -u * Real.log u ≤ Real.exp (-1) := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-1)) hu)
  rw [Real.log_div (Real.exp_pos (-1)).ne' hu.ne', Real.log_exp] at h1
  have h2 : -Real.log u ≤ Real.exp (-1) / u := by linarith
  have h3 := (le_div_iff₀ hu).mp h2
  linarith

private lemma abs_mul_log_le_two_sqrt {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    |u * Real.log u| ≤ 2 * Real.sqrt u := by
  have hlog_le : Real.log u ≤ 0 := Real.log_nonpos hu.le hu1
  have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hsq_pos)
  rw [Real.log_div one_ne_zero hsq_pos.ne', Real.log_one, zero_sub, Real.log_sqrt hu.le] at h1
  have h2 : -Real.log u ≤ 2 / Real.sqrt u := by
    rw [show (2 : ℝ) / Real.sqrt u = 2 * (1 / Real.sqrt u) by ring]
    linarith
  have h3 : -u * Real.log u ≤ u * (2 / Real.sqrt u) := by nlinarith
  have h4 : u * (2 / Real.sqrt u) = 2 * Real.sqrt u := by
    have hsq := Real.mul_self_sqrt hu.le
    field_simp
    linarith
  rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hu.le hlog_le)]
  linarith

private lemma abs_g1_le (t : ℝ) : |g1 t| ≤ 2 * Real.exp (-1) := by
  wlog ht : 0 ≤ t generalizing t
  · rw [← abs_neg, ← g1_odd]
    exact this (-t) (by linarith)
  unfold g1
  rw [abs_of_nonneg ht]
  split_ifs with h1c
  · rcases eq_or_lt_of_le ht with rfl | htpos
    · simp; positivity
    · have hlog_neg : Real.log t ≤ 0 :=
        Real.log_nonpos ht (le_trans h1c exp_neg_one_lt_one.le)
      have hnonpos : 2 * t * Real.log t ≤ 0 := by nlinarith
      rw [abs_of_nonpos hnonpos]
      linarith [neg_mul_log_le_exp_neg_one htpos]
  · rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos (-1))]

private lemma G1_ge_linear (t : ℝ) : -2 * Real.exp (-1) * |t| ≤ G1 t := by
  unfold G1
  split_ifs with h1c
  · rcases eq_or_lt_of_le (abs_nonneg t) with h0 | hpos
    · have ht0 : t = 0 := abs_eq_zero.mp h0.symm
      subst ht0; simp
    · have h1 : -|t| * Real.log |t| ≤ Real.exp (-1) := neg_mul_log_le_exp_neg_one hpos
      have h2 : -t ^ 2 * Real.log |t| ≤ Real.exp (-1) * |t| := by
        have hsq : t ^ 2 = |t| * |t| := by rw [← sq_abs, sq]
        rw [hsq]
        nlinarith [abs_nonneg t]
      have h3 : t ^ 2 * (1 / 2) ≤ (1 / 2) * Real.exp (-1) * |t| := by
        have hsq : t ^ 2 = |t| * |t| := by rw [← sq_abs, sq]
        rw [hsq]
        nlinarith [abs_nonneg t]
      rw [mul_sub]
      linarith [mul_nonneg (Real.exp_pos (-1)).le (abs_nonneg t)]
  · linarith [Real.exp_pos (-2)]

private lemma G1_abs_le (t : ℝ) : |G1 t| ≤ 2 * Real.exp (-1) * |t| + Real.exp (-2) / 2 := by
  have hlo := G1_ge_linear t
  have hhi : G1 t ≤ Real.exp (-2) / 2 := by
    unfold G1
    split_ifs with h1c
    · rcases eq_or_lt_of_le (abs_nonneg t) with h0 | hpos
      · have ht0 : t = 0 := abs_eq_zero.mp h0.symm
        subst ht0; simp; positivity
      · have hlog : Real.log |t| ≤ 0 :=
          Real.log_nonpos (abs_nonneg t) (le_trans h1c exp_neg_one_lt_one.le)
        have : t ^ 2 * (Real.log |t| - 1 / 2) ≤ 0 := by nlinarith [sq_nonneg t]
        linarith [Real.exp_pos (-2)]
    · linarith [mul_nonneg (show (0 : ℝ) ≤ 2 * Real.exp (-1) by positivity) (abs_nonneg t)]
  rw [abs_le]
  constructor <;> linarith [Real.exp_pos (-2),
    mul_nonneg (show (0 : ℝ) ≤ 2 * Real.exp (-1) by positivity) (abs_nonneg t)]

private lemma hasDerivAt_G1_zero : HasDerivAt G1 (g1 0) 0 := by
  have hh0 : g1 0 = 0 := by simp [g1, (Real.exp_pos (-1)).le]
  have hG0 : G1 0 = 0 := by simp [G1, (Real.exp_pos (-1)).le]
  rw [hh0, hasDerivAt_iff_tendsto_slope_zero]
  have hlim : Filter.Tendsto (fun t : ℝ => 2 * Real.sqrt |t| + |t| / 2) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have hcont : Continuous (fun t : ℝ => 2 * Real.sqrt |t| + |t| / 2) := by fun_prop
    have h1 := hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := {0}ᶜ))
    simpa using h1
  apply squeeze_zero_norm' (a := fun t : ℝ => 2 * Real.sqrt |t| + |t| / 2) _ hlim
  have hev : Set.Ioo (-Real.exp (-1)) (Real.exp (-1)) ∈ nhds (0 : ℝ) :=
    Ioo_mem_nhds (by linarith [Real.exp_pos (-1)]) (Real.exp_pos (-1))
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with t ht hne
  have hne0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp hne
  have habs_le : |t| ≤ Real.exp (-1) := le_of_lt (abs_lt.mpr ht)
  have habs_pos : 0 < |t| := abs_pos.mpr hne0
  have hGeq : G1 (0 + t) = t ^ 2 * (Real.log |t| - 1 / 2) := by
    rw [zero_add]; unfold G1; rw [if_pos habs_le]
  rw [hGeq, hG0, sub_zero, smul_eq_mul, Real.norm_eq_abs]
  have hsimp : t⁻¹ * (t ^ 2 * (Real.log |t| - 1 / 2)) = t * Real.log |t| - t / 2 := by
    field_simp
  rw [hsimp]
  have htri : |t * Real.log (|t|) - t / 2| ≤ |t * Real.log (|t|)| + |t / 2| := by
    simpa [sub_eq_add_neg] using abs_add_le (t * Real.log (|t|)) (-(t / 2))
  have h1 : |t * Real.log (|t|)| = abs (|t| * Real.log (|t|)) := by
    rw [abs_mul, abs_mul, abs_abs]
  have h2 : abs (|t| * Real.log (|t|)) ≤ 2 * Real.sqrt |t| :=
    abs_mul_log_le_two_sqrt habs_pos (le_trans habs_le exp_neg_one_lt_one.le)
  have h3 : |t / 2| = |t| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma hasDerivAt_G1_inner {t : ℝ} (htpos : 0 < t) :
    HasDerivAt (fun s : ℝ => s ^ 2 * (Real.log s - 1 / 2)) (2 * t * Real.log t) t := by
  have hd1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hd2 : HasDerivAt (fun s : ℝ => Real.log s - 1 / 2) t⁻¹ t :=
    (Real.hasDerivAt_log htpos.ne').sub_const (1 / 2)
  have hd := hd1.mul hd2
  have hval : 2 * t * (Real.log t - 1 / 2) + t ^ 2 * t⁻¹ = 2 * t * Real.log t := by
    have hne := htpos.ne'
    field_simp
    ring
  rw [hval] at hd
  exact hd

private lemma hasDerivAt_G1_nonneg {t : ℝ} (ht : 0 ≤ t) : HasDerivAt G1 (g1 t) t := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · exact hasDerivAt_G1_zero
  rcases lt_trichotomy t (Real.exp (-1)) with hlt | heq | hgt
  · have haux := hasDerivAt_G1_inner htpos
    have hev : G1 =ᶠ[nhds t] (fun s : ℝ => s ^ 2 * (Real.log s - 1 / 2)) := by
      filter_upwards [Ioo_mem_nhds htpos hlt] with s hs
      unfold G1
      rw [abs_of_pos hs.1, if_pos hs.2.le]
    have hval : g1 t = 2 * t * Real.log t := by
      unfold g1; rw [abs_of_pos htpos, if_pos hlt.le]
    rw [hval]
    exact haux.congr_of_eventuallyEq hev
  · subst heq
    have hval : g1 (Real.exp (-1)) = -2 * Real.exp (-1) := by
      unfold g1
      rw [abs_of_pos (Real.exp_pos (-1)), if_pos le_rfl, Real.log_exp]
      ring
    rw [hval]
    have hleft : HasDerivWithinAt G1 (-2 * Real.exp (-1)) (Set.Iic (Real.exp (-1))) (Real.exp (-1)) := by
      have haux := hasDerivAt_G1_inner (Real.exp_pos (-1))
      rw [Real.log_exp, show 2 * Real.exp (-1) * (-1) = -2 * Real.exp (-1) by ring] at haux
      apply haux.hasDerivWithinAt.congr_of_eventuallyEq
      · have hmem : Set.Ioi (0 : ℝ) ∈ nhds (Real.exp (-1)) := Ioi_mem_nhds (Real.exp_pos (-1))
        filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with s hspos hsle
        unfold G1
        rw [abs_of_pos (Set.mem_Ioi.mp hspos), if_pos (Set.mem_Iic.mp hsle)]
      · unfold G1
        rw [abs_of_pos (Real.exp_pos (-1)), if_pos le_rfl]
    have hright : HasDerivWithinAt G1 (-2 * Real.exp (-1)) (Set.Ici (Real.exp (-1))) (Real.exp (-1)) := by
      have haux : HasDerivAt (fun s : ℝ => -2 * Real.exp (-1) * s + Real.exp (-2) / 2)
          (-2 * Real.exp (-1)) (Real.exp (-1)) := by
        simpa using ((hasDerivAt_id (Real.exp (-1))).const_mul (-2 * Real.exp (-1))).add_const
          (Real.exp (-2) / 2)
      apply haux.hasDerivWithinAt.congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin] with s hsge
        have hsge' : Real.exp (-1) ≤ s := Set.mem_Ici.mp hsge
        have hspos : 0 < s := lt_of_lt_of_le (Real.exp_pos (-1)) hsge'
        unfold G1
        rw [abs_of_pos hspos]
        split_ifs with hle
        · have hseq : s = Real.exp (-1) := le_antisymm hle hsge'
          rw [hseq, Real.log_exp, exp_neg_one_sq]
          have : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by rw [← sq, exp_neg_one_sq]
          linarith
        · rfl
      · unfold G1
        rw [abs_of_pos (Real.exp_pos (-1)), if_pos le_rfl, Real.log_exp, exp_neg_one_sq]
        have : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by rw [← sq, exp_neg_one_sq]
        linarith
    have hunion := hleft.union hright
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · have haux : HasDerivAt (fun s : ℝ => -2 * Real.exp (-1) * s + Real.exp (-2) / 2)
        (-2 * Real.exp (-1)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-2 * Real.exp (-1))).add_const (Real.exp (-2) / 2)
    have hev : G1 =ᶠ[nhds t] (fun s : ℝ => -2 * Real.exp (-1) * s + Real.exp (-2) / 2) := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      have hspos : 0 < s := lt_trans (Real.exp_pos (-1)) hs
      unfold G1
      rw [abs_of_pos hspos, if_neg (not_le.mpr hs)]
    have hval : g1 t = -2 * Real.exp (-1) := by
      unfold g1
      rw [abs_of_pos htpos, if_neg (not_le.mpr hgt), if_pos htpos.le]
    rw [hval]
    exact haux.congr_of_eventuallyEq hev

private lemma hasDerivAt_G1 (t : ℝ) : HasDerivAt G1 (g1 t) t := by
  by_cases ht : 0 ≤ t
  · exact hasDerivAt_G1_nonneg ht
  · have hnt : 0 ≤ -t := by linarith
    have hd := (hasDerivAt_G1_nonneg hnt).comp t (hasDerivAt_neg t)
    have hcomp : G1 ∘ Neg.neg = G1 := funext G1_even
    rw [hcomp, g1_odd] at hd
    simpa using hd

private lemma hasDerivAt_phi {u : ℝ} (hupos : 0 < u) :
    HasDerivAt phi (-2 * Real.log u - 2) u := by
  have h1 : HasDerivAt (fun x : ℝ => -2 * x) (-2) u := by
    simpa using (hasDerivAt_id u).const_mul (-2)
  have h2 := h1.mul (Real.hasDerivAt_log hupos.ne')
  have hval : -2 * Real.log u + -2 * u * u⁻¹ = -2 * Real.log u - 2 := by
    have hne := hupos.ne'
    field_simp
    ring
  rw [hval] at h2
  exact h2

private lemma phi_mono : MonotoneOn phi (Set.Icc 0 (Real.exp (-1))) := by
  have hcont : ContinuousOn phi (Set.Icc 0 (Real.exp (-1))) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hupos
    · rw [ContinuousWithinAt, phi]
      simp only [mul_zero, zero_mul]
      have hlim : Filter.Tendsto (fun x : ℝ => 4 * Real.sqrt |x|)
          (nhdsWithin 0 (Set.Icc 0 (Real.exp (-1)))) (nhds 0) := by
        have hc : Continuous (fun x : ℝ => 4 * Real.sqrt |x|) := by fun_prop
        have h1 := hc.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Icc 0 (Real.exp (-1))))
        simpa using h1
      apply squeeze_zero_norm' _ hlim
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [Real.norm_eq_abs, phi]
      rcases eq_or_lt_of_le hx.1 with rfl | hxpos
      · simp
      · have h1 := abs_mul_log_le_two_sqrt hxpos (le_trans hx.2 exp_neg_one_lt_one.le)
        rw [abs_of_pos hxpos]
        have h2 : |-2 * x * Real.log x| = 2 * |x * Real.log x| := by
          rw [mul_assoc, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
    · have hc : ContinuousAt phi u := by
        unfold phi
        exact (continuousAt_const.mul continuousAt_id).mul (Real.continuousAt_log hupos.ne')
      exact hc.continuousWithinAt
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.exp (-1))) hcont
  · intro u hu
    rw [interior_Icc] at hu
    exact (hasDerivAt_phi hu.1).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    rw [(hasDerivAt_phi hu.1).deriv]
    have hlog : Real.log u ≤ -1 := by
      have := Real.log_le_log hu.1 hu.2.le
      rwa [Real.log_exp] at this
    linarith

private lemma phi_sub_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.exp (-1)) :
    phi b - phi a ≤ phi (b - a) := by
  rcases eq_or_lt_of_le ha with rfl | hapos
  · simp [phi]
  rcases eq_or_lt_of_le hab with rfl | hablt
  · simp [phi]
  have hbpos : 0 < b := lt_trans hapos hablt
  have hdiff : 0 < b - a := sub_pos.mpr hablt
  have h1 : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div hapos).mpr hab)
  have h2 : 0 ≤ Real.log (b / (b - a)) := Real.log_nonneg ((one_le_div hdiff).mpr (by linarith))
  rw [Real.log_div hbpos.ne' hapos.ne'] at h1
  rw [Real.log_div hbpos.ne' hdiff.ne'] at h2
  unfold phi
  nlinarith

private lemma g1_nonneg_eq_neg_phi {u : ℝ} (hu : 0 ≤ u) :
    g1 u = -phi (min u (Real.exp (-1))) := by
  unfold g1 phi
  rw [abs_of_nonneg hu]
  split_ifs with h1c
  · rw [min_eq_left h1c]; ring
  · rw [min_eq_right (le_of_not_ge h1c), Real.log_exp]; ring

private lemma g1_modulus_small {s t : ℝ} (hd : |s - t| ≤ Real.exp (-1)) :
    |g1 s - g1 t| ≤ 2 * phi |s - t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm (g1 s), abs_sub_comm s]
    exact this (by rwa [abs_sub_comm]) (le_of_not_ge hst)
  have hdel : |s - t| = t - s := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
  rw [hdel] at hd ⊢
  have hdel_nn : 0 ≤ t - s := sub_nonneg.mpr hst
  have hphi_nn : 0 ≤ phi (t - s) := by
    have h0 := phi_mono ⟨le_rfl, (Real.exp_pos (-1)).le⟩ ⟨hdel_nn, hd⟩ hdel_nn
    simpa [phi] using h0
  by_cases hs : 0 ≤ s
  · have ht : 0 ≤ t := le_trans hs hst
    rw [g1_nonneg_eq_neg_phi hs, g1_nonneg_eq_neg_phi ht]
    let s' := min s (Real.exp (-1))
    let t' := min t (Real.exp (-1))
    have hs'0 : 0 ≤ s' := le_min hs (Real.exp_pos (-1)).le
    have hst' : s' ≤ t' := min_le_min_right _ hst
    have ht'e : t' ≤ Real.exp (-1) := min_le_right _ _
    have hdiff_le : t' - s' ≤ t - s := by
      dsimp [s', t']
      rcases le_total s (Real.exp (-1)) with h1 | h1 <;>
      rcases le_total t (Real.exp (-1)) with h2 | h2
      · rw [min_eq_left h1, min_eq_left h2]
      · rw [min_eq_left h1, min_eq_right h2]; linarith
      · rw [min_eq_right h1, min_eq_left h2]; linarith
      · rw [min_eq_right h1, min_eq_right h2]; linarith
    have hmono1 : phi s' ≤ phi t' :=
      phi_mono ⟨hs'0, le_trans hst' ht'e⟩ ⟨le_trans hs'0 hst', ht'e⟩ hst'
    have hmono2 : phi (t' - s') ≤ phi (t - s) :=
      phi_mono ⟨sub_nonneg.mpr hst', le_trans hdiff_le hd⟩ ⟨hdel_nn, hd⟩ hdiff_le
    have hsub := phi_sub_le hs'0 hst' ht'e
    have habs : |-phi s' - -phi t'| = phi t' - phi s' := by
      rw [show -phi s' - -phi t' = phi t' - phi s' by ring, abs_of_nonneg (sub_nonneg.mpr hmono1)]
    rw [habs]
    linarith
  · by_cases ht : t ≤ 0
    · have h1 : |g1 s - g1 t| = |g1 (-t) - g1 (-s)| := by
        rw [g1_odd t, g1_odd s]
        rw [show -g1 t - -g1 s = g1 s - g1 t by ring]
      rw [h1]
      have hnt : 0 ≤ -t := by linarith
      have hns : 0 ≤ -s := by linarith
      have hnt_le : -t ≤ -s := by linarith
      rw [g1_nonneg_eq_neg_phi hnt, g1_nonneg_eq_neg_phi hns]
      let a' := min (-t) (Real.exp (-1))
      let b' := min (-s) (Real.exp (-1))
      have ha'0 : 0 ≤ a' := le_min hnt (Real.exp_pos (-1)).le
      have hab' : a' ≤ b' := min_le_min_right _ hnt_le
      have hb'e : b' ≤ Real.exp (-1) := min_le_right _ _
      have hdiff_le : b' - a' ≤ t - s := by
        dsimp [a', b']
        rcases le_total (-t) (Real.exp (-1)) with h1 | h1 <;>
        rcases le_total (-s) (Real.exp (-1)) with h2 | h2
        · rw [min_eq_left h1, min_eq_left h2]; linarith
        · rw [min_eq_left h1, min_eq_right h2]; linarith
        · rw [min_eq_right h1, min_eq_left h2]; linarith
        · rw [min_eq_right h1, min_eq_right h2]; linarith
      have hmono1 : phi a' ≤ phi b' :=
        phi_mono ⟨ha'0, le_trans hab' hb'e⟩ ⟨le_trans ha'0 hab', hb'e⟩ hab'
      have hmono2 : phi (b' - a') ≤ phi (t - s) :=
        phi_mono ⟨sub_nonneg.mpr hab', le_trans hdiff_le hd⟩ ⟨hdel_nn, hd⟩ hdiff_le
      have hsub := phi_sub_le ha'0 hab' hb'e
      have habs : |-phi a' - -phi b'| = phi b' - phi a' := by
        rw [show -phi a' - -phi b' = phi b' - phi a' by ring, abs_of_nonneg (sub_nonneg.mpr hmono1)]
      rw [habs]
      linarith
    · push Not at hs ht
      have hns_pos : 0 ≤ -s := by linarith
      have hns_le : -s ≤ t - s := by linarith
      have ht_le : t ≤ t - s := by linarith
      have hns_e : -s ≤ Real.exp (-1) := le_trans hns_le hd
      have ht_e : t ≤ Real.exp (-1) := le_trans ht_le hd
      have h1s : g1 s = phi (-s) := by
        have := g1_odd s
        have h2 := g1_nonneg_eq_neg_phi hns_pos
        rw [min_eq_left hns_e] at h2
        linarith
      have h1t : g1 t = -phi t := by
        have h2 := g1_nonneg_eq_neg_phi ht.le
        rw [min_eq_left ht_e] at h2
        exact h2
      rw [h1s, h1t, sub_neg_eq_add]
      have hm1 : phi (-s) ≤ phi (t - s) := phi_mono ⟨hns_pos, hns_e⟩ ⟨hdel_nn, hd⟩ hns_le
      have hm2 : phi t ≤ phi (t - s) := phi_mono ⟨ht.le, ht_e⟩ ⟨hdel_nn, hd⟩ ht_le
      have hp1 : 0 ≤ phi (-s) := by
        simpa [phi] using phi_mono ⟨le_rfl, (Real.exp_pos (-1)).le⟩ ⟨hns_pos, hns_e⟩ hns_pos
      have hp2 : 0 ≤ phi t := by
        simpa [phi] using phi_mono ⟨le_rfl, (Real.exp_pos (-1)).le⟩ ⟨ht.le, ht_e⟩ ht.le
      rw [abs_of_nonneg (add_nonneg hp1 hp2)]
      linarith

private lemma psi_le_self (u : ℝ) (hu : 0 ≤ u) : u ≤ psi u := by
  unfold psi
  dsimp only
  set α := Real.exp (-(1 + Real.sqrt 2))
  have hsq2 : 1 < Real.sqrt 2 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  split_ifs with h1 h2
  · linarith
  · push Not at h1
    have hlog : Real.log u ≤ -(1 + Real.sqrt 2) := by
      have := Real.log_le_log h1 h2
      rwa [Real.log_exp] at this
    have hsq_ge : 1 ≤ (Real.log u) ^ 2 := by nlinarith
    nlinarith
  · have hlogα : Real.log α = -(1 + Real.sqrt 2) := Real.log_exp _
    have hαpos : 0 < α := Real.exp_pos _
    rw [hlogα]
    nlinarith

private lemma hasDerivAt_x_log_sq {x : ℝ} (hxpos : 0 < x) :
    HasDerivAt (fun t : ℝ => t * (Real.log t) ^ 2) ((Real.log x) ^ 2 + 2 * Real.log x) x := by
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hxpos.ne'
  have hsq : HasDerivAt (fun t : ℝ => Real.log t * Real.log t) (x⁻¹ * Real.log x + Real.log x * x⁻¹) x :=
    hlog.mul hlog
  have hprod := (hasDerivAt_id x).mul hsq
  have hfn : (fun t : ℝ => t * (Real.log t) ^ 2) = (fun t : ℝ => id t * (Real.log t * Real.log t)) := by
    funext t; simp [sq]
  have hval : 1 * (Real.log x * Real.log x) + id x * (x⁻¹ * Real.log x + Real.log x * x⁻¹) =
      (Real.log x) ^ 2 + 2 * Real.log x := by
    have hne := hxpos.ne'
    dsimp only [id]
    field_simp
    ring
  rw [hfn, ← hval]
  exact hprod

private lemma psi_mono : MonotoneOn psi (Set.Ici 0) := by
  set α := Real.exp (-(1 + Real.sqrt 2))
  have hαpos : 0 < α := Real.exp_pos _
  have hsq2 : 1 < Real.sqrt 2 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hpsi_alpha : α * (Real.log α) ^ 2 = α - 2 * α * Real.log α := by
    have hlogα : Real.log α = -(1 + Real.sqrt 2) := Real.log_exp _
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [hlogα]
    nlinarith
  have hmono_left : MonotoneOn (fun x : ℝ => x * (Real.log x) ^ 2) (Set.Ioc 0 α) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 α)
    · intro x hx
      have hc : ContinuousAt (fun x : ℝ => x * (Real.log x) ^ 2) x :=
        continuousAt_id.mul ((Real.continuousAt_log hx.1.ne').pow 2)
      exact hc.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      exact (hasDerivAt_x_log_sq hx.1).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(hasDerivAt_x_log_sq hx.1).deriv]
      have hlog : Real.log x ≤ -(1 + Real.sqrt 2) := by
        have := Real.log_le_log hx.1 hx.2.le
        rwa [Real.log_exp] at this
      nlinarith
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hxpos
  · have h0 : psi 0 = 0 := by simp [psi]
    rw [h0]
    unfold psi; dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · positivity
    · have hlogα : Real.log α = -(1 + Real.sqrt 2) := Real.log_exp _
      rw [hlogα]; nlinarith
  · have hypos : 0 < y := lt_of_lt_of_le hxpos hxy
    by_cases hxa : x ≤ α
    · by_cases hya : y ≤ α
      · unfold psi; dsimp only
        rw [if_neg (not_le.mpr hxpos), if_pos hxa, if_neg (not_le.mpr hypos), if_pos hya]
        exact hmono_left ⟨hxpos, hxa⟩ ⟨hypos, hya⟩ hxy
      · unfold psi; dsimp only
        rw [if_neg (not_le.mpr hxpos), if_pos hxa, if_neg (not_le.mpr hypos), if_neg hya]
        have h1 : x * (Real.log x) ^ 2 ≤ α * (Real.log α) ^ 2 :=
          hmono_left ⟨hxpos, hxa⟩ ⟨hαpos, le_rfl⟩ hxa
        linarith [lt_of_not_ge hya]
    · have hya : ¬ y ≤ α := fun h => hxa (le_trans hxy h)
      unfold psi; dsimp only
      rw [if_neg (not_le.mpr hxpos), if_neg hxa, if_neg (not_le.mpr hypos), if_neg hya]
      linarith

private lemma g1_sq_le_psi : ∃ K : ℝ, 0 < K ∧ ∀ s t : ℝ, (g1 s - g1 t) ^ 2 ≤ K * psi ((s - t) ^ 2) := by
  set α := Real.exp (-(1 + Real.sqrt 2))
  have hαpos : 0 < α := Real.exp_pos _
  have hsq2 : 1 < Real.sqrt 2 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hα_lt : α < Real.exp (-2) := by
    apply Real.exp_lt_exp.mpr
    linarith
  let K : ℝ := max 4 (16 * Real.exp (-2) / α)
  have hKpos : 0 < K := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨K, hKpos, ?_⟩
  intro s t
  by_cases hst : s = t
  · subst hst; simp [psi]
  have hsq_pos : 0 < (s - t) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hst)
  by_cases hle : (s - t) ^ 2 ≤ α
  · have habs_le : |s - t| ≤ Real.exp (-1) := by
      have h1 : |s - t| ^ 2 ≤ Real.exp (-1) ^ 2 := by
        rw [sq_abs, exp_neg_one_sq]
        exact le_trans hle hα_lt.le
      nlinarith [abs_nonneg (s - t), Real.exp_pos (-1)]
    have hmod := g1_modulus_small habs_le
    have hphi_eq : 2 * phi |s - t| = -2 * |s - t| * Real.log ((s - t) ^ 2) := by
      unfold phi
      rw [← sq_abs, Real.log_pow]
      push_cast
      ring
    rw [hphi_eq] at hmod
    have hsq_le : (g1 s - g1 t) ^ 2 ≤ 4 * ((s - t) ^ 2 * (Real.log ((s - t) ^ 2)) ^ 2) := by
      have hsqeq : (g1 s - g1 t) ^ 2 = |g1 s - g1 t| ^ 2 := (sq_abs _).symm
      rw [hsqeq]
      have h2 : |g1 s - g1 t| ^ 2 ≤ (-2 * |s - t| * Real.log ((s - t) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hmod 2
      have h3 : (-2 * |s - t| * Real.log ((s - t) ^ 2)) ^ 2 =
          4 * ((s - t) ^ 2 * (Real.log ((s - t) ^ 2)) ^ 2) := by
        have : |s - t| ^ 2 = (s - t) ^ 2 := sq_abs _
        calc (-2 * |s - t| * Real.log ((s - t) ^ 2)) ^ 2
            = 4 * |s - t| ^ 2 * (Real.log ((s - t) ^ 2)) ^ 2 := by ring
          _ = 4 * ((s - t) ^ 2 * (Real.log ((s - t) ^ 2)) ^ 2) := by rw [this]; ring
      linarith
    have hpsi_eq : psi ((s - t) ^ 2) = (s - t) ^ 2 * (Real.log ((s - t) ^ 2)) ^ 2 := by
      unfold psi; dsimp only
      rw [if_neg (not_le.mpr hsq_pos), if_pos hle]
    rw [hpsi_eq]
    have hK4 : 4 ≤ K := le_max_left _ _
    have hterm_nn : 0 ≤ (s - t) ^ 2 * (Real.log ((s - t) ^ 2)) ^ 2 := by positivity
    nlinarith
  · have hbound : |g1 s - g1 t| ≤ 4 * Real.exp (-1) := by
      have := abs_sub_le (g1 s) 0 (g1 t)
      rw [sub_zero, zero_sub, abs_neg] at this
      linarith [abs_g1_le s, abs_g1_le t]
    have hsq_b : (g1 s - g1 t) ^ 2 ≤ 16 * Real.exp (-2) := by
      have hsqeq : (g1 s - g1 t) ^ 2 = |g1 s - g1 t| ^ 2 := (sq_abs _).symm
      rw [hsqeq]
      have h2 := pow_le_pow_left₀ (abs_nonneg _) hbound 2
      have h3 : (4 * Real.exp (-1)) ^ 2 = 16 * Real.exp (-2) := by
        rw [mul_pow, exp_neg_one_sq]; norm_num
      linarith
    have hpsi_ge : α ≤ psi ((s - t) ^ 2) :=
      le_trans (le_of_not_ge hle) (psi_le_self _ (sq_nonneg _))
    have hK2 : 16 * Real.exp (-2) / α ≤ K := le_max_right _ _
    have hmul : 16 * Real.exp (-2) ≤ K * α := by
      rwa [div_le_iff₀ hαpos] at hK2
    nlinarith

theorem w_main : ∀ (d : ℕ), 0 < d →
    ∃ V : EuclideanSpace ℝ (Fin d) → ℝ,
      Differentiable ℝ V ∧
      ¬ ConvexOn ℝ Set.univ V ∧
      MeasureTheory.Integrable (fun x => Real.exp (-V x)) ∧
      (∃ C : ℝ, 0 < C ∧
        (∀ x, -C ≤ V x ∧ |V x| + ‖gradient V x‖ ^ 2 ≤ C * (1 + ‖x‖ ^ 2)) ∧
        (∀ x y, ‖gradient V x - gradient V y‖ ^ 2 ≤ C * psi (‖x - y‖ ^ 2))) ∧
      ¬ LocallyLipschitz (gradient V) := by
  intro d hd
  let i0 : Fin d := ⟨0, hd⟩
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he0_apply : ∀ x : EuclideanSpace ℝ (Fin d), inner ℝ e0 x = x i0 := by
    intro x
    simp [e0, EuclideanSpace.inner_single_left]
  let V : EuclideanSpace ℝ (Fin d) → ℝ := fun x => ‖x‖ ^ 2 + G1 (x i0)
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin d),
      HasGradientAt V ((2 : ℝ) • x + g1 (x i0) • e0) x := by
    intro x
    rw [hasGradientAt_iff_hasFDerivAt]
    have hf1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) ((2 : ℝ) • x)) x := by
      have hraw := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
      have heq_f : (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2) =
          (fun y : EuclideanSpace ℝ (Fin d) => inner ℝ (id y) (id y)) := by
        funext y; exact (real_inner_self_eq_norm_sq y).symm
      have heq_d : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) ((2 : ℝ) • x) =
          (fderivInnerCLM ℝ (id x, id x)).comp
            ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod
              (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) := by
        ext v
        simp [InnerProductSpace.toDual_apply_apply, real_inner_comm, two_mul]
      rw [heq_f, heq_d]
      exact hraw
    have hf2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => G1 (y i0))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (g1 (x i0) • e0)) x := by
      have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => y i0) (innerSL ℝ e0) x := by
        have heq : (fun y : EuclideanSpace ℝ (Fin d) => y i0) = (innerSL ℝ e0 : _ → _) := by
          funext y; exact (he0_apply y).symm
        rw [heq]
        exact (innerSL ℝ e0).hasFDerivAt
      have hcomp := (hasDerivAt_G1 (x i0)).comp_hasFDerivAt x hlin
      have heq_d : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (g1 (x i0) • e0) =
          g1 (x i0) • innerSL ℝ e0 := by
        ext v
        simp [InnerProductSpace.toDual_apply_apply]
      rw [heq_d]
      exact hcomp
    have hsum := hf1.add hf2
    rw [← map_add] at hsum
    exact hsum
  have hgrad_eq : ∀ x, gradient V x = (2 : ℝ) • x + g1 (x i0) • e0 := fun x => (hgrad x).gradient
  have hdiff : Differentiable ℝ V := fun x => (hgrad x).differentiableAt
  have hnonconv : ¬ ConvexOn ℝ Set.univ V := by
    intro hconv
    let a : EuclideanSpace ℝ (Fin d) := Real.exp (-1) • e0
    let b : EuclideanSpace ℝ (Fin d) := (-Real.exp (-1)) • e0
    have hineq := hconv.2 (Set.mem_univ a) (Set.mem_univ b)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have hmid : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = 0 := by
      dsimp [a, b]
      rw [smul_smul, smul_smul, ← add_smul]
      norm_num
    have hV0 : V 0 = 0 := by simp [V, G1, (Real.exp_pos (-1)).le]
    have ha_i0 : a i0 = Real.exp (-1) := by simp [a, e0]
    have hb_i0 : b i0 = -Real.exp (-1) := by simp [b, e0]
    have ha_norm : ‖a‖ = Real.exp (-1) := by
      rw [norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-1))]
    have hb_norm : ‖b‖ = Real.exp (-1) := by
      rw [norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos (-1))]
    have hVa : V a = -(1 / 2) * Real.exp (-2) := by
      dsimp [V]
      rw [ha_norm, ha_i0]
      unfold G1
      rw [abs_of_pos (Real.exp_pos (-1)), if_pos le_rfl, Real.log_exp, exp_neg_one_sq]
      ring
    have hVb : V b = -(1 / 2) * Real.exp (-2) := by
      dsimp [V]
      rw [hb_norm, hb_i0, G1_even]
      unfold G1
      rw [abs_of_pos (Real.exp_pos (-1)), if_pos le_rfl, Real.log_exp, exp_neg_one_sq]
      ring
    rw [hmid, hV0, hVa, hVb] at hineq
    simp only [smul_eq_mul] at hineq
    linarith [Real.exp_pos (-2)]
  have hV_lb : ∀ x : EuclideanSpace ℝ (Fin d), (1 / 2) * ‖x‖ ^ 2 - 2 * Real.exp (-2) ≤ V x := by
    intro x
    have h1 := G1_ge_linear (x i0)
    have h2 : |x i0| ≤ ‖x‖ := by
      simpa using PiLp.norm_apply_le x i0
    have h3 : 2 * Real.exp (-1) * |x i0| ≤ (1 / 2) * ‖x‖ ^ 2 + 2 * Real.exp (-2) := by
      have hsq : 0 ≤ (|x i0| - 2 * Real.exp (-1)) ^ 2 := sq_nonneg _
      have h4 : |x i0| ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      have h5 : (2 * Real.exp (-1)) ^ 2 = 4 * Real.exp (-2) := by
        rw [mul_pow, exp_neg_one_sq]; norm_num
      nlinarith
    dsimp [V]
    linarith
  have hint : MeasureTheory.Integrable (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-V x)) := by
    have hgauss_pi : MeasureTheory.Integrable
        (fun x : Fin d → ℝ => ∏ i : Fin d, Real.exp (-(1 / 2) * (x i) ^ 2)) :=
      MeasureTheory.Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq (by norm_num))
    have hgauss_euc : MeasureTheory.Integrable
        (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-(1 / 2) * ‖x‖ ^ 2)) := by
      have hmp := PiLp.volume_preserving_ofLp (Fin d)
      have h1 : MeasureTheory.Integrable
          ((fun y : Fin d → ℝ => ∏ i : Fin d, Real.exp (-(1 / 2) * (y i) ^ 2)) ∘
            (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)) :=
        (hmp.integrable_comp_emb
          (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding).mpr hgauss_pi
      refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Function.comp_apply, ← Real.exp_sum]
      congr 1
      rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    have hdom : MeasureTheory.Integrable
        (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (2 * Real.exp (-2)) * Real.exp (-(1 / 2) * ‖x‖ ^ 2)) :=
      hgauss_euc.const_mul _
    refine hdom.mono' (Continuous.aestronglyMeasurable (by exact Real.continuous_exp.comp hdiff.continuous.neg))
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hV_lb x])
  have hC : ∃ C : ℝ, 0 < C ∧
      (∀ x, -C ≤ V x ∧ |V x| + ‖gradient V x‖ ^ 2 ≤ C * (1 + ‖x‖ ^ 2)) ∧
      (∀ x y, ‖gradient V x - gradient V y‖ ^ 2 ≤ C * psi (‖x - y‖ ^ 2)) := by
    obtain ⟨K, hKpos, hK⟩ := g1_sq_le_psi
    let C : ℝ := max (max 16 (2 * Real.exp (-2))) (8 + 2 * K)
    have hCpos : 0 < C := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _))
    refine ⟨C, hCpos, ?_, ?_⟩
    · intro x
      have he1_le : Real.exp (-1) ≤ 1 := exp_neg_one_lt_one.le
      have he2_le : Real.exp (-2) ≤ 1 := by
        rw [← exp_neg_one_sq]; nlinarith [Real.exp_pos (-1)]
      have hx0 : |x i0| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i0
      have hC1 : 2 * Real.exp (-2) ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
      have hC16 : 16 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
      constructor
      · linarith [hV_lb x, sq_nonneg ‖x‖]
      · have hVabs : |V x| ≤ ‖x‖ ^ 2 + 2 * Real.exp (-1) * |x i0| + Real.exp (-2) / 2 := by
          dsimp [V]
          have h1 := abs_add_le (‖x‖ ^ 2) (G1 (x i0))
          rw [abs_of_nonneg (sq_nonneg ‖x‖)] at h1
          linarith [G1_abs_le (x i0)]
        have hVabs2 : |V x| ≤ 2 * ‖x‖ ^ 2 + 2 := by
          have hsq : 2 * |x i0| ≤ ‖x‖ ^ 2 + 1 := by
            have : 0 ≤ (‖x‖ - 1) ^ 2 := sq_nonneg _
            nlinarith
          have : 2 * Real.exp (-1) * |x i0| ≤ 2 * |x i0| := by nlinarith [abs_nonneg (x i0)]
          linarith
        have hgnorm : ‖gradient V x‖ ≤ 2 * ‖x‖ + 2 * Real.exp (-1) := by
          rw [hgrad_eq x]
          calc ‖(2 : ℝ) • x + g1 (x i0) • e0‖
              ≤ ‖(2 : ℝ) • x‖ + ‖g1 (x i0) • e0‖ := norm_add_le _ _
            _ = 2 * ‖x‖ + |g1 (x i0)| := by
                rw [norm_smul, norm_smul, he0_norm, mul_one, Real.norm_eq_abs,
                  Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ ≤ 2 * ‖x‖ + 2 * Real.exp (-1) := by linarith [abs_g1_le (x i0)]
        have hgsq : ‖gradient V x‖ ^ 2 ≤ 8 * ‖x‖ ^ 2 + 8 := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) hgnorm 2
          have h2 : (2 * ‖x‖ + 2 * Real.exp (-1)) ^ 2 ≤ 8 * ‖x‖ ^ 2 + 8 * Real.exp (-1) ^ 2 := by
            nlinarith [sq_nonneg (2 * ‖x‖ - 2 * Real.exp (-1))]
          rw [exp_neg_one_sq] at h2
          linarith
        nlinarith [sq_nonneg ‖x‖]
    · intro x y
      have hdiff_grad : gradient V x - gradient V y =
          (2 : ℝ) • (x - y) + (g1 (x i0) - g1 (y i0)) • e0 := by
        rw [hgrad_eq x, hgrad_eq y, smul_sub, sub_smul]
        abel
      have hnorm_le : ‖gradient V x - gradient V y‖ ≤ 2 * ‖x - y‖ + |g1 (x i0) - g1 (y i0)| := by
        rw [hdiff_grad]
        calc ‖(2 : ℝ) • (x - y) + (g1 (x i0) - g1 (y i0)) • e0‖
            ≤ ‖(2 : ℝ) • (x - y)‖ + ‖(g1 (x i0) - g1 (y i0)) • e0‖ := norm_add_le _ _
          _ = 2 * ‖x - y‖ + |g1 (x i0) - g1 (y i0)| := by
              rw [norm_smul, norm_smul, he0_norm, mul_one, Real.norm_eq_abs,
                Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hsq_le : ‖gradient V x - gradient V y‖ ^ 2 ≤
          8 * ‖x - y‖ ^ 2 + 2 * (g1 (x i0) - g1 (y i0)) ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        have h2 : (2 * ‖x - y‖ + |g1 (x i0) - g1 (y i0)|) ^ 2 ≤
            8 * ‖x - y‖ ^ 2 + 2 * |g1 (x i0) - g1 (y i0)| ^ 2 := by
          nlinarith [sq_nonneg (2 * ‖x - y‖ - |g1 (x i0) - g1 (y i0)|)]
        rw [sq_abs] at h2
        linarith
      have hcoord : (x i0 - y i0) ^ 2 ≤ ‖x - y‖ ^ 2 := by
        have h1 : |x i0 - y i0| ≤ ‖x - y‖ := by
          simpa using PiLp.norm_apply_le (x - y) i0
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hpsi1 : ‖x - y‖ ^ 2 ≤ psi (‖x - y‖ ^ 2) := psi_le_self _ (sq_nonneg _)
      have hpsi2 : psi ((x i0 - y i0) ^ 2) ≤ psi (‖x - y‖ ^ 2) :=
        psi_mono (Set.mem_Ici.mpr (sq_nonneg _)) (Set.mem_Ici.mpr (sq_nonneg _)) hcoord
      have hg1 := hK (x i0) (y i0)
      have hC_ge : 8 + 2 * K ≤ C := le_max_right _ _
      have hpsi_nn : 0 ≤ psi (‖x - y‖ ^ 2) := le_trans (sq_nonneg _) hpsi1
      nlinarith
  have hnotlip : ¬ LocallyLipschitz (gradient V) := by
    intro hloc
    obtain ⟨K, s, hs, hlip⟩ := hloc 0
    obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.mp hs
    let t : ℝ := min (min (δ / 2) (Real.exp (-1))) (Real.exp (-((K : ℝ) + 2)))
    have htpos : 0 < t := lt_min (lt_min (by linarith) (Real.exp_pos (-1))) (Real.exp_pos _)
    have ht_lt_δ : t < δ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
    have ht_le_e : t ≤ Real.exp (-1) := le_trans (min_le_left _ _) (min_le_right _ _)
    have ht_le_K : t ≤ Real.exp (-((K : ℝ) + 2)) := min_le_right _ _
    let x : EuclideanSpace ℝ (Fin d) := t • e0
    have hx_mem : x ∈ s := hball (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, he0_norm, mul_one,
        Real.norm_eq_abs, abs_of_pos htpos]
      exact ht_lt_δ)
    have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ s := hball (Metric.mem_ball_self hδpos)
    have hdist := hlip.dist_le_mul x hx_mem 0 h0_mem
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at hdist
    have hx_norm : ‖x‖ = t := by
      rw [norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_of_pos htpos]
    have hg0 : gradient V 0 = 0 := by
      rw [hgrad_eq 0]; simp [g1, (Real.exp_pos (-1)).le]
    have hgx : gradient V x = (2 * t + 2 * t * Real.log t) • e0 := by
      rw [hgrad_eq x]
      have hxi0 : x i0 = t := by simp [x, e0]
      rw [hxi0]
      have hh : g1 t = 2 * t * Real.log t := by
        unfold g1; rw [abs_of_pos htpos, if_pos ht_le_e]
      rw [hh]
      dsimp [x]
      rw [smul_smul, ← add_smul]
    rw [hg0, sub_zero, hgx, hx_norm, norm_smul, he0_norm, mul_one, Real.norm_eq_abs] at hdist
    have hlog_le : Real.log t ≤ -((K : ℝ) + 2) := by
      have := Real.log_le_log htpos ht_le_K
      rwa [Real.log_exp] at this
    have hneg : 2 * t + 2 * t * Real.log t ≤ -2 * ((K : ℝ) + 1) * t := by
      nlinarith
    have hneg0 : 2 * t + 2 * t * Real.log t ≤ 0 := by
      have hKnn : (0 : ℝ) ≤ (K : ℝ) := NNReal.coe_nonneg K
      nlinarith
    rw [abs_of_nonpos hneg0] at hdist
    have hKnn : (0 : ℝ) ≤ (K : ℝ) := NNReal.coe_nonneg K
    nlinarith
  exact ⟨V, hdiff, hnonconv, hint, hC, hnotlip⟩

end OMA.S_mo_478579

theorem OMA.solution : type_of% @OMA.S_mo_478579.main := OMA.S_mo_478579.w_main
