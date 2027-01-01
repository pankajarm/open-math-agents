import OMAStatements.S_arxiv_2501_01976_c2
import Mathlib

namespace WaitU

open MeasureTheory Filter Topology OMA.S_arxiv_2501_01976_c2

variable {al gam : ℝ} {w W : ℝ → ℝ}

lemma W_cont (h : IsWaitingTime al gam w W) : ContinuousOn W (Set.Ici 0) := by
  intro t ht
  rcases eq_or_lt_of_le (Set.mem_Ici.1 ht) with e | e
  · rw [← e]; exact h.cont
  · exact (h.deriv t e).continuousAt.continuousWithinAt

lemma W_mono (h : IsWaitingTime al gam w W) : MonotoneOn W (Set.Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (W_cont h) ?_ ?_
  · intro t ht; rw [interior_Ici] at ht
    exact (h.deriv t ht).differentiableAt.differentiableWithinAt
  · intro t ht; rw [interior_Ici] at ht
    rw [(h.deriv t ht).deriv]; exact h.nonneg t ht

lemma W_bds (h : IsWaitingTime al gam w W) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ 1 - W t ∧ 1 - W t ≤ 1 := by
  constructor
  · refine sub_nonneg.2 (ge_of_tendsto h.total ?_)
    filter_upwards [eventually_ge_atTop t] with x hx
    exact W_mono h ht (ht.trans hx) hx
  · have := W_mono h (Set.mem_Ici.2 le_rfl) ht ht
    rw [h.zero] at this; linarith

lemma exp_int {s : ℝ} (hs : 0 < s) : IntegrableOn (fun t : ℝ => Real.exp (-(s * t))) (Set.Ioi 0) := by
  have := integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0
  refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp

lemma by_parts (h : IsWaitingTime al gam w W) {s : ℝ} (hs : 0 < s) :
    1 - laplace w s = s * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) * (1 - W t) := by
  have hW : AEStronglyMeasurable W (volume.restrict (Set.Ioi 0)) :=
    ((W_cont h).mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hexp : AEStronglyMeasurable (fun t : ℝ => Real.exp (-(s * t))) (volume.restrict (Set.Ioi 0)) :=
    (by fun_prop : Continuous fun t : ℝ => Real.exp (-(s * t))).aestronglyMeasurable
  have wint : IntegrableOn w (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg h.cont (fun t ht => h.deriv t ht) (fun t ht => h.nonneg t ht)
      h.total
  have i1 : IntegrableOn (fun t => Real.exp (-(s * t)) * w t) (Set.Ioi 0) := by
    refine Integrable.mono' wint (hexp.mul wint.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h1 : Real.exp (-(s * t)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := mul_pos hs (Set.mem_Ioi.1 ht); linarith)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (h.nonneg t ht))]
    exact mul_le_of_le_one_left (h.nonneg t ht) h1
  have i2 : IntegrableOn (fun t => Real.exp (-(s * t)) * (1 - W t)) (Set.Ioi 0) := by
    refine Integrable.mono' (exp_int hs) (hexp.mul (aestronglyMeasurable_const.sub hW)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hb := W_bds h (le_of_lt (Set.mem_Ioi.1 ht))
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hb.1)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le hb.2
  have i3 : IntegrableOn (fun t => s * (Real.exp (-(s * t)) * (1 - W t))) (Set.Ioi 0) := i2.const_mul s
  have hec : Continuous fun t : ℝ => Real.exp (-(s * t)) := by fun_prop
  have hlim : Tendsto (fun t => Real.exp (-(s * t)) * (W t - 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (-(s * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hs)
    simpa using h1.mul (h.total.sub_const 1)
  have key := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0)
    (f := fun t => Real.exp (-(s * t)) * (W t - 1))
    (f' := fun t => Real.exp (-(s * t)) * w t + s * (Real.exp (-(s * t)) * (1 - W t)))
    (hec.continuousWithinAt.mul (h.cont.sub continuousWithinAt_const)) (fun t ht => by
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (-(s * t))) (Real.exp (-(s * t)) * (-s)) t := by
        have := ((hasDerivAt_id t).const_mul s).neg.exp
        simpa using this
      refine (h1.mul ((h.deriv t ht).sub_const 1)).congr_deriv ?_
      ring) (i1.add i3) hlim
  rw [integral_add i1 i3, integral_const_mul] at key
  simp only [h.zero, mul_zero, neg_zero, Real.exp_zero] at key
  rw [laplace]; linarith

lemma limit (h0 : 0 < al) (h1 : al < 1) (hg : 0 < gam) (h : IsWaitingTime al gam w W) :
    Tendsto (fun s => (1 - laplace w s) / s ^ al) (𝓝[>] 0) (𝓝 (Real.Gamma (1 - al) * gam ^ al)) := by
  have hga : 0 < gam ^ al := Real.rpow_pos_of_pos hg _
  have tail : Tendsto (fun y => y ^ al * (1 - W y)) atTop (𝓝 (gam ^ al)) := by
    have := h.tail.mul_const (gam ^ al)
    rw [one_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    have hy' : 0 < y ^ al := Real.rpow_pos_of_pos hy _
    rw [Real.div_rpow hg.le hy.le]; field_simp
  obtain ⟨Y, hY0, hY⟩ : ∃ Y : ℝ, 0 < Y ∧ ∀ y, Y ≤ y → y ^ al * (1 - W y) ≤ gam ^ al + 1 := by
    obtain ⟨Y, hY⟩ := eventually_atTop.1 (tail.eventually_le_const (lt_add_one (gam ^ al)))
    exact ⟨max Y 1, by positivity, fun y hy => hY y ((le_max_left _ _).trans hy)⟩
  set C := gam ^ al + 1 + Y ^ al with hC
  have hYa : 0 < Y ^ al := Real.rpow_pos_of_pos hY0 _
  have bd : ∀ y, 0 < y → |y ^ al * (1 - W y)| ≤ C := by
    intro y hy
    have hb := W_bds h hy.le
    have hy' : 0 < y ^ al := Real.rpow_pos_of_pos hy _
    rw [abs_of_nonneg (mul_nonneg hy'.le hb.1)]
    rcases le_total Y y with e | e
    · have := hY y e; linarith
    · have : y ^ al ≤ Y ^ al := Real.rpow_le_rpow hy.le e h0.le
      nlinarith
  have eq : ∀ s : ℝ, 0 < s → (1 - laplace w s) / s ^ al =
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ (1 - al - 1) * ((x / s) ^ al * (1 - W (x / s))) := by
    intro s hs
    have hsa : 0 < s ^ al := Real.rpow_pos_of_pos hs _
    have hsub := integral_comp_mul_left_Ioi (fun x => Real.exp (-x) * (1 - W (x / s))) 0 hs
    rw [mul_zero] at hsub
    have e1 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) * (1 - W t) =
        s⁻¹ • ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * (1 - W (x / s)) := by
      rw [← hsub]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [mul_div_cancel_left₀ t hs.ne']
    rw [by_parts h hs, e1, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul, ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx' : 0 < x := hx
    have hxa : 0 < x ^ al := Real.rpow_pos_of_pos hx' _
    rw [Real.div_rpow hx'.le hs.le, show 1 - al - 1 = -al by ring, Real.rpow_neg hx'.le]
    field_simp
  have hgam : Real.Gamma (1 - al) * gam ^ al =
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ (1 - al - 1) * gam ^ al := by
    rw [integral_mul_const, ← Real.Gamma_eq_integral (by linarith)]
  rw [hgam]
  refine Tendsto.congr' (f₁ := fun s => ∫ x in Set.Ioi (0 : ℝ),
    Real.exp (-x) * x ^ (1 - al - 1) * ((x / s) ^ al * (1 - W (x / s)))) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs using (eq s hs).symm
  · refine tendsto_integral_filter_of_dominated_convergence
      (fun x => Real.exp (-x) * x ^ (1 - al - 1) * C) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : 0 < s := hs
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      have hq : ContinuousOn (fun x : ℝ => x / s) (Set.Ioi 0) := by fun_prop
      have hWc : ContinuousOn (fun x => W (x / s)) (Set.Ioi 0) :=
        (W_cont h).comp hq fun x hx => (div_pos (Set.mem_Ioi.1 hx) hs').le
      refine (ContinuousOn.mul (by fun_prop) (continuousOn_id.rpow_const fun x hx => Or.inl
        (Set.mem_Ioi.1 hx).ne')).mul ((hq.rpow_const fun x _ => Or.inr h0.le).mul
          (continuousOn_const.sub hWc))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : 0 < s := hs
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx' : 0 < x := hx
      have hp : 0 < Real.exp (-x) * x ^ (1 - al - 1) :=
        mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hx' _)
      rw [norm_mul, Real.norm_of_nonneg hp.le]
      exact mul_le_mul_of_nonneg_left (bd _ (div_pos hx' hs')) hp.le
    · exact (Real.GammaIntegral_convergent (by linarith)).mul_const C
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx' : 0 < x := hx
      refine Tendsto.const_mul _ (tail.comp ?_)
      have := tendsto_inv_nhdsGT_zero.const_mul_atTop hx'
      exact this.congr fun s => (div_eq_mul_inv x s).symm

lemma gamma_gt (h0 : 0 < al) (h1 : al < 1) : 1 < Real.Gamma (1 - al) := by
  have := Real.Gamma_strictAntiOn_Ioc (a := 1 - al) (b := 1) ⟨by linarith, by linarith⟩
    ⟨one_pos, le_rfl⟩ (by linarith)
  rwa [Real.Gamma_one] at this

lemma first (h0 : 0 < al) (hg : 0 < gam) :
    IsWaitingTime al gam (fun t => al / gam / (1 + t / gam) ^ (1 + al))
      (fun t => 1 - 1 / (1 + t / gam) ^ al) := by
  have hpos : ∀ t, 0 ≤ t → 0 < 1 + t / gam := fun t ht => by positivity
  have hd : ∀ t, 0 ≤ t → HasDerivAt (fun t => 1 - 1 / (1 + t / gam) ^ al)
      (al / gam / (1 + t / gam) ^ (1 + al)) t := by
    intro t ht
    have hp := hpos t ht
    have hpa : 0 < (1 + t / gam) ^ al := Real.rpow_pos_of_pos hp _
    have h1 : HasDerivAt (fun t => 1 + t / gam) (1 / gam) t :=
      ((hasDerivAt_id t).div_const gam).const_add 1
    have h2 := ((h1.rpow_const (p := al) (Or.inl hp.ne')).inv hpa.ne').const_sub 1
    simp only [one_div]
    refine h2.congr_deriv ?_
    rw [Real.rpow_sub hp, Real.rpow_add hp, Real.rpow_one]
    field_simp
  have hinf : Tendsto (fun t => 1 + t / gam) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_div_const hg)
  refine ⟨by simp, (hd 0 le_rfl).continuousAt.continuousWithinAt, fun t ht => hd t ht.le, ?_, ?_, ?_⟩
  · intro t ht
    have := Real.rpow_pos_of_pos (hpos t ht.le) (1 + al)
    positivity
  · have h2 := ((tendsto_rpow_atTop h0).comp hinf).inv_tendsto_atTop.const_sub 1
    simpa using h2
  · have h2 : Tendsto (fun t => (gam / t + 1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_id).add_const (1 : ℝ)
    have h3 := (h2.rpow_const (p := al) (Or.inl one_ne_zero)).inv₀ (by simp)
    rw [Real.one_rpow, inv_one] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have e : gam / t + 1 = (1 + t / gam) * (gam / t) := by field_simp
    have hq : 0 < gam / t := div_pos hg ht
    rw [e, Real.mul_rpow (hpos t ht.le).le hq.le, mul_inv]
    simp [div_eq_mul_inv]

end WaitU

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_01976_c2.main := by
  intro al gam h0 h1 hg
  have hga : 0 < gam ^ al := Real.rpow_pos_of_pos hg _
  have hG := WaitU.gamma_gt h0 h1
  refine ⟨fun w W h => ⟨WaitU.limit h0 h1 hg h, fun hcon => ?_⟩, by nlinarith, WaitU.first h0 hg⟩
  have hl := (WaitU.limit h0 h1 hg h).div_const (gam ^ al)
  have hcon2 := hcon.congr' (f₂ := fun s =>
      (1 - OMA.S_arxiv_2501_01976_c2.laplace w s) / s ^ al / gam ^ al) (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Real.mul_rpow hg.le (le_of_lt hs), div_div, mul_comm])
  have := tendsto_nhds_unique hl hcon2
  rw [mul_div_cancel_right₀ _ hga.ne'] at this
  linarith
