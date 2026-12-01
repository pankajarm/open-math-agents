import OMAStatements.S_mo_435068
import Mathlib

open Set Filter Topology

namespace OMA.W210

lemma toIci {f : ℝ → ℝ} {f' x a b : ℝ} (h : HasDerivWithinAt f f' (Icc a b) x)
    (hx : x ∈ Ico a b) : HasDerivWithinAt f f' (Ici x) x :=
  h.mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE hx.2)
    (Icc_subset_Icc hx.1 le_rfl))

lemma toIciP {f : ℝ → ℝ × ℝ} {f' : ℝ × ℝ} {x a b : ℝ} (h : HasDerivWithinAt f f' (Icc a b) x)
    (hx : x ∈ Ico a b) : HasDerivWithinAt f f' (Ici x) x :=
  h.mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE hx.2)
    (Icc_subset_Icc hx.1 le_rfl))

lemma slope_nonneg' {f : ℝ → ℝ} {f' a b x : ℝ} (h : HasDerivWithinAt f f' (Icc a b) x)
    (hx : a ≤ x) (hxb : x < b) (hle : ∀ y ∈ Ioo x b, f x ≤ f y) : 0 ≤ f' := by
  have h2 : HasDerivWithinAt f f' (Ioo x b) x :=
    h.mono (fun y hy => ⟨by linarith [hy.1], hy.2.le⟩)
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp), nhdsWithin_Ioo_eq_nhdsGT hxb] at h2
  refine ge_of_tendsto h2 ?_
  filter_upwards [Ioo_mem_nhdsGT hxb] with y hy
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.2 (hle y hy)) (sub_nonneg.2 hy.1.le)

lemma slope_nonpos' {f : ℝ → ℝ} {f' a b x : ℝ} (h : HasDerivWithinAt f f' (Icc a b) x)
    (hax : a < x) (hxb : x ≤ b) (hle : ∀ y ∈ Ioo a x, f x ≤ f y) : f' ≤ 0 := by
  have h2 : HasDerivWithinAt f f' (Ioo a x) x :=
    h.mono (fun y hy => ⟨hy.1.le, by linarith [hy.2]⟩)
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp), nhdsWithin_Ioo_eq_nhdsLT hax] at h2
  refine le_of_tendsto h2 ?_
  filter_upwards [Ioo_mem_nhdsLT hax] with y hy
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hle y hy)) (sub_nonpos.2 hy.2.le)

lemma slope_pos' {f : ℝ → ℝ} {f' a b : ℝ} (h : HasDerivWithinAt f f' (Icc a b) a)
    (hab : a < b) (hpos : 0 < f') : ∃ c, a < c ∧ ∀ y ∈ Ioo a c, f a < f y := by
  have h2 : HasDerivWithinAt f f' (Ioo a b) a :=
    h.mono Ioo_subset_Icc_self
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp), nhdsWithin_Ioo_eq_nhdsGT hab] at h2
  have hev : ∀ᶠ y in 𝓝[>] a, 0 < slope f a y ∧ y ∈ Ioo a b :=
    (h2.eventually (lt_mem_nhds hpos)).and (Ioo_mem_nhdsGT hab)
  obtain ⟨c, hc, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨c, hc, fun y hy => ?_⟩
  obtain ⟨hs, hy2⟩ := hsub hy
  rw [slope_def_field] at hs
  have := (div_pos_iff_of_pos_right (sub_pos.2 hy2.1)).1 hs
  linarith

end OMA.W210

open OMA.W210 in
theorem OMA.solution : type_of% @OMA.S_mo_435068.main := by
  refine ⟨1, one_pos, ?_⟩
  intro ε hε _ u du v dv hu0 hu1 hv0 hv1 hpos hD
  have hm1 : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨le_refl _, by norm_num⟩
  have hp1 : (1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num, le_refl _⟩
  have hε2 : 0 < ε ^ 2 := by positivity
  have cu : ContinuousOn u (Icc (-1:ℝ) 1) := fun x hx => (hD x hx).1.continuousWithinAt
  have cdu : ContinuousOn du (Icc (-1:ℝ) 1) := fun x hx => (hD x hx).2.1.continuousWithinAt
  have cv : ContinuousOn v (Icc (-1:ℝ) 1) := fun x hx => (hD x hx).2.2.1.continuousWithinAt
  have cdv : ContinuousOn dv (Icc (-1:ℝ) 1) := fun x hx => (hD x hx).2.2.2.continuousWithinAt
  -- energy
  set E : ℝ → ℝ := fun x => 2 * ε ^ 2 * du x ^ 2 - (u x ^ 2 - 1) ^ 2 with hE
  have hEd : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivWithinAt E 0 (Icc (-1:ℝ) 1) x := by
    intro x hx
    obtain ⟨h1, h2, -, -⟩ := hD x hx
    have := ((h2.pow 2).const_mul (2 * ε ^ 2)).sub (((h1.pow 2).sub_const 1).pow 2)
    refine this.congr_deriv ?_
    simp only [Pi.pow_apply, Pi.mul_apply, Nat.cast_ofNat]
    field_simp
    ring
  have cE : ContinuousOn E (Icc (-1:ℝ) 1) := fun x hx => (hEd x hx).continuousWithinAt
  have Econst : ∀ x ∈ Icc (-1:ℝ) 1, E x = E (-1) :=
    constant_of_has_deriv_right_zero cE (fun x hx => toIci (hEd x ⟨hx.1, hx.2.le⟩) hx)
  have du0 : 0 ≤ du (-1) := slope_nonneg' (hD _ hm1).1 le_rfl (by norm_num)
    (fun y hy => by rw [hu0]; exact (hpos y hy).le)
  have du1 : du 1 ≤ 0 := slope_nonpos' (hD _ hp1).1 (by norm_num) le_rfl
    (fun y hy => by rw [hu1]; exact (hpos y hy).le)
  have duPos : 0 < du (-1) := by
    rcases du0.lt_or_eq with h | h
    · exact h
    exfalso
    have hc : Tendsto u (𝓝[>] (-1:ℝ)) (𝓝 0) := by
      have := (cu (-1) hm1).mono (Ioo_subset_Icc_self (a := (-1:ℝ)) (b := 1))
      rw [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT (by norm_num), hu0] at this
      exact this
    have hev : ∀ᶠ x in 𝓝[>] (-1:ℝ), x ∈ Ioo (-1:ℝ) 1 ∧ u x < 1 :=
      Filter.Eventually.and (Ioo_mem_nhdsGT (by norm_num : (-1:ℝ) < 1)) (hc.eventually (gt_mem_nhds one_pos))
    obtain ⟨x, hx, hux⟩ := hev.exists
    have hEx := Econst x (Ioo_subset_Icc_self hx)
    simp only [hE, hu0, ← h] at hEx
    have hux0 := hpos x hx
    have h1 : u x ^ 2 < 1 := by nlinarith
    have h2 : 0 < u x ^ 2 := by positivity
    nlinarith [sq_nonneg (du x), mul_nonneg hε2.le (sq_nonneg (du x))]
  have du1neg : du 1 < 0 := by
    rcases du1.lt_or_eq with h | h
    · exact h
    exfalso
    have hE1 := Econst 1 hp1
    simp only [hE, hu0, hu1, h] at hE1
    nlinarith [mul_pos hε2 (mul_pos duPos duPos)]
  -- the solution w
  set c := du (-1) with hc
  set w : ℝ → ℝ := fun x => v x + du x / c with hwdef
  set dw : ℝ → ℝ := fun x => dv x + u x * (u x ^ 2 - 1) / ε ^ 2 / c with hdwdef
  set k : ℝ → ℝ := fun x => (3 * u x ^ 2 - 1) / ε ^ 2 with hkdef
  have hw : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivWithinAt w (dw x) (Icc (-1:ℝ) 1) x ∧
      HasDerivWithinAt dw (k x * w x) (Icc (-1:ℝ) 1) x := by
    intro x hx
    obtain ⟨h1, h2, h3, h4⟩ := hD x hx
    refine ⟨h3.add (h2.div_const c), ?_⟩
    have := h4.add (((h1.mul ((h1.pow 2).sub_const 1)).div_const (ε ^ 2)).div_const c)
    refine this.congr_deriv ?_
    simp only [k, w, Pi.pow_apply, Nat.cast_ofNat]
    field_simp
    ring
  have cw : ContinuousOn w (Icc (-1:ℝ) 1) := fun x hx => (hw x hx).1.continuousWithinAt
  have cdw : ContinuousOn dw (Icc (-1:ℝ) 1) := fun x hx => (hw x hx).2.continuousWithinAt
  have wm1 : w (-1) = 0 := by
    simp only [hwdef, hv0, ← hc]; field_simp; ring
  have dw0 : dw (-1) = dv (-1) := by simp [hdwdef, hu0]
  have w1 : w 1 < 0 := by
    simp only [hwdef, hv1, zero_add]; exact div_neg_of_neg_of_pos du1neg duPos
  by_contra hcon
  push Not at hcon
  rcases hcon.lt_or_eq with hgt | heq
  · obtain ⟨c1, hc1, hc1'⟩ := slope_pos' (hw _ hm1).1 (by norm_num : (-1:ℝ) < 1)
      (by rw [dw0]; exact hgt)
    set b0 := min ((-1 + c1) / 2) 0 with hb0def
    have hb0 : -1 < b0 := lt_min (by linarith) (by norm_num)
    have hb0c : b0 < c1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hb01 : b0 < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    set T := Icc b0 1 ∩ w ⁻¹' Iic 0 with hT
    have Tclosed : IsClosed T :=
      (cw.mono (Icc_subset_Icc hb0.le le_rfl)).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Iic
    have h1T : (1:ℝ) ∈ T := ⟨⟨hb01.le, le_rfl⟩, w1.le⟩
    have Tbdd : BddBelow T := ⟨b0, fun x hx => hx.1.1⟩
    set a := sInf T with ha
    have haT : a ∈ T := Tclosed.csInf_mem ⟨1, h1T⟩ Tbdd
    have ha1 : a ≤ 1 := haT.1.2
    have hab0 : b0 ≤ a := haT.1.1
    have hwa : w a ≤ 0 := haT.2
    have ham1 : -1 < a := lt_of_lt_of_le hb0 hab0
    have hpw : ∀ y ∈ Ioo (-1:ℝ) a, 0 < w y := by
      intro y hy
      by_cases hyc : y < c1
      · have := hc1' y ⟨hy.1, hyc⟩
        rwa [wm1] at this
      · by_contra hneg
        push Not at hneg
        have hyT : y ∈ T := ⟨⟨by linarith, by linarith [hy.2]⟩, hneg⟩
        have := csInf_le Tbdd hyT
        linarith [hy.2]
    have hwa0 : w a = 0 := by
      refine le_antisymm hwa ?_
      have hcw : ContinuousWithinAt w (Ioo (-1:ℝ) a) a :=
        (cw a ⟨ham1.le, ha1⟩).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ha1))
      rw [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsLT ham1] at hcw
      refine ge_of_tendsto hcw ?_
      filter_upwards [Ioo_mem_nhdsLT ham1] with y hy using (hpw y hy).le
    rcases ha1.lt_or_eq with ha1' | ha1'
    · set W : ℝ → ℝ := fun x => u x * dw x - du x * w x with hWdef
      have hWd : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivWithinAt W (2 * u x ^ 3 * w x / ε ^ 2)
          (Icc (-1:ℝ) 1) x := by
        intro x hx
        obtain ⟨h1, h2, -, -⟩ := hD x hx
        have := (h1.mul (hw x hx).2).sub (h2.mul (hw x hx).1)
        refine this.congr_deriv ?_
        simp only [hkdef, hwdef, hdwdef, Pi.pow_apply, Pi.mul_apply, Nat.cast_ofNat]
        field_simp
        ring
      have smono : StrictMonoOn W (Icc (-1:ℝ) a) := by
        refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun x => 2 * u x ^ 3 * w x / ε ^ 2)
          (convex_Icc _ _) ?_ ?_ ?_
        · exact fun x hx => (hWd x ⟨hx.1, hx.2.trans ha1⟩).continuousWithinAt.mono
            (Icc_subset_Icc le_rfl ha1)
        · intro x hx
          rw [interior_Icc] at hx
          exact ((hWd x ⟨hx.1.le, (hx.2.trans_le ha1).le⟩).hasDerivAt
            (Icc_mem_nhds hx.1 (hx.2.trans_le ha1))).hasDerivWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hux := hpos x ⟨hx.1, hx.2.trans_le ha1⟩
          have hwx := hpw x hx
          positivity
      have hlt := smono ⟨le_rfl, ham1.le⟩ ⟨ham1.le, le_rfl⟩ ham1
      have hdwa : dw a ≤ 0 := slope_nonpos' (hw a ⟨ham1.le, ha1⟩).1 ham1 ha1
        (fun y hy => by rw [hwa0]; exact (hpw y hy).le)
      have hua : 0 < u a := hpos a ⟨ham1, ha1'⟩
      simp only [hWdef, hu0, wm1, hwa0] at hlt
      nlinarith
    · rw [ha1'] at hwa0
      linarith
  · -- dw (-1) = 0 : Gronwall
    have ck : ContinuousOn k (Icc (-1:ℝ) 1) :=
      (((continuousOn_const.mul (cu.pow 2)).sub continuousOn_const)).div_const _
    obtain ⟨K0, hK0⟩ := isCompact_Icc.exists_bound_of_continuousOn ck
    have K0nn : 0 ≤ K0 := (norm_nonneg _).trans (hK0 _ hm1)
    have hF : ∀ x ∈ Ico (-1:ℝ) 1, HasDerivWithinAt (fun y => (w y, dw y))
        ((dw x, k x * w x)) (Ici x) x := fun x hx =>
      toIciP (((hw x ⟨hx.1, hx.2.le⟩).1).prodMk (hw x ⟨hx.1, hx.2.le⟩).2) hx
    have cF : ContinuousOn (fun y => (w y, dw y)) (Icc (-1:ℝ) 1) := cw.prodMk cdw
    have key := norm_le_gronwallBound_of_norm_deriv_right_le (K := 1 + K0) (δ := 0) (ε := 0)
      cF hF (by simp [wm1, dw0, ← heq]) (by
        intro x hx
        have hkx := hK0 x ⟨hx.1, hx.2.le⟩
        simp only [Prod.norm_def, add_zero, norm_mul]
        have a1 : ‖w x‖ ≤ max ‖w x‖ ‖dw x‖ := le_max_left _ _
        have a2 : ‖dw x‖ ≤ max ‖w x‖ ‖dw x‖ := le_max_right _ _
        have a3 : 0 ≤ ‖w x‖ := norm_nonneg _
        refine max_le ?_ ?_
        · nlinarith
        · nlinarith [mul_le_mul hkx a1 a3 K0nn]) 1 hp1
    rw [gronwallBound_ε0_δ0] at key
    simp only [Prod.norm_def] at key
    have : ‖w 1‖ ≤ 0 := (le_max_left _ _).trans key
    rw [norm_le_zero_iff] at this
    linarith
