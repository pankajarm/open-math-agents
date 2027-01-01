import OMAStatements.S_arxiv_2001_04240_c2
import Mathlib

namespace RLDProof

open Filter Topology Set OMA.S_arxiv_2001_04240_c2

section
variable {V φ φ' χ χ' : ℝ → ℝ}

lemma cont1 (h : Sol V φ φ') : Continuous φ := continuous_iff_continuousAt.mpr fun s => (h s).1.continuousAt
lemma cont2 (h : Sol V φ φ') : Continuous φ' := continuous_iff_continuousAt.mpr fun s => (h s).2.continuousAt

lemma flux_deriv (h : Sol V φ φ') {s : ℝ} (hs : 0 < φ s) :
    HasDerivAt (fun s => -φ' s / φ s) (V s + (-φ' s / φ s) ^ 2) s := by
  have := ((h s).2.neg).div (h s).1 hs.ne'
  refine this.congr_deriv ?_
  rw [show (-φ') s = -(φ' s) from rfl]
  field_simp
  ring

/-- The derivative is strictly decreasing where the solution is positive. -/
lemma der_anti (hV : ∀ s, 0 < V s) (h : Sol V φ φ') {a b : ℝ} (hp : ∀ s ∈ Ioo a b, 0 < φ s) :
    StrictAntiOn φ' (Icc a b) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc a b) (cont2 h).continuousOn fun s hs => ?_
  rw [interior_Icc] at hs
  rw [(h s).2.deriv]
  exact neg_neg_of_pos (mul_pos (hV s) (hp s hs))

/-- A solution which is positive on a half line has positive derivative there. -/
lemma der_pos (hV : ∀ s, 0 < V s) (h : Sol V φ φ') {a : ℝ} (hp : ∀ s, a < s → 0 < φ s) {s : ℝ} (hs : a < s) :
    0 < φ' s := by
  by_contra hn
  have h1 : ∀ x, s < x → φ' x < φ' s := fun x hx =>
    der_anti hV h (a := a) (b := x) (fun y hy => hp y hy.1) ⟨hs.le, hx.le⟩ ⟨(hs.trans hx).le, le_rfl⟩ hx
  have hm : φ' (s + 1) < 0 := (h1 _ (by linarith)).trans_le (not_lt.mp hn)
  set m := φ' (s + 1)
  set y := s + 1 + φ (s + 1) / (-m) with hy
  have hq : 0 < φ (s + 1) / (-m) := div_pos (hp _ (by linarith)) (by linarith)
  have hsy : s + 1 < y := by linarith
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope φ φ' hsy (cont1 h).continuousOn fun x _ => (h x).1
  have h2 : φ' c < m := der_anti hV h (a := a) (b := c) (fun y hy => hp y hy.1) ⟨by linarith, hc.1.le⟩
    ⟨by linarith [hc.1], le_rfl⟩ hc.1
  have h3 : φ y - φ (s + 1) = φ' c * (y - (s + 1)) := by rw [hce]; field_simp [(sub_pos.mpr hsy).ne']
  have h4 : y - (s + 1) = φ (s + 1) / (-m) := by rw [hy]; ring
  have h5 : m * (φ (s + 1) / (-m)) = -φ (s + 1) := by field_simp [hm.ne]
  have h6 : φ y < 0 := by
    have := mul_lt_mul_of_pos_right h2 hq
    rw [h4] at h3
    linarith
  exact absurd (hp y (by linarith)) (not_lt.mpr h6.le)

lemma root (hV : ∀ s, 0 < V s) (h : Sol V φ φ') (h0 : φ 0 = 1) (h0' : φ' 0 = 0) :
    ∃ R, 0 < R ∧ φ R = 0 ∧ ∀ s ∈ Ico 0 R, 0 < φ s := by
  have h1 : ∃ s, 0 ≤ s ∧ φ s ≤ 0 := by
    by_contra hn
    push Not at hn
    have h2 := der_pos hV h (a := 0) (fun s hs => hn s hs.le) one_pos
    have h3 := der_anti hV h (a := 0) (b := 1) (fun s hs => hn s hs.1.le) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ one_pos
    linarith
  let Z := {s : ℝ | 0 ≤ s ∧ φ s ≤ 0}
  have hZc : IsClosed Z := isClosed_Ici.inter (isClosed_le (cont1 h) continuous_const)
  have hZb : BddBelow Z := ⟨0, fun s hs => hs.1⟩
  have hR : sInf Z ∈ Z := hZc.csInf_mem h1 hZb
  have hpos : ∀ s ∈ Ico 0 (sInf Z), 0 < φ s := fun s hs => by
    by_contra hn
    exact absurd (csInf_le hZb ⟨hs.1, not_lt.mp hn⟩) (not_le.mpr hs.2)
  have hR0 : 0 < sInf Z := by
    rcases hR.1.eq_or_lt with h2 | h2
    · have := hR.2; rw [← h2, h0] at this; linarith
    · exact h2
  refine ⟨sInf Z, hR0, le_antisymm hR.2 ?_, hpos⟩
  have hcl : sInf Z ∈ closure (Ico 0 (sInf Z)) := by rw [closure_Ico hR0.ne]; exact ⟨hR0.le, le_rfl⟩
  exact closure_minimal (fun s hs => (hpos s hs).le) (isClosed_le continuous_const (cont1 h)) hcl

/-- Two solutions with zero Wronskian at `0` are proportional where one of them is positive. -/
lemma prop_of_wronskian {u u' v v' : ℝ → ℝ} (hu : Sol V u u') (hv : Sol V v v') (h0 : u 0 = v 0) (h0' : u' 0 = 0)
    (h1' : v' 0 = 0) (h1 : v 0 = 1) :
    (∀ s, u s * v' s = u' s * v s) ∧ ∀ a b, a ≤ 0 → 0 ≤ b → (∀ s ∈ Icc a b, 0 < v s) → ∀ s ∈ Icc a b, u s = v s := by
  have hW : ∀ s, u s * v' s - u' s * v s = 0 := by
    have hd : ∀ s, HasDerivAt (fun s => u s * v' s - u' s * v s) 0 s := fun s => by
      have := ((hu s).1.mul (hv s).2).sub ((hu s).2.mul (hv s).1)
      refine this.congr_deriv ?_; ring
    intro s
    have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) s 0
    rw [this, h0', h1']; ring
  refine ⟨fun s => sub_eq_zero.mp (hW s), fun a b ha hb hp s hs => ?_⟩
  have hd : ∀ x ∈ Icc a b, HasDerivAt (fun s => u s / v s) 0 x := fun x hx => by
    refine ((hu x).1.div (hv x).1 (hp x hx).ne').congr_deriv ?_
    have := hW x
    rw [div_eq_zero_iff]; left; linarith
  have h4 := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => u s / v s) (f' := fun _ => 0)
    (C := 0) (fun x hx => (hd x hx).hasDerivWithinAt) (fun x _ => by simp) (⟨ha, hb⟩ : (0 : ℝ) ∈ Icc a b) hs
  have h2 : u s / v s = u 0 / v 0 := by
    rw [zero_mul] at h4
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h4)
  have h3 : u s / v s = 1 := by rw [h2, h0, div_self (by rw [h1]; exact one_ne_zero)]
  exact (div_eq_one_iff_eq (hp s hs).ne').mp h3

/-- The unique balanced latitude. -/
lemma latitude (hV : ∀ s, 0 < V s) (h : Sol V φ φ') (h0 : φ 0 = 1) (h0' : φ' 0 = 0) (hχ : Sol V χ χ')
    (hχp : ∀ s, 0 < s → 0 < χ s) :
    (∃ s, 0 < s ∧ (∀ x ∈ Icc 0 s, 0 < φ x) ∧ -φ' s / φ s = χ' s / χ s) ∧
    ∀ s t, 0 < s → s < t → (∀ x ∈ Icc 0 t, 0 < φ x) → -φ' s / φ s = χ' s / χ s → -φ' t / φ t ≠ χ' t / χ t := by
  constructor
  · obtain ⟨R, hR, hR0, hRp⟩ := root hV h h0 h0'
    have a1 := der_anti hV h (a := 0) (b := R) fun s hs => hRp s ⟨hs.1.le, hs.2⟩
    have hφR : φ' R < 0 := by have := a1 ⟨le_rfl, hR.le⟩ ⟨hR.le, le_rfl⟩ hR; linarith
    have a2 := der_anti hV hχ (a := 0) (b := 1) fun s hs => hχp s hs.1
    have hχ0 : 0 < χ' 0 := (der_pos hV hχ hχp one_pos).trans (a2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ one_pos)
    let D := fun s => -(φ' s * χ s + χ' s * φ s)
    have hDc : Continuous D := (((cont2 h).mul (cont1 hχ)).add ((cont2 hχ).mul (cont1 h))).neg
    have hD0 : D 0 < 0 := by simp only [D, h0, h0']; linarith
    have hDR : 0 < D R := by
      have := mul_pos (neg_pos.mpr hφR) (hχp R hR)
      simp only [D, hR0]; linarith
    obtain ⟨s, hs, hsD⟩ := intermediate_value_Ioo hR.le hDc.continuousOn ⟨hD0, hDR⟩
    refine ⟨s, hs.1, fun x hx => hRp x ⟨hx.1, hx.2.trans_lt hs.2⟩, ?_⟩
    rw [div_eq_div_iff (hRp s ⟨hs.1.le, hs.2⟩).ne' (hχp s hs.1).ne']
    simp only [D] at hsD; linarith
  · intro s t hs hst hp he he'
    have m1 : -φ' s / φ s < -φ' t / φ t := by
      refine strictMonoOn_of_deriv_pos (f := fun s => -φ' s / φ s) (convex_Icc s t) (fun x hx => ?_) (fun x hx => ?_) ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩ hst
      · exact (flux_deriv h (hp x ⟨hs.le.trans hx.1, hx.2⟩)).continuousAt.continuousWithinAt
      · rw [interior_Icc] at hx
        rw [(flux_deriv h (hp x ⟨hs.le.trans hx.1.le, hx.2.le⟩)).deriv]
        have := hV x; positivity
    have m2 : -χ' s / χ s < -χ' t / χ t := by
      refine strictMonoOn_of_deriv_pos (f := fun s => -χ' s / χ s) (convex_Icc s t) (fun x hx => ?_) (fun x hx => ?_) ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩ hst
      · exact (flux_deriv hχ (hχp x (hs.trans_le hx.1))).continuousAt.continuousWithinAt
      · rw [interior_Icc] at hx
        rw [(flux_deriv hχ (hχp x (hs.trans hx.1))).deriv]
        have := hV x; positivity
    rw [neg_div, neg_div] at m2
    linarith

/-- The glued function. -/
noncomputable def glue (φ χ : ℝ → ℝ) (s₁ : ℝ) (s : ℝ) : ℝ := if |s| ≤ s₁ then φ |s| else φ s₁ / χ s₁ * χ |s|

lemma exists_unique (hV : ∀ s, 0 < V s) (hVe : ∀ s, V (-s) = V s) (h : Sol V φ φ') (h0 : φ 0 = 1) (h0' : φ' 0 = 0)
    (hχ : Sol V χ χ') (hχp : ∀ s, 0 < s → 0 < χ s) : ∃! p : ℝ × (ℝ → ℝ), BalancedRLD V χ χ' p.1 p.2 := by
  obtain ⟨⟨s₁, hs, hp, he⟩, huniq⟩ := latitude hV h h0 h0' hχ hχp
  have hφe : Sol V (fun s => φ (-s)) (fun s => -φ' (-s)) := fun s => by
    have hn : HasDerivAt (fun s : ℝ => -s) (-1) s := hasDerivAt_neg s
    refine ⟨((h (-s)).1.comp s hn).congr_deriv (by ring), (((h (-s)).2.comp s hn).neg).congr_deriv ?_⟩
    rw [hVe]; ring
  have heven : ∀ s ∈ Icc 0 s₁, φ (-s) = φ s :=
    (prop_of_wronskian hφe h (by simp) (by simp [h0']) h0' h0).2 0 s₁ le_rfl hs.le hp
  refine ⟨(s₁, glue φ χ s₁), ?_, ?_⟩
  · refine ⟨hs, ?_, fun s => by simp [glue], fun s => ?_, ?_, ?_, ?_⟩
    · refine Continuous.if_le ((cont1 h).comp continuous_abs) (continuous_const.mul ((cont1 hχ).comp continuous_abs))
        continuous_abs continuous_const fun s hs' => ?_
      simp only [Function.comp, hs']
      field_simp [(hχp s₁ hs).ne']
    · simp only [glue]
      split_ifs with h1
      · exact hp _ ⟨abs_nonneg s, h1⟩
      · exact mul_pos (div_pos (hp s₁ ⟨hs.le, le_rfl⟩) (hχp s₁ hs)) (hχp _ (hs.trans (not_le.mp h1)))
    · simp [glue, hs.le, h0]
    · refine ⟨φ s₁ / χ s₁, fun s hs' => ?_⟩
      have h1 : |s| = s := abs_of_pos (hs.trans_le hs')
      simp only [glue, h1]
      split_ifs with h2
      · rw [le_antisymm h2 hs']; field_simp [(hχp s₁ hs).ne']
      · rfl
    · refine ⟨φ, φ', h, fun s hs' => ?_, ?_, he⟩
      · have h1 : |s| ≤ s₁ := abs_le.mpr hs'
        simp only [glue, h1, if_true]
        rcases abs_choice s with h2 | h2
        · rw [h2]
        · have := heven |s| ⟨abs_nonneg s, h1⟩
          rw [← this, h2, neg_neg]
      · rw [he]; exact div_pos (der_pos hV hχ hχp hs) (hχp s₁ hs)
  · rintro ⟨t, Φ⟩ ⟨ht, hc, hev, hpos, hun, ⟨c, hout⟩, u, u', hu, hin, _, hbal⟩
    simp only at ht hc hev hpos hun hout hin hbal
    have hue : Sol V (fun s => u (-s)) (fun s => -u' (-s)) := fun s => by
      have hn : HasDerivAt (fun s : ℝ => -s) (-1) s := hasDerivAt_neg s
      refine ⟨((hu (-s)).1.comp s hn).congr_deriv (by ring), (((hu (-s)).2.comp s hn).neg).congr_deriv ?_⟩
      rw [hVe]; ring
    have hu0 : u 0 = 1 := by rw [← hin 0 ⟨by linarith, ht.le⟩, hun]
    have hu0' : u' 0 = 0 := by
      have h1 : (fun s => u (-s)) =ᶠ[𝓝 0] u := by
        filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr ht) ht] with s hs'
        rw [← hin s ⟨hs'.1.le, hs'.2.le⟩, ← hev s]
        exact (hin (-s) ⟨by linarith [hs'.2], by linarith [hs'.1]⟩).symm
      have h2 := ((hue 0).1.congr_of_eventuallyEq h1.symm).unique (hu 0).1
      simp only [neg_zero] at h2; linarith
    have hup : ∀ s ∈ Icc (-t) t, 0 < u s := fun s hs' => by rw [← hin s hs']; exact hpos s
    obtain ⟨hw, hprop⟩ := prop_of_wronskian h hu (by rw [h0, hu0]) h0' hu0' hu0
    have hφu := hprop (-t) t (by linarith) ht.le hup
    have hφp : ∀ x ∈ Icc 0 t, 0 < φ x := fun x hx => by
      have : x ∈ Icc (-t) t := ⟨by linarith [hx.1], hx.2⟩
      rw [hφu x this]; exact hup x this
    have htt : t ∈ Icc (-t) t := ⟨by linarith, le_rfl⟩
    have hbal' : -φ' t / φ t = χ' t / χ t := by
      rw [← hbal, div_eq_div_iff (hφp t ⟨ht.le, le_rfl⟩).ne' (hup t htt).ne']
      have := hw t; linarith
    have hts : t = s₁ := by
      rcases lt_trichotomy t s₁ with h1 | h1 | h1
      · exact absurd he (huniq t s₁ ht h1 hp hbal')
      · exact h1
      · exact absurd hbal' (huniq s₁ t hs h1 hφp he)
    subst hts
    have hc' : c = φ t / χ t := by
      rw [eq_div_iff (hχp t ht).ne', ← hout t le_rfl, hin t htt, hφu t htt]
    have hΦ : Φ = glue φ χ t := by
      funext s
      have h1 : Φ s = Φ |s| := by
        rcases abs_choice s with h2 | h2
        · rw [h2]
        · rw [h2, hev]
      rw [h1, glue]
      split_ifs with h2
      · have h3 : |s| ∈ Icc (-t) t := ⟨by linarith [abs_nonneg s], h2⟩
        rw [hin _ h3, hφu _ h3]
      · rw [hout _ (not_le.mp h2).le, hc']
    rw [hΦ]

end

lemma tanh_deriv (s : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh s ^ 2) s := by
  have h1 : Real.tanh = fun s => Real.sinh s / Real.cosh s := funext Real.tanh_eq_sinh_div_cosh
  rw [h1]
  refine ((Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s) (Real.cosh_pos s).ne').congr_deriv ?_
  congr 1
  have := Real.cosh_sq s; linarith

lemma sech_deriv (s : ℝ) : HasDerivAt (fun s => 1 / Real.cosh s ^ 2) (-(2 / Real.cosh s ^ 2 * Real.tanh s)) s := by
  have hc := (Real.cosh_pos s).ne'
  refine ((hasDerivAt_const s (1 : ℝ)).div ((Real.hasDerivAt_cosh s).pow 2) (pow_ne_zero 2 hc)).congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]; field_simp; simp; ring

end RLDProof

open RLDProof Filter Topology Set OMA.S_arxiv_2001_04240_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2001_04240_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V φ φ' a b hVc hV h hab hp
    refine ⟨fun s hs => ⟨flux_deriv h (hp s hs), by have := hV s; positivity⟩, ?_⟩
    have hu : uIcc a b = Icc a b := uIcc_of_le hab
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => -φ' s / φ s)
      (fun s hs => flux_deriv h (hp s (hu ▸ hs)))]
    · ring
    · refine ContinuousOn.intervalIntegrable ?_
      rw [hu]
      exact hVc.continuousOn.add (((cont2 h).neg.continuousOn.div (cont1 h).continuousOn fun s hs => (hp s hs).ne').pow 2)
  · intro V φ φ' hV h h0 h0'
    obtain ⟨R, hR, hR0, hRp⟩ := root hV h h0 h0'
    refine ⟨R, hR, hR0, hRp, ?_⟩
    have a1 := der_anti hV h (a := 0) (b := R) fun s hs => hRp s ⟨hs.1.le, hs.2⟩
    have hφR : φ' R < 0 := by have := a1 ⟨le_rfl, hR.le⟩ ⟨hR.le, le_rfl⟩ hR; linarith
    have t1 : Tendsto (fun s => -φ' s) (𝓝[<] R) (𝓝 (-φ' R)) := ((cont2 h).neg.tendsto R).mono_left nhdsWithin_le_nhds
    have t2 : Tendsto φ (𝓝[<] R) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have := ((cont1 h).tendsto R).mono_left (nhdsWithin_le_nhds (s := Iio R)); rwa [hR0] at this
      · filter_upwards [Ioo_mem_nhdsLT hR] with s hs using hRp s ⟨hs.1.le, hs.2⟩
    have := t1.pos_mul_atTop (neg_pos.mpr hφR) (tendsto_inv_nhdsGT_zero.comp t2)
    simpa [div_eq_mul_inv, Function.comp] using this
  · intro V φ φ' χ χ' hV hVe h h0 h0' hχ hχp
    exact exists_unique hV hVe h h0 h0' hχ hχp
  · have hc : ∀ s, Real.cosh s ≠ 0 := fun s => (Real.cosh_pos s).ne'
    refine ⟨fun s => by have := Real.cosh_pos s; positivity, fun s => by simp, ?_, fun s => ⟨tanh_deriv s, sech_deriv s⟩, ?_⟩
    · refine ⟨fun s => -(Real.tanh s + s * (1 / Real.cosh s ^ 2)), fun s => ⟨?_, ?_⟩, by simp⟩
      · refine (((hasDerivAt_id s).mul (tanh_deriv s)).const_sub 1).congr_deriv ?_
        simp
      · refine (((tanh_deriv s).add ((hasDerivAt_id s).mul (sech_deriv s))).neg).congr_deriv ?_
        simp only [id]; ring
    · intro s hs
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr hs) (Real.cosh_pos s)
