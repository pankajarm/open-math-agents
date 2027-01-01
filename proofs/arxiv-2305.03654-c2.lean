import OMAStatements.S_arxiv_2305_03654_c2
import Mathlib

namespace FlameFront

open Set Filter Topology OMA.S_arxiv_2305_03654_c2

lemma const_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) : f a = f b := by
  obtain ⟨c, _, h2⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hab hf h
  have : b - a ≠ 0 := by linarith
  field_simp at h2
  linarith

/-- the trajectory of a front in the phase plane: minus the slope of `v`, as a function of `v` -/
structure Phase (θ α c : ℝ) (p : ℝ → ℝ) : Prop where
  cont : ContinuousOn p (Icc 0 (1 - θ))
  zero : p 0 = 0
  last : p (1 - θ) = c * θ
  pos : ∀ y ∈ Ioo 0 (1 - θ), 0 < p y
  der : ∀ y ∈ Ioo 0 (1 - θ), HasDerivAt p (y ^ α / p y - c) y

lemma deriv_zero_right {u : ℝ → ℝ} {a : ℝ} (hu : ContDiff ℝ 1 u) (h : ∀ ξ, 0 ≤ ξ → u ξ = a) :
    deriv u 0 = 0 := by
  have hc : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have h1 : Tendsto (deriv u) (𝓝[>] 0) (𝓝 (deriv u 0)) := hc.continuousAt.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (deriv u) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have : u =ᶠ[𝓝 x] fun _ => a := by
      filter_upwards [lt_mem_nhds (show (0 : ℝ) < x from hx)] with y hy using h y hy.le
    rw [this.deriv_eq]; simp
  exact tendsto_nhds_unique h1 h2

lemma exp_der (c x : ℝ) : HasDerivAt (fun x => Real.exp (-c * x)) (-c * Real.exp (-c * x)) x := by
  have := ((hasDerivAt_id x).const_mul (-c)).exp
  simpa [mul_comm] using this

lemma left_slope {α θ c R : ℝ} {u v : ℝ → ℝ} (h : IsFront 1 α θ c R u v) :
    deriv u (-R) = c * θ := by
  have hc := h.speed_pos
  have hdu : ∀ x, HasDerivAt u (deriv u x) x := fun x =>
    (h.smooth_u.differentiable (by norm_num) x).hasDerivAt
  have hcu : Continuous (deriv u) := h.smooth_u.continuous_deriv le_rfl
  set K := deriv u (-R) - c * u (-R) with hK
  have h1 : ∀ x ≤ -R, deriv u x - c * u x = K := by
    intro x hx
    rcases hx.eq_or_lt with rfl | hx
    · rfl
    refine const_Icc (f := fun x => deriv u x - c * u x) hx
      (hcu.sub (continuous_const.mul h.smooth_u.continuous)).continuousOn ?_
    intro y hy
    have := (h.ahead_u y hy.2).sub ((hdu y).const_mul c)
    exact this.congr_deriv (by ring)
  have h2 : ∀ x ≤ -R, Real.exp (-c * x) * (u x + K / c) =
      Real.exp (-c * (-R)) * (u (-R) + K / c) := by
    intro x hx
    rcases hx.eq_or_lt with rfl | hx
    · rfl
    refine const_Icc (f := fun x => Real.exp (-c * x) * (u x + K / c)) hx
      (by have := h.smooth_u.continuous; fun_prop) ?_
    intro y hy
    have := (exp_der c y).mul ((hdu y).add_const (K / c))
    refine this.congr_deriv ?_
    have h3 := h1 y hy.2.le
    have : c * (K / c) = K := by field_simp
    linear_combination (Real.exp (-c * y)) * (h3 - this)
  set J := Real.exp (-c * (-R)) * (u (-R) + K / c)
  have h3 : ∀ x ≤ -R, u x + K / c = J * Real.exp (c * x) := by
    intro x hx
    rw [← h2 x hx]
    have : Real.exp (-c * x) * Real.exp (c * x) = 1 := by rw [← Real.exp_add]; simp
    linear_combination (-(u x + K / c)) * this
  have h4 : Tendsto (fun x => u x + K / c) atBot (𝓝 (0 + K / c)) := h.limit_u.add_const _
  have h5 : Tendsto (fun x => J * Real.exp (c * x)) atBot (𝓝 (J * 0)) :=
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hc)).const_mul J
  have h6 : Tendsto (fun x => u x + K / c) atBot (𝓝 (J * 0)) := by
    refine h5.congr' ?_
    filter_upwards [eventually_le_atBot (-R)] with x hx using (h3 x hx).symm
  have h7 := tendsto_nhds_unique h4 h6
  have h8 : K = 0 := by
    have : K / c = 0 := by linarith
    rcases div_eq_zero_iff.1 this with h | h
    · exact h
    · exact absurd h hc.ne'
  rw [hK, h.ignition] at h8
  linarith

lemma exists_phase {α θ c R : ℝ} {u v : ℝ → ℝ} (h : IsFront 1 α θ c R u v) :
    ∃ p, Phase θ α c p := by
  have hc := h.speed_pos
  have hR := h.width_pos
  have hR' : -R < 0 := by linarith
  have hdu : ∀ x, HasDerivAt u (deriv u x) x := fun x =>
    (h.smooth_u.differentiable (by norm_num) x).hasDerivAt
  have hdv : ∀ x, HasDerivAt v (deriv v x) x := fun x =>
    (h.smooth_v.differentiable (by norm_num) x).hasDerivAt
  have hcu : Continuous (deriv u) := h.smooth_u.continuous_deriv le_rfl
  have hcv : Continuous (deriv v) := h.smooth_v.continuous_deriv le_rfl
  have hu0 : deriv u 0 = 0 := deriv_zero_right h.smooth_u fun ξ hξ => (h.burned ξ hξ).1
  have hv0 : deriv v 0 = 0 := deriv_zero_right h.smooth_v fun ξ hξ => (h.burned ξ hξ).2
  have hv00 : v 0 = 0 := (h.burned 0 le_rfl).2
  have hu00 : u 0 = 1 := (h.burned 0 le_rfl).1
  have hzv : ∀ ξ ∈ Ioo (-R) 0, HasDerivAt (deriv v) (c * deriv v ξ + v ξ ^ α) ξ := by
    intro ξ hξ; simpa using h.zone_v ξ hξ
  have a1 : Real.exp (-c * (-R)) * (deriv u (-R) + deriv v (-R)) =
      Real.exp (-c * 0) * (deriv u 0 + deriv v 0) := by
    refine const_Icc (f := fun x => Real.exp (-c * x) * (deriv u x + deriv v x)) hR'
      (by fun_prop) ?_
    intro y hy
    have := (exp_der c y).mul ((h.zone_u y hy).add (hzv y hy))
    refine this.congr_deriv ?_
    simp only [Pi.add_apply]
    ring
  have a2 : deriv u (-R) + deriv v (-R) = 0 := by
    rw [hu0, hv0, add_zero, mul_zero] at a1
    rcases mul_eq_zero.1 a1 with h | h
    · exact absurd h (Real.exp_pos _).ne'
    · exact h
  have a3 : deriv u (-R) + deriv v (-R) - c * (u (-R) + v (-R)) =
      deriv u 0 + deriv v 0 - c * (u 0 + v 0) := by
    refine const_Icc (f := fun x => deriv u x + deriv v x - c * (u x + v x)) hR'
      (by have := h.smooth_u.continuous; have := h.smooth_v.continuous; fun_prop) ?_
    intro y hy
    have := ((h.zone_u y hy).add (hzv y hy)).sub (((hdu y).add (hdv y)).const_mul c)
    refine this.congr_deriv ?_
    ring
  have hvR : v (-R) = 1 - θ := by
    rw [a2, hu0, hv0, hu00, hv00, h.ignition] at a3
    have : c * (θ + v (-R) - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hc.ne'
    · linarith
  have hvR' : deriv v (-R) = -(c * θ) := by rw [left_slope h] at a2; linarith
  have hMmono : StrictMonoOn (fun x => Real.exp (-c * x) * deriv v x) (Icc (-R) 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) ?_
    intro y hy
    rw [interior_Icc] at hy
    have := (exp_der c y).mul (hzv y hy)
    have e : deriv (fun x => Real.exp (-c * x) * deriv v x) y = Real.exp (-c * y) * v y ^ α := by
      refine HasDerivAt.deriv ?_
      refine this.congr_deriv ?_
      ring
    rw [e]
    exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (h.v_pos y hy.2) _)
  have hneg : ∀ x ∈ Ico (-R) 0, deriv v x < 0 := by
    intro x hx
    have := hMmono ⟨hx.1, hx.2.le⟩ ⟨hR'.le, le_rfl⟩ hx.2
    simp only [hv0, mul_zero] at this
    exact (pos_iff_neg_of_mul_neg this).1 (Real.exp_pos _)
  have hanti : StrictAntiOn v (Icc (-R) 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) h.smooth_v.continuous.continuousOn ?_
    intro y hy
    rw [interior_Icc] at hy
    exact hneg y ⟨hy.1.le, hy.2⟩
  have hbij : BijOn v (Icc (-R) 0) (Icc 0 (1 - θ)) := by
    refine ⟨?_, hanti.injOn, ?_⟩
    · intro x hx
      refine ⟨?_, ?_⟩
      · rw [← hv00]; exact hanti.antitoneOn hx ⟨hR'.le, le_rfl⟩ hx.2
      · rw [← hvR]; exact hanti.antitoneOn ⟨le_rfl, hR'.le⟩ hx hx.1
    · have := intermediate_value_Icc' hR'.le h.smooth_v.continuous.continuousOn
      rwa [hv00, hvR] at this
  have h1θ : 0 ≤ 1 - θ := by rw [← hvR]; exact (h.v_pos _ hR').le
  let e : Icc (-R) 0 ≃ Icc 0 (1 - θ) := hbij.equiv v
  have he : Continuous e := by
    refine Continuous.subtype_mk (h.smooth_v.continuous.comp continuous_subtype_val) _
  let hom := he.homeoOfEquivCompactToT2
  let g : ℝ → ℝ := fun y => (hom.symm (projIcc 0 (1 - θ) h1θ y) : ℝ)
  have hg : Continuous g := continuous_subtype_val.comp (hom.symm.continuous.comp continuous_projIcc)
  have hgm : ∀ y, g y ∈ Icc (-R) 0 := fun y => (hom.symm (projIcc 0 (1 - θ) h1θ y)).2
  have hvg : ∀ y ∈ Icc 0 (1 - θ), v (g y) = y := by
    intro y hy
    have : hom (hom.symm (projIcc 0 (1 - θ) h1θ y)) = projIcc 0 (1 - θ) h1θ y :=
      hom.apply_symm_apply _
    have h2 := congrArg Subtype.val this
    rw [projIcc_of_mem h1θ hy] at h2
    have h3 : v (hom.symm (⟨y, hy⟩ : Icc 0 (1 - θ)) : ℝ) = y := h2
    change v (hom.symm (projIcc 0 (1 - θ) h1θ y) : ℝ) = y
    rw [projIcc_of_mem h1θ hy]; exact h3
  have hg0 : g 0 = 0 := by
    apply hanti.injOn (hgm 0) ⟨hR'.le, le_rfl⟩
    rw [hvg 0 ⟨le_rfl, h1θ⟩, hv00]
  have hg1 : g (1 - θ) = -R := by
    apply hanti.injOn (hgm _) ⟨le_rfl, hR'.le⟩
    rw [hvg _ ⟨h1θ, le_rfl⟩, hvR]
  have hgi : ∀ y ∈ Ioo 0 (1 - θ), g y ∈ Ioo (-R) 0 := by
    intro y hy
    have hv := hvg y ⟨hy.1.le, hy.2.le⟩
    refine ⟨lt_of_le_of_ne (hgm y).1 ?_, lt_of_le_of_ne (hgm y).2 ?_⟩
    · intro e; rw [← e, hvR] at hv; exact hy.2.ne hv.symm
    · intro e; rw [e, hv00] at hv; exact hy.1.ne hv
  refine ⟨fun y => - deriv v (g y), ⟨(hcv.comp hg).neg.continuousOn, ?_, ?_, ?_, ?_⟩⟩
  · simp [hg0, hv0]
  · simp [hg1, hvR']
  · intro y hy
    have := hneg (g y) ⟨(hgi y hy).1.le, (hgi y hy).2⟩
    linarith
  · intro y hy
    have hn := hneg (g y) ⟨(hgi y hy).1.le, (hgi y hy).2⟩
    have hd : HasDerivAt g (deriv v (g y))⁻¹ y := by
      refine HasDerivAt.of_local_left_inverse hg.continuousAt (hdv (g y)) hn.ne ?_
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz using hvg z ⟨hz.1.le, hz.2.le⟩
    have := ((hzv (g y) (hgi y hy)).comp y hd).neg
    refine this.congr_deriv ?_
    rw [hvg y ⟨hy.1.le, hy.2.le⟩]
    have hn' := hn.ne
    field_simp
    ring

/-- a smaller speed and a smaller order give a higher trajectory -/
lemma compare {θ₁ θ₂ α₁ α₂ c₁ c₂ : ℝ} {p₁ p₂ : ℝ → ℝ} (h₁ : Phase θ₁ α₁ c₁ p₁)
    (h₂ : Phase θ₂ α₂ c₂ p₂) (hθ : θ₁ ≤ θ₂) (hα : α₁ ≤ α₂) (hc : c₁ ≤ c₂) (hc1 : 0 < c₁)
    (_hθ2 : 0 < θ₂) :
    ∀ y ∈ Icc 0 (1 - θ₂), p₂ y ^ 2 - p₁ y ^ 2 ≤ 0 := by
  intro y hy
  by_contra hlt
  push Not at hlt
  have hcont : ContinuousOn (fun x => p₂ x ^ 2 - p₁ x ^ 2) (Icc 0 y) :=
    ((h₂.cont.mono (Icc_subset_Icc_right hy.2)).pow 2).sub
      ((h₁.cont.mono (Icc_subset_Icc_right (by linarith [hy.2]))).pow 2)
  have hS : IsCompact {x ∈ Icc 0 y | p₂ x ^ 2 - p₁ x ^ 2 ≤ 0} := by
    refine isCompact_Icc.of_isClosed_subset ?_ (fun x hx => hx.1)
    exact isClosed_Icc.isClosed_le hcont continuousOn_const
  obtain ⟨z, hz, hmax⟩ := hS.exists_isGreatest
    ⟨0, ⟨le_rfl, hy.1⟩, by simp [h₁.zero, h₂.zero]⟩
  have hzy : z < y := by
    refine lt_of_le_of_ne hz.1.2 ?_
    rintro rfl
    exact absurd hz.2 (not_le.2 hlt)
  have hanti : AntitoneOn (fun x => p₂ x ^ 2 - p₁ x ^ 2) (Icc z y) := by
    have hd : ∀ x ∈ Ioo z y, HasDerivAt (fun x => p₂ x ^ 2 - p₁ x ^ 2)
        (2 * (x ^ α₂ - x ^ α₁) - 2 * (c₂ * p₂ x - c₁ * p₁ x)) x := by
      intro x hx
      have hx2 : x ∈ Ioo 0 (1 - θ₂) := ⟨hz.1.1.trans_lt hx.1, hx.2.trans_le hy.2⟩
      have hx1 : x ∈ Ioo 0 (1 - θ₁) := ⟨hx2.1, hx2.2.trans_le (by linarith)⟩
      have := ((h₂.der x hx2).pow 2).sub ((h₁.der x hx1).pow 2)
      refine this.congr_deriv ?_
      have q1 := (h₁.pos x hx1).ne'
      have q2 := (h₂.pos x hx2).ne'
      field_simp
      ring
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (hcont.mono (Icc_subset_Icc_left hz.1.1)) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hd x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x hx).deriv]
      have hx2 : x ∈ Ioo 0 (1 - θ₂) := ⟨hz.1.1.trans_lt hx.1, hx.2.trans_le hy.2⟩
      have hx1 : x ∈ Ioo 0 (1 - θ₁) := ⟨hx2.1, hx2.2.trans_le (by linarith)⟩
      have hpos : 0 < p₂ x ^ 2 - p₁ x ^ 2 := by
        by_contra hle
        push Not at hle
        have := hmax ⟨⟨hx2.1.le, hx.2.le⟩, hle⟩
        linarith [hx.1]
      have hp : p₁ x < p₂ x := by
        have q1 := h₁.pos x hx1
        have q2 := h₂.pos x hx2
        nlinarith
      have hr : x ^ α₂ ≤ x ^ α₁ :=
        Real.rpow_le_rpow_of_exponent_ge hx2.1 (by linarith [hx2.2]) hα
      have : c₁ * p₁ x ≤ c₂ * p₂ x :=
        mul_le_mul hc hp.le (h₁.pos x hx1).le (hc1.le.trans hc)
      linarith
  have := hanti ⟨le_rfl, hzy.le⟩ ⟨hzy.le, le_rfl⟩ hzy.le
  simp only at this
  linarith [hz.2]

lemma rigid {θ₁ θ₂ α₁ α₂ c₁ c₂ : ℝ} {p₁ p₂ : ℝ → ℝ} (h₁ : Phase θ₁ α₁ c₁ p₁)
    (h₂ : Phase θ₂ α₂ c₂ p₂) (hθ : θ₁ ≤ θ₂) (hα : α₁ ≤ α₂) (hc : c₁ ≤ c₂) (hc1 : 0 < c₁)
    (hθ1 : 0 < θ₁) (hθ2 : θ₂ < 1) : c₁ = c₂ ∧ θ₁ = θ₂ ∧ α₁ = α₂ := by
  have hθ2' : 0 < θ₂ := hθ1.trans_le hθ
  have hcmp := compare h₁ h₂ hθ hα hc hc1 hθ2'
  have hm : (1 - θ₂) ∈ Icc 0 (1 - θ₂) := ⟨by linarith, le_rfl⟩
  have hm1 : (1 - θ₂) ∈ Icc 0 (1 - θ₁) := ⟨by linarith, by linarith⟩
  have hc2 : 0 < c₂ := hc1.trans_le hc
  have hp1nn : ∀ y ∈ Icc 0 (1 - θ₁), 0 ≤ p₁ y := by
    intro y hy
    rcases hy.1.eq_or_lt with h | h
    · rw [← h, h₁.zero]
    rcases hy.2.eq_or_lt with h' | h'
    · rw [h', h₁.last]; positivity
    · exact (h₁.pos y ⟨h, h'⟩).le
  have k1 : c₂ * θ₂ ≤ p₁ (1 - θ₂) := by
    have := hcmp _ hm
    rw [h₂.last] at this
    have h3 := hp1nn _ hm1
    have h4 : 0 < c₂ * θ₂ := by positivity
    nlinarith
  have hmono : StrictMonoOn (fun y => p₁ y + c₁ * y) (Icc 0 (1 - θ₁)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (h₁.cont.add (by fun_prop)) ?_
    intro y hy
    rw [interior_Icc] at hy
    have := (h₁.der y hy).add ((hasDerivAt_id y).const_mul c₁)
    have e : deriv (fun y => p₁ y + c₁ * y) y = y ^ α₁ / p₁ y := by
      refine HasDerivAt.deriv ?_
      refine this.congr_deriv ?_
      ring
    rw [e]
    exact div_pos (Real.rpow_pos_of_pos hy.1 _) (h₁.pos y hy)
  have hl : (1 - θ₁) ∈ Icc 0 (1 - θ₁) := ⟨by linarith, le_rfl⟩
  have k2 : p₁ (1 - θ₂) + c₁ * (1 - θ₂) ≤ c₁ := by
    have := hmono.monotoneOn hm1 hl (by linarith)
    simp only [h₁.last] at this
    linarith
  have k3 : c₁ * θ₂ ≤ c₂ * θ₂ := mul_le_mul_of_nonneg_right hc hθ2'.le
  have e1 : c₁ = c₂ := by
    have : c₂ * θ₂ ≤ c₁ * θ₂ := by linarith
    exact le_antisymm hc (le_of_mul_le_mul_right this hθ2')
  have e2 : θ₁ = θ₂ := by
    by_contra hne
    have hlt : θ₁ < θ₂ := lt_of_le_of_ne hθ hne
    have := hmono hm1 hl (by linarith)
    simp only [h₁.last] at this
    linarith
  refine ⟨e1, e2, ?_⟩
  by_contra hne
  have hlt : α₁ < α₂ := lt_of_le_of_ne hα hne
  subst e1; subst e2
  set m := 1 - θ₁ with hmdef
  have hm0 : 0 < m := by linarith
  have hm1' : m < 1 := by linarith
  have hr : m ^ α₂ < m ^ α₁ := Real.rpow_lt_rpow_of_exponent_gt hm0 hm1' hlt
  -- near the endpoint the difference of the squares decreases strictly
  have hcE : ContinuousOn (fun x => (x ^ α₂ - x ^ α₁) - (c₁ * p₂ x - c₁ * p₁ x)) (Icc (m / 2) m) := by
    have s : Icc (m / 2) m ⊆ Icc 0 m := Icc_subset_Icc_left (by linarith)
    refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_)
      ((continuousOn_const.mul (h₂.cont.mono s)).sub (continuousOn_const.mul (h₁.cont.mono s)))
    · exact continuousOn_id.rpow_const fun x hx => Or.inl (by
        have : (0 : ℝ) < x := by linarith [hx.1]
        exact this.ne')
    · exact continuousOn_id.rpow_const fun x hx => Or.inl (by
        have : (0 : ℝ) < x := by linarith [hx.1]
        exact this.ne')
  have hEm : (m ^ α₂ - m ^ α₁) - (c₁ * p₂ m - c₁ * p₁ m) < 0 := by
    rw [h₁.last, h₂.last]; linarith
  have hev := (hcE m ⟨by linarith, le_rfl⟩).eventually (gt_mem_nhds hEm)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set z := max (m / 2) (m - ε / 2) with hz
  have hz1 : m / 2 ≤ z := le_max_left _ _
  have hz2 : m - ε / 2 ≤ z := le_max_right _ _
  have hzm : z < m := max_lt (by linarith) (by linarith)
  have hz0 : 0 < z := by linarith
  have hanti : StrictAntiOn (fun x => p₂ x ^ 2 - p₁ x ^ 2) (Icc z m) := by
    have s : Icc z m ⊆ Icc 0 m := Icc_subset_Icc_left hz0.le
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (((h₂.cont.mono s).pow 2).sub ((h₁.cont.mono s).pow 2)) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hx' : x ∈ Ioo 0 m := ⟨hz0.trans hx.1, hx.2⟩
    have hE : (x ^ α₂ - x ^ α₁) - (c₁ * p₂ x - c₁ * p₁ x) < 0 := by
      refine hball ⟨?_, ⟨hz1.trans hx.1.le, hx.2.le⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    have hd : HasDerivAt (fun x => p₂ x ^ 2 - p₁ x ^ 2)
        (2 * ((x ^ α₂ - x ^ α₁) - (c₁ * p₂ x - c₁ * p₁ x))) x := by
      have := ((h₂.der x hx').pow 2).sub ((h₁.der x hx').pow 2)
      refine this.congr_deriv ?_
      have q1 := (h₁.pos x hx').ne'
      have q2 := (h₂.pos x hx').ne'
      field_simp
      ring
    rw [hd.deriv]
    linarith
  have h5 := hanti ⟨le_rfl, hzm.le⟩ ⟨hzm.le, le_rfl⟩ hzm
  have h6 := hcmp z ⟨hz0.le, hzm.le⟩
  have h7 : p₁ m = c₁ * θ₁ := h₁.last
  have h8 : p₂ m = c₁ * θ₁ := h₂.last
  have h9 : p₂ m ^ 2 - p₁ m ^ 2 < p₂ z ^ 2 - p₁ z ^ 2 := h5
  rw [h7, h8] at h9
  linarith

end FlameFront

open FlameFront OMA.S_arxiv_2305_03654_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2305_03654_c2.main := by
  intro θ₁ θ₂ α₁ α₂ c₁ c₂ R₁ R₂ u₁ v₁ u₂ v₂ hθ₁ hθ₂ hα₁ hα₂ h₁ h₂ hθ hα
  obtain ⟨p₁, hp₁⟩ := exists_phase h₁
  obtain ⟨p₂, hp₂⟩ := exists_phase h₂
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have := rigid hp₁ hp₂ hθ hα hlt.le h₁.speed_pos hθ₁.1 hθ₂.2
    exact hlt.ne this.1
  · intro hor
    by_contra hle
    push Not at hle
    obtain ⟨-, e1, e2⟩ := rigid hp₁ hp₂ hθ hα hle h₁.speed_pos hθ₁.1 hθ₂.2
    rcases hor with h | h
    · exact h.ne e1
    · exact h.ne e2
