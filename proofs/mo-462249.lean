import OMAStatements.S_mo_462249
import Mathlib
-- Credit: @pankajarm

theorem OMA.x212w4_h1 (F : (ℝ × ℝ × ℝ) → ℝ) (u u_x u_xx u_xxx v_t : ℝ → ℝ) (x Fu Fq Fp : ℝ)
    (hF : HasFDerivAt F
        (Fu • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
          Fq • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
          Fp • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
        (u x, u_x x, u_xx x))
    (h1 : HasDerivAt u (u_x x) x) (h2 : HasDerivAt u_x (u_xx x) x)
    (h3 : HasDerivAt u_xx (u_xxx x) x)
    (h4 : HasDerivAt (fun y => F (u y, u_x y, u_xx y)) (v_t x) x) :
    v_t x = Fp * u_xxx x + Fq * u_xx x + Fu * u_x x := by
  have hh := h1.prodMk (h2.prodMk h3)
  have := hF.comp_hasDerivAt x hh
  have e := h4.unique this
  rw [e]
  simp
  ring

/-- second derivative test at a global max -/
theorem OMA.x212w4_h2 (f f' : ℝ → ℝ) (x0 d : ℝ) (hmax : ∀ y, f y ≤ f x0)
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : HasDerivAt f' d x0) : d ≤ 0 := by
  have h0 : f' x0 = 0 := IsLocalMax.hasDerivAt_eq_zero
    (Filter.Eventually.of_forall hmax) (hf x0)
  by_contra hd
  push Not at hd
  have ht := hasDerivAt_iff_tendsto_slope.mp hf'
  have ht' : Filter.Tendsto (slope f' x0) (nhdsWithin x0 (Set.Ioi x0)) (nhds d) :=
    ht.mono_left (nhdsWithin_mono _ (fun y hy => ne_of_gt hy))
  have ev : ∀ᶠ y in nhdsWithin x0 (Set.Ioi x0), 0 < slope f' x0 y :=
    ht'.eventually (lt_mem_nhds hd)
  have ev2 : ∀ᶠ y in nhdsWithin x0 (Set.Ioi x0), 0 < f' y := by
    filter_upwards [ev, self_mem_nhdsWithin] with y hy hy2
    rw [slope_def_field, h0, sub_zero] at hy
    have : 0 < y - x0 := sub_pos.mpr hy2
    exact (div_pos_iff_of_pos_right this).mp hy
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ev2
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope f f' hb
    (fun y _ => (hf y).continuousAt.continuousWithinAt) (fun y _ => hf y)
  have p1 : 0 < f' ξ := hsub hξ
  rw [hξe] at p1
  have : 0 < b - x0 := sub_pos.mpr hb
  have := (div_pos_iff_of_pos_right this).mp p1
  linarith [hmax b]

/-- derivative sign at the first touching time -/
theorem OMA.x212w4_h3 (g : ℝ → ℝ) (t0 d : ℝ) (ht0 : 0 < t0)
    (hlt : ∀ t, 0 ≤ t → t < t0 → g t < g t0) (hg : HasDerivAt g d t0) : 0 ≤ d := by
  have ht := hasDerivAt_iff_tendsto_slope.mp hg
  have ht' : Filter.Tendsto (slope g t0) (nhdsWithin t0 (Set.Iio t0)) (nhds d) :=
    ht.mono_left (nhdsWithin_mono _ (fun y hy => ne_of_lt hy))
  apply ge_of_tendsto ht'
  have hI : Set.Ioo 0 t0 ∈ nhdsWithin t0 (Set.Iio t0) := Ioo_mem_nhdsLT ht0
  filter_upwards [hI] with t ht
  rw [slope_def_field]
  have a1 : g t - g t0 < 0 := sub_neg.mpr (hlt t ht.1.le ht.2)
  have a2 : t - t0 < 0 := sub_neg.mpr ht.2
  exact (div_pos_of_neg_of_neg a1 a2).le

theorem OMA.x212w4_h4 (P T M K ε : ℝ) (v v_t v_x v_xx a b c : ℝ → ℝ → ℝ)
    (hP : 0 < P) (hK : 0 ≤ K) (hε : 0 < ε)
    (hcont : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T))
    (hper : ∀ x t, v (x + P) t = v x t)
    (hvt : ∀ x, ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s => v x s) (v_t x t) t)
    (hvx : ∀ x, ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun y => v y t) (v_x x t) x)
    (hvxx : ∀ x, ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun y => v_x y t) (v_xx x t) x)
    (ha : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ a x t)
    (hc : ∀ x, ∀ t ∈ Set.Icc 0 T, c x t ≤ M)
    (heq : ∀ x, ∀ t ∈ Set.Icc 0 T,
      v_t x t = a x t * v_xx x t + b x t * v_x x t + c x t * v x t)
    (h0 : ∀ x, v x 0 ≤ K) :
    ∀ x, ∀ t ∈ Set.Icc 0 T, Real.exp (-M * t) * v x t - K - ε * (1 + t) < 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x1, t1, ht1, hw1⟩ := hcon
  let w : ℝ × ℝ → ℝ := fun p => Real.exp (-M * p.2) * v p.1 p.2 - K - ε * (1 + p.2)
  have wcont : ContinuousOn w (Set.univ ×ˢ Set.Icc 0 T) := by
    have e1 : Continuous (fun p : ℝ × ℝ => Real.exp (-M * p.2)) := by fun_prop
    have e2 : Continuous (fun p : ℝ × ℝ => K + ε * (1 + p.2)) := by fun_prop
    have := (e1.continuousOn.mul hcont).sub e2.continuousOn
    refine this.congr (fun p _ => ?_)
    simp only [w]
    show _ = Real.exp (-M * p.2) * v p.1 p.2 - (K + ε * (1 + p.2))
    ring
  have hred : ∀ x t, ∃ y ∈ Set.Ico 0 P, v x t = v y t := fun x t =>
    (show Function.Periodic (fun y => v y t) P from fun y => hper y t).exists_mem_Ico₀ hP x
  set S := (Set.Icc 0 P ×ˢ Set.Icc 0 T) ∩ w ⁻¹' (Set.Ici 0) with hS
  have hSc : IsClosed S :=
    (wcont.mono (Set.prod_mono (Set.subset_univ _) le_rfl)).preimage_isClosed_of_isClosed
      (isClosed_Icc.prod isClosed_Icc) isClosed_Ici
  have hSk : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hSc Set.inter_subset_left
  have hSn : S.Nonempty := by
    obtain ⟨y, hy, hyv⟩ := hred x1 t1
    refine ⟨(y, t1), ⟨⟨Set.Ico_subset_Icc_self hy, ht1⟩, ?_⟩⟩
    show 0 ≤ Real.exp (-M * t1) * v y t1 - K - ε * (1 + t1)
    rw [← hyv]; exact hw1
  obtain ⟨p0, hp0, hmin⟩ := hSk.exists_isMinOn hSn continuous_snd.continuousOn
  set t0 := p0.2 with ht0def
  have ht0 : t0 ∈ Set.Icc 0 T := hp0.1.2
  have hw0 : 0 ≤ w p0 := hp0.2
  have hbefore : ∀ x t, 0 ≤ t → t < t0 →
      Real.exp (-M * t) * v x t - K - ε * (1 + t) < 0 := by
    intro x t h1 h2
    by_contra hh
    push Not at hh
    obtain ⟨y, hy, hyv⟩ := hred x t
    have hm : (y, t) ∈ S := by
      refine ⟨⟨Set.Ico_subset_Icc_self hy, h1, le_trans h2.le ht0.2⟩, ?_⟩
      show 0 ≤ Real.exp (-M * t) * v y t - K - ε * (1 + t)
      rw [← hyv]; exact hh
    have : p0.2 ≤ t := hmin hm
    linarith
  have ht0pos : 0 < t0 := by
    rcases lt_or_eq_of_le ht0.1 with h | h
    · exact h
    · exfalso
      have : w p0 = Real.exp (-M * t0) * v p0.1 t0 - K - ε * (1 + t0) := rfl
      rw [← h] at this
      simp only [mul_zero, Real.exp_zero, one_mul, add_zero, mul_one] at this
      have := h0 p0.1
      linarith
  obtain ⟨xs, hxs, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hP.le)
    (fun x _ => (hvx x t0 ht0).continuousAt.continuousWithinAt : ContinuousOn (fun y => v y t0) (Set.Icc 0 P))
  have hgmax : ∀ y, v y t0 ≤ v xs t0 := by
    intro y
    obtain ⟨y', hy', hyv⟩ := hred y t0
    rw [hyv]
    exact hmax (Set.Ico_subset_Icc_self hy')
  have hexp : 0 < Real.exp (-M * t0) := Real.exp_pos _
  have hwp0 : 0 ≤ Real.exp (-M * t0) * v p0.1 t0 - K - ε * (1 + t0) := hw0
  have hwxs : 0 ≤ Real.exp (-M * t0) * v xs t0 - K - ε * (1 + t0) := by
    have := mul_le_mul_of_nonneg_left (hgmax p0.1) hexp.le
    linarith
  have hvpos : 0 < v xs t0 := by
    have : 0 < Real.exp (-M * t0) * v xs t0 := by nlinarith
    exact pos_of_mul_pos_right this hexp.le
  have vx0 : v_x xs t0 = 0 :=
    IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hgmax) (hvx xs t0 ht0)
  have vxx : v_xx xs t0 ≤ 0 :=
    OMA.x212w4_h2 (fun y => v y t0) (fun y => v_x y t0) xs _ hgmax (fun y => hvx y t0 ht0)
      (hvxx xs t0 ht0)
  have hd1 : HasDerivAt (fun t => Real.exp (-M * t)) (Real.exp (-M * t0) * (-M)) t0 := by
    have := ((hasDerivAt_id t0).const_mul (-M)).exp
    simp only [id, mul_one] at this
    exact this
  have hd2 : HasDerivAt (fun t => 1 + t) 1 t0 := (hasDerivAt_id t0).const_add 1
  have hg : HasDerivAt (fun t => Real.exp (-M * t) * v xs t - K - ε * (1 + t))
      (Real.exp (-M * t0) * (-M) * v xs t0 + Real.exp (-M * t0) * v_t xs t0 - ε * 1) t0 :=
    ((hd1.mul (hvt xs t0 ht0)).sub_const K).sub (hd2.const_mul ε)
  have hD := OMA.x212w4_h3 _ t0 _ ht0pos (fun t h1 h2 => by
    have := hbefore xs t h1 h2
    linarith) hg
  rw [heq xs t0 ht0, vx0] at hD
  have q1 : a xs t0 * v_xx xs t0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (ha xs t0 ht0) vxx
  have q2 : (c xs t0 - M) * v xs t0 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith [hc xs t0 ht0]) hvpos.le
  have q3 : Real.exp (-M * t0) * (a xs t0 * v_xx xs t0 + (c xs t0 - M) * v xs t0) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hexp.le (by linarith)
  nlinarith

theorem OMA.x212w4_h5 (P T M K : ℝ) (v v_t v_x v_xx a b c : ℝ → ℝ → ℝ)
    (hP : 0 < P) (hK : 0 ≤ K)
    (hcont : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T))
    (hper : ∀ x t, v (x + P) t = v x t)
    (hvt : ∀ x, ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s => v x s) (v_t x t) t)
    (hvx : ∀ x, ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun y => v y t) (v_x x t) x)
    (hvxx : ∀ x, ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun y => v_x y t) (v_xx x t) x)
    (ha : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ a x t)
    (hc : ∀ x, ∀ t ∈ Set.Icc 0 T, c x t ≤ M)
    (heq : ∀ x, ∀ t ∈ Set.Icc 0 T,
      v_t x t = a x t * v_xx x t + b x t * v_x x t + c x t * v x t)
    (h0 : ∀ x, v x 0 ≤ K) :
    ∀ x, ∀ t ∈ Set.Icc 0 T, v x t ≤ K * Real.exp (M * t) := by
  intro x t ht
  by_contra hcon
  push Not at hcon
  have he : Real.exp (-M * t) * Real.exp (M * t) = 1 := by
    rw [← Real.exp_add]; simp
  have hexp : 0 < Real.exp (-M * t) := Real.exp_pos _
  have hδ : K < Real.exp (-M * t) * v x t := by
    have := mul_lt_mul_of_pos_left hcon hexp
    rw [mul_comm K, ← mul_assoc, he, one_mul] at this
    exact this
  set δ := Real.exp (-M * t) * v x t - K with hδdef
  have h1t : 0 < 1 + t := by linarith [ht.1]
  have hεpos : 0 < δ / (2 * (1 + t)) := by
    apply div_pos <;> linarith
  have := OMA.x212w4_h4 P T M K (δ / (2 * (1 + t))) v v_t v_x v_xx a b c hP hK hεpos hcont hper
    hvt hvx hvxx ha hc heq h0 x t ht
  have e : δ / (2 * (1 + t)) * (1 + t) = δ / 2 := by field_simp
  rw [e] at this
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_462249.main := by
  refine ⟨OMA.x212w4_h1, ?_⟩
  intro P T M K v v_t v_x v_xx a b c hP hT hK hcont hper hvt hvx hvxx ha hc heq h0 x t ht
  rw [abs_le]
  constructor
  · have := OMA.x212w4_h5 P T M K (fun x t => -v x t) (fun x t => -v_t x t)
      (fun x t => -v_x x t) (fun x t => -v_xx x t) a b c hP hK
      (by
        have : Function.uncurry (fun x t => -v x t) = fun p => -Function.uncurry v p := by
          funext p; rfl
        rw [this]; exact hcont.neg)
      (fun x t => by simp only [hper x t])
      (fun x t ht => (hvt x t ht).neg) (fun x t ht => (hvx x t ht).neg)
      (fun x t ht => (hvxx x t ht).neg) ha hc
      (fun x t ht => by simp only [heq x t ht]; ring)
      (fun x => by have := h0 x; rw [abs_le] at this; linarith) x t ht
    linarith
  · exact OMA.x212w4_h5 P T M K v v_t v_x v_xx a b c hP hK hcont hper hvt hvx hvxx ha hc heq
      (fun x => le_trans (le_abs_self _) (h0 x)) x t ht
