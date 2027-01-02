import OMAStatements.S_arxiv_2410_18776_c2
open OMA.S_arxiv_2410_18776_c2
open MeasureTheory Set Filter

variable {T : ℝ} {f g : ℝ → ℝ}

private lemma Hbounded (hf : H1 T f) (q : ENNReal) : MemLp f q (times T) := by
  let : IsFiniteMeasure (times T) := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hf.1.continuousOn
  have hm := hf.1.continuousOn.mono uIoc_subset_uIcc
  exact MemLp.of_bound (hm.aestronglyMeasurable measurableSet_uIoc) C
    (ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => hC t (uIoc_subset_uIcc ht))

private lemma Hdiff (hf : H1 T f) :
    ∀ᵐ t ∂times T, HasDerivAt f (deriv f t) t := by
  apply (ae_restrict_iff' measurableSet_uIoc).mpr
  filter_upwards [hf.1.ae_differentiableAt] with t ht h
  exact (ht (uIoc_subset_uIcc h)).hasDerivAt

private lemma Hprod (hf : H1 T f) (hg : H1 T g) : H1 T (f * g) := by
  have p : MemLp (fun t => deriv f t * g t) 2 (times T) := (Hbounded hg ⊤).mul' hf.2
  have q : MemLp (fun t => f t * deriv g t) 2 (times T) := hg.2.mul' (Hbounded hf ⊤)
  refine ⟨hf.1.fun_mul hg.1, (memLp_congr_ae ?_).mp (p.add q)⟩
  filter_upwards [Hdiff hf, Hdiff hg] with t h k
  exact (h.mul k).deriv.symm

private lemma Hneg (hf : H1 T f) : H1 T (-f) := by
  refine ⟨hf.1.neg, (memLp_congr_ae ?_).mp hf.2.neg⟩
  filter_upwards [Hdiff hf] with t h
  exact h.neg.deriv.symm

private lemma Hprim (hf : MemLp f 2 (times T)) :
    H1 T (fun t => ∫ s in (0 : ℝ)..t, f s) ∧
    deriv (fun t => ∫ s in (0 : ℝ)..t, f s) =ᵐ[times T] f := by
  let : IsFiniteMeasure (times T) := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hi : IntervalIntegrable f volume 0 T := intervalIntegrable_iff.mpr
    (hf.integrable (by norm_num))
  have eq : deriv (fun t => ∫ s in (0 : ℝ)..t, f s) =ᵐ[times T] f := by
    apply (ae_restrict_iff' measurableSet_uIoc).mpr
    filter_upwards [hi.ae_hasDerivAt_integral] with t ht h
    exact (ht (uIoc_subset_uIcc h) 0 (by simp)).deriv
  exact ⟨⟨hi.absolutelyContinuousOnInterval_intervalIntegral (by simp),
    (memLp_congr_ae eq).mpr hf⟩, eq⟩

private lemma testRotation {x y A B : ℝ → ℝ} (hx : H1 T x) (hy : H1 T y)
    (stat : stationary T x y A B) (φ : ℝ → ℝ) (hφ : H1 T φ) :
    (∫ t in (0 : ℝ)..T,
      (x t * deriv y t - y t * deriv x t) * deriv φ t +
      (x t * B t - y t * A t) * φ t) = 0 := by
  obtain ⟨Λ, hΛ, h⟩ := stat
  specialize h (-(y * φ)) (x * φ) (Hneg (Hprod hy hφ)) (Hprod hx hφ)
  have normal : x * -(y * φ) + y * (x * φ) = 0 := by
    funext t
    simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.zero_apply]
    ring
  rw [normal, hΛ, add_zero] at h
  refine Eq.trans (intervalIntegral.integral_congr_ae_restrict ?_) h
  filter_upwards [Hdiff hx, Hdiff hy, Hdiff hφ] with t dx dy dφ
  rw [((dy.mul dφ).neg).deriv, (dx.mul dφ).deriv]
  simp only [Pi.mul_apply, Pi.neg_apply]
  ring

private lemma angular {ω F : ℝ → ℝ} (hT : 0 < T)
    (hω : MemLp ω 2 (times T)) (hF : MemLp F 2 (times T))
    (htest : ∀ φ, H1 T φ →
      (∫ t in (0 : ℝ)..T, ω t * deriv φ t + F t * φ t) = 0) :
    ∃ w, H1 T w ∧ ω =ᵐ[times T] w ∧ w 0 = 0 ∧ w T = 0 ∧
      ∀ t, w t = ∫ s in (0 : ℝ)..t, F s := by
  let : IsFiniteMeasure (times T) := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let w (t : ℝ) := ∫ s in (0 : ℝ)..t, F s
  obtain ⟨hw, hdw⟩ : H1 T w ∧ deriv w =ᵐ[times T] F := Hprim hF
  have h0 : w 0 = 0 := by simp [w]
  have h1 : H1 T (fun _ => (1 : ℝ)) := by
    refine ⟨LipschitzOnWith.absolutelyContinuousOnInterval (K := 0)
      (by intro a _ b _; simp), ?_⟩
    simpa only [deriv_const'] using (memLp_const (μ := times T) (p := 2) (0 : ℝ))
  have hEnd : w T = 0 := by simpa [w] using htest _ h1
  refine ⟨w, hw, ?_, h0, hEnd, fun _ => rfl⟩
  let φ (t : ℝ) := ∫ s in (0 : ℝ)..t, (ω - w) s
  have hr := hω.sub (Hbounded hw 2)
  obtain ⟨hφ, hdφ⟩ : H1 T φ ∧ deriv φ =ᵐ[times T] ω - w := Hprim hr
  let J (t : ℝ) := ω t * deriv φ t + F t * φ t
  let K (t : ℝ) := deriv w t * φ t + w t * deriv φ t
  have iJ : IntervalIntegrable J volume 0 T :=
    intervalIntegrable_iff.mpr ((hω.integrable_mul hφ.2).add (hF.integrable_mul (Hbounded hφ 2)))
  have iK : IntervalIntegrable K volume 0 T :=
    intervalIntegrable_iff.mpr ((hw.2.integrable_mul (Hbounded hφ 2)).add
      ((Hbounded hw 2).integrable_mul hφ.2))
  have ze : (∫ t in (0 : ℝ)..T, J t - K t) = 0 := by
    rw [intervalIntegral.integral_sub iJ iK]
    unfold J K
    rw [htest _ hφ, hw.1.integral_deriv_mul_eq_sub hφ.1, h0, hEnd]
    ring
  have sq : (fun t => J t - K t) =ᵐ[times T] (fun t => (ω t - w t)^2) := by
    filter_upwards [hdw, hdφ] with t ht ht'
    unfold J K
    rw [ht, ht', Pi.sub_apply]
    ring
  have nn : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] (fun t => J t - K t) := by
    rw [← uIoc_of_le hT.le]
    filter_upwards [sq] with t ht
    exact ht.symm ▸ sq_nonneg (ω t - w t)
  have hz := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT.le nn
    (iJ.sub iK)).mp ze
  rw [← uIoc_of_le hT.le] at hz
  filter_upwards [sq, hz] with t he hz'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (he.symm.trans hz'))

private lemma circle {x y w : ℝ → ℝ} (hT : 0 < T) (hx : H1 T x) (hy : H1 T y)
    (h : ∀ t ∈ Icc 0 T, x t ^ 2 + y t ^ 2 = 1)
    (hw : (fun t => x t * deriv y t - y t * deriv x t) =ᵐ[times T] w) :
    deriv x =ᵐ[times T] -(y * w) ∧ deriv y =ᵐ[times T] x * w := by
  have interior : ∀ᵐ t ∂times T, t ∈ Ioo 0 T := by
    unfold times
    rw [uIoc_of_le hT.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  have pair : ∀ᵐ t ∂times T,
      deriv x t = -(y t * w t) ∧ deriv y t = x t * w t := by
    filter_upwards [Hdiff hx, Hdiff hy, hw, interior] with t dx dy eq ht
    have val := h t (Ioo_subset_Icc_self ht)
    have fixed : HasDerivAt (fun s => x s * x s + y s * y s) 0 t := by
      refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      simpa only [sq] using h s (Ioo_subset_Icc_self hs)
    have orth : deriv x t * x t + x t * deriv x t +
        (deriv y t * y t + y t * deriv y t) = 0 :=
      ((dx.fun_mul dx).add (dy.fun_mul dy)).unique fixed
    rw [← eq]
    constructor
    · linarith only [congrArg (fun z => z * deriv x t) val,
        congrArg (fun z => z * x t) orth]
    · linarith only [congrArg (fun z => z * deriv y t) val,
        congrArg (fun z => z * y t) orth]
  exact ⟨pair.mono fun _ ht => ht.1, pair.mono fun _ ht => ht.2⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_18776_c2.main := by
  intro T R c Γ p x y hT _ _ hx hy h A B hA hB stat
  have hω : MemLp (fun t => x t * deriv y t - y t * deriv x t) 2 (times T) :=
    (hy.2.mul' (Hbounded hx ⊤)).sub (hx.2.mul' (Hbounded hy ⊤))
  have hF : MemLp (fun t => x t * B t - y t * A t) 2 (times T) :=
    (hB.mul' (Hbounded hx ⊤)).sub (hA.mul' (Hbounded hy ⊤))
  obtain ⟨w, hw, eq, h0, he, prim⟩ := angular hT hω hF (testRotation hx hy stat)
  obtain ⟨dx, dy⟩ := circle hT hx hy h eq
  refine ⟨-(y * w), x * w, w, Hneg (Hprod hy hw), Hprod hx hw, hw, dx, dy,
    ?_, ?_, ?_, ?_, fun t _ => ⟨?_, rfl, prim t⟩⟩
  all_goals simp [h0, he]
