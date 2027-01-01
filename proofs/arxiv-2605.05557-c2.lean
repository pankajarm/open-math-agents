import OMAStatements.S_arxiv_2605_05557_c2
import Mathlib

namespace KA2605
open OMA.S_arxiv_2605_05557_c2 MeasureTheory
open scoped InnerProductSpace

lemma gram (a b : E3) : ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2 =
    (a 0 * b 1 - a 1 * b 0) ^ 2 + (a 0 * b 2 - a 2 * b 0) ^ 2 + (a 1 * b 2 - a 2 * b 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

lemma cross_ge (a b : E3) : |a 0 * b 1 - a 1 * b 0| ≤ cross a b := by
  unfold cross
  rw [gram]
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (a 0 * b 2 - a 2 * b 0), sq_nonneg (a 1 * b 2 - a 2 * b 1)]

lemma cross_planar (a b : E3) (ha : a 2 = 0) (hb : b 2 = 0) :
    cross a b = |a 0 * b 1 - a 1 * b 0| := by
  unfold cross
  rw [gram, ha, hb, ← Real.sqrt_sq_eq_abs]
  congr 1; ring

lemma cross_smul (r : ℝ) (a b : E3) : cross (r • a) (r • b) = r ^ 2 * cross a b := by
  unfold cross
  rw [norm_smul, norm_smul, inner_smul_left, inner_smul_right, Real.norm_eq_abs, conj_trivial,
    mul_pow, mul_pow, sq_abs,
    show r ^ 2 * ‖a‖ ^ 2 * (r ^ 2 * ‖b‖ ^ 2) - (r * (r * ⟪a, b⟫_ℝ)) ^ 2 =
      (r ^ 2) ^ 2 * (‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

lemma coord {f : ℝ → E3} {f' : E3} {x : ℝ} (h : HasDerivAt f f' x) (i : Fin 3) :
    HasDerivAt (fun x => f x i) (f' i) x :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt x h)

lemma cont_coord {f : ℝ → ℝ → E3} (h : Continuous (Function.uncurry f)) (i : Fin 3) :
    Continuous (fun p : ℝ × ℝ => f p.1 p.2 i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp h

lemma cont_cross {X : Type} [TopologicalSpace X] {f g : X → E3} (hf : Continuous f)
    (hg : Continuous g) : Continuous (fun x => cross (f x) (g x)) := by
  unfold cross; fun_prop

lemma slice {F : ℝ → ℝ → ℝ} (h : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) (t : ℝ) :
    Continuous (fun s => F s t) := h.comp (by fun_prop : Continuous fun s : ℝ => (s, t))

lemma slice' {F : ℝ → ℝ → ℝ} (h : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) (s : ℝ) :
    Continuous (fun t => F s t) := h.comp (by fun_prop : Continuous fun t : ℝ => (s, t))

lemma cswap {F : ℝ → ℝ → ℝ} (h : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) (L : ℝ) :
    Continuous (fun t => ∫ s in (0 : ℝ)..L, F s t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t s => F s t) (h.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.2, q.1))) _ _

/-- Scalar form of the calibration. -/
lemma green {x y xs ys xt yt xst yst A : ℝ → ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (cx : Continuous (fun p : ℝ × ℝ => x p.1 p.2)) (cy : Continuous (fun p : ℝ × ℝ => y p.1 p.2))
    (cxs : Continuous (fun p : ℝ × ℝ => xs p.1 p.2)) (cys : Continuous (fun p : ℝ × ℝ => ys p.1 p.2))
    (cxt : Continuous (fun p : ℝ × ℝ => xt p.1 p.2)) (cyt : Continuous (fun p : ℝ × ℝ => yt p.1 p.2))
    (cxst : Continuous (fun p : ℝ × ℝ => xst p.1 p.2))
    (cyst : Continuous (fun p : ℝ × ℝ => yst p.1 p.2))
    (cA : Continuous (fun p : ℝ × ℝ => A p.1 p.2))
    (dxs : ∀ s t, HasDerivAt (fun s => x s t) (xs s t) s)
    (dys : ∀ s t, HasDerivAt (fun s => y s t) (ys s t) s)
    (dxt : ∀ s t, HasDerivAt (fun t => x s t) (xt s t) t)
    (dyt : ∀ s t, HasDerivAt (fun t => y s t) (yt s t) t)
    (dxst : ∀ s t, HasDerivAt (fun t => xs s t) (xst s t) t)
    (dyst : ∀ s t, HasDerivAt (fun t => ys s t) (yst s t) t)
    (dxts : ∀ s t, HasDerivAt (fun s => xt s t) (xst s t) s)
    (dyts : ∀ s t, HasDerivAt (fun s => yt s t) (yst s t) s)
    (hper : ∀ t, x L t * yt L t - y L t * xt L t = x 0 t * yt 0 t - y 0 t * xt 0 t)
    (hA : ∀ s t, |xs s t * yt s t - ys s t * xt s t| ≤ A s t) :
    ∫ s in (0 : ℝ)..L, ((x s 1 * ys s 1 - y s 1 * xs s 1) / 2 -
      (x s 0 * ys s 0 - y s 0 * xs s 0) / 2) ≤ ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..L, A s t := by
  set D : ℝ → ℝ → ℝ := fun s t => (xt s t * ys s t + x s t * yst s t -
    (yt s t * xs s t + y s t * xst s t)) / 2 with hD
  have hDc : Continuous (fun p : ℝ × ℝ => D p.1 p.2) := by simp only [hD]; fun_prop
  set J : ℝ → ℝ → ℝ := fun s t => xs s t * yt s t - ys s t * xt s t with hJ
  have hJc : Continuous (fun p : ℝ × ℝ => J p.1 p.2) := by simp only [hJ]; fun_prop
  have e1 : ∀ s, (x s 1 * ys s 1 - y s 1 * xs s 1) / 2 -
      (x s 0 * ys s 0 - y s 0 * xs s 0) / 2 = ∫ t in (0 : ℝ)..1, D s t := by
    intro s
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => (x s t * ys s t - y s t * xs s t) / 2)
      (fun t _ => ?_) ((slice' hDc s).intervalIntegrable _ _)]
    exact (((dxt s t).mul (dyst s t)).sub ((dyt s t).mul (dxst s t))).div_const 2
  simp only [e1]
  rw [intervalIntegral_intervalIntegral_swap]
  swap
  · have := (hDc.continuousOn (s := Set.uIcc 0 L ×ˢ Set.uIcc 0 1)).integrableOn_compact
      (μ := (volume : Measure (ℝ × ℝ))) (isCompact_uIcc.prod isCompact_uIcc)
    exact this.mono_set (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  apply intervalIntegral.integral_mono_on zero_le_one
    ((cswap hDc L).intervalIntegrable _ _) ((cswap cA L).intervalIntegrable _ _)
  intro t _
  have hi : IntervalIntegrable (fun s => D s t + J s t) volume 0 L :=
    ((slice hDc t).add (slice hJc t)).intervalIntegrable _ _
  have e2 : ∫ s in (0 : ℝ)..L, (D s t + J s t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => (x s t * yt s t - y s t * xt s t) / 2)
      (fun s _ => ?_) hi]
    · simp only [hper t, sub_self]
    · refine ((((dxs s t).mul (dyts s t)).sub ((dys s t).mul (dxts s t))).div_const 2).congr_deriv ?_
      simp only [hD, hJ]; ring
  replace e2 := (intervalIntegral.integral_add ((slice hDc t).intervalIntegrable _ _)
    ((slice hJc t).intervalIntegrable _ _)).symm.trans e2
  have e3 : ∫ s in (0 : ℝ)..L, D s t = ∫ s in (0 : ℝ)..L, -J s t := by
    rw [intervalIntegral.integral_neg]; linarith
  rw [e3]
  apply intervalIntegral.integral_mono_on hL ((slice hJc t).neg.intervalIntegrable _ _)
    ((slice cA t).intervalIntegrable _ _)
  intro s _
  exact (neg_le_abs _).trans (hA s t)

lemma cont_Γ (G : Motion) : Continuous (Function.uncurry G.Γ) := by
  have hcΓ : Continuous (fun s => G.Γ s 0) :=
    continuous_iff_continuousAt.mpr fun s => (G.has_ds s 0).continuousAt
  have e : Function.uncurry G.Γ = fun p : ℝ × ℝ => G.Γ p.1 0 + ∫ t in (0 : ℝ)..p.2, G.dt p.1 t := by
    funext p
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => G.has_dt p.1 t)
      ((G.cont_dt.comp (by fun_prop : Continuous fun t : ℝ => (p.1, t))).intervalIntegrable _ _)]
    simp [Function.uncurry]
  rw [e]
  refine (hcΓ.comp continuous_fst).add ?_
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (p : ℝ × ℝ) t => G.dt p.1 t) (s := fun p => p.2)
    (G.cont_dt.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2))) continuous_snd

/-- The projected-area calibration. -/
lemma lower (G : Motion) :
    ∫ s in (0 : ℝ)..(2 * Real.pi), ((G.Γ s 1 0 * G.ds s 1 1 - G.Γ s 1 1 * G.ds s 1 0) / 2 -
      (G.Γ s 0 0 * G.ds s 0 1 - G.Γ s 0 1 * G.ds s 0 0) / 2) ≤ sweptArea G := by
  have hper : ∀ s t, G.dt (s + 2 * Real.pi) t = G.dt s t := by
    intro s t
    have h := G.has_dt (s + 2 * Real.pi) t
    simp only [G.periodic] at h
    exact h.unique (G.has_dt s t)
  refine green (x := fun s t => G.Γ s t 0) (y := fun s t => G.Γ s t 1)
    (xs := fun s t => G.ds s t 0) (ys := fun s t => G.ds s t 1)
    (xt := fun s t => G.dt s t 0) (yt := fun s t => G.dt s t 1)
    (xst := fun s t => G.dst s t 0) (yst := fun s t => G.dst s t 1)
    (A := fun s t => cross (G.ds s t) (G.dt s t)) (by positivity)
    (cont_coord (cont_Γ G) 0) (cont_coord (cont_Γ G) 1) (cont_coord G.cont_ds 0)
    (cont_coord G.cont_ds 1) (cont_coord G.cont_dt 0) (cont_coord G.cont_dt 1)
    (cont_coord G.cont_dst 0) (cont_coord G.cont_dst 1) (cont_cross G.cont_ds G.cont_dt)
    (fun s t => coord (G.has_ds s t) 0) (fun s t => coord (G.has_ds s t) 1)
    (fun s t => coord (G.has_dt s t) 0) (fun s t => coord (G.has_dt s t) 1)
    (fun s t => coord (G.has_dt_ds s t) 0) (fun s t => coord (G.has_dt_ds s t) 1)
    (fun s t => coord (G.has_ds_dt s t) 0) (fun s t => coord (G.has_ds_dt s t) 1)
    (fun t => ?_) (fun s t => cross_ge _ _)
  have h1 := hper 0 t
  have h2 := G.periodic 0 t
  rw [zero_add] at h1 h2
  simp only [h1, h2]

noncomputable def radial (c c' : ℝ → E3) (R : ℝ) (h : ∀ s, HasDerivAt c (c' s) s) (hc : Continuous c')
    (hp : ∀ s, c (s + 2 * Real.pi) = c s) : Motion where
  Γ s t := (1 + (R - 1) * t) • c s
  ds s t := (1 + (R - 1) * t) • c' s
  dt s _ := (R - 1) • c s
  dst s _ := (R - 1) • c' s
  cont_ds := by simp only [Function.uncurry_def]; fun_prop
  cont_dt := by
    have : Continuous c := continuous_iff_continuousAt.mpr fun s => (h s).continuousAt
    simp only [Function.uncurry_def]; fun_prop
  cont_dst := by simp only [Function.uncurry_def]; fun_prop
  has_ds s t := (h s).const_smul (1 + (R - 1) * t)
  has_dt s t := by
    have : HasDerivAt (fun t : ℝ => 1 + (R - 1) * t) (R - 1) t := by
      simpa using ((hasDerivAt_id t).const_mul (R - 1)).const_add 1
    exact this.smul_const (c s)
  has_dt_ds s t := by
    have : HasDerivAt (fun t : ℝ => 1 + (R - 1) * t) (R - 1) t := by
      simpa using ((hasDerivAt_id t).const_mul (R - 1)).const_add 1
    exact this.smul_const (c' s)
  has_ds_dt s _ := (h s).const_smul (R - 1)
  periodic s t := by rw [hp]

end KA2605

open KA2605 OMA.S_arxiv_2605_05557_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_05557_c2.main := by
  intro c c' R Λ h hc hp hz hstar hR hwin hlen
  have hcc : Continuous c := continuous_iff_continuousAt.mpr fun s => (h s).continuousAt
  have hz' : ∀ s, c' s 2 = 0 := by
    intro s
    have h1 := coord (h s) 2
    simp only [hz] at h1
    exact h1.unique (hasDerivAt_const s (0 : ℝ))
  have harea : sweptArea (radial c c' R h hc hp) = (R ^ 2 - 1) *
      ((∫ s in (0 : ℝ)..(2 * Real.pi), (c s 0 * c' s 1 - c s 1 * c' s 0)) / 2) := by
    unfold sweptArea
    have e : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ∫ s in (0 : ℝ)..(2 * Real.pi),
        cross ((radial c c' R h hc hp).ds s t) ((radial c c' R h hc hp).dt s t) =
        (1 + (R - 1) * t) * ((R - 1) *
          ∫ s in (0 : ℝ)..(2 * Real.pi), (c s 0 * c' s 1 - c s 1 * c' s 0)) := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hr : 0 ≤ 1 + (R - 1) * t := by nlinarith [ht.1]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      congr 1
      funext s
      simp only [radial]
      rw [cross_planar _ _ (by simp [hz']) (by simp [hz])]
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [← abs_neg, abs_of_nonneg]
      · ring
      · have := mul_nonneg hr (mul_nonneg (sub_nonneg.mpr hR) (hstar s))
        nlinarith
    rw [intervalIntegral.integral_congr e, intervalIntegral.integral_mul_const]
    have : ∫ t in (0 : ℝ)..1, (1 + (R - 1) * t) = (R + 1) / 2 := by
      rw [intervalIntegral.integral_add (by simp) (by apply Continuous.intervalIntegrable; fun_prop),
        intervalIntegral.integral_const_mul]
      simp; ring
    rw [this]; ring
  refine ⟨radial c c' R h hc hp, fun s t => rfl, ⟨fun s => by simp [radial],
    fun s => by simp [radial], fun t ht => ?_⟩, harea, fun G' hG' => ?_⟩
  · have hr : 1 ≤ 1 + (R - 1) * t := by nlinarith [ht.1]
    have hrR : 1 + (R - 1) * t ≤ R := by nlinarith [ht.2]
    have hr0 : 0 < 1 + (R - 1) * t := by linarith
    simp only [radial]
    set r := 1 + (R - 1) * t
    refine ⟨fun x hx y hy hxy => hwin.1 hx hy (smul_right_injective _ hr0.ne' hxy),
      fun s => smul_ne_zero hr0.ne' (hwin.2.1 s), fun s u v => ?_, ?_⟩
    · rw [← smul_sub, ← smul_sub, ← smul_sub, ← smul_sub, cross_smul, norm_smul, norm_smul,
        norm_smul, Real.norm_of_nonneg hr0.le]
      have h1 := hwin.2.2.1 s u v
      set P := ‖c u - c s‖ * ‖c v - c u‖ * ‖c s - c v‖ with hP
      have hP0 : 0 ≤ P := by positivity
      calc 2 * (r ^ 2 * cross (c u - c s) (c v - c s))
          = r ^ 2 * (2 * cross (c u - c s) (c v - c s)) := by ring
        _ ≤ r ^ 2 * P := by gcongr
        _ ≤ r ^ 2 * P * r := le_mul_of_one_le_right (by positivity) hr
        _ = _ := by rw [hP]; ring
    · refine le_trans ?_ hlen
      apply intervalIntegral.integral_mono_on (by positivity)
      · apply Continuous.intervalIntegrable; fun_prop
      · apply Continuous.intervalIntegrable; fun_prop
      · intro s _
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hr0.le, Real.norm_of_nonneg (by linarith)]
        gcongr
  · rw [harea]
    refine le_trans (le_of_eq ?_) (lower G')
    have d0 : ∀ s, G'.ds s 0 = c' s := by
      intro s
      have h1 := G'.has_ds s 0
      simp only [hG'.1] at h1
      exact h1.unique (h s)
    have d1 : ∀ s, G'.ds s 1 = R • c' s := by
      intro s
      have h1 := G'.has_ds s 1
      simp only [hG'.2.1] at h1
      exact h1.unique ((h s).const_smul R)
    simp only [d0, d1, hG'.1, hG'.2.1, PiLp.smul_apply, smul_eq_mul]
    rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_const_mul]
    congr 1
    funext s
    ring
