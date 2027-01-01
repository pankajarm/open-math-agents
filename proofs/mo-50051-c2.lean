import OMAStatements.S_mo_50051_c2
import Mathlib

namespace W4e50051
open OMA.S_mo_50051_c2 MeasureTheory

variable {u : ℝ × ℝ → ℝ}

lemma pd_metric (hu : ContDiff ℝ 2 u) (m i j : Fin 2) (p : ℝ × ℝ) :
    pd m (metric u i j) p = if i = j then 2 * Real.exp (2 * u p) * pd m u p else 0 := by
  have hd : DifferentiableAt ℝ u p := (hu.differentiable (by norm_num)) p
  by_cases h : i = j
  · have e : metric u i j = fun p => Real.exp (2 * u p) := by funext q; simp [metric, h]
    have h1 := ((hd.hasFDerivAt.const_mul 2).exp).fderiv
    rw [if_pos h, pd, e, h1]
    simp [pd]; ring
  · have e : metric u i j = fun _ => 0 := by funext q; simp [metric, h]
    rw [if_neg h, pd, e]; simp

lemma chr (hu : ContDiff ℝ 2 u) (k i j : Fin 2) (p : ℝ × ℝ) :
    christoffel u k i j p = (if j = k then pd i u p else 0) + (if i = k then pd j u p else 0)
      - (if i = j then pd k u p else 0) := by
  rw [christoffel, pd_metric hu, pd_metric hu, pd_metric hu, Real.exp_neg]
  have := (Real.exp_pos (2 * u p)).ne'
  split_ifs <;> field_simp <;> ring

lemma pd_c1 (hu : ContDiff ℝ 2 u) (i : Fin 2) : ContDiff ℝ 1 (pd i u) := by
  unfold pd
  exact (hu.fderiv_right (by norm_num)).clm_apply contDiff_const

lemma pd_neg' (i : Fin 2) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : pd i (fun q => -f q) p = - pd i f p := by
  simp [pd]

lemma curv (hu : ContDiff ℝ 2 u) (p : ℝ × ℝ) :
    gaussCurvature u p * Real.sqrt (det u p) = -(pd 0 (pd 0 u) p + pd 1 (pd 1 u) p) := by
  have hdet : det u p = Real.exp (2 * u p) ^ 2 := by simp [det, metric]; ring
  have hpos := Real.exp_pos (2 * u p)
  have e1 : christoffel u 0 1 1 = fun q => -pd 0 u q := by funext q; rw [chr hu]; simp
  have e2 : christoffel u 0 0 1 = fun q => pd 1 u q := by funext q; rw [chr hu]; simp
  rw [hdet, Real.sqrt_sq hpos.le, gaussCurvature, hdet]
  simp only [Fin.sum_univ_two]
  rw [e1, e2, pd_neg']
  simp only [chr hu]
  simp [metric]
  field_simp
  ring

/-- The connection form on the direction `w`. -/
noncomputable def om (u : ℝ × ℝ → ℝ) (p q : ℝ × ℝ) (t : ℝ) : ℝ :=
  (q - p).2 * pd 0 u (p + t • (q - p)) - (q - p).1 * pd 1 u (p + t • (q - p))

noncomputable def ph (u : ℝ × ℝ → ℝ) (p q : ℝ × ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, om u p q s

lemma om_cont (hu : ContDiff ℝ 2 u) (p q : ℝ × ℝ) : Continuous (om u p q) := by
  have h0 := (pd_c1 hu 0).continuous
  have h1 := (pd_c1 hu 1).continuous
  unfold om
  fun_prop

lemma ph_deriv (hu : ContDiff ℝ 2 u) (p q : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (ph u p q) (om u p q t) t :=
  intervalIntegral.integral_hasDerivAt_right ((om_cont hu p q).intervalIntegrable _ _)
    ((om_cont hu p q).stronglyMeasurableAtFilter _ _) (om_cont hu p q).continuousAt

/-- Derivative of `u` along the segment. -/
noncomputable def du (u : ℝ × ℝ → ℝ) (p q : ℝ × ℝ) (t : ℝ) : ℝ :=
  (q - p).1 * pd 0 u (p + t • (q - p)) + (q - p).2 * pd 1 u (p + t • (q - p))

lemma lin2 (L : ℝ × ℝ →L[ℝ] ℝ) (w : ℝ × ℝ) :
    L w = w.1 * L (if (0 : Fin 2) = 0 then (1, 0) else (0, 1)) +
      w.2 * L (if (1 : Fin 2) = 0 then (1, 0) else (0, 1)) := by
  have e : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [e, map_add, map_smul, map_smul]
  simp

lemma u_deriv (hu : ContDiff ℝ 2 u) (p q : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => u (p + s • (q - p))) (du u p q t) t := by
  have hd : HasFDerivAt u (fderiv ℝ u (p + t • (q - p))) (p + t • (q - p)) :=
    ((hu.differentiable (by norm_num)) _).hasFDerivAt
  have hg : HasDerivAt (fun s : ℝ => p + s • (q - p)) (q - p) t := by
    simpa using ((hasDerivAt_id t).smul_const (q - p)).const_add p
  have := hd.comp_hasDerivAt t hg
  exact HasDerivAt.congr_deriv this (lin2 _ _)

/-- The factor that turns parallel fields into constants. -/
noncomputable def fac (u : ℝ × ℝ → ℝ) (p q : ℝ × ℝ) (t : ℝ) : ℂ :=
  Complex.exp ((u (p + t • (q - p)) : ℂ) + (ph u p q t : ℂ) * Complex.I)

lemma fac_deriv (hu : ContDiff ℝ 2 u) (p q : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fac u p q) (fac u p q t * ((du u p q t : ℂ) + (om u p q t : ℂ) * Complex.I)) t :=
  ((u_deriv hu p q t).ofReal_comp.add ((ph_deriv hu p q t).ofReal_comp.mul_const Complex.I)).cexp

lemma rhs_eq (hu : ContDiff ℝ 2 u) (p q : ℝ × ℝ) (t : ℝ) (W : Fin 2 → ℝ) (k : Fin 2) :
    (-∑ i : Fin 2, ∑ j : Fin 2, christoffel u k i j (p + t • (q - p)) *
        (if i = 0 then (q - p).1 else (q - p).2) * W j) =
      if k = 0 then -du u p q t * W 0 + om u p q t * W 1 else -du u p q t * W 1 - om u p q t * W 0 := by
  simp only [chr hu, Fin.sum_univ_two, du, om]
  fin_cases k <;> simp <;> ring

noncomputable def toC (v : Fin 2 → ℝ) : ℂ := (v 0 : ℂ) + (v 1 : ℂ) * Complex.I

lemma parallel_const (hu : ContDiff ℝ 2 u) (p q : ℝ × ℝ) (V : ℝ → Fin 2 → ℝ)
    (h : IsParallel u p q V) : fac u p q 1 * toC (V 1) = fac u p q 0 * toC (V 0) := by
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => fac u p q s * toC (V s)) 0
      (Set.Icc 0 1) t := by
    intro t ht
    have h0 := h t ht 0
    have h1 := h t ht 1
    rw [rhs_eq hu] at h0 h1
    simp only [if_true, one_ne_zero, if_false] at h0 h1
    have := (fac_deriv hu p q t).hasDerivWithinAt (s := Set.Icc 0 1) |>.mul
      (h0.ofReal_comp.add (h1.ofReal_comp.mul_const Complex.I))
    refine HasDerivWithinAt.congr_deriv (f := fun s => fac u p q s * toC (V s)) this ?_
    simp only [Pi.add_apply]
    push_cast
    linear_combination (fac u p q t * (V t 1 : ℂ) * (om u p q t : ℂ)) * Complex.I_sq
  have hc := constant_of_derivWithin_zero (f := fun s => fac u p q s * toC (V s)) (a := 0) (b := 1)
    (fun t ht => (hd t ht).differentiableWithinAt)
    (fun t ht => (hd t (Set.Ico_subset_Icc_self ht)).derivWithin
      (uniqueDiffOn_Icc one_pos t (Set.Ico_subset_Icc_self ht)))
  exact hc 1 (by simp)

lemma parallel_exists (hu : ContDiff ℝ 2 u) (p q : ℝ × ℝ) (v : Fin 2 → ℝ) :
    ∃ V, IsParallel u p q V ∧ V 0 = v := by
  let Z : ℝ → ℂ := fun t => (fac u p q t)⁻¹ * (fac u p q 0 * toC v)
  have hne : ∀ t, fac u p q t ≠ 0 := fun t => Complex.exp_ne_zero _
  have hZ : ∀ t, HasDerivAt Z (-((du u p q t : ℂ) + (om u p q t : ℂ) * Complex.I) * Z t) t := by
    intro t
    have := ((fac_deriv hu p q t).fun_inv (hne t)).mul_const (fac u p q 0 * toC v)
    refine HasDerivAt.congr_deriv this ?_
    have := hne t
    simp only [Z]
    field_simp
  refine ⟨fun t => ![(Z t).re, (Z t).im], fun t _ k => ?_, ?_⟩
  · rw [rhs_eq hu]
    have hr := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hZ t)).hasDerivWithinAt (s := Set.Icc 0 1)
    have hi := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hZ t)).hasDerivWithinAt (s := Set.Icc 0 1)
    fin_cases k
    · refine HasDerivWithinAt.congr_deriv (f := fun s => (Z s).re) hr ?_
      simp
    · refine HasDerivWithinAt.congr_deriv (f := fun s => (Z s).im) hi ?_
      simp; ring
  · have : Z 0 = toC v := by simp only [Z]; rw [inv_mul_cancel_left₀ (hne 0)]
    funext k
    fin_cases k <;> simp [this, toC]

lemma seg (hu : ContDiff ℝ 2 u) (p q : ℝ × ℝ) (V : ℝ → Fin 2 → ℝ) (h : IsParallel u p q V) :
    Complex.exp ((u q : ℂ) + (ph u p q 1 : ℂ) * Complex.I) * toC (V 1) =
      Complex.exp (u p : ℂ) * toC (V 0) := by
  have := parallel_const hu p q V h
  simpa [fac, ph] using this

lemma ph_h (a b c : ℝ) : ph u (a, c) (b, c) 1 = -∫ x in a..b, pd 1 u (x, c) := by
  have := intervalIntegral.mul_integral_comp_add_mul (a := 0) (b := 1) (f := fun x => pd 1 u (x, c)) (b - a) a
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at this
  rw [← this, ph, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
  congr 1
  funext t
  simp [om, mul_comm t]

lemma ph_v (a c d : ℝ) : ph u (a, c) (a, d) 1 = ∫ y in c..d, pd 0 u (a, y) := by
  have := intervalIntegral.mul_integral_comp_add_mul (a := 0) (b := 1) (f := fun y => pd 0 u (a, y)) (d - c) c
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at this
  rw [← this, ph, ← intervalIntegral.integral_const_mul]
  congr 1
  funext t
  simp [om, mul_comm t]

lemma green (hu : ContDiff ℝ 2 u) (a b c d : ℝ) :
    (∫ x in a..b, ∫ y in c..d, gaussCurvature u (x, y) * Real.sqrt (det u (x, y))) =
      -(ph u (a, c) (b, c) 1 + ph u (b, c) (b, d) 1 + ph u (b, d) (a, d) 1 + ph u (a, d) (a, c) 1) := by
  have h0 := pd_c1 hu 0
  have h1 := pd_c1 hu 1
  have c0 : Continuous fun p => fderiv ℝ (pd 0 u) p (1, 0) :=
    (h0.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have c1 : Continuous fun p => fderiv ℝ (pd 1 u) p (0, 1) :=
    (h1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have := integral2_divergence_prod_of_hasFDerivAt (pd 0 u) (pd 1 u)
    (fderiv ℝ (pd 0 u)) (fderiv ℝ (pd 1 u)) a c b d
    h0.continuous.continuousOn h1.continuous.continuousOn
    (fun p _ => ((h0.differentiable (by norm_num)) p).hasFDerivAt)
    (fun p _ => ((h1.differentiable (by norm_num)) p).hasFDerivAt)
    ((c0.add c1).continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc))
  simp only [curv hu, intervalIntegral.integral_neg]
  rw [ph_h, ph_v, ph_h, ph_v, intervalIntegral.integral_symm a b, intervalIntegral.integral_symm c d]
  have e : ∀ p : ℝ × ℝ, pd 0 (pd 0 u) p + pd 1 (pd 1 u) p =
      fderiv ℝ (pd 0 u) p (1, 0) + fderiv ℝ (pd 1 u) p (0, 1) := fun p => by simp [pd]
  simp only [e]
  rw [this]
  ring

end W4e50051

open W4e50051 OMA.S_mo_50051_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_50051_c2.main := by
  intro u hu a b c d _ _
  refine ⟨fun v => ?_, fun V hV => ?_⟩
  · obtain ⟨V0, h0, e0⟩ := parallel_exists hu (a, c) (b, c) v
    obtain ⟨V1, h1, e1⟩ := parallel_exists hu (b, c) (b, d) (V0 1)
    obtain ⟨V2, h2, e2⟩ := parallel_exists hu (b, d) (a, d) (V1 1)
    obtain ⟨V3, h3, e3⟩ := parallel_exists hu (a, d) (a, c) (V2 1)
    exact ⟨![V0, V1, V2, V3], ⟨h0, h1, h2, h3, e1, e2, e3⟩, e0⟩
  · obtain ⟨h0, h1, h2, h3, e1, e2, e3⟩ := hV
    intro θ
    have s0 := seg hu _ _ _ h0
    have s1 := seg hu _ _ _ h1
    have s2 := seg hu _ _ _ h2
    have s3 := seg hu _ _ _ h3
    rw [e1] at s1
    rw [e2] at s2
    rw [e3] at s3
    have hθ : θ = _ := green hu a b c d
    rw [Complex.exp_add] at s0 s1 s2 s3
    have n1 := Complex.exp_ne_zero (u (b, c) : ℂ)
    have n2 := Complex.exp_ne_zero (u (b, d) : ℂ)
    have n3 := Complex.exp_ne_zero (u (a, d) : ℂ)
    have n0 := Complex.exp_ne_zero (u (a, c) : ℂ)
    have tot : toC (V 3 1) = Complex.exp (θ * Complex.I) * toC (V 0 0) := by
      have hh : Complex.exp (θ * Complex.I) * (Complex.exp (ph u (a, c) (b, c) 1 * Complex.I) *
          Complex.exp (ph u (b, c) (b, d) 1 * Complex.I) * Complex.exp (ph u (b, d) (a, d) 1 * Complex.I) *
          Complex.exp (ph u (a, d) (a, c) 1 * Complex.I)) = 1 := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, hθ]
        rw [← Complex.exp_zero]
        congr 1
        push_cast; ring
      have f0 : Complex.exp (ph u (a, c) (b, c) 1 * Complex.I) * (Complex.exp (u (b, c)) * toC (V 0 1)) =
        Complex.exp (u (a, c)) * toC (V 0 0) := by rw [← s0]; ring
      rw [← s1] at f0
      have f1 : Complex.exp (ph u (a, c) (b, c) 1 * Complex.I) *
          Complex.exp (ph u (b, c) (b, d) 1 * Complex.I) * (Complex.exp (u (b, d)) * toC (V 1 1)) =
        Complex.exp (u (a, c)) * toC (V 0 0) := by rw [← f0]; ring
      rw [← s2] at f1
      have f2 : Complex.exp (ph u (a, c) (b, c) 1 * Complex.I) *
          Complex.exp (ph u (b, c) (b, d) 1 * Complex.I) * Complex.exp (ph u (b, d) (a, d) 1 * Complex.I) *
          (Complex.exp (u (a, d)) * toC (V 2 1)) =
        Complex.exp (u (a, c)) * toC (V 0 0) := by rw [← f1]; ring
      rw [← s3] at f2
      apply mul_left_cancel₀ n0
      linear_combination Complex.exp (θ * Complex.I) * f2 - Complex.exp (u (a, c)) * toC (V 3 1) * hh
    have hr := congrArg Complex.re tot
    have hi := congrArg Complex.im tot
    rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hr
    rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hi
    simp only [toC, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      add_zero, zero_add] at hr hi
    funext k
    fin_cases k
    · exact hr
    · exact hi.trans (add_comm _ _)
