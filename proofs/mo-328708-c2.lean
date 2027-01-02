import OMAStatements.S_mo_328708_c2
import Mathlib

namespace W4K328708

open MeasureTheory Set OMA.S_mo_328708_c2

lemma k_norm_le (x y : ℝ) : ‖k x y‖ ≤ Real.exp (-|x - y|) := by
  unfold k
  split_ifs with h
  · rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_exp_ofReal]
    rw [abs_of_neg (by linarith), neg_neg]
  · simpa using (Real.exp_pos _).le

lemma k_norm_le_one (x y : ℝ) : ‖k x y‖ ≤ 1 := by
  refine (k_norm_le x y).trans ?_
  rw [Real.exp_le_one_iff]
  exact neg_nonpos.mpr (abs_nonneg _)

lemma g_integrableOn (f : ℝ → ℂ) (hf : Continuous f) (hi : Integrable f) (a : ℝ) :
    IntegrableOn (fun y : ℝ => Complex.exp (-(y : ℂ)) * f y) (Ioi a) := by
  refine Integrable.mono' ((hi.norm.const_mul (Real.exp (-a))).integrableOn) ?_ ?_
  · exact ((Complex.continuous_exp.comp (Complex.continuous_ofReal.neg)).mul hf).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi ?_
    intro y hy
    rw [norm_mul]
    have : ‖Complex.exp (-(y : ℂ))‖ ≤ Real.exp (-a) := by
      rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
      exact Real.exp_le_exp.mpr (by simp only [mem_Ioi] at hy; linarith)
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)

lemma u_eq (f : ℝ → ℂ) (x : ℝ) :
    ∫ y, k x y * f y =
      -Complex.I * (Complex.exp (x : ℂ) * ∫ y in Ioi x, Complex.exp (-(y : ℂ)) * f y) := by
  have h1 : (fun y => k x y * f y) =
      Set.indicator (Ioi x) (fun y => -Complex.I * (Complex.exp (x : ℂ) *
        (Complex.exp (-(y : ℂ)) * f y))) := by
    funext y
    unfold k
    by_cases h : x < y
    · rw [if_pos h, Set.indicator_of_mem (show y ∈ Ioi x from h)]
      rw [Complex.ofReal_sub, sub_eq_add_neg, Complex.exp_add]
      ring
    · rw [if_neg h, Set.indicator_of_notMem (show y ∉ Ioi x from h), zero_mul]
  rw [h1, integral_indicator measurableSet_Ioi, integral_const_mul, integral_const_mul]

end W4K328708

open W4K328708 MeasureTheory Set OMA.S_mo_328708_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_328708_c2.main := by
  refine ⟨?_, ?_, fun x y => k_norm_le x y, ?_⟩
  · intro f hf hi u x
    set g : ℝ → ℂ := fun y => Complex.exp (-(y : ℂ)) * f y with hg
    have gc : Continuous g :=
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.neg)).mul hf
    set G : ℝ → ℂ := fun x => ∫ y in Ioi x, g y with hG
    have hu : u = fun z : ℝ => -Complex.I * (Complex.exp (z : ℂ) * G z) := by
      funext z; exact u_eq f z
    have hGeq : G = fun z => G 0 - ∫ y in (0 : ℝ)..z, g y := by
      funext z
      have := intervalIntegral.integral_Ioi_sub_Ioi' (g_integrableOn f hf hi 0)
        (g_integrableOn f hf hi z)
      rw [← this]; ring
    have hGd : HasDerivAt G (-(g x)) x := by
      rw [hGeq]
      exact ((gc.integral_hasStrictDerivAt 0 x).hasDerivAt).const_sub _
    have hE : HasDerivAt (fun z : ℝ => Complex.exp (z : ℂ)) (Complex.exp (x : ℂ)) x :=
      (Complex.hasDerivAt_exp (x : ℂ)).comp_ofReal
    have hd := ((hE.mul hGd).const_mul (-Complex.I))
    have hfx : Complex.exp (x : ℂ) * g x = f x := by
      simp only [hg, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    have hux : u x = -Complex.I * (Complex.exp (x : ℂ) * G x) := by rw [hu]
    refine ⟨?_, ?_, ?_⟩
    · have key : u x + Complex.I * f x = -Complex.I * (Complex.exp (x : ℂ) * G x +
          Complex.exp (x : ℂ) * -g x) := by
        rw [hux]; linear_combination (-Complex.I) * hfx
      rw [key, hu]
      exact hd
    · have : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (-1 : ℂ) * (f x) * this
    · show ‖∫ y, k x y * f y‖ ≤ ∫ y, ‖f y‖
      refine norm_integral_le_of_norm_le hi.norm (Filter.Eventually.of_forall fun y => ?_)
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (k_norm_le_one x y) (norm_nonneg _)).trans (by rw [one_mul])
  · intro p hp
    apply ContinuousAt.continuousWithinAt
    rcases lt_or_gt_of_ne (show p.1 ≠ p.2 from hp) with h | h
    · have hev : (fun q : ℝ × ℝ => -Complex.I * Complex.exp ((q.1 - q.2 : ℝ) : ℂ)) =ᶠ[nhds p]
          Function.uncurry k := by
        filter_upwards [(isOpen_lt continuous_fst continuous_snd).mem_nhds h] with q hq
        simp only [Function.uncurry, k, if_pos (show q.1 < q.2 from hq)]
      refine ContinuousAt.congr ?_ hev
      fun_prop
    · have hev : (fun _ : ℝ × ℝ => (0 : ℂ)) =ᶠ[nhds p] Function.uncurry k := by
        filter_upwards [(isOpen_lt continuous_snd continuous_fst).mem_nhds h] with q hq
        simp only [Function.uncurry, k, if_neg (not_lt.mpr (le_of_lt (show q.2 < q.1 from hq)))]
      exact continuousAt_const.congr hev
  · intro x hc
    have h0 : Function.uncurry k (x, x) = 0 := by simp [Function.uncurry, k]
    rw [Metric.continuousAt_iff] at hc
    obtain ⟨δ, hδ, hδ'⟩ := hc (1 / 2) (by norm_num)
    set t : ℝ := min (δ / 2) (1 / 4) with ht
    have htpos : 0 < t := lt_min (by linarith) (by norm_num)
    have htd : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have htq : t ≤ 1 / 4 := min_le_right _ _
    have hdist : dist (x, x + t) (x, x) < δ := by
      rw [Prod.dist_eq]
      simp only [dist_self, Real.dist_eq, add_sub_cancel_left, abs_of_pos htpos]
      exact max_lt hδ htd
    have := hδ' hdist
    rw [h0, dist_zero_right] at this
    have hk : ‖Function.uncurry k (x, x + t)‖ = Real.exp (-t) := by
      simp only [Function.uncurry, k, if_pos (show x < x + t by linarith)]
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_exp_ofReal]
      congr 1; ring
    rw [hk] at this
    have := Real.add_one_le_exp (-t)
    linarith
