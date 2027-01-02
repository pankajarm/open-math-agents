import OMAStatements.S_mo_255011_c2
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
open OMA.S_mo_255011_c2
open MeasureTheory Real

private lemma smallTheta (z : ℂ) (a : ℝ) (ha : 0 < a) (hz : z.im = a^2) :
    ‖jacobiTheta z - 1‖ * (exp a - 1) ≤ 6 := by
  have hp : 0 < z.im := by rw [hz]; positivity
  have hex : 1 < exp a := one_lt_exp_iff.mpr ha
  have e := hasSum_geometric_of_lt_one (exp_pos (-a)).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  have est := (hasSum_nat_jacobiTheta hp).norm_le_of_bounded
    (e.mul_left (3 * exp (-a))) (by
      intro n
      rw [Complex.norm_exp]
      have realPart : ((π : ℂ) * Complex.I * ((n : ℂ) + 1)^2 * z).re =
          -π * (n+1 : ℝ)^2 * a^2 := by simp [Complex.mul_re,Complex.mul_im,pow_two,hz]
      rw [realPart,← exp_nat_mul]
      calc
        _ ≤ exp (1 + -a + n * -a) := by
          apply exp_le_exp.mpr
          have h := mul_le_mul_of_nonneg_right (show 1 ≤ π by linarith [pi_gt_three])
            (show 0 ≤ ((n:ℝ)+1)^2 * a^2 by positivity)
          nlinarith [sq_nonneg (((n:ℝ)+1)*a-1/2)]
        _ ≤ _ := by rw [exp_add,exp_add]; gcongr; exact exp_one_lt_three.le)
  rw [norm_div,Complex.norm_two,exp_neg] at est
  have hpos : 0 < exp a - 1 := by linarith
  have idn : 3 * (exp a)⁻¹ * (1 - (exp a)⁻¹)⁻¹ = 3 / (exp a - 1) := by
    rw [show 1 - (exp a)⁻¹ = (exp a - 1) / exp a by field_simp]
    field_simp
  rw [idn] at est
  linarith [(le_div_iff₀ hpos).mp est]

private lemma cubeTheta (z : ℂ) (a : ℝ) (ha : 0 < a) (hz : z.im = a^2) :
    ‖jacobiTheta z ^ 3 - 1‖ ≤ 1600 / a^3 := by
  let r := ‖jacobiTheta z - 1‖
  have hr : 0 ≤ r := norm_nonneg _
  have h := smallTheta z a ha hz
  have h₁ : r * a ≤ 6 :=
    (mul_le_mul_of_nonneg_left (show a ≤ exp a - 1 by linarith [add_one_le_exp a]) hr).trans h
  have h₂ := sum_le_exp_of_nonneg ha.le 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at h₂
  have h₃ : r * a^3 ≤ 36 := by
    have h₄ : a^3 ≤ 6 * (exp a - 1) := by nlinarith [sq_nonneg a]
    have h₅ := mul_le_mul_of_nonneg_left h₄ hr
    unfold r at *
    nlinarith
  have hθ : ‖jacobiTheta z‖ ≤ r + 1 := by simpa [r] using norm_sub_le (jacobiTheta z - 1) (-1)
  calc
    _ = ‖(jacobiTheta z - 1) * (jacobiTheta z ^ 2 + jacobiTheta z + 1)‖ := by congr 1; ring
    _ ≤ r * ((r+1)^2 + (r+1) + 1) := by
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ hr
      refine (norm_add_le _ _).trans ?_
      rw [norm_one]
      apply add_le_add_left
      refine (norm_add_le _ _).trans ?_
      rw [norm_pow]
      gcongr
    _ ≤ _ := by
      apply (le_div_iff₀ (by positivity : 0 < a^3)).mpr
      rcases le_total r 1 with hle|hge
      · have p : (r+1)^2 + (r+1) + 1 ≤ 7 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left p (show 0 ≤ r*a^3 by positivity)]
      · have p : (r+1)^2 + (r+1) + 1 ≤ 7*r^2 := by nlinarith
        have q := pow_le_pow_left₀ (by positivity) h₁ 3
        nlinarith [mul_le_mul_of_nonneg_left p (show 0 ≤ r*a^3 by positivity)]

private lemma amp (T t : ℝ) (hT : 1 ≤ T) (ht : 0 ≤ t) (ht' : t ≤ T) :
    exp (π/2*t) ≤ exp 2 * |arc T t| := by
  have hp : 0 < T := by linarith
  have h : exp (π/2*t - 2) ≤ arc T t := by
    have hc : Continuous (fun u => exp (t * (π/2 - arctan (u/T)))) := by fun_prop
    unfold arc
    calc
      _ = ∫ _ in (1:ℝ)..2, exp (π/2*t - 2) := by simp; norm_num
      _ ≤ _ := by
       apply intervalIntegral.integral_mono_on (by norm_num)
         intervalIntegrable_const (hc.intervalIntegrable _ _)
       intro u hu
       have hu' : 0 ≤ u / T := div_nonneg (le_trans zero_le_one hu.1) hp.le
       have ha := le_tan (arctan_nonneg.mpr hu') (arctan_lt_pi_div_two _)
       rw [tan_arctan] at ha
       apply exp_le_exp.mpr
       have hx := mul_le_mul_of_nonneg_left ha ht
       have hb := mul_le_mul_of_nonneg_right ht' hu'
       rw [mul_div_cancel₀ _ hp.ne'] at hb
       linarith [hu.2]
  calc
    _ = exp 2 * exp (π/2*t - 2) := by rw [← exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.trans (le_abs_self _)) (exp_pos _).le

private lemma prodBound (B : ℝ) (hB : 0 < B) (f : ℂ) (hf : Deformed B f) :
    ‖f‖ ≤ 3000000 * B := by
  obtain ⟨z,w,c,a,b,ha,hb,hz,hw,ca,cb,cab,rfl⟩ := hf
  let x := jacobiTheta z ^ 3 - 1
  let y := star (jacobiTheta w ^ 3) - 1
  have xle : ‖x‖ ≤ 1600 / a^3 := cubeTheta z a ha hz
  have yle : ‖y‖ ≤ 1600 / b^3 := by
    unfold y
    rw [← star_one ℂ,← star_sub,norm_star]
    exact cubeTheta w b hb hw
  have ex : jacobiTheta z ^ 3 * star (jacobiTheta w ^ 3) - 1 = x*y + x + y := by
    unfold x y
    ring
  have m : ‖c‖ * (‖x‖ * ‖y‖) ≤ B * 1600^2 := by
    calc
      _ ≤ B * (a*b)^3 * ((1600 / a^3)*(1600 / b^3)) := by gcongr
      _ = _ := by field_simp
  have l : ‖c‖ * ‖x‖ ≤ B * 1600 := by
    calc
      _ ≤ B * a^3 * (1600 / a^3) := by gcongr
      _ = _ := by field_simp
  have r : ‖c‖ * ‖y‖ ≤ B * 1600 := by
    calc
      _ ≤ B * b^3 * (1600 / b^3) := by gcongr
      _ = _ := by field_simp
  rw [ex,norm_mul]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add_left (norm_add_le (x*y) x) _)) (norm_nonneg c)).trans ?_
  rw [norm_mul,mul_add,mul_add]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_255011_c2.main := by
  intro X J _ ν _ z μ t T C hT hC _ _ F v orth hF hproj S hS
  have htp : 0 < T := by linarith
  have bd : ‖F‖ ≤ 3000000 * (C * T^3) := by
    have hl : ∀ᵐ x ∂ν, ‖F x‖ ≤ 3000000 * (C * T^3) :=
      hF.mono fun x hx => prodBound _ (by positivity) _ hx
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (by positivity) hl
  have point (j : J) (hj : j ∈ S) :
      ‖period ν z (μ j)‖ * exp (π/2*t j) ≤
      100 * exp 2 * ‖inner ℂ (v j) F‖ := by
    rw [hproj j,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      show ‖(100 : ℂ)‖ = (100 : ℝ) by norm_num]
    have h := mul_le_mul_of_nonneg_left (amp T _ hT (hS j hj).1 (hS j hj).2)
      (norm_nonneg (period ν z (μ j)))
    linarith
  calc
    _ ≤ ∑ j ∈ S, (100 * exp 2 * ‖inner ℂ (v j) F‖)^2 :=
      Finset.sum_le_sum fun j hj => pow_le_pow_left₀ (by positivity) (point j hj) _
    _ = (100 * exp 2)^2 * (∑ j ∈ S, ‖inner ℂ (v j) F‖^2) := by
      simp_rw [mul_pow,Finset.mul_sum]
    _ ≤ (100 * exp 2)^2 * ‖F‖^2 :=
      mul_le_mul_of_nonneg_left (orth.sum_inner_products_le F) (sq_nonneg _)
    _ ≤ (100 * exp 2)^2 * (3000000 * (C * T^3))^2 := by gcongr
    _ = _ := by ring
