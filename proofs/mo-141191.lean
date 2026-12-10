import OMAStatements.S_mo_141191
import Mathlib

namespace OMA.W213d

open MeasureTheory ProbabilityTheory

lemma std_eq : stdGaussian ℝ = gaussianReal 0 1 := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_stdGaussian, charFun_gaussianReal]
  have ht : ((|t| : ℝ) : ℂ) ^ 2 = (t : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
  simp [Real.norm_eq_abs, ht, neg_div]

lemma half_int : ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-(1 / 2) * x ^ 2) = 1 := by
  have h := integral_mul_cexp_neg_mul_sq (b := (1 / 2 : ℂ)) (by norm_num)
  have h2 : ((∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-(1 / 2) * x ^ 2) : ℝ) : ℂ) = 1 := by
    rw [← integral_complex_ofReal]
    rw [show ((2 : ℂ) * (1 / 2))⁻¹ = 1 by norm_num] at h
    rw [← h]
    congr 1
    funext x
    push_cast
    rfl
  exact_mod_cast h2

lemma abs_int : ∫ x, |x| ∂(gaussianReal 0 1) = 2 * (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have : (fun x : ℝ => gaussianPDFReal 0 1 x • |x|) =
      fun x => (fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (t * Real.exp (-(1 / 2) * t ^ 2))) |x| := by
    funext x
    simp only [gaussianPDFReal, smul_eq_mul, sq_abs]
    push_cast
    ring_nf
  rw [this, integral_comp_abs (f := fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (t * Real.exp (-(1 / 2) * t ^ 2))),
    integral_const_mul, half_int]
  ring

lemma abs_int_lt : ∫ x, |x| ∂(gaussianReal 0 1) < 1 := by
  rw [abs_int]
  have hpi := Real.pi_gt_three
  have h4 : (2 : ℝ) < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hpos : (0 : ℝ) < Real.sqrt (2 * Real.pi) := by linarith
  rw [← div_eq_mul_inv, div_lt_one hpos]
  exact h4

end OMA.W213d

open MeasureTheory ProbabilityTheory OMA.W213d in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_141191.main) := by
  intro H
  have h := H ℝ (Metric.closedBall 0 1) 1 (fun _ => ⊤) (by simp) one_pos
    (isCompact_closedBall _ _) (convex_closedBall _ _)
    (by rw [interior_closedBall _ one_ne_zero]; simp)
    (by intro x hx; simpa using hx)
  simp only [Submodule.top_coe, Set.iUnion_const, Set.inter_univ, Module.finrank_self] at h
  have hi : ∀ a b : ℝ, inner ℝ a b = a * b := fun a b => by
    simp [mul_comm]
  have hs : ∀ g : ℝ, sSup ((fun y => inner ℝ g y) '' Metric.closedBall (0 : ℝ) 1) = |g| := by
    intro g
    apply IsGreatest.csSup_eq
    constructor
    · refine ⟨if 0 ≤ g then 1 else -1, ?_, ?_⟩
      · split_ifs <;> simp
      · simp only [hi]
        split_ifs with hg
        · rw [abs_of_nonneg hg, mul_one]
        · rw [abs_of_neg (not_le.1 hg)]; ring
    · rintro _ ⟨y, hy, rfl⟩
      simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hy
      simp only [hi]
      calc g * y ≤ |g * y| := le_abs_self _
        _ = |g| * |y| := abs_mul _ _
        _ ≤ |g| * 1 := by gcongr
        _ = |g| := mul_one _
  have hv : (volume (Metric.closedBall (0 : ℝ) 1)).toReal ≠ 0 := by
    rw [Real.volume_closedBall]; norm_num
  simp only [hs, div_self hv, std_eq, Nat.cast_one, div_one, Real.one_rpow, Real.sqrt_one,
    one_mul] at h
  linarith [abs_int_lt]

