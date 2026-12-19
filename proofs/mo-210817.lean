import OMAStatements.S_mo_210817
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_210817
open MeasureTheory

theorem chirp_norm (t : ℝ) : ‖chirp t‖ = 1 := by
  unfold chirp
  rw [Complex.norm_exp]
  simp [Complex.mul_re, pow_two]

theorem integrand_eq (x : ℝ) :
    (fun y : ℝ => Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) * chirp (x+y) * test y) =
      (Set.Icc (1 : ℝ) 2).indicator (fun _ => Complex.exp (Complex.I * (x : ℂ)^2 / 2)) := by
  funext y
  unfold test chirp
  by_cases hy : y ∈ Set.Icc (1 : ℝ) 2
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]

theorem transform_eq (x : ℝ) :
    transform chirp test x = Complex.exp (Complex.I * (x : ℂ)^2 / 2) := by
  unfold transform
  rw [integrand_eq x, integral_indicator_const _ measurableSet_Icc]
  simp only [Real.volume_real_Icc]
  norm_num

theorem rpow_not_integrable (r : ℝ) :
    ¬ Integrable (fun x : ℝ => |x| ^ r) := by
  intro h
  have h1 : IntegrableOn (fun x : ℝ => x ^ r) (Set.Ioi 1) := by
    refine (h.integrableOn).congr_fun (fun x hx => ?_) measurableSet_Ioi
    have : (0:ℝ) ≤ x := le_of_lt (lt_trans one_pos hx)
    simp [abs_of_nonneg this]
  have h2 : IntegrableOn (fun x : ℝ => x ^ r) (Set.Ioo 0 1) := by
    refine (h.integrableOn).congr_fun (fun x hx => ?_) measurableSet_Ioo
    simp [abs_of_nonneg (le_of_lt hx.1)]
  rw [integrableOn_Ioi_rpow_iff one_pos] at h1
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff one_pos] at h2
  linarith

theorem test_norm (y : ℝ) : ‖test y‖ = (Set.Icc (1 : ℝ) 2).indicator (fun _ => (1:ℝ)) y := by
  unfold test
  by_cases hy : y ∈ Set.Icc (1 : ℝ) 2
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Complex.norm_exp]
    simp [Complex.mul_re, pow_two]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, norm_zero]

theorem full_claim (p q b : ℝ) (hp : 1 < p) (hpq : p ≤ q) (hb : 0 < b) (hb2 : b < (p-1)/p)
    (hβ : 1-1/p-1/q-b < 0) :
    (Continuous chirp ∧ (∀ t, ‖chirp t‖ = 1)) ∧ Measurable test ∧
    Integrable (fun y : ℝ => ‖test y‖ ^ p * |y| ^ (b*p)) ∧
    (∀ x : ℝ, Integrable (fun y : ℝ => Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) * chirp (x+y) * test y)) ∧
    (∀ x, ‖transform chirp test x‖ = 1) ∧
    ¬ Integrable (fun x : ℝ => ‖transform chirp test x‖ ^ q * |x| ^ ((1-1/p-1/q-b)*q)) := by
  have hp0 : (0:ℝ) < p := by linarith
  have hq0 : (0:ℝ) < q := by linarith
  have htr : ∀ x, ‖transform chirp test x‖ = 1 := by
    intro x
    rw [transform_eq, Complex.norm_exp]
    simp [Complex.mul_re, pow_two]
  refine ⟨⟨?_, chirp_norm⟩, ?_, ?_, ?_, htr, ?_⟩
  · unfold chirp
    fun_prop
  · unfold test
    refine Measurable.indicator ?_ measurableSet_Icc
    fun_prop
  · have heq : (fun y : ℝ => ‖test y‖ ^ p * |y| ^ (b*p)) =
        (Set.Icc (1 : ℝ) 2).indicator (fun y => |y| ^ (b*p)) := by
      funext y
      rw [test_norm]
      by_cases hy : y ∈ Set.Icc (1 : ℝ) 2
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Real.one_rpow, one_mul]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, Real.zero_rpow hp0.ne', zero_mul]
    rw [heq, integrable_indicator_iff measurableSet_Icc]
    refine ContinuousOn.integrableOn_Icc ?_
    intro y hy
    have : (0:ℝ) < y := by linarith [hy.1]
    exact ((continuous_abs.continuousAt).rpow_const (Or.inl (by positivity))).continuousWithinAt
  · intro x
    rw [integrand_eq x, integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by simp [Real.volume_Icc])
  · simp only [htr, Real.one_rpow, one_mul]
    exact rpow_not_integrable _

end OMA.S_mo_210817

theorem OMA.solution : type_of% @OMA.S_mo_210817.main := by
  intro p q b hp hpq hb hb2 β hβ
  exact OMA.S_mo_210817.full_claim p q b hp hpq hb hb2 hβ
