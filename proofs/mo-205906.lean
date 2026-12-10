import OMAStatements.S_mo_205906
import Mathlib

namespace W257
open MeasureTheory Set OMA.S_mo_205906

lemma q_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (x : ℝ) : 0 < a * x ^ 2 + b := by positivity

lemma kernel_nonneg {a b σ : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hσ : 0 < σ) (x : ℝ) :
    0 ≤ kernel a b σ x := by
  unfold kernel; positivity

lemma kernel_le {a b σ : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hσ : 0 < σ) (x : ℝ) :
    kernel a b σ x ≤ (1 / (σ * Real.sqrt b)) * (x ^ (2:ℝ) * Real.exp (-(1 / σ ^ 2) * x ^ 2)) := by
  unfold kernel
  rw [Real.rpow_two, one_div_mul_eq_div]
  have h1 : -(x ^ 2 / σ ^ 2) = -(1 / σ ^ 2) * x ^ 2 := by ring
  rw [h1]
  have hq := q_pos ha hb x
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  apply mul_le_mul_of_nonneg_left _ hσ.le
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg x, mul_nonneg ha (sq_nonneg x)]

lemma kernel_cont {a b σ : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hσ : 0 < σ) :
    Continuous (kernel a b σ) := by
  have : kernel a b σ = fun x => x ^ 2 * Real.exp (-(x ^ 2 / σ ^ 2)) /
      (σ * Real.sqrt (a * x ^ 2 + b)) := by
    funext x; rfl
  rw [this]
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro x
  have := q_pos ha hb x
  positivity

lemma kernel_int {a b σ : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hσ : 0 < σ) :
    Integrable (kernel a b σ) (volume.restrict (Ioi 0)) := by
  have hI : IntegrableOn (fun x : ℝ => x ^ (2:ℝ) * Real.exp (-(1 / σ ^ 2) * x ^ 2)) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_sq (by positivity) (by norm_num)
  refine Integrable.mono' (hI.const_mul (1 / (σ * Real.sqrt b)))
    (kernel_cont ha hb hσ).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun x => ?_)
  rw [Real.norm_of_nonneg (kernel_nonneg ha hb hσ x)]
  exact kernel_le ha hb hσ x

lemma part1 (a b σ l : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hσ : 0 < σ) :
    HasSum (fun n : ℕ ↦ (-l) ^ n / (n.factorial : ℝ) * moment a b σ n)
      (∫ x in Ioi (0 : ℝ), kernel a b σ x * Real.exp (-l / (a * x ^ 2 + b))) := by
  have hk := kernel_int ha hb hσ
  have hkc := kernel_cont ha hb hσ
  set t := |l| / b with ht
  have hexp : ∀ y : ℝ, HasSum (fun n : ℕ => y ^ n / (n.factorial : ℝ)) (Real.exp y) := by
    intro y
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp y
  have key := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0:ℝ)))
    (F := fun (n : ℕ) x => (-l) ^ n / (n.factorial : ℝ) * (kernel a b σ x / (a * x ^ 2 + b) ^ n))
    (f := fun x => kernel a b σ x * Real.exp (-l / (a * x ^ 2 + b)))
    (fun n x => kernel a b σ x * (t ^ n / (n.factorial : ℝ))) ?_ ?_ ?_ ?_ ?_
  · simpa only [moment, integral_const_mul] using key
  · intro n
    apply Continuous.aestronglyMeasurable
    apply Continuous.mul continuous_const
    apply Continuous.div hkc (by fun_prop)
    intro x; exact pow_ne_zero _ (q_pos ha hb x).ne'
  · intro n
    refine Filter.Eventually.of_forall (fun x => ?_)
    have hq := q_pos ha hb x
    have hk0 := kernel_nonneg ha hb hσ x
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, Nat.abs_cast,
      abs_of_nonneg (div_nonneg hk0 (pow_nonneg hq.le n)), ht, div_pow]
    have hbn : b ^ n ≤ (a * x ^ 2 + b) ^ n :=
      pow_le_pow_left₀ hb.le (by nlinarith [mul_nonneg ha (sq_nonneg x)]) n
    have : kernel a b σ x / (a * x ^ 2 + b) ^ n ≤ kernel a b σ x / b ^ n :=
      div_le_div_of_nonneg_left hk0 (by positivity) hbn
    calc |l| ^ n / (n.factorial : ℝ) * (kernel a b σ x / (a * x ^ 2 + b) ^ n)
        ≤ |l| ^ n / (n.factorial : ℝ) * (kernel a b σ x / b ^ n) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = kernel a b σ x * (|l| ^ n / b ^ n / (n.factorial : ℝ)) := by ring
  · exact Filter.Eventually.of_forall (fun x => ((hexp t).mul_left (kernel a b σ x)).summable)
  · have : (fun x => ∑' n : ℕ, kernel a b σ x * (t ^ n / (n.factorial : ℝ))) =
        fun x => kernel a b σ x * Real.exp t := by
      funext x; exact ((hexp t).mul_left _).tsum_eq
    rw [this]; exact hk.mul_const _
  · refine Filter.Eventually.of_forall (fun x => ?_)
    have h := (hexp (-l / (a * x ^ 2 + b))).mul_left (kernel a b σ x)
    have e : ∀ n : ℕ, kernel a b σ x * ((-l / (a * x ^ 2 + b)) ^ n / (n.factorial : ℝ)) =
        (-l) ^ n / (n.factorial : ℝ) * (kernel a b σ x / (a * x ^ 2 + b) ^ n) := by
      intro n; rw [div_pow]; ring
    simp only [e] at h
    exact h

lemma part2 (a b σ : ℝ) (ha : 0 < a) (hb : 0 < b) (hσ : 0 < σ) (n : ℕ) (c : ℝ) (hc : c = b / a) :
    moment a b σ n = c * Real.sqrt c / (2 * σ * Real.sqrt b * b ^ n) *
        tricomiKernelIntegral (c / σ ^ 2) n := by
  have hcpos : 0 < c := by rw [hc]; positivity
  have hrpos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hcpos
  have hr : Real.sqrt c ^ 2 = c := Real.sq_sqrt hcpos.le
  generalize Real.sqrt c = r at hrpos hr ⊢
  let g : ℝ → ℝ := fun u => Real.sqrt u * Real.exp (-(c / σ ^ 2 * u)) /
    (Real.sqrt (1 + u) * (1 + u) ^ n)
  have hT : tricomiKernelIntegral (c / σ ^ 2) n = ∫ u in Ioi (0:ℝ), g u := rfl
  have hA : tricomiKernelIntegral (c / σ ^ 2) n = ∫ y in Ioi (0:ℝ), 2 * y * g (y ^ 2) := by
    rw [hT, ← integral_comp_rpow_Ioi g (p := 2) two_ne_zero]
    refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
    simp only [smul_eq_mul]
    rw [show (2:ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, abs_two]
  have hB0 := integral_comp_mul_left_Ioi (fun y => 2 * y * g (y ^ 2)) 0 (inv_pos.mpr hrpos)
  rw [mul_zero, smul_eq_mul, inv_inv] at hB0
  have hB : ∫ y in Ioi (0:ℝ), 2 * y * g (y ^ 2) =
      r⁻¹ * ∫ x in Ioi (0:ℝ), 2 * (r⁻¹ * x) * g ((r⁻¹ * x) ^ 2) := by
    rw [hB0, ← mul_assoc, inv_mul_cancel₀ hrpos.ne', one_mul]
  rw [hA, hB, ← integral_const_mul, ← integral_const_mul, moment]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx0 : 0 < x := hx
  have hq := q_pos ha.le hb x
  have hsq : 0 < Real.sqrt (a * x ^ 2 + b) := Real.sqrt_pos.mpr hq
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have e1 : (r⁻¹ * x) ^ 2 = x ^ 2 / c := by rw [mul_pow, inv_pow, hr]; ring
  have e4 : Real.sqrt ((r⁻¹ * x) ^ 2) = r⁻¹ * x := Real.sqrt_sq (by positivity)
  have e2 : 1 + x ^ 2 / c = (a * x ^ 2 + b) / b := by
    rw [hc]; field_simp; ring
  have e3 : c / σ ^ 2 * (x ^ 2 / c) = x ^ 2 / σ ^ 2 := by field_simp
  simp only [g, kernel]
  rw [e4, e1, e2, e3, Real.sqrt_div hq.le]
  rw [← hr, div_pow]
  field_simp

end W257

theorem OMA.solution : type_of% @OMA.S_mo_205906.main := by
  intro a b σ l ha hb hσ
  exact ⟨(W257.part1 a b σ l ha hb hσ).mul_left _,
    fun ha' n => W257.part2 a b σ ha' hb hσ n (b / a) rfl⟩
