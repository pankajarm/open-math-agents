import OMAStatements.S_mo_496970
import Mathlib

namespace OMA.W259

open MeasureTheory Complex

lemma g_nonneg (μ ν : ProbabilityMeasure ℝ) (t : ℝ) :
    0 ≤ ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|) :=
  div_nonneg (norm_nonneg _) (Real.exp_pos _).le

lemma g_le (μ ν : ProbabilityMeasure ℝ) (t : ℝ) :
    ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|) ≤ 2 := by
  have h1 : 1 ≤ Real.exp (2 * |t|) := Real.one_le_exp (by positivity)
  have h2 : ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ ≤ 2 := by
    calc _ ≤ ‖charFun (μ : Measure ℝ) t‖ + ‖charFun (ν : Measure ℝ) t‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (norm_charFun_le_one t) (norm_charFun_le_one t)
      _ = 2 := by norm_num
  rw [div_le_iff₀ (Real.exp_pos _)]
  nlinarith [norm_nonneg (charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t)]

lemma bdd (μ ν : ProbabilityMeasure ℝ) : BddAbove (Set.range fun t : ℝ =>
    ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|)) :=
  ⟨2, by rintro _ ⟨t, rfl⟩; exact g_le μ ν t⟩

lemma g_le_dist (μ ν : ProbabilityMeasure ℝ) (t : ℝ) :
    ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|)
      ≤ OMA.S_mo_496970.fourierDist μ ν :=
  le_ciSup (bdd μ ν) t

end OMA.W259

open MeasureTheory Complex in
theorem OMA.solution : type_of% @OMA.S_mo_496970.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro μ ν
    exact Real.iSup_nonneg (fun t => OMA.W259.g_nonneg μ ν t)
  · intro μ ν
    constructor
    · intro h
      have hc : charFun (μ : Measure ℝ) = charFun (ν : Measure ℝ) := by
        funext t
        have h1 := OMA.W259.g_le_dist μ ν t
        have h2 := OMA.W259.g_nonneg μ ν t
        rw [h] at h1
        have h3 : ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|)
            = 0 := le_antisymm h1 h2
        rw [div_eq_zero_iff] at h3
        rcases h3 with h3 | h3
        · exact sub_eq_zero.1 (norm_eq_zero.1 h3)
        · exact absurd h3 (Real.exp_pos _).ne'
      apply ProbabilityMeasure.toMeasure_injective
      exact Measure.ext_of_charFun hc
    · rintro rfl
      simp [OMA.S_mo_496970.fourierDist]
  · intro μ ν
    unfold OMA.S_mo_496970.fourierDist
    congr 1
    funext t
    rw [norm_sub_rev]
  · intro μ ν ξ
    apply ciSup_le
    intro t
    calc ‖charFun (μ : Measure ℝ) t - charFun (ξ : Measure ℝ) t‖ / Real.exp (2 * |t|)
        ≤ ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|)
          + ‖charFun (ν : Measure ℝ) t - charFun (ξ : Measure ℝ) t‖ / Real.exp (2 * |t|) := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ _ _)
            (Real.exp_pos _).le
      _ ≤ _ := add_le_add (OMA.W259.g_le_dist μ ν t) (OMA.W259.g_le_dist ν ξ t)
  · intro n C μ ν hn hC _ _ hT
    apply ciSup_le
    intro t
    have hd : DifferentiableOn ℂ (fun z : ℂ => Complex.exp (t * z * I)) (Metric.ball 0 2) := by
      fun_prop
    have hb : ∀ z ∈ Metric.ball (0 : ℂ) 2, ‖Complex.exp (t * z * I)‖ ≤ Real.exp (2 * |t|) := by
      intro z hz
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.2
      have hz' : ‖z‖ < 2 := by simpa using hz
      have hre : (↑t * z * I).re = -(t * z.im) := by simp
      rw [hre]
      have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
      have h2 : -(t * z.im) ≤ |t| * |z.im| := by
        rw [← abs_mul]; exact neg_le_abs _
      nlinarith [abs_nonneg t]
    have key := hT _ _ hd hb
    rw [charFun_apply_real, charFun_apply_real, div_le_iff₀ (Real.exp_pos _)]
    exact key
