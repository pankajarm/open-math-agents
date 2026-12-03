import OMAStatements.S_mo_282661
import Mathlib

namespace OMA.W265b

noncomputable def phi (x t : ℝ) : ℝ := x * Real.exp t / Real.sqrt (1 + x ^ 2 * (Real.exp t ^ 2 - 1))

theorem D_pos (x t : ℝ) (ht : 0 ≤ t) : 0 < 1 + x ^ 2 * (Real.exp t ^ 2 - 1) := by
  have h1 : 1 ≤ Real.exp t := Real.one_le_exp ht
  have : 0 ≤ Real.exp t ^ 2 - 1 := by nlinarith
  positivity

theorem deriv_phi (x t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (phi x) (phi x t - phi x t ^ 3) t := by
  have hD := D_pos x t ht
  have hS : 0 < Real.sqrt (1 + x ^ 2 * (Real.exp t ^ 2 - 1)) := Real.sqrt_pos.mpr hD
  have hN : HasDerivAt (fun s => x * Real.exp s) (x * Real.exp t) t := (Real.hasDerivAt_exp t).const_mul x
  have hDd : HasDerivAt (fun s => 1 + x ^ 2 * (Real.exp s ^ 2 - 1))
      (x ^ 2 * (2 * Real.exp t ^ 1 * Real.exp t)) t := by
    have := (((Real.hasDerivAt_exp t).pow 2).sub_const 1).const_mul (x ^ 2)
    simpa using this.const_add 1
  have hSd := hDd.sqrt hD.ne'
  have := hN.div hSd hS.ne'
  have hsq : Real.sqrt (1 + x ^ 2 * (Real.exp t ^ 2 - 1)) ^ 2 = 1 + x ^ 2 * (Real.exp t ^ 2 - 1) :=
    Real.sq_sqrt hD.le
  refine this.congr_deriv ?_
  unfold phi
  field_simp

theorem cont_phi1 : Continuous (fun x => phi x 1) := by
  unfold phi
  refine Continuous.div (by fun_prop) (by fun_prop) (fun x => ?_)
  exact (Real.sqrt_pos.mpr (D_pos x 1 zero_le_one)).ne'

theorem phi_one : phi 1 1 = 1 := by
  unfold phi
  have : (1 : ℝ) + 1 ^ 2 * (Real.exp 1 ^ 2 - 1) = Real.exp 1 ^ 2 := by ring
  rw [this, Real.sqrt_sq (Real.exp_pos 1).le]
  rw [one_mul, div_self (Real.exp_pos 1).ne']

theorem phi_neg (x : ℝ) : phi (-x) 1 = - phi x 1 := by
  unfold phi
  rw [neg_sq]
  ring

theorem phi_two : phi 2 1 < 2 := by
  unfold phi
  have he : 1 < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := 1) one_ne_zero
    linarith
  have hD := D_pos 2 1 zero_le_one
  have hS : 0 < Real.sqrt (1 + 2 ^ 2 * (Real.exp 1 ^ 2 - 1)) := Real.sqrt_pos.mpr hD
  rw [div_lt_iff₀ hS]
  have : Real.exp 1 < Real.sqrt (1 + 2 ^ 2 * (Real.exp 1 ^ 2 - 1)) := by
    rw [Real.lt_sqrt (Real.exp_pos 1).le]
    nlinarith
  linarith

theorem phi_half : 1 / 2 < phi (1 / 2) 1 := by
  unfold phi
  have he : 1 < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := 1) one_ne_zero
    linarith
  have hD := D_pos (1 / 2) 1 zero_le_one
  have hS : 0 < Real.sqrt (1 + (1 / 2) ^ 2 * (Real.exp 1 ^ 2 - 1)) := Real.sqrt_pos.mpr hD
  rw [lt_div_iff₀ hS]
  have : Real.sqrt (1 + (1 / 2) ^ 2 * (Real.exp 1 ^ 2 - 1)) < Real.exp 1 := by
    rw [Real.sqrt_lt' (Real.exp_pos 1)]
    nlinarith
  linarith

open MeasureTheory in
theorem aux : ∃ y : ℝ → ℝ → ℝ,
      (∀ x, y x 0 = x) ∧
      (∀ x t, 0 ≤ t → HasDerivAt (y x) (y x t - (y x t)^3) t) ∧
      ∀ ε > (0 : ℝ), ∃ c : ℝ, 0 < c ∧ c < ε ∧
        ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
          μ.map (fun x => y x 1 + c) = μ ∧ ν.map (fun x => y x 1 + c) = ν := by
  refine ⟨phi, ?_, fun x t ht => deriv_phi x t ht, ?_⟩
  · intro x
    simp [phi]
  · intro ε hε
    have h2 := phi_two
    have hh := phi_half
    set c := min (ε / 2) (min (2 - phi 2 1) (phi (1 / 2) 1 - 1 / 2) / 2) with hc
    have hc0 : 0 < c := by
      rw [hc]
      refine lt_min (by linarith) (by
        have : 0 < min (2 - phi 2 1) (phi (1 / 2) 1 - 1 / 2) := lt_min (by linarith) (by linarith)
        linarith)
    have hc1 : c < 2 - phi 2 1 := by
      have := min_le_right (ε / 2) (min (2 - phi 2 1) (phi (1 / 2) 1 - 1 / 2) / 2)
      have := min_le_left (2 - phi 2 1) (phi (1 / 2) 1 - 1 / 2)
      linarith
    have hc2 : c < phi (1 / 2) 1 - 1 / 2 := by
      have := min_le_right (ε / 2) (min (2 - phi 2 1) (phi (1 / 2) 1 - 1 / 2) / 2)
      have := min_le_right (2 - phi 2 1) (phi (1 / 2) 1 - 1 / 2)
      linarith
    have hcε : c < ε := by
      have := min_le_left (ε / 2) (min (2 - phi 2 1) (phi (1 / 2) 1 - 1 / 2) / 2)
      linarith
    let g : ℝ → ℝ := fun x => phi x 1 + c - x
    have gc : Continuous g := (cont_phi1.add continuous_const).sub continuous_id
    have hm1 : -1 = -(1 : ℝ) := rfl
    obtain ⟨x1, hx1, hgx1⟩ : ∃ x ∈ Set.Icc (1 : ℝ) 2, g x = 0 := by
      have := intermediate_value_Icc' (show (1 : ℝ) ≤ 2 by norm_num) gc.continuousOn
      refine this ⟨?_, ?_⟩
      · simp only [g]; linarith
      · simp only [g, phi_one]; linarith
    obtain ⟨x2, hx2, hgx2⟩ : ∃ x ∈ Set.Icc (-1 : ℝ) (-1 / 2), g x = 0 := by
      have := intermediate_value_Icc' (show (-1 : ℝ) ≤ -1 / 2 by norm_num) gc.continuousOn
      refine this ⟨?_, ?_⟩
      · simp only [g]
        have : phi (-1 / 2) 1 = - phi (1 / 2) 1 := by
          rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, phi_neg]
        rw [this]; linarith
      · simp only [g]
        rw [phi_neg, phi_one]; linarith
    have hf : Measurable (fun x => phi x 1 + c) := (cont_phi1.add continuous_const).measurable
    have hne : x1 ≠ x2 := by
      intro h; rw [h] at hx1; linarith [hx1.1, hx2.2]
    refine ⟨c, hc0, hcε, Measure.dirac x1, Measure.dirac x2, inferInstance, inferInstance, ?_, ?_, ?_⟩
    · exact MeasureTheory.dirac_ne_dirac_iff_exists_measurableSet.mpr
        ⟨{x1}, MeasurableSet.singleton x1, Set.mem_singleton x1, fun h => hne (Set.mem_singleton_iff.mp h).symm⟩
    · rw [Measure.map_dirac' hf]
      congr 1
      simp only [g] at hgx1; linarith
    · rw [Measure.map_dirac' hf]
      congr 1
      simp only [g] at hgx2; linarith

end OMA.W265b

theorem OMA.solution : type_of% @OMA.S_mo_282661.main := OMA.W265b.aux
