import OMAStatements.S_mo_376513
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_376513.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro μ _
    constructor
    · intro h
      have hs : ∀ t, (⟨charFun μ, continuous_charFun⟩ : C(ℝ, ℂ)) t ∈ ({0}ᶜ : Set ℂ) := by
        intro t; exact h t
      obtain ⟨F, ⟨hF0, hF⟩, hu⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
        (⟨charFun μ, continuous_charFun⟩ : C(ℝ, ℂ)) (a₀ := (0:ℝ)) (e₀ := (0:ℂ))
        (by simp) hs
      exact ⟨F, ⟨hF0, hF⟩, fun G hG => hu G hG⟩
    · rintro ⟨ψ, ⟨_, hψ⟩, _⟩ t
      rw [← hψ]
      exact Complex.exp_ne_zero _
  · intro μ _ ψ _ 
    constructor
    · intro h
      refine ⟨ψ, ⟨⟨by assumption, h⟩, rfl⟩, fun χ hχ => hχ.2⟩
    · rintro ⟨χ, ⟨⟨_, h⟩, rfl⟩, _⟩
      exact h
  · refine ⟨(1/2 : ENNReal) • (Measure.dirac (1:ℝ) + Measure.dirac (-1)), ⟨?_⟩, Real.pi / 2, ?_⟩
    · simp only [Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
      rw [one_add_one_eq_two, ENNReal.div_mul_cancel] <;> norm_num
    · rw [charFun_apply_real, integral_smul_measure, integral_add_measure, integral_dirac, integral_dirac]
      · have h1 : Complex.exp (↑(Real.pi / 2) * ((1:ℝ):ℂ) * Complex.I) = Complex.I := by
          rw [show (↑(Real.pi / 2) * ((1:ℝ):ℂ) * Complex.I) = ↑Real.pi / 2 * Complex.I by push_cast; ring]
          exact Complex.exp_pi_div_two_mul_I
        have h2 : Complex.exp (↑(Real.pi / 2) * ((-1:ℝ):ℂ) * Complex.I) = -Complex.I := by
          rw [show (↑(Real.pi / 2) * ((-1:ℝ):ℂ) * Complex.I) = -↑Real.pi / 2 * Complex.I by push_cast; ring]
          exact Complex.exp_neg_pi_div_two_mul_I
        rw [h1, h2]; simp
      · exact integrable_dirac enorm_lt_top
      · exact integrable_dirac enorm_lt_top
