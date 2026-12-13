import OMAStatements.S_mo_413170
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Shift

lemma W5_413170_logquad (A B C : ℝ) (hA : 0 < A) :
    deriv (deriv (fun x : ℝ => Real.log (A + 2*B*x + C*x^2))) 0 = (2*C*A - 4*B^2)/A^2 := by
  have hp : ∀ x : ℝ, HasDerivAt (fun x : ℝ => A + 2*B*x + C*x^2) (2*B + 2*C*x) x := by
    intro x
    have h1 := ((hasDerivAt_id' x).const_mul (2*B)).const_add A
    have h2 := ((hasDerivAt_pow 2 x).const_mul C)
    have h3 := h1.add h2
    exact h3.congr_deriv (by norm_num <;> ring)
  have hev : ∀ᶠ x in nhds (0:ℝ), A + 2*B*x + C*x^2 ≠ 0 := by
    have hc : Continuous (fun x : ℝ => A + 2*B*x + C*x^2) := by fun_prop
    exact hc.continuousAt.eventually_ne (by simp; exact hA.ne')
  have hderiv : deriv (fun x : ℝ => Real.log (A + 2*B*x + C*x^2)) =ᶠ[nhds 0]
      fun x => (2*B + 2*C*x) / (A + 2*B*x + C*x^2) := by
    filter_upwards [hev] with x hx
    exact ((hp x).log hx).deriv
  rw [hderiv.deriv_eq]
  have hn : HasDerivAt (fun x : ℝ => 2*B + 2*C*x) (2*C) 0 := by
    have := ((hasDerivAt_id' (0:ℝ)).const_mul (2*C)).const_add (2*B)
    rwa [mul_one] at this
  have hq : HasDerivAt (fun x : ℝ => (2*B + 2*C*x) / (A + 2*B*x + C*x^2))
      (((2*C) * (A + 2*B*0 + C*0^2) - (2*B + 2*C*0) * (2*B + 2*C*0)) / (A + 2*B*0 + C*0^2)^2) 0 :=
    hn.div (hp 0) (by simp; exact hA.ne')
  rw [hq.deriv]
  have hA0 : A ≠ 0 := hA.ne'
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  field_simp
  ring

lemma W5_413170_even (g : ℝ → ℝ) (hg : ∀ u, g (-u) = g u) : deriv g 0 = 0 := by
  have h1 : deriv (fun u => g (-u)) 0 = -deriv g (-0) := deriv_comp_neg g 0
  have h2 : (fun u => g (-u)) = g := funext hg
  rw [h2, neg_zero] at h1
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_413170.main := by
  intro V _ _ a ha
  have hA : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hA' : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hdiag : ∀ ξ : V, OMA.S_mo_413170.fubiniStudyForm a ξ ξ =
      (((‖ξ‖^2 * ‖a‖^2 - ‖inner ℂ a ξ‖^2) / ‖a‖^4 : ℝ) : ℂ) := by
    intro ξ
    simp only [OMA.S_mo_413170.fubiniStudyForm]
    have hxx : inner ℂ ξ ξ = ((‖ξ‖:ℝ):ℂ)^2 := inner_self_eq_norm_sq_to_K ξ
    rw [hxx, ← inner_conj_symm ξ a, Complex.conj_mul']
    push_cast
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ξ η
    simp only [OMA.S_mo_413170.fubiniStudyForm, map_div₀, map_sub, map_mul, inner_conj_symm,
      Complex.conj_ofReal]
    ring
  · intro c hc ξ η
    simp only [OMA.S_mo_413170.fubiniStudyForm, inner_smul_left, inner_smul_right, norm_smul]
    have hk : (starRingEnd ℂ) c * c = ((‖c‖ : ℝ) : ℂ)^2 := Complex.conj_mul' c
    have hcn : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hc)
    push_cast
    rw [div_eq_div_iff (by simp [hcn, hA']) (by simp [hA'])]
    linear_combination (inner ℂ ξ η * (‖a‖:ℂ)^6 * (‖c‖:ℂ)^2 - inner ℂ ξ a * inner ℂ a η *
      (‖a‖:ℂ)^4 * ((starRingEnd ℂ) c * c + (‖c‖:ℂ)^2)) * hk
  · intro c ξ
    have haa : inner ℂ a a = ((‖a‖:ℝ):ℂ)^2 := inner_self_eq_norm_sq_to_K a
    constructor
    · simp only [OMA.S_mo_413170.fubiniStudyForm, inner_smul_left, haa]
      push_cast; ring
    · simp only [OMA.S_mo_413170.fubiniStudyForm, inner_smul_right, haa]
      push_cast; ring
  · intro ξ
    rw [hdiag ξ, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, ?_, ?_⟩
    · apply div_nonneg _ (by positivity)
      have h1 := norm_inner_le_norm (𝕜 := ℂ) a ξ
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [h2]
    · intro h0 hξ
      rw [h0, norm_zero]
      have : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      rw [show (0:ℝ)^2 = 0 by norm_num, sub_zero]
      positivity
  · intro ξ ρ
    have hA2 : 0 < ‖a‖^2 := by positivity
    have ex : (fun x : ℝ => Real.log (‖a + (x : ℂ) • ξ‖ ^ 2)) =
        fun x => Real.log (‖a‖^2 + 2 * (inner ℂ a ξ).re * x + ‖ξ‖^2 * x^2) := by
      funext x
      congr 1
      rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul]
      simp [mul_pow, sq_abs]
      ring
    have ey : (fun y : ℝ => Real.log (‖a + ((y : ℂ) * Complex.I) • ξ‖ ^ 2)) =
        fun y => Real.log (‖a‖^2 + 2 * (-(inner ℂ a ξ).im) * y + ‖ξ‖^2 * y^2) := by
      funext y
      congr 1
      rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul]
      simp [mul_pow, sq_abs]
      ring
    have eu : (fun u : ℝ => Real.log (‖a‖ ^ 2 + u ^ 2 * ρ)) =
        fun u => Real.log (‖a‖^2 + 2*0*u + ρ * u^2) := by
      funext u; congr 1; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [ex, ey, W5_413170_logquad _ _ _ hA2, W5_413170_logquad _ _ _ hA2, hdiag ξ,
        Complex.ofReal_re]
      have hw : ‖inner ℂ a ξ‖^2 = (inner ℂ a ξ).re^2 + (inner ℂ a ξ).im^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hw]
      field_simp
      ring
    · rw [eu, W5_413170_logquad _ _ _ hA2]
      field_simp
      ring
    · apply W5_413170_even
      intro u
      simp only [neg_sq]
