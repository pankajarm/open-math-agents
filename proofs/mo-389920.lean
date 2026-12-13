import OMAStatements.S_mo_389920
import Mathlib

-- Credit: @pankajarm

theorem x213w8_hE (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ))) (Complex.exp (c * (t : ℂ)) * c) t := by
  have h1 : HasDerivAt (fun s : ℝ => ((s : ℝ) : ℂ)) ((1 : ℝ) : ℂ) t := (hasDerivAt_id t).ofReal_comp
  have h2 := (h1.const_mul c).cexp
  simpa using h2

theorem x213w8_form (lam : ℝ) (u : ℝ → ℂ) (hu : Differentiable ℝ u)
    (hd : ∀ t : ℝ, -Complex.I * deriv u t = (lam : ℂ) * u t) (t : ℝ) :
    u t = u 0 * Complex.exp (Complex.I * lam * t) := by
  have hd' : ∀ t : ℝ, deriv u t = Complex.I * lam * u t := by
    intro t
    have := congrArg (fun z => Complex.I * z) (hd t)
    rw [← mul_assoc, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul] at this
    rw [this, mul_assoc]
  have hf : ∀ s : ℝ, HasDerivAt (fun s : ℝ => u s * Complex.exp ((-(Complex.I * lam)) * s)) 0 s := by
    intro s
    have h := (hu s).hasDerivAt.mul (x213w8_hE (-(Complex.I * lam)) s)
    refine h.congr_deriv ?_
    rw [hd' s]
    ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt) (fun s => (hf s).deriv) t 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hc
  rw [← hc, mul_assoc, ← Complex.exp_add]
  have : -(Complex.I * lam) * t + Complex.I * lam * t = 0 := by ring
  rw [this, Complex.exp_zero, mul_one]

theorem x213w8_ex (lam : ℝ) :
    Differentiable ℝ (fun t : ℝ => Complex.exp (Complex.I * lam * t)) ∧
      (∀ t : ℝ, -Complex.I * deriv (fun t : ℝ => Complex.exp (Complex.I * lam * t)) t =
        (lam : ℂ) * Complex.exp (Complex.I * lam * t)) ∧
      ∀ t : ℝ, ‖Complex.exp (Complex.I * lam * t)‖ = 1 := by
  refine ⟨fun t => (x213w8_hE (Complex.I * lam) t).differentiableAt, fun t => ?_, fun t => ?_⟩
  · rw [(x213w8_hE (Complex.I * lam) t).deriv]
    have : -Complex.I * (Complex.exp (Complex.I * ↑lam * ↑t) * (Complex.I * ↑lam)) =
        -(Complex.I * Complex.I) * lam * Complex.exp (Complex.I * ↑lam * ↑t) := by ring
    rw [this, Complex.I_mul_I, neg_neg, one_mul]
  · have : Complex.I * lam * t = ((lam * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]

theorem x213w8_u0 (lam : ℝ) (u : ℝ → ℂ) (hu : Differentiable ℝ u)
    (hd : ∀ t : ℝ, -Complex.I * deriv u t = (lam : ℂ) * u t) (hne : ∃ t : ℝ, u t ≠ 0) :
    u 0 ≠ 0 := by
  intro h0
  obtain ⟨t, ht⟩ := hne
  apply ht
  rw [x213w8_form lam u hu hd t, h0, zero_mul]

theorem x213w8_p1 (lam : ℝ) :
    (∃ u : ℝ → ℂ, Differentiable ℝ u ∧
        (∀ t : ℝ, -Complex.I * deriv u t = (lam : ℂ) * u t) ∧
        u 1 = u 0 ∧ ∃ t : ℝ, u t ≠ 0) ↔
      ∃ n : ℤ, lam = 2 * Real.pi * (n : ℝ) := by
  constructor
  · rintro ⟨u, hu, hd, h1, hne⟩
    have h0 := x213w8_u0 lam u hu hd hne
    have e := x213w8_form lam u hu hd 1
    rw [h1] at e
    have e2 : Complex.exp (Complex.I * lam * ((1 : ℝ) : ℂ)) = 1 := by
      have := congrArg (fun z => z / u 0) e
      rw [mul_div_cancel_left₀ _ h0, div_self h0] at this
      exact this.symm
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 e2
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    linarith
  · rintro ⟨n, rfl⟩
    obtain ⟨h1, h2, h3⟩ := x213w8_ex (2 * Real.pi * n)
    refine ⟨_, h1, h2, ?_, ⟨0, ?_⟩⟩
    · simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_one, mul_one]
      rw [Complex.exp_eq_one_iff]
      exact ⟨n, by push_cast; ring⟩
    · intro h
      have := h3 0
      rw [h] at this
      simp at this

theorem x213w8_p2 (lam : ℝ) :
    (∃ u : ℝ → ℂ, Differentiable ℝ u ∧
        (∀ t : ℝ, -Complex.I * deriv u t = (lam : ℂ) * u t) ∧
        u 1 = -u 0 ∧ ∃ t : ℝ, u t ≠ 0) ↔
      ∃ n : ℤ, lam = (2 * (n : ℝ) + 1) * Real.pi := by
  constructor
  · rintro ⟨u, hu, hd, h1, hne⟩
    have h0 := x213w8_u0 lam u hu hd hne
    have e := x213w8_form lam u hu hd 1
    rw [h1] at e
    have e2 : Complex.exp (Complex.I * lam * ((1 : ℝ) : ℂ)) = -1 := by
      have := congrArg (fun z => z / u 0) e
      rw [mul_div_cancel_left₀ _ h0, neg_div, div_self h0] at this
      exact this.symm
    have e3 : Complex.exp (Complex.I * lam * ((1 : ℝ) : ℂ) - Real.pi * Complex.I) = 1 := by
      rw [Complex.exp_sub, e2, Complex.exp_pi_mul_I]
      norm_num
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 e3
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    linarith
  · rintro ⟨n, rfl⟩
    obtain ⟨h1, h2, h3⟩ := x213w8_ex ((2 * (n : ℝ) + 1) * Real.pi)
    refine ⟨_, h1, h2, ?_, ⟨0, ?_⟩⟩
    · simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_one, mul_one]
      have : Complex.I * (((2 * (n : ℝ) + 1) * Real.pi : ℝ) : ℂ) =
          n * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
      norm_num
    · intro h
      have := h3 0
      rw [h] at this
      simp at this

theorem OMA.solution : type_of% @OMA.S_mo_389920.main :=
  ⟨x213w8_p1, x213w8_p2, fun lam => ⟨_, x213w8_ex lam⟩⟩
