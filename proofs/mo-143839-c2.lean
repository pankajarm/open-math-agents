import OMAStatements.S_mo_143839_c2
import Mathlib

namespace W143839
open OMA.S_mo_143839_c2 UpperHalfPlane Complex

lemma part1 (s : ℂ) (hs : 7 < s.re) : HasSum (fun n : ℕ => tau n / (n : ℂ) ^ s) (Ltau s) := by
  have := CuspForm.hasSum_L (by norm_num : (0 : ℤ) < 12) CuspForm.discriminant
    (s := s) (by norm_num; linarith)
  simpa [Subgroup.strictWidthInfty_SL2Z, tau, Ltau] using this

lemma part2 : Differentiable ℂ Ltau := CuspForm.differentiable_L _ _

section
variable (hk : (0 : ℤ) < 12)

lemma g_eq_f : (ModularForm.weakFEPair hk CuspForm.discriminant).g =
    (ModularForm.weakFEPair hk CuspForm.discriminant).f := by
  funext t
  simp only [ModularForm.weakFEPair_g, ModularForm.weakFEPair_f]
  have h := ModularForm.discriminant_S_invariant
  rw [CuspForm.coe_discriminant]
  exact congrFun h _

lemma Λ_refl (w : ℂ) : ModularForm.Λ hk CuspForm.discriminant (12 - w) =
    ModularForm.Λ hk CuspForm.discriminant w := by
  set P := ModularForm.weakFEPair hk CuspForm.discriminant
  have hP : IsStrongFEPair P := CuspForm.isStrongFEPair hk _
  have h1 := P.functional_equation w
  have h2 : P.symm.Λ = P.Λ := by
    rw [hP.symm.Λ_eq, hP.Λ_eq]
    exact congrArg mellin (g_eq_f hk)
  have hk' : (P.k : ℂ) = 12 := by simp [P]
  have hε : P.ε = 1 := by
    simp only [P, ModularForm.weakFEPair_ε]
    rw [show (12 : ℤ) = ((12 : ℕ) : ℤ) from rfl, zpow_natCast]
    rw [show (12 : ℕ) = 4 * 3 from rfl, pow_mul, Complex.I_pow_four, one_pow]
  rw [hk', hε, h2, one_smul] at h1
  exact h1

end

lemma conj_exp_of_real (z : ℂ) (r : ℝ) (h : z = r) :
    (starRingEnd ℂ) (Complex.exp z) = Complex.exp z := by
  rw [h, ← Complex.ofReal_exp, Complex.conj_ofReal]

lemma conj_eta_I_mul (t : ℝ) (ht : 0 < t) :
    (starRingEnd ℂ) (ModularForm.eta (Complex.I * t)) = ModularForm.eta (Complex.I * t) := by
  have hre : (2 * (Real.pi : ℂ) * Complex.I * (Complex.I * t)).re = -(2 * Real.pi * t) := by
    have : 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * t) = ((-(2 * Real.pi * t) : ℝ) : ℂ) := by
      push_cast
      linear_combination (2 * (Real.pi : ℂ) * t) * Complex.I_sq
    rw [this, Complex.ofReal_re]
  have hq : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (Complex.I * t))‖ < 1 := by
    rw [Complex.norm_exp, hre, ← Real.exp_zero]
    apply Real.exp_lt_exp.2
    have := Real.pi_pos
    nlinarith
  have hmult : Multipliable (fun n => 1 - ModularForm.eta_q n (Complex.I * t)) := by
    simp_rw [ModularForm.eta_q_eq_pow]
    exact ModularForm.multipliable_one_sub_pow hq
  unfold ModularForm.eta
  rw [map_mul, hmult.map_tprod (starRingEnd ℂ) Complex.continuous_conj]
  congr 1
  · simp only [Function.Periodic.qParam]
    apply conj_exp_of_real _ (-(2 * Real.pi * t / 24))
    push_cast
    linear_combination (2 * (Real.pi : ℂ) * t / 24) * Complex.I_sq
  · congr 1
    funext n
    rw [map_sub, map_one, ModularForm.eta_q_eq_cexp]
    congr 1
    apply conj_exp_of_real _ (-(2 * Real.pi * (n + 1) * t))
    push_cast
    linear_combination (2 * (Real.pi : ℂ) * (n + 1) * t) * Complex.I_sq

lemma f_real (hk : (0 : ℤ) < 12) (t : ℝ) (ht : 0 < t) :
    (starRingEnd ℂ) ((ModularForm.weakFEPair hk CuspForm.discriminant).f t) =
      (ModularForm.weakFEPair hk CuspForm.discriminant).f t := by
  simp only [ModularForm.weakFEPair_f, CuspForm.coe_discriminant]
  have him : 0 < (Complex.I * (t : ℂ)).im := by simpa using ht
  unfold ModularForm.discriminant
  rw [ofComplex_apply_of_im_pos him, map_pow, conj_eta_I_mul t ht]

lemma mellin_conj_of_real (F : ℝ → ℂ) (hF : ∀ t : ℝ, 0 < t → (starRingEnd ℂ) (F t) = F t)
    (s : ℂ) : mellin F ((starRingEnd ℂ) s) = (starRingEnd ℂ) (mellin F s) := by
  unfold mellin
  rw [← integral_conj]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  have ht' : (0 : ℝ) < t := ht
  simp only [smul_eq_mul, map_mul]
  rw [hF t ht']
  congr 1
  have harg : (t : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg ht'.le]
    exact Real.pi_pos.ne
  rw [← map_one (starRingEnd ℂ), ← map_sub, Complex.cpow_conj _ _ harg, Complex.conj_ofReal,
    map_one]

lemma Gammaℂ_conj (s : ℂ) :
    Complex.Gammaℂ ((starRingEnd ℂ) s) = (starRingEnd ℂ) (Complex.Gammaℂ s) := by
  have harg : ((2 * Real.pi : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_pos.ne
  simp only [Complex.Gammaℂ_def, map_mul, map_ofNat, Complex.Gamma_conj]
  congr 2
  have := Complex.cpow_conj ((2 * Real.pi : ℝ) : ℂ) (-s) harg
  rw [Complex.conj_ofReal, map_neg] at this
  push_cast at this
  rw [this]

lemma Gammaℂ_ne_zero {s : ℂ} (hs : 0 < s.re) : Complex.Gammaℂ s ≠ 0 := by
  rw [Complex.Gammaℂ_def]
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.Gamma_ne_zero_of_re_pos hs)
  apply (Complex.cpow_ne_zero_iff (x := 2 * (Real.pi : ℂ)) (y := -s)).2
  left
  exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')

lemma part3 (s : ℂ) (hs0 : 0 < s.re) (hs1 : s.re < 12) :
    Ltau s = 0 ↔ Ltau (12 - (starRingEnd ℂ) s) = 0 := by
  have hk : (0 : ℤ) < 12 := by norm_num
  have hP : IsStrongFEPair (ModularForm.weakFEPair hk CuspForm.discriminant) :=
    CuspForm.isStrongFEPair hk _
  have hΛ : ModularForm.Λ hk CuspForm.discriminant = mellin
      (ModularForm.weakFEPair hk CuspForm.discriminant).f := hP.Λ_eq
  have hconj : ModularForm.Λ hk CuspForm.discriminant ((starRingEnd ℂ) s) =
      (starRingEnd ℂ) (ModularForm.Λ hk CuspForm.discriminant s) := by
    rw [hΛ]
    exact mellin_conj_of_real _ (f_real hk) s
  have hre : 0 < (12 - (starRingEnd ℂ) s).re := by
    simp only [Complex.sub_re, Complex.conj_re]
    norm_num
    linarith
  have hG1 : (2 : ℂ) / Complex.Gammaℂ s ≠ 0 := div_ne_zero two_ne_zero (Gammaℂ_ne_zero hs0)
  have hG2 : (2 : ℂ) / Complex.Gammaℂ (12 - (starRingEnd ℂ) s) ≠ 0 :=
    div_ne_zero two_ne_zero (Gammaℂ_ne_zero hre)
  unfold Ltau ModularForm.L
  rw [Λ_refl hk, hconj, mul_eq_zero, mul_eq_zero, or_iff_left hG1, or_iff_left hG2,
    map_eq_zero]

theorem mainProof :
    (∀ s : ℂ, 7 < s.re → HasSum (fun n : ℕ => tau n / (n : ℂ) ^ s) (Ltau s)) ∧
    Differentiable ℂ Ltau ∧
    (∀ s : ℂ, 0 < s.re → s.re < 12 →
      (Ltau s = 0 ↔ Ltau (12 - (starRingEnd ℂ) s) = 0)) :=
  ⟨part1, part2, part3⟩

end W143839

theorem OMA.solution : type_of% @OMA.S_mo_143839_c2.main := W143839.mainProof
