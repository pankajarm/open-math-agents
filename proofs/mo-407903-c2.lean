import OMAStatements.S_mo_407903_c2
import Mathlib

namespace W4cMo407903

theorem norm_invol {A : Type} [NormedRing A] [StarRing A] [CStarRing A] (τ : A)
    (hs : IsSelfAdjoint τ) (h1 : τ * τ = 1) : ‖τ‖ ≤ 1 := by
  have e1 : ‖(1 : A)‖ = ‖(1 : A)‖ * ‖(1 : A)‖ := by
    have := CStarRing.norm_star_mul_self (x := (1 : A))
    rwa [star_one, one_mul] at this
  have hone : ‖(1 : A)‖ ≤ 1 := by
    rcases eq_or_ne ‖(1 : A)‖ 0 with h | h
    · rw [h]; norm_num
    · have : ‖(1 : A)‖ = 1 := by
        have := mul_left_cancel₀ h (e1.symm.trans (mul_one _).symm)
        exact this
      rw [this]
  have e2 : ‖τ‖ * ‖τ‖ = ‖(1 : A)‖ := by
    have := CStarRing.norm_star_mul_self (x := τ)
    rw [hs.star_eq, h1] at this
    exact this.symm
  nlinarith [norm_nonneg τ]

end W4cMo407903

open W4cMo407903 in
theorem OMA.solution : type_of% @OMA.S_mo_407903_c2.main := by
  intro A _ _ _ _ _ M x c hc
  refine ⟨?_, fun τ hτ hs h1 => hc τ hτ hs (norm_invol τ hs h1)⟩
  intro u hu hnu
  have hsu : ‖star u‖ ≤ 1 := by rw [norm_star]; exact hnu
  set h : A := (2⁻¹ : ℂ) • (u + star u) with hh
  set k : A := (-(Complex.I / 2)) • (u - star u) with hk
  have hstar2 : star (2⁻¹ : ℂ) = 2⁻¹ := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofNat]
  have hstarI : star (-(Complex.I / 2)) = Complex.I / 2 := by
    rw [Complex.star_def, map_neg, map_div₀, Complex.conj_I, Complex.conj_ofNat]; ring
  have hhs : IsSelfAdjoint h := by
    rw [IsSelfAdjoint, hh, star_smul, hstar2, star_add, star_star, add_comm]
  have hks : IsSelfAdjoint k := by
    rw [IsSelfAdjoint, hk, star_smul, hstarI, star_sub, star_star]
    rw [← neg_sub, smul_neg, ← neg_smul]
  have hus : star u ∈ M := star_mem hu
  have hhM : h ∈ M := SMulMemClass.smul_mem _ (add_mem hu hus)
  have hkM : k ∈ M := SMulMemClass.smul_mem _ (sub_mem hu hus)
  have hhn : ‖h‖ ≤ 1 := by
    rw [hh, norm_smul]
    have := norm_add_le u (star u)
    have h2 : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by simp
    rw [h2]; nlinarith [norm_nonneg (u + star u)]
  have hkn : ‖k‖ ≤ 1 := by
    rw [hk, norm_smul]
    have := norm_sub_le u (star u)
    have h2 : ‖(-(Complex.I / 2))‖ = 2⁻¹ := by simp
    rw [h2]; nlinarith [norm_nonneg (u - star u)]
  have hdec : u = h + Complex.I • k := by
    rw [hh, hk, smul_smul]
    have : Complex.I * -(Complex.I / 2) = 2⁻¹ := by
      rw [mul_neg, mul_div_assoc', Complex.I_mul_I]; norm_num
    rw [this]
    module
  clear_value h k
  have hcomm : x * u - u * x = (x * h - h * x) + Complex.I • (x * k - k * x) := by
    rw [hdec, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
    abel
  rw [hcomm]
  calc ‖(x * h - h * x) + Complex.I • (x * k - k * x)‖
      ≤ ‖x * h - h * x‖ + ‖Complex.I • (x * k - k * x)‖ := norm_add_le _ _
    _ = ‖x * h - h * x‖ + ‖x * k - k * x‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    _ ≤ c + c := add_le_add (hc h hhM hhs hhn) (hc k hkM hks hkn)
    _ = 2 * c := by ring
