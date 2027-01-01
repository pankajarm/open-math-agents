import OMAStatements.S_wpc_bloch_kato_l_values_c2
import Mathlib

namespace W5bk
open Complex Real

lemma bern_ne (k : ℕ) (hk : k ≠ 0) : bernoulli (2 * k) ≠ 0 := by
  intro h
  have h1 := riemannZeta_two_mul_nat hk
  rw [h] at h1; simp at h1
  exact riemannZeta_ne_zero_of_one_lt_re (s := 2 * k) (by
    simp; have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
    linarith) h1

lemma deriv_ne (n : ℕ) : deriv riemannZeta (-2 * ((n : ℂ) + 1)) ≠ 0 := by
  set s0 : ℂ := 2 * n + 3 with hs0
  have hre : 1 < s0.re := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp [hs0]; linarith
  set G : ℂ → ℂ := fun s => 2 * (2 * π) ^ (-s) * Gamma s * riemannZeta s with hG
  set c : ℂ → ℂ := fun s => cos (π * s / 2) with hc
  have hne : ∀ s : ℂ, 1 < s.re → (∀ m : ℕ, s ≠ -m) ∧ s ≠ 1 := by
    intro s hs
    refine ⟨fun m h => ?_, fun h => ?_⟩
    · rw [h] at hs; simp at hs; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    · rw [h] at hs; simp at hs
  have hev : (fun s => riemannZeta (1 - s)) =ᶠ[nhds s0] fun s => G s * c s := by
    have : {s : ℂ | 1 < s.re} ∈ nhds s0 :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre
    filter_upwards [this] with s hs
    obtain ⟨h1, h2⟩ := hne s hs
    rw [riemannZeta_one_sub h1 h2]; simp only [hG, hc]; ring
  obtain ⟨h1, h2⟩ := hne s0 hre
  have hGd : DifferentiableAt ℂ G s0 := by
    have h2pi : (2 * (π : ℂ)) ≠ 0 := by
      have := Real.pi_pos; exact mul_ne_zero two_ne_zero (by exact_mod_cast this.ne')
    exact ((differentiableAt_const _).mul
      ((differentiableAt_id.neg).const_cpow (Or.inl h2pi))).mul
      (differentiableAt_Gamma s0 h1) |>.mul (differentiableAt_riemannZeta h2)
  have hcd : HasDerivAt c (-sin (π * s0 / 2) * (π / 2)) s0 := by
    have : HasDerivAt (fun s : ℂ => π * s / 2) (π / 2) s0 := by
      simpa using ((hasDerivAt_id s0).const_mul (π : ℂ)).div_const 2
    exact (Complex.hasDerivAt_cos _).comp s0 this
  have hc0 : c s0 = 0 := by
    simp only [hc]; rw [Complex.cos_eq_zero_iff]; exact ⟨n + 1, by rw [hs0]; push_cast; ring⟩
  have hsin : sin (π * s0 / 2) ≠ 0 := by
    rw [Ne, Complex.sin_eq_zero_iff]; rintro ⟨k, hk⟩
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    have : (2 * n + 3 : ℂ) = 2 * k := by
      rw [hs0] at hk; field_simp at hk; linear_combination hk
    have : (2 * n + 3 : ℤ) = 2 * k := by exact_mod_cast this
    omega
  have hGne : G s0 ≠ 0 := by
    simp only [hG]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Gamma_ne_zero_of_re_pos (by linarith)))
      (riemannZeta_ne_zero_of_one_lt_re hre)
    rw [Ne, Complex.cpow_eq_zero_iff]; push_neg; intro h
    exfalso; have := Real.pi_pos
    exact mul_ne_zero two_ne_zero (by exact_mod_cast this.ne' : (π : ℂ) ≠ 0) h
  have hD : HasDerivAt (fun s => riemannZeta (1 - s))
      (deriv G s0 * c s0 + G s0 * (-sin (π * s0 / 2) * (π / 2))) s0 :=
    (hGd.hasDerivAt.mul hcd).congr_of_eventuallyEq hev
  have hpt : (1 : ℂ) - s0 = -2 * ((n : ℂ) + 1) := by rw [hs0]; ring
  have hz : DifferentiableAt ℂ riemannZeta (1 - s0) := by
    apply differentiableAt_riemannZeta; rw [hpt]; intro h
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hchain : HasDerivAt (fun s => riemannZeta (1 - s)) (deriv riemannZeta (1 - s0) * (-1)) s0 := by
    have : HasDerivAt (fun s : ℂ => 1 - s) (-1) s0 := by
      simpa using (hasDerivAt_id s0).const_sub 1
    exact hz.hasDerivAt.comp s0 this
  have huniq := hchain.unique hD
  rw [hc0, mul_zero, zero_add] at huniq
  rw [← hpt]; intro h0
  rw [h0, zero_mul] at huniq
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have : G s0 * (-sin (π * s0 / 2) * (π / 2)) ≠ 0 :=
    mul_ne_zero hGne (mul_ne_zero (neg_ne_zero.2 hsin) (div_ne_zero hpi two_ne_zero))
  exact this huniq.symm

end W5bk

open W5bk in
theorem OMA.solution : type_of% @OMA.S_wpc_bloch_kato_l_values_c2.main := by
  intro n
  refine ⟨by exact_mod_cast riemannZeta_neg_two_mul_nat_add_one n, deriv_ne n, ?_⟩
  refine ⟨-bernoulli (2 * (n + 1)) / (2 * (n + 1)), ?_, ?_⟩
  · have := bern_ne (n + 1) (by omega)
    exact div_ne_zero (neg_ne_zero.2 this) (by positivity)
  · have h := riemannZeta_neg_nat_eq_bernoulli (2 * n + 1)
    have e1 : (-((2 * n + 1 : ℕ) : ℂ)) = -(2 * (n : ℂ) + 1) := by push_cast; ring
    rw [e1] at h
    rw [h]
    have e2 : 2 * n + 1 + 1 = 2 * (n + 1) := by ring
    rw [e2, pow_succ, pow_mul]; push_cast; ring
