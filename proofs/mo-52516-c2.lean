import OMAStatements.S_mo_52516_c2
import Mathlib

open OMA.S_mo_52516_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_52516_c2.main := by
  have h1 : ∀ σ : ℂ ≃+* ℂ, FixesExpClass σ →
      ∀ n : ℕ, 0 < n → σ (Complex.exp (2 * Real.pi * Complex.I / n)) =
        Complex.exp (2 * Real.pi * Complex.I / n) := by
    rintro σ ⟨L, hL, he⟩ n hn
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have h2 : n • L (2 * Real.pi * Complex.I / n) = 2 * Real.pi * Complex.I := by
      rw [← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hn']
      simpa using hL 1
    have h3 : L (2 * Real.pi * Complex.I / n) = 2 * Real.pi * Complex.I / n := by
      rw [nsmul_eq_mul] at h2
      rw [eq_div_iff hn', mul_comm, h2]
    rw [← he, h3]
  refine ⟨h1, fun h => ?_, ⟨(starRingEnd ℂ).toAddMonoidHom, fun k => ?_, fun z => ?_⟩⟩
  · have := h1 _ h 4 (by norm_num)
    have h4 : 2 * (Real.pi : ℂ) * Complex.I / ((4 : ℕ) : ℂ) = Real.pi / 2 * Complex.I := by
      push_cast; ring
    rw [h4, Complex.exp_pi_div_two_mul_I] at this
    have h5 := congrArg Complex.im this
    simp at h5
    norm_num at h5
  · simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_mul, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I, map_intCast]
    ring
  · simp [Complex.exp_conj]
