import OMAStatements.S_mo_236172_c2
import Mathlib

namespace P5MO236172

theorem upper (R : ℝ) (hR : 0 < R) (u : ℝ → ℝ) (hu : ContDiff ℝ 1 u) :
    u 0 ^ 2 + u R ^ 2 ≤ (1 + 2 / R) * ∫ x in (0 : ℝ)..R, (u x ^ 2 + deriv u x ^ 2) := by
  have hd : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hc : Continuous (deriv u) := hu.continuous_deriv (by norm_num)
  have huc : Continuous u := hd.continuous
  set φ : ℝ → ℝ := fun t => (2 * t / R - 1) * u t ^ 2 with hφ
  set φ' : ℝ → ℝ := fun t => 2 / R * u t ^ 2 + (2 * t / R - 1) * (2 * u t * deriv u t) with hφ'
  have hder : ∀ t ∈ Set.uIcc (0 : ℝ) R, HasDerivAt φ (φ' t) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => 2 * t / R - 1) (2 / R) t := by
      have := ((hasDerivAt_id t).const_mul 2).div_const R
      simpa using this.sub_const 1
    have h2 : HasDerivAt (fun t => u t ^ 2) (2 * u t * deriv u t) t := by
      have := (hd t).hasDerivAt.fun_pow 2
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at this
      exact this
    exact h1.fun_mul h2
  have hcont' : Continuous φ' := by
    simp only [hφ']
    fun_prop
  have hFTC : ∫ t in (0 : ℝ)..R, φ' t = φ R - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont'.intervalIntegrable _ _)
  have hval : φ R - φ 0 = u 0 ^ 2 + u R ^ 2 := by
    simp only [hφ]
    field_simp
    ring
  have hmono : ∫ t in (0 : ℝ)..R, φ' t ≤ ∫ t in (0 : ℝ)..R, (1 + 2 / R) * (u t ^ 2 + deriv u t ^ 2) := by
    apply intervalIntegral.integral_mono_on hR.le (hcont'.intervalIntegrable _ _)
    · exact (by fun_prop : Continuous fun t => (1 + 2 / R) * (u t ^ 2 + deriv u t ^ 2)).intervalIntegrable _ _
    · intro t ht
      obtain ⟨h0, h1⟩ := ht
      have hs1 : 2 * t / R - 1 ≤ 1 := by
        rw [sub_le_iff_le_add, div_le_iff₀ hR]; linarith
      have hs2 : -1 ≤ 2 * t / R - 1 := by
        have : 0 ≤ 2 * t / R := by positivity
        linarith
      simp only [hφ']
      set s := 2 * t / R - 1
      set a := u t
      set b := deriv u t
      have hR2 : 0 ≤ 2 / R := by positivity
      have hss : 0 ≤ 1 - s ^ 2 := by nlinarith
      nlinarith [sq_nonneg (a - s * b), mul_nonneg hss (sq_nonneg b), mul_nonneg hR2 (sq_nonneg b)]
  rw [← hval, ← hFTC, ← intervalIntegral.integral_const_mul]
  exact hmono

end P5MO236172

theorem OMA.solution : type_of% @OMA.S_mo_236172_c2.main := by
  intro R hR
  refine ⟨P5MO236172.upper R hR, ?_⟩
  intro C hC
  have h := hC (fun _ => 1) contDiff_const
  simp only [deriv_const', one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  rw [div_le_iff₀ hR]
  norm_num at h
  linarith
