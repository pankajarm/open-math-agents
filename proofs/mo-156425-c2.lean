import OMAStatements.S_mo_156425_c2
import Mathlib

namespace MO156425C2

open PowerSeries

theorem trivial_sol (φ L : PowerSeries ℚ) (hφ : constantCoeff φ = 0) (hL : constantCoeff L = 0)
    (h : L = X * (φ.subst L : PowerSeries ℚ)) : L = 0 := by
  obtain ⟨ψ, rfl⟩ := (X_dvd_iff).mpr hφ
  have ha : HasSubst L := HasSubst.of_constantCoeff_zero' hL
  have hs : ((X * ψ).subst L : PowerSeries ℚ) = L * (ψ.subst L : PowerSeries ℚ) := by
    rw [subst_mul ha, subst_X ha]
  rw [hs] at h
  have h2 : L * (1 - X * (ψ.subst L : PowerSeries ℚ)) = 0 := by
    rw [mul_sub, mul_one]
    nth_rewrite 1 [h]
    ring
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact h3
  · exfalso
    have := congrArg constantCoeff h3
    simp at this

/-- `C = ∑ 3^n catalan n X^n`. -/
noncomputable def C3 : PowerSeries ℚ := mk fun n => (3 : ℚ) ^ n * (catalan n : ℚ)

theorem C3_eq : C3 = 1 + 3 * X * C3 ^ 2 := by
  ext n
  rcases n with _ | n
  · simp [C3]
  · rw [map_add, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add, mul_assoc,
      show (3 : PowerSeries ℚ) = C (3 : ℚ) from rfl, coeff_C_mul, coeff_succ_X_mul, pow_two,
      coeff_mul]
    simp only [C3, coeff_mk, catalan_succ', Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ij hij
    have hij' : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [← hij', pow_succ, pow_add]
    ring

theorem exists_sol : ∃ L : PowerSeries ℚ, constantCoeff L = 0 ∧ L * (1 - 3 * L) = X := by
  refine ⟨X * C3, by simp, ?_⟩
  have h := C3_eq
  calc X * C3 * (1 - 3 * (X * C3)) = X * (C3 - 3 * X * C3 ^ 2) := by ring
    _ = X := by rw [show C3 - 3 * X * C3 ^ 2 = 1 by linear_combination h, mul_one]

theorem uniq_sol (L M : PowerSeries ℚ) (hL : constantCoeff L = 0) (hM : constantCoeff M = 0)
    (h1 : L * (1 - 3 * L) = X) (h2 : M * (1 - 3 * M) = X) : L = M := by
  have h : (L - M) * (1 - 3 * (L + M)) = 0 := by linear_combination h1 - h2
  rcases mul_eq_zero.mp h with h3 | h3
  · exact sub_eq_zero.mp h3
  · exfalso
    have := congrArg constantCoeff h3
    simp [hL, hM] at this

theorem deriv_Φ (τ : ℝ) (hτ : 1 - 3 * τ ≠ 0) :
    deriv OMA.S_mo_156425_c2.Φ τ = 3 / (1 - 3 * τ) ^ 2 := by
  have hd : HasDerivAt (fun t : ℝ => 1 - 3 * t) (-3) τ := by
    simpa using ((hasDerivAt_id τ).const_mul 3).const_sub 1
  have hi := hd.inv hτ
  have : OMA.S_mo_156425_c2.Φ = fun t : ℝ => (1 - 3 * t)⁻¹ := by
    funext t; simp [OMA.S_mo_156425_c2.Φ]
  have hi' : HasDerivAt (fun t : ℝ => (1 - 3 * t)⁻¹) (- -3 / (1 - 3 * τ) ^ 2) τ := hi
  rw [this, hi'.deriv]
  ring

end MO156425C2

theorem OMA.solution : type_of% @OMA.S_mo_156425_c2.main := by
  refine ⟨MO156425C2.trivial_sol, ?_, ?_, ?_⟩
  · obtain ⟨L, hL0, hL⟩ := MO156425C2.exists_sol
    exact ⟨L, ⟨hL0, hL⟩, fun M ⟨hM0, hM⟩ => MO156425C2.uniq_sol M L hM0 hL0 hM hL⟩
  · intro τ h0 h1
    have hne : 1 - 3 * τ ≠ 0 := by intro h; linarith
    have hpos : 0 < 1 - 3 * τ := by linarith
    rw [MO156425C2.deriv_Φ τ hne, OMA.S_mo_156425_c2.Φ]
    have key : τ * (3 / (1 - 3 * τ) ^ 2) - 1 / (1 - 3 * τ) = (6 * τ - 1) / (1 - 3 * τ) ^ 2 := by
      field_simp
      ring
    constructor
    · intro h
      have h6 : (6 * τ - 1) / (1 - 3 * τ) ^ 2 = 0 := by rw [← key, h, sub_self]
      rcases div_eq_zero_iff.mp h6 with h7 | h7
      · linarith
      · exact absurd h7 (pow_ne_zero 2 hne)
    · intro h
      subst h
      norm_num
  · simp [OMA.S_mo_156425_c2.Φ]
    norm_num
