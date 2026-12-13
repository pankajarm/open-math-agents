import OMAStatements.S_mo_445837
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_445837

theorem OMA.solution : type_of% @OMA.S_mo_445837.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ a2 a1 a0 d e he
    simp only [monicCubic, cubicDisc, depressedQuarticDisc] at *
    refine ⟨fun x => by rw [he]; ring, ?_, ?_⟩
    · rw [he]; ring
    · linear_combination (-110592*a0 + 73728*a1*a2 + 110592*a1*d - 16384*a2^3 + 110592*a2*d^2
        + 110592*d^3 - 110592*e^2) * he
  · intro R _ a2 a1 a0 d e he
    dsimp only
    intro x
    simp only [monicCubic, ferrariResolvent] at *
    linear_combination (-64 : R) * he
  · intro S _ θ1 θ2 θ3 d u1 u2 u3 h1 h2 h3
    dsimp only
    simp only [monicCubic, washingtonQuartic]
    refine ⟨?_, fun x => ?_, ?_⟩
    · linear_combination (u2^2*u3^2) * h1 + (u3^2 * (d - θ1)) * h2 + ((d-θ1)*(d-θ2)) * h3
    · linear_combination (-d + θ1 - u1^2 + 2*u2^2 + 2*u3^2 + 2*x^2) * h1
        + (d - 2*θ1 + θ2 - u2^2 + 2*u3^2 + 2*x^2) * h2
        + (3*d - 2*θ1 - 2*θ2 + θ3 - u3^2 + 2*x^2) * h3
    · linear_combination (-64*(u2 - u3)*(u2 + u3)*(-d + θ1 - u1^2 + u2^2 + u3^2)) * h1
        + (64*(-d + θ1 + u3^2)*(θ1 - θ2 + u2^2 - u3^2)) * h2
        + (-64*(θ1 - θ2)*(-d + θ1 + θ2 - θ3 + u3^2)) * h3
  · intro S _ a2 a1 a0 d1 d2 d3 l μ θ h1 h2 h3 h4
    simp only [monicCubic] at h4
    linear_combination θ^2 * h1 + θ * h2 + h3 - h4
  · intro k _ h2 a2 a1 a0 x0 y0 hy hy0
    dsimp only
    have h2y : (2 : k) * y0 ≠ 0 := mul_ne_zero h2 hy0
    have hk : 2 * y0 * ((3 * x0 ^ 2 + 2 * a2 * x0 + a1) / (2 * y0)) =
        3 * x0 ^ 2 + 2 * a2 * x0 + a1 := by
      field_simp
    generalize (3 * x0 ^ 2 + 2 * a2 * x0 + a1) / (2 * y0) = m at hk ⊢
    simp only [monicCubic, washingtonQuartic] at *
    refine ⟨?_, ?_, ?_⟩
    · linear_combination hy - (a2 - m^2 + 3*x0) * hk
    · linear_combination 4 * hk
    · intro θ hθ hne
      have hne' : (θ - x0) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hne)
      rw [div_pow, eq_div_iff hne']
      linear_combination -hθ - hy - (θ - x0) * hk
