import OMAStatements.S_mo_265257_c2
import Mathlib

namespace OMA.P_mo_265257_c2


open OMA.S_mo_265257_c2

lemma der (H₀ σ p R : ℝ) (hR : R ≠ 0) : HasDerivAt (lagrangian H₀ σ p)
    (4 * Real.pi * (-2 * H₀ * (1 - H₀ * R) + 2 * σ * R + p * R ^ 2)) R := by
  have h1 : HasDerivAt (fun R : ℝ => 4 * Real.pi * (1 - H₀ * R) ^ 2 + σ * (4 * Real.pi * R ^ 2)
      + p * (4 / 3 * Real.pi * R ^ 3))
      (4 * Real.pi * (-2 * H₀ * (1 - H₀ * R) + 2 * σ * R + p * R ^ 2)) R := by
    have a1 := (((hasDerivAt_id R).const_mul H₀).const_sub 1).pow 2
    have a2 := (hasDerivAt_id R).pow 2
    have a3 := (hasDerivAt_id R).pow 3
    have := ((a1.const_mul (4 * Real.pi)).add ((a2.const_mul (4 * Real.pi)).const_mul σ)).add
      ((a3.const_mul (4 / 3 * Real.pi)).const_mul p)
    refine (this.congr_deriv ?_)
    simp
    ring
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hR] with x hx
  have hx : x ≠ 0 := hx
  unfold lagrangian energy area volume
  field_simp

lemma stat (H₀ σ p R : ℝ) (hR : R ≠ 0) : HasDerivAt (lagrangian H₀ σ p) 0 R ↔
    -2 * H₀ * (1 - H₀ * R) + 2 * σ * R + p * R ^ 2 = 0 := by
  constructor
  · intro h
    have := h.unique (der H₀ σ p R hR)
    have hpi := Real.pi_ne_zero
    have h2 : 4 * Real.pi ≠ 0 := by positivity
    exact (mul_eq_zero.1 this.symm).resolve_left h2
  · intro h
    have := der H₀ σ p R hR
    rwa [h, mul_zero] at this

/-- sum and product of the curvatures of a stationary pair -/
lemma pair (H₀ σ p R₁ R₂ : ℝ) (h1 : R₁ ≠ 0) (h2 : R₂ ≠ 0) (h : R₁ ≠ R₂) :
    StationaryPair H₀ σ p R₁ R₂ ↔
      H₀ * (1 / R₁ + 1 / R₂) = σ + H₀ ^ 2 ∧ p = -2 * H₀ * (1 / R₁ * (1 / R₂)) := by
  unfold StationaryPair
  rw [stat _ _ _ _ h1, stat _ _ _ _ h2]
  have hd : R₁ - R₂ ≠ 0 := sub_ne_zero.2 h
  constructor
  · rintro ⟨e1, e2⟩
    have e3 : (R₁ - R₂) * (p * (R₁ * R₂) + 2 * H₀) = 0 := by linear_combination R₂ * e1 - R₁ * e2
    have e4 := (mul_eq_zero.1 e3).resolve_left hd
    have hp : p = -2 * H₀ * (1 / R₁ * (1 / R₂)) := by
      field_simp; linear_combination e4
    refine ⟨?_, hp⟩
    have e5 : (R₁ - R₂) * (2 * (σ + H₀ ^ 2) + p * (R₁ + R₂)) = 0 := by linear_combination e1 - e2
    have e6 := (mul_eq_zero.1 e5).resolve_left hd
    have e7 : σ + H₀ ^ 2 = -p * (R₁ + R₂) / 2 := by linear_combination e6 / 2
    rw [e7, hp]; field_simp; ring
  · rintro ⟨e1, e2⟩
    have hs : σ = H₀ * (1 / R₁ + 1 / R₂) - H₀ ^ 2 := by linear_combination -e1
    rw [hs, e2]
    constructor <;> field_simp <;> ring

theorem result :
    ∀ H₀ R₁ R₂ : ℝ, H₀ ≠ 0 → R₁ ≠ 0 → R₂ ≠ 0 → R₁ ≠ R₂ →
      (∃! m : ℝ × ℝ, StationaryPair H₀ m.1 m.2 R₁ R₂) ∧
      ∀ σ p : ℝ, StationaryPair H₀ σ p R₁ R₂ →
        1 / R₁ + 1 / R₂ = (σ + H₀ ^ 2) / H₀ ∧
        (1 / R₁ + 1 / R₂ = 2 * H₀ ↔ σ = H₀ ^ 2) ∧
        (1 / R₁ + 1 / R₂ = 2 * H₀ ↔
          (1 / R₁ - H₀) ^ 2 = (1 / R₂ - H₀) ^ 2) := by
  intro H₀ R₁ R₂ h0 h1 h2 h
  constructor
  · refine ⟨(H₀ * (1 / R₁ + 1 / R₂) - H₀ ^ 2, -2 * H₀ * (1 / R₁ * (1 / R₂))), ?_, ?_⟩
    · exact (pair _ _ _ _ _ h1 h2 h).2 ⟨by ring, rfl⟩
    · rintro ⟨σ, p⟩ hm
      obtain ⟨e1, e2⟩ := (pair _ _ _ _ _ h1 h2 h).1 hm
      exact Prod.ext (by change σ = _; linear_combination -e1) e2
  · intro σ p hm
    obtain ⟨e1, -⟩ := (pair _ _ _ _ _ h1 h2 h).1 hm
    have hne : 1 / R₁ - 1 / R₂ ≠ 0 := by
      intro hc
      apply h
      have : R₁⁻¹ = R₂⁻¹ := by simpa using sub_eq_zero.1 hc
      exact inv_injective this
    refine ⟨by rw [eq_div_iff h0]; linear_combination e1, ⟨fun hk => ?_, fun hs => ?_⟩,
      ⟨fun hk => ?_, fun hk => ?_⟩⟩
    · rw [hk] at e1; linear_combination -e1
    · rw [hs] at e1
      exact mul_left_cancel₀ h0 (by linear_combination e1)
    · linear_combination (1 / R₁ - 1 / R₂) * hk
    · have : (1 / R₁ - 1 / R₂) * (1 / R₁ + 1 / R₂ - 2 * H₀) = 0 := by linear_combination hk
      linear_combination (mul_eq_zero.1 this).resolve_left hne

end OMA.P_mo_265257_c2

theorem OMA.solution : type_of% @OMA.S_mo_265257_c2.main := @OMA.P_mo_265257_c2.result
