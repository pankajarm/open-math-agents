import OMAStatements.S_mo_237260
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_237260.main := by
  intro E F G _ _ _ _ _ _ dA_star dA P B_A c ε DeltaA LB hε hc hker hdec hcoer hP
  have hLB : ∀ β, LB β = DeltaA β + P (dA_star β) := fun β => rfl
  have hD : ∀ β, DeltaA β = dA (dA_star β) := fun β => rfl
  have coer : ∀ β ∈ B_A, (c - ε) * ‖β‖ ≤ ‖LB β‖ := by
    intro β hβ
    have h1 := hcoer β hβ
    have h2 := hP β hβ
    have h3 : ‖DeltaA β‖ - ‖P (dA_star β)‖ ≤ ‖LB β‖ := by
      rw [hLB]
      have := norm_sub_norm_le (DeltaA β + P (dA_star β)) (P (dA_star β))
      have h4 := norm_add_le (DeltaA β + P (dA_star β)) (-P (dA_star β))
      rw [norm_neg, add_neg_cancel_right] at h4
      linarith
    nlinarith
  have inj : ∀ β ∈ B_A, LB β = 0 → β = 0 := by
    intro β hβ h0
    have h1 := coer β hβ
    rw [h0, norm_zero] at h1
    have hn : ‖β‖ ≤ 0 := by
      by_contra hcon
      push Not at hcon
      have : 0 < (c - ε) * ‖β‖ := mul_pos (by linarith) hcon
      linarith
    exact norm_le_zero_iff.mp hn
  refine ⟨?_, coer, inj⟩
  ext β
  constructor
  · intro hβ
    rw [LinearMap.mem_ker] at hβ
    obtain ⟨β₀, h0, β₁, h1, rfl⟩ := hdec β
    have h0' : dA_star β₀ = 0 := by
      have : β₀ ∈ LinearMap.ker dA_star := hker ▸ h0
      exact this
    have hLB0 : LB β₀ = 0 := by rw [hLB, hD, h0', map_zero, map_zero, add_zero]
    have hb1 : LB β₁ = 0 := by
      rw [map_add, hLB0, zero_add] at hβ
      exact hβ
    rw [inj β₁ h1 hb1, add_zero]
    exact h0
  · intro hβ
    have h0' : dA_star β = 0 := by
      have : β ∈ LinearMap.ker dA_star := hker ▸ hβ
      exact this
    rw [LinearMap.mem_ker, hLB, hD, h0', map_zero, map_zero, add_zero]
