import OMAStatements.S_mo_506993
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_506993.main := by
  refine ⟨?_, ?_⟩
  · intro H _ _ G L B C hC hG hL hsym hpos hlow
    have hM1 : (1:ℝ) ≤ max 1 C := le_max_left _ _
    have hMC : C ≤ max 1 C := le_max_right _ _
    have h1 : ∀ φ, B φ φ ≤ max 1 C * (G φ + L φ) := by
      intro φ
      have := hlow φ
      nlinarith [mul_nonneg (sub_nonneg.2 hM1) (hG φ), mul_nonneg (sub_nonneg.2 hMC) (hL φ)]
    refine ⟨h1, ?_⟩
    intro φ ψ
    have hcs : (B φ ψ) ^ 2 ≤ B φ φ * B ψ ψ := by
      have hq : ∀ t : ℝ, 0 ≤ B ψ ψ * (t * t) + (2 * B φ ψ) * t + B φ φ := by
        intro t
        have := hpos (φ + t • ψ)
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul] at this
        rw [hsym ψ φ] at this
        nlinarith [this]
      have := discrim_le_zero hq
      unfold discrim at this
      nlinarith [this]
    have hM0 : 0 ≤ max 1 C := le_trans zero_le_one hM1
    have habs : |B φ ψ| ≤ Real.sqrt (B φ φ) * Real.sqrt (B ψ ψ) := by
      rw [← Real.sqrt_mul (hpos φ), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hcs
    have hs1 : Real.sqrt (B φ φ) ≤ Real.sqrt (max 1 C) * Real.sqrt (G φ + L φ) := by
      rw [← Real.sqrt_mul hM0]
      exact Real.sqrt_le_sqrt (h1 φ)
    have hs2 : Real.sqrt (B ψ ψ) ≤ Real.sqrt (max 1 C) * Real.sqrt (G ψ + L ψ) := by
      rw [← Real.sqrt_mul hM0]
      exact Real.sqrt_le_sqrt (h1 ψ)
    have hsq : Real.sqrt (max 1 C) * Real.sqrt (max 1 C) = max 1 C := Real.mul_self_sqrt hM0
    calc |B φ ψ| ≤ Real.sqrt (B φ φ) * Real.sqrt (B ψ ψ) := habs
      _ ≤ (Real.sqrt (max 1 C) * Real.sqrt (G φ + L φ)) *
            (Real.sqrt (max 1 C) * Real.sqrt (G ψ + L ψ)) :=
          mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity)
      _ = (Real.sqrt (max 1 C) * Real.sqrt (max 1 C)) * Real.sqrt (G φ + L φ) *
            Real.sqrt (G ψ + L ψ) := by ring
      _ = max 1 C * Real.sqrt (G φ + L φ) * Real.sqrt (G ψ + L ψ) := by rw [hsq]
  · intro U W Z _ _ _ _ _ _ A B T P ν u w hT hA hinj hB hw
    refine ⟨?_, ?_⟩
    · intro k
      rw [hT, hA, hB]
      simp
    · have hker : LinearMap.ker (P u) = ⊥ := LinearMap.ker_eq_bot'.2 hinj
      exact hw.map' (P u) hker
