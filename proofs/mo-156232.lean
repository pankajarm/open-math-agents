import OMAStatements.S_mo_156232
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_156232.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c Y
    have q : ∀ x : Fin 2 → ℝ, dotProduct x (Y.mulVec x) = a * x 0 ^ 2 + 2 * b * x 0 * x 1 + c * x 1 ^ 2 := by
      intro x
      simp [Y, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    constructor
    · intro h
      have ha : 0 < a := by
        have := h ![1, 0] (fun e => by simpa using congrFun e 0)
        rw [q] at this
        simpa using this
      refine ⟨ha, ?_⟩
      have := h ![-b, a] (fun e => by
        have := congrFun e 1
        simp at this
        exact ha.ne' this)
      rw [q] at this
      simp at this
      have e : a * b ^ 2 + -(2 * b * b * a) + c * a ^ 2 = a * (a * c - b ^ 2) := by ring
      have h2 : 0 < a * (a * c - b ^ 2) := by nlinarith
      exact pos_of_mul_pos_right h2 ha.le
    · rintro ⟨ha, hd⟩ x hx
      rw [q]
      have key : 0 < a * (a * x 0 ^ 2 + 2 * b * x 0 * x 1 + c * x 1 ^ 2) := by
        have e : a * (a * x 0 ^ 2 + 2 * b * x 0 * x 1 + c * x 1 ^ 2)
            = (a * x 0 + b * x 1) ^ 2 + (a * c - b ^ 2) * x 1 ^ 2 := by ring
        rw [e]
        by_cases h1 : x 1 = 0
        · have h0 : x 0 ≠ 0 := by
            intro h0
            apply hx
            funext i
            fin_cases i <;> assumption
          rw [h1]
          have : a * x 0 ≠ 0 := mul_ne_zero ha.ne' h0
          have : 0 < (a * x 0) ^ 2 := by positivity
          simpa using this
        · have : 0 < (a * c - b ^ 2) * x 1 ^ 2 := mul_pos hd (by positivity)
          positivity
      exact pos_of_mul_pos_right key ha.le
  · intro K _ t₁ t₁₂ t₂ τ τinv h
    have h' : t₁ * t₂ - t₁₂ * t₁₂ ≠ 0 := by rwa [← pow_two]
    refine ⟨?_, ?_, ?_⟩
    · unfold Matrix.IsSymm
      ext i j
      fin_cases i <;> fin_cases j <;> simp [τinv]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [τ, τinv, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [τ, τinv, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  · intro K _ I₂ I₄ I₆ I₁₀ l hl h
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
  · intro z₁ z₂ τ
    constructor
    · constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, pos_of_mul_pos_right (by simpa using h2) h1.le⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by simpa using mul_pos h1 h2⟩
    · intro h1 h2
      have d : τ.det = z₁ * z₂ := by simp [τ, det_fin_two]
      rw [d]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> field_simp
