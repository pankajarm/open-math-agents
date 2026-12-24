import OMAStatements.S_mo_408681
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_408681.main := by
  intro K _ s t F l
  constructor
  · intro h
    have h0 : F (1, 0) = l 0 • ((1, 0) : K × K) := h 0
    have h1 : F (0, 1) = l 1 • ((0, 1) : K × K) := h 1
    have h2 : F (1, 1) = l 2 • ((1, 1) : K × K) := h 2
    have h3 : F (1, s) = l 3 • ((1, t) : K × K) := h 3
    have hF : ∀ a b : K, F (a, b) = (a * l 0, b * l 1) := by
      intro a b
      have : ((a, b) : K × K) = a • (1, 0) + b • (0, 1) := by ext <;> simp
      rw [this, map_add, map_smul, map_smul, h0, h1]
      ext <;> simp
    rw [hF] at h2 h3
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, one_mul, mul_zero, Prod.mk.injEq] at h2 h3
    obtain ⟨a, b⟩ := h2
    obtain ⟨c, d⟩ := h3
    have e1 : l 1 = l 0 := by rw [b, a]
    have e2 : l 2 = l 0 := a.symm
    have e3 : l 3 = l 0 := c.symm
    refine ⟨l 0, ?_, ?_, ?_⟩
    · rw [e1, e3] at d
      have : (s - t) * l 0 = 0 := by linear_combination d
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr h
    · rintro ⟨x, y⟩
      rw [hF, e1]
      ext <;> simp [mul_comm]
    · intro i
      fin_cases i
      · rfl
      · exact e1
      · exact e2
      · exact e3
  · rintro ⟨c, hc, hF, hl⟩ i
    rw [hF, hl]
    rcases hc with h | h
    · rw [h]
    · simp [h]
