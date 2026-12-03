import OMAStatements.S_mo_403044
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_403044.main := by
  intro V
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, c⟩ hv
    simp only [V, Set.mem_ofPred_eq] at hv
    refine ⟨(a, b), ?_, ?_⟩
    · simp only [Prod.mk.injEq, true_and]
      linarith
    · rintro ⟨p, q⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, -⟩ := h
      rw [h1, h2]
  · rintro ⟨a, b, c⟩ hv hne l h
    simp only [V, Set.mem_ofPred_eq] at hv
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    apply hne
    have ha : a = l ^ 3 * a := by
      calc a = l * b := h2
        _ = l * (l * c) := by rw [h3]
        _ = l ^ 3 * a := by rw [h1]; ring
    by_cases ha0 : a = 0
    · have hb : b = 0 := by
        have : c = l * a := h1
        rw [ha0, mul_zero] at this
        linarith
      have hc : c = 0 := by linarith
      simp [ha0, hb, hc]
    · have hl3 : l ^ 3 = 1 := by
        have : (l ^ 3 - 1) * a = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · linarith
        · exact absurd h ha0
      have hl : l = 1 := by
        have : (l - 1) * (l ^ 2 + l + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h
        · linarith
        · nlinarith [sq_nonneg (l + 1/2)]
      subst hl
      have hb : b = a := by linarith
      have hc : c = a := by linarith
      have : a = 0 := by linarith
      exact absurd this ha0
