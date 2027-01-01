import OMAStatements.S_mo_273014_c2
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_273014_c2.main := by
  intro r R hr hrR u hu1 hu2
  have hR : 0 < R := lt_trans hr hrR
  set s := Real.sqrt (1 - u ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = 1 - u ^ 2 := by
    rw [hs, Real.sq_sqrt]; nlinarith
  have key : ∀ t, OMA.S_mo_273014_c2.sq R u t = t * (t - 2 * R * s) + R ^ 2 := by
    intro t; unfold OMA.S_mo_273014_c2.sq; rw [← hs]; linear_combination t ^ 2 * hss
  have key2 : ∀ t, OMA.S_mo_273014_c2.sq R u t = (t - R * s) ^ 2 + (R * |u|) ^ 2 := by
    intro t; rw [key, mul_pow, sq_abs]; linear_combination (-R ^ 2) * hss
  refine ⟨?_, ?_, ?_⟩
  · rw [key]; ring
  · intro t ht
    rw [key]
    have h1 : 0 < t := ht.1
    have h2 : t - 2 * R * s < 0 := by linarith [ht.2]
    nlinarith [mul_neg_of_pos_of_neg h1 h2]
  · constructor
    · intro h
      have hmem : R * s ∈ Set.Icc 0 (2 * R * s) :=
        ⟨mul_nonneg hR.le hs0, by nlinarith [mul_nonneg hR.le hs0]⟩
      have := h _ hmem
      rw [key2, sub_self] at this
      have hu0 : 0 ≤ R * |u| := mul_nonneg hR.le (abs_nonneg u)
      nlinarith
    · intro h t _
      rw [key2]
      nlinarith [sq_nonneg (t - R * s), mul_pos hr hr]
