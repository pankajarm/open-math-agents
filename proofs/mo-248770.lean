import OMAStatements.S_mo_248770
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_248770.main := by
  refine ⟨?_, ?_⟩
  · intro c x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    constructor
    · have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left hx.1 ha, mul_le_mul_of_nonneg_left hy.1 hb]
    · rw [hx.2, hy.2]
      ring
  · intro l hl
    exact ⟨by positivity, by ring⟩
