import OMAStatements.S_mo_335432
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_335432.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro t a b p
    refine Prod.ext rfl ?_
    show a ^ 2 * (Real.exp t * p.2) = Real.exp t * (a ^ 2 * p.2)
    ring
  · intro t p hp
    simp only [OMA.S_mo_335432.hypAreaDensity, OMA.S_mo_335432.verticalFlow]
    have he : 0 < Real.exp t := Real.exp_pos t
    rw [Real.exp_neg]
    have h1 : (Real.exp t * p.2) ^ (-2 : ℤ) = ((Real.exp t) ^ 2)⁻¹ * (p.2 ^ 2)⁻¹ := by
      rw [zpow_neg, mul_zpow, mul_inv]
      norm_num
    rw [h1, zpow_neg]
    have h2 : p.2 ^ (2:ℤ) = p.2 ^ 2 := by norm_num
    rw [h2]
    field_simp
  · intro X _ μ E t hpos htop hE ht ⟨φ, h1, h2⟩
    rw [h1] at h2
    have hc : μ Eᶜ = μ Set.univ := by
      rw [Set.compl_eq_univ_sdiff]
      exact MeasureTheory.measure_sdiff_null hE
    rw [hc] at h2
    have hr : ENNReal.ofReal (Real.exp (-t)) < 1 := by
      rw [← ENNReal.ofReal_one]
      rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
      rw [Real.exp_lt_one_iff]
      linarith
    have h3 : ENNReal.ofReal (Real.exp (-t)) * μ Set.univ < 1 * μ Set.univ :=
      ENNReal.mul_lt_mul_left hpos.ne' htop.ne hr
    rw [one_mul, ← h2] at h3
    exact lt_irrefl _ h3
