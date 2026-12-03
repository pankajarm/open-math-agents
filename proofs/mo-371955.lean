import OMAStatements.S_mo_371955
import Mathlib

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_371955.main := by
  intro f
  have h1 : ∀ t ≥ (1:ℝ), (∫ s in (0:ℝ)..t, f s) = 1 := by
    intro t ht
    rw [intervalIntegral.integral_of_le (by linarith)]
    simp only [f]
    rw [setIntegral_indicator measurableSet_Iic]
    have : Ioc (0:ℝ) t ∩ Iic 1 = Ioc 0 1 := by
      ext x; simp only [mem_inter_iff, mem_Ioc, mem_Iic]; constructor
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, c⟩
      · rintro ⟨a, c⟩; exact ⟨⟨a, by linarith⟩, c⟩
    rw [this]
    simp
  refine ⟨h1, ?_, ?_⟩
  · have : (∫ t in (0:ℝ)..1, t*(f t)^2) = ∫ t in (0:ℝ)..1, t := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      simp [f, indicator_of_mem (show x ∈ Iic (1:ℝ) from hx.2)]
    rw [this, integral_id]; norm_num
  · intro h
    apply not_integrableOn_Ioi_inv (a := (1:ℝ))
    refine h.congr_fun ?_ measurableSet_Ioi
    intro t ht
    have ht' : (1:ℝ) < t := ht
    show t * ((∫ (s : ℝ) in (0:ℝ)..t, f s) / t) ^ 2 = t⁻¹
    rw [h1 t ht'.le]
    have : t ≠ 0 := by linarith
    field_simp
