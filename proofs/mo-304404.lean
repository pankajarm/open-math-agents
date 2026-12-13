import OMAStatements.S_mo_304404
import Mathlib
-- Credit: @pankajarm

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_304404.main := by
  intro lam α hα h0 hpos
  have hα2 : α / 2 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro hinj
    have h := @hinj (Pi.single 0 1) 0 (by
      funext k
      simp only [OMA.S_mo_304404.spectralFracLap, Pi.zero_apply, mul_zero]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [h0, Real.zero_rpow hα2, zero_mul]
      · rw [Pi.single_eq_of_ne (by omega), mul_zero])
    have := congrFun h 0
    simp at this
  · intro c hc
    constructor
    · funext k
      simp only [OMA.S_mo_304404.spectralFracLap, OMA.S_mo_304404.spectralGreen]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [hc]
      · rw [if_neg (by omega), ← mul_assoc, ← Real.rpow_add (hpos k hk)]
        simp
    · funext k
      simp only [OMA.S_mo_304404.spectralFracLap, OMA.S_mo_304404.spectralGreen]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [hc]
      · rw [if_neg (by omega), ← mul_assoc, ← Real.rpow_add (hpos k hk)]
        simp
  · intro k hk
    have hp : 0 < lam k ^ (α / 2) := Real.rpow_pos_of_pos (hpos k hk) _
    rw [integral_exp_mul_Ioi (by linarith) 0, Real.rpow_neg (hpos k hk).le]
    simp only [mul_zero, Real.exp_zero]
    have hne := hp.ne'
    field_simp
