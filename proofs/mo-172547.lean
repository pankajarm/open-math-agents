import OMAStatements.S_mo_172547
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_172547.main := by
  rintro ⟨C, hC, h⟩
  have hs : OMA.S_mo_172547.SmoothPeriodic (fun _ => (1:ℝ)) :=
    ⟨contDiff_const, fun _ => rfl⟩
  have h1 : OMA.S_mo_172547.h1 (fun _ => (1:ℝ)) = 1 := by
    simp [OMA.S_mo_172547.h1]
  have hd : OMA.S_mo_172547.dualSize (fun _ => (1:ℝ)) = 0 := by
    unfold OMA.S_mo_172547.dualSize
    have : {a : ℝ | ∃ v : ℝ → ℝ, OMA.S_mo_172547.SmoothPeriodic v ∧ OMA.S_mo_172547.h1 v ≤ 1 ∧
        a = |∫ x in (0 : ℝ)..1, deriv (fun _ => (1:ℝ)) x * deriv v x|} = {0} := by
      ext a
      simp only [deriv_const', zero_mul, intervalIntegral.integral_zero, abs_zero,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨v, -, -, rfl⟩; rfl
      · rintro rfl
        refine ⟨fun _ => 0, ⟨contDiff_const, fun _ => rfl⟩, ?_, rfl⟩
        simp [OMA.S_mo_172547.h1]
    rw [this, csSup_singleton]
  have := h _ hs
  rw [h1, hd] at this
  linarith
