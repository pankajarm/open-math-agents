import OMAStatements.S_mo_219695
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_219695.main := by
  refine ⟨?_, ?_⟩
  · intro Z Y _ _ _ _ _ B
    haveI : FiniteDimensional ℝ Z := ‹_›
    haveI : ProperSpace Z := FiniteDimensional.proper_real Z
    have hc : IsCompact (B '' Metric.closedBall (0 : Z) 1) :=
      (isCompact_closedBall 0 1).image B.continuous
    exact ⟨hc, by rw [hc.isClosed.closure_eq]; exact hc⟩
  · intro X Z Y _ _ _ _ _ _ _ T A B hT
    haveI : FiniteDimensional ℝ Z := ‹_›
    haveI : ProperSpace Z := FiniteDimensional.proper_real Z
    have hc : IsCompact (B '' Metric.closedBall (0 : Z) ‖A‖) :=
      (isCompact_closedBall 0 ‖A‖).image B.continuous
    apply hc.closure_of_subset
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨A x, ?_, by rw [hT]; rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    calc ‖A x‖ ≤ ‖A‖ * ‖x‖ := A.le_opNorm x
      _ ≤ ‖A‖ * 1 := by gcongr
      _ = ‖A‖ := mul_one _
