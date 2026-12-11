import OMAStatements.S_mo_94884
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_94884.main := by
  intro U x z f hU hf
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  let φ : ContDiffBump x := ⟨r / 2, r, by positivity, by linarith⟩
  refine ⟨fun y => f y + ((φ y : ℝ) : ℂ) * (z - f x), ?_, ?_, ?_⟩
  · exact hf.add ((Complex.ofRealCLM.contDiff.comp φ.contDiff).mul contDiff_const)
  · intro y hy
    have : y ∉ Metric.ball x r := fun h => hball h hy
    have h0 : φ y = 0 := by
      apply φ.zero_of_le_dist
      simpa [Metric.mem_ball, not_lt] using this
    simp [h0]
  · simp [φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity : (0:ℝ) ≤ φ.rIn))]
