import OMAStatements.S_mo_368266
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_368266.main := by
  intro n g
  have h1 : g.1 * g.1.conjTranspose = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp g.2
    simpa [Matrix.star_eq_conjTranspose] using this
  have h2 : g.1.conjTranspose * g.1 = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp g.2
    simpa [Matrix.star_eq_conjTranspose] using this
  refine ⟨h1, h2, ?_, ?_⟩
  · exact ⟨⟨g.1, g.1.conjTranspose, h1, h2⟩, rfl⟩
  · have hd := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at hd
    have hn : Complex.normSq g.1.det = 1 := by
      have hc : ((Complex.normSq g.1.det : ℝ) : ℂ) = 1 := by
        rw [← Complex.mul_conj]; exact hd
      exact_mod_cast hc
    have : ‖g.1.det‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, hn]
    have h0 : 0 ≤ ‖g.1.det‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖g.1.det‖ - 1)]
