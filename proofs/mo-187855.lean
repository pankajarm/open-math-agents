import OMAStatements.S_mo_187855
import Mathlib
-- Credit: @pankajarm

theorem OMA.S_mo_187855.wr_hasDerivAt (f g : ℝ → ℝ) (x : ℝ)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hf' : DifferentiableAt ℝ (deriv f) x) (hg' : DifferentiableAt ℝ (deriv g) x) :
    HasDerivAt (OMA.S_mo_187855.wronskian f g)
      (f x * deriv (deriv g) x - deriv (deriv f) x * g x) x := by
  have h := (hf.hasDerivAt.mul hg'.hasDerivAt).sub (hf'.hasDerivAt.mul hg.hasDerivAt)
  have e : OMA.S_mo_187855.wronskian f g = f * deriv g - deriv f * g := by
    funext y; simp [OMA.S_mo_187855.wronskian]
  rw [e]
  exact h.congr_deriv (by ring)

theorem OMA.solution : type_of% @OMA.S_mo_187855.main := by
  intro f g x hf hg hf' hg'
  have hd := (OMA.S_mo_187855.wr_hasDerivAt f g x hf hg hf' hg').deriv
  refine ⟨?_, ?_, hd, ?_⟩
  · simp only [OMA.S_mo_187855.wronskian]; ring
  · simp only [OMA.S_mo_187855.wronskian]; ring
  · intro p q h1 h2
    rw [hd]
    simp only [OMA.S_mo_187855.wronskian]
    have e1 : deriv (deriv f) x = -(p * deriv f x + q * f x) := by linarith
    have e2 : deriv (deriv g) x = -(p * deriv g x + q * g x) := by linarith
    rw [e1, e2]; ring
