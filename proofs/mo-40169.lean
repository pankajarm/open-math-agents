import OMAStatements.S_mo_40169
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_40169.main := by
  intro c r k
  have h : ∀ n, (OMA.S_mo_40169.orbit c n).im = 0 := by
    intro n
    induction n with
    | zero => simp [OMA.S_mo_40169.orbit]
    | succ n ih => simp [OMA.S_mo_40169.orbit, pow_two, Complex.mul_im, ih]
  constructor
  · rintro ⟨s, _, h2⟩
    rw [Finset.sum_eq_zero (fun i _ => h _)] at h2
    exact h2
  · intro hk
    exact ⟨∅, by rw [Finset.sum_empty]; exact hk, by rw [Finset.sum_empty]; exact hk⟩
