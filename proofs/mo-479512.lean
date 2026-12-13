import OMAStatements.S_mo_479512
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_479512.main := by
  intro ι _ _ bdy j h1 h2 τ
  have key : OMA.S_mo_479512.massNorm (bdy + τ) - OMA.S_mo_479512.massNorm (bdy - τ)
      = 2 * bdy j := by
    unfold OMA.S_mo_479512.massNorm
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single j]
    · simp only [τ, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      ring
    · intro b _ hb
      simp [τ, hb]
    · intro h; exact absurd (Finset.mem_univ j) h
  refine ⟨key, ?_⟩
  rw [key]
  rcases lt_trichotomy (bdy j) 0 with h | h | h
  · rw [Real.sign_of_neg h, Real.sign_of_neg (by linarith)]
  · rw [h]; simp
  · rw [Real.sign_of_pos h, Real.sign_of_pos (by linarith)]
