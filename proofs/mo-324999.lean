import OMAStatements.S_mo_324999
import Mathlib
-- Credit: @pankajarm

theorem OMA.S_mo_324999.refl_iter (f : ℝ → ℝ)
    (hd : ∀ n : ℕ, Differentiable ℝ (iteratedDeriv n f))
    (hs : ∀ s : ℝ, f (2 - s) = f s) :
    ∀ n : ℕ, iteratedDeriv n f = fun s => (-1 : ℝ) ^ n * iteratedDeriv n f (2 - s) := by
  intro n
  induction n with
  | zero => funext s; simp [hs]
  | succ n ih =>
    funext s
    have h2 : HasDerivAt (fun t : ℝ => 2 - t) (-1) s := (hasDerivAt_id s).const_sub 2
    have h1 : HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f (2 - s)) (2 - s) := by
      rw [iteratedDeriv_succ]; exact (hd n (2 - s)).hasDerivAt
    have h3 := (h1.comp s h2).const_mul ((-1 : ℝ) ^ n)
    have h4 : HasDerivAt (iteratedDeriv n f)
        ((-1) ^ n * (iteratedDeriv (n + 1) f (2 - s) * -1)) s := by
      rw [ih]; exact h3
    rw [show iteratedDeriv (n + 1) f s = deriv (iteratedDeriv n f) s by
      rw [iteratedDeriv_succ], h4.deriv]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_324999.main := by
  intro f hd hs i hi
  have h := congrFun (OMA.S_mo_324999.refl_iter f hd hs i) 1
  norm_num [hi.neg_one_pow] at h
  linarith
