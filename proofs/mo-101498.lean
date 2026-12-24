import OMAStatements.S_mo_101498
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_101498.main := by
  intro F a b g hg u
  have hx : ∀ t x, HasDerivAt (u t) (2*a*x+b) x := by
    intro t x
    have h := (((hasDerivAt_pow 2 x).const_mul a).add ((hasDerivAt_id x).const_mul b)).add_const (g t)
    refine (h.congr_deriv ?_)
    push_cast; ring
  have hd : ∀ t, deriv (u t) = fun x => 2*a*x+b := fun t => funext fun x => (hx t x).deriv
  have hdd : ∀ t x, deriv (deriv (u t)) x = 2*a := by
    intro t x
    rw [hd t]
    have h := ((hasDerivAt_id x).const_mul (2*a)).add_const b
    simpa using h.deriv
  refine ⟨?_, ?_⟩
  · intro t x
    rw [hdd]
    exact ((hg t).const_add (a*x^2+b*x)).deriv
  · intro t s x y
    rw [hd t, hd s, ← abs_mul]
    congr 1; ring
