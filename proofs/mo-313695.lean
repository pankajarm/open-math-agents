import OMAStatements.S_mo_313695
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_313695.main := by
  intro a b c x y hxy h
  obtain ⟨u, v, huv⟩ := hxy
  refine ⟨2*a*x*(-v) + (2*b+1)*(x*u + y*(-v)) + 2*c*y*u, ?_⟩
  have e : (2*a*x*(-v) + (2*b+1)*(x*u + y*(-v)) + 2*c*y*u)^2
      = ((2*b+1)^2 - 4*a*c) * (u*x+v*y)^2
        + 4 * (a*x^2 + (2*b+1)*x*y + c*y^2) * (a*v^2 - (2*b+1)*u*v + c*u^2) := by
    ring
  rw [e, h, huv]
  ring
