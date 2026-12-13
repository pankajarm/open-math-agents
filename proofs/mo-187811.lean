import OMAStatements.S_mo_187811
import Mathlib

-- Credit: @pankajarm


theorem x216c_g (α z : ℂ) :
    HasDerivAt (fun z => Complex.exp (-α * z)) (-α * Complex.exp (-α * z)) z := by
  have h := ((hasDerivAt_id z).const_mul (-α)).cexp
  simp only [id, mul_one] at h
  rw [mul_comm]
  exact h

theorem x216c_dy (α : ℂ) (w : ℂ → ℂ) (hw : Differentiable ℂ w) :
    deriv (fun z => w (Complex.exp (-α * z))) =
      fun z => deriv w (Complex.exp (-α * z)) * (-α * Complex.exp (-α * z)) := by
  funext z
  exact ((hw _).hasDerivAt.comp z (x216c_g α z)).deriv

theorem x216c_ddy (α : ℂ) (w : ℂ → ℂ) (hw : Differentiable ℂ w)
    (hw' : Differentiable ℂ (deriv w)) (z : ℂ) :
    deriv (deriv (fun z => w (Complex.exp (-α * z)))) z =
      deriv (deriv w) (Complex.exp (-α * z)) * (-α * Complex.exp (-α * z)) *
          (-α * Complex.exp (-α * z)) +
        deriv w (Complex.exp (-α * z)) * (-α * (-α * Complex.exp (-α * z))) := by
  rw [x216c_dy α w hw]
  have h1 := (hw' _).hasDerivAt.comp z (x216c_g α z)
  have h2 := (x216c_g α z).const_mul (-α)
  exact (h1.mul h2).deriv

theorem OMA.solution : type_of% @OMA.S_mo_187811.main := by
  intro α m h ω w hw hw' y z u
  have e1 : deriv y z = deriv w u * (-α * u) := by
    show deriv (fun z => w (Complex.exp (-α * z))) z = _
    rw [x216c_dy α w hw]
  have e2 : deriv (deriv y) z =
      deriv (deriv w) u * (-α * u) * (-α * u) + deriv w u * (-α * (-α * u)) :=
    x216c_ddy α w hw hw' z
  have e3 : y z = w u := rfl
  rw [e1, e2, e3]
  ring
