import OMAStatements.S_mo_425232
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_425232.main := by
  intro n α c₁ c₂ r hr
  have hd : deriv (fun t : ℝ => c₁ * t ^ (2-n-α) + c₂) r = c₁ * ((2-n-α) * r ^ (2-n-α-1)) := by
    have := ((Real.hasDerivAt_rpow_const (p := 2-n-α) (x := r) (Or.inl hr.ne')).const_mul c₁).add_const c₂
    exact this.deriv
  rw [hd]
  have : r ^ (n-1+α) * r ^ (2-n-α-1) = 1 := by
    rw [← Real.rpow_add hr]; ring_nf; simp
  calc r ^ (n-1+α) * (c₁ * ((2-n-α) * r ^ (2-n-α-1))) = c₁ * (2-n-α) * (r ^ (n-1+α) * r ^ (2-n-α-1)) := by ring
    _ = _ := by rw [this, mul_one]
