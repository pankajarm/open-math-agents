import OMAStatements.S_mo_366570
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_366570.main := by
  intro n b c x y z
  set P := b x (b y z) + b y (b z x) + b z (b x y)
  set Q := b x (c y z) + c x (b y z) + b y (c z x) + c y (b z x) +
      b z (c x y) + c z (b x y)
  set R := c x (c y z) + c y (c z x) + c z (c x y)
  have key : (fun t : ℝ => OMA.S_mo_366570.jac b c t x y z) =
      fun t => P + t • Q + (t * t) • R := by
    funext t
    simp only [OMA.S_mo_366570.jac, OMA.S_mo_366570.deform, map_add, map_smul,
      smul_add, smul_smul, P, Q, R]
    module
  rw [key]
  have h1 : HasDerivAt (fun t : ℝ => t • Q) ((1:ℝ) • Q) 0 := (hasDerivAt_id 0).smul_const Q
  have h2 : HasDerivAt (fun t : ℝ => (t * t) • R) ((1 * 0 + 0 * 1 : ℝ) • R) 0 :=
    ((hasDerivAt_id 0).mul (hasDerivAt_id 0)).smul_const R
  exact (((hasDerivAt_const (0:ℝ) P).add h1).add h2).congr_deriv (by simp)
