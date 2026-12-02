import OMAStatements.S_mo_355376
import Mathlib

open scoped Matrix.Norms.Frobenius in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355376.main) := by
  intro h
  have hM : ∀ M : Matrix (Fin 0) (Fin 0) ℝ, M = 0 := fun M => Matrix.ext fun i => i.elim0
  have h1 := h 0 Set.univ (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 1 one_ne_zero
    (fun x _ => hasFDerivWithinAt_const 0 x _) (fun x _ => hasFDerivWithinAt_const 0 x _)
    (fun x _ => by
      rw [show (OMA.S_mo_355376.hessianMatrix ((fun _ => (0 : OMA.S_mo_355376.Coordinates 0 →L[ℝ]
          OMA.S_mo_355376.Coordinates 0 →L[ℝ] ℝ)) x) + (Real.sqrt (1 + 0 ^ 2) / 1) • 1) = 1 from
          Matrix.ext fun i => i.elim0]
      exact Matrix.PosSemidef.one) 0 (Set.mem_univ _)
  rw [hM (OMA.S_mo_355376.hessianMatrix _), norm_zero, mul_zero] at h1
  exact absurd h1 (by norm_num)

