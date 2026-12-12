import OMAStatements.S_mo_397275
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_397275

theorem pos_zero {d n : ℕ} (x : Fin d → ℤ) (s : Fin n → Dir d) : pos x s 0 = x := by
  simp [pos]

theorem pos_cons {d n : ℕ} (x : Fin d → ℤ) (e : Dir d) (s : Fin n → Dir d) (k : ℕ) :
    pos x (Fin.cons e s : Fin (n+1) → Dir d) (k+1) = pos (x + step e) s k := by
  simp only [pos]
  rw [Fin.sum_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ, add_assoc]

theorem key (d : ℕ) (V : (Fin d → ℤ) → ℝ) (f : (Fin d → ℤ) → ℝ) (n : ℕ) : ∀ (x : Fin d → ℤ),
    (T V)^[n] f x =
      (1 / (2 * (d : ℝ))) ^ n *
        ∑ s : Fin n → Dir d,
          (∏ k : Fin n, Real.exp (-V (pos x s k.val))) * f (pos x s n) := by
  induction n with
  | zero => intro x; simp [pos_zero]
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply']
    simp only [T]
    simp_rw [ih]
    have hR : ∀ g : (Fin (n+1) → Dir d) → ℝ, ∑ s : Fin (n+1) → Dir d, g s =
        ∑ e : Dir d, ∑ s : Fin n → Dir d, g (Fin.cons e s) := by
      intro g
      rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Dir d)).sum_comp]
      exact Fintype.sum_prod_type (fun p => g ((Fin.consEquiv fun _ : Fin (n+1) => Dir d) p))
    rw [hR]
    simp only [Fin.prod_univ_succ, Fin.val_zero, Fin.val_succ, pos_cons, pos_zero]
    rw [pow_succ, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring

end OMA.S_mo_397275

theorem OMA.solution : type_of% @OMA.S_mo_397275.main := by
  intro d V f n x
  rw [OMA.S_mo_397275.key, one_div_pow]
