import OMAStatements.S_mo_172350_c2
import Mathlib

open Polynomial

namespace CLDim

theorem eval_foldr {R : Type} [CommRing R] {n : ℕ} (x : Fin n → R) (a : Fin n → R[X])
    (m : Fin n → ℕ) (l : List (Fin n)) :
    (l.foldr (fun i y => C (x i) ^ m i * (y + a i * C (x i))) 1).eval 0 =
      l.foldr (fun i y => x i ^ m i * (y + (a i).eval 0 * x i)) 1 := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih]

theorem down {R : Type} [CommRing R] (n : ℕ)
    (h : OMA.S_mo_172350_c2.dimensionLT R[X] (n + 1)) : OMA.S_mo_172350_c2.dimensionLT R n := by
  intro x
  obtain ⟨a, m, hz⟩ := h (Fin.cons X (fun i => C (x i)))
  rw [List.finRange_succ, List.foldr_cons, List.foldr_map] at hz
  simp only [Fin.cons_zero, Fin.cons_succ] at hz
  have h1 := ((monic_X_pow (m 0)).mul_right_eq_zero_iff).1 hz
  have h2 := congrArg (eval 0) h1
  simp only [eval_add, eval_mul, eval_X, mul_zero, add_zero, eval_zero] at h2
  rw [eval_foldr x (fun i => a i.succ) (fun i => m i.succ)] at h2
  exact ⟨fun i => (a i.succ).eval 0, fun i => m i.succ, h2⟩

end CLDim

theorem OMA.solution : type_of% @OMA.S_mo_172350_c2.main := by
  intro R _
  refine ⟨CLDim.down, CLDim.down 0, fun h => ?_⟩
  obtain ⟨a, m, hz⟩ := h Fin.elim0
  have h10 : (1 : R) = 0 := by simpa using hz
  have h10' : (1 : R[X]) = 0 := by
    rw [← C_1, h10, C_0]
  have := subsingleton_of_zero_eq_one h10'.symm
  intro x
  exact ⟨0, 0, Subsingleton.elim _ _⟩
