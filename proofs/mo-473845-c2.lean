import OMAStatements.S_mo_473845_c2
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_473845_c2.main := by
  intro d hd
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp⟩
    set Q : ℝ[X] := X * (X + C ((d : ℝ) - 1)) with hQ
    have hQeval : ∀ k : ℕ, Q.eval (k : ℝ) = OMA.S_mo_473845_c2.lapEig d k := by
      intro k
      simp only [hQ, OMA.S_mo_473845_c2.lapEig, eval_mul, eval_X, eval_add, eval_C]
      ring
    have hQdeg : Q.natDegree = 2 := by
      rw [hQ, natDegree_mul X_ne_zero (X_add_C_ne_zero _), natDegree_X, natDegree_X_add_C]
    have hcomp : p.comp Q = X ^ 2 := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply Set.Infinite.mono (s := Set.range (fun k : ℕ => (k : ℝ)))
      · rintro x ⟨k, rfl⟩
        simp only [Set.mem_ofPred_eq, eval_comp, hQeval, hp, eval_pow, eval_X]
      · exact Set.infinite_range_of_injective Nat.cast_injective
    have hdeg : p.natDegree = 1 := by
      have := congrArg natDegree hcomp
      rw [natDegree_comp, hQdeg, natDegree_X_pow] at this
      omega
    have hlin := eq_X_add_C_of_natDegree_le_one (p := p) (le_of_eq hdeg)
    have e0 := hp 0
    have e1 := hp 1
    have e2 := hp 2
    rw [hlin] at e0 e1 e2
    simp [OMA.S_mo_473845_c2.lapEig] at e0 e1 e2
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [e0] at e1 e2
    norm_num at e1 e2
    nlinarith
  · intro m k
    simp [OMA.S_mo_473845_c2.lapEig]
    ring
