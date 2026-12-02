import OMAStatements.S_mo_366081
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_366081.main := by
  intro m n hnm
  have hdeg : (OMA.S_mo_366081.legendre n).natDegree ≤ n := by
    unfold OMA.S_mo_366081.legendre
    refine (natDegree_comp_le).trans ?_
    have h1 : ((shiftedLegendre n).map (Int.castRingHom ℝ)).natDegree ≤ n :=
      (natDegree_map_le).trans (by simp)
    have h2 : ((1 - X) * C (1 / 2 : ℝ)).natDegree ≤ 1 := by
      refine (natDegree_mul_le).trans ?_
      have : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
      have h3 : (C (1 / 2 : ℝ)).natDegree = 0 := natDegree_C _
      omega
    calc _ ≤ n * 1 := Nat.mul_le_mul h1 h2
      _ = n := by ring
  have hz : derivative^[m] (OMA.S_mo_366081.legendre n) = 0 :=
    iterate_derivative_eq_zero (by omega)
  have : ∀ θ : ℝ, (OMA.S_mo_366081.ferrers m n (Real.cos θ)) ^ 2 = 0 := by
    intro θ
    simp [OMA.S_mo_366081.ferrers, hz]
  simp [this]
