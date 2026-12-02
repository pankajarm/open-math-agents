import OMAStatements.S_mo_44410
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_44410.main := by
  have key : ∀ (F : Type) [Field F] (n : ℕ) (c : Fin (n + 1) → F) (s : Finset F), n < s.card →
      (∀ x ∈ s, ∑ m, c m * x ^ (m : ℕ) = 0) → ∀ m, c m = 0 := by
    intro F _ n c s hs hz m
    set P : Polynomial F := ∑ i : Fin (n + 1), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ) with hP
    have hdeg : P.natDegree < s.card := by
      have : P.natDegree ≤ n := by
        rw [hP]
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro i _
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.2)
      omega
    have hev : ∀ x ∈ s, P.eval x = 0 := by
      intro x hx
      rw [hP, Polynomial.eval_finsetSum]
      simpa using hz x hx
    have hP0 : P = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P s hev hdeg
    have hc : P.coeff m = c m := by
      rw [hP, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hb
        rw [if_neg]
        intro h
        exact hb (Fin.ext h.symm)
      · simp
    rw [← hc, hP0, Polynomial.coeff_zero]
  refine ⟨key, ?_⟩
  intro F _ hF n c hz m
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq F (n + 1)
  exact key F n c s (by omega) (fun x _ => hz x) m
