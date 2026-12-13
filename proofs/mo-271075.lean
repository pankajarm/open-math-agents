import OMAStatements.S_mo_271075
import Mathlib
-- Credit: @pankajarm

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_271075.main := by
  intro k A _ _ _ F hF h1 hmul
  have hz : ∀ n, (0 : A) ∈ F n := fun n => (F n).zero_mem
  let R : Subalgebra k (Polynomial A) :=
    { carrier := {p | ∀ n : ℕ, p.coeff n ∈ F n}
      mul_mem' := by
        intro p q hp hq n
        simp only [Set.mem_ofPred_eq] at hp hq
        rw [Polynomial.coeff_mul]
        apply Submodule.sum_mem
        intro x hx
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rw [← hx]
        exact hmul _ _ _ (hp _) _ (hq _)
      add_mem' := by
        intro p q hp hq n
        simp only [Set.mem_ofPred_eq] at hp hq
        rw [Polynomial.coeff_add]
        exact (F n).add_mem (hp n) (hq n)
      algebraMap_mem' := by
        intro c n
        rw [Polynomial.algebraMap_apply, Polynomial.coeff_C]
        split_ifs with h
        · subst h
          rw [Algebra.algebraMap_eq_smul_one]
          exact (F 0).smul_mem c h1
        · exact hz n }
  have h1' : (1 : A) ∈ F 1 := hF (Nat.zero_le 1) h1
  refine ⟨R, fun p => Iff.rfl, ?_, ?_⟩
  · intro n
    rw [Polynomial.coeff_X]
    split_ifs with h
    · subst h; exact h1'
    · exact hz n
  · intro n a ha
    refine ⟨Polynomial.monomial n a, ?_, ?_⟩
    · intro m
      rw [Polynomial.coeff_monomial]
      split_ifs with h
      · subst h; exact ha
      · exact hz m
    · simp
