import OMAStatements.S_mo_199789
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_199789

theorem fp_ne (n : ℕ) (hn : 1 ≤ n) : firstPontryagin n ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (fun _ : Fin n => (1 : ℝ))) h
  simp [firstPontryagin] at this
  omega

theorem fp_inv (n : ℕ) : isHyperoctahedralInvariant n (firstPontryagin n) := by
  refine ⟨fun σ => ?_, fun ε hε => ?_⟩
  · simp only [firstPontryagin, map_sum, map_pow, MvPolynomial.rename_X]
    exact Equiv.sum_comp σ (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ 2)
  · simp only [firstPontryagin, map_sum, map_pow, MvPolynomial.aeval_X]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, ← map_pow, hε i, map_one, one_mul]

theorem sol_aux (n : ℕ) (hn : 1 ≤ n) :
      firstPontryagin n ≠ 0 ∧
      MvPolynomial.eval (fun _ : Fin n => (0 : ℝ)) (firstPontryagin n) = 0 ∧
      isHyperoctahedralInvariant n (firstPontryagin n) ∧
      ∀ (S : Set (MvPolynomial (Fin n) ℝ)),
        (∀ f, isHyperoctahedralInvariant n f →
          MvPolynomial.eval (fun _ : Fin n => (0 : ℝ)) f = 0 → f ∈ S) →
        ¬ Function.Injective (Ideal.Quotient.mk (Ideal.span S)) := by
  have h0 : MvPolynomial.eval (fun _ : Fin n => (0 : ℝ)) (firstPontryagin n) = 0 := by
    simp [firstPontryagin]
  refine ⟨fp_ne n hn, h0, fp_inv n, fun S hS hinj => fp_ne n hn ?_⟩
  have hmem : firstPontryagin n ∈ S := hS _ (fp_inv n) h0
  apply hinj
  rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span hmem

end OMA.S_mo_199789

theorem OMA.solution : type_of% @OMA.S_mo_199789.main :=
  fun n hn => OMA.S_mo_199789.sol_aux n hn
