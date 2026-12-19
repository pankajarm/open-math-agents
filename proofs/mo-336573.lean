import OMAStatements.S_mo_336573
import Mathlib
-- Credit: @pankajarm

theorem OMA.mo336573_aux : ¬ ∀ n m : ℕ, 0 < n → 0 < m → ∀ d : ℤ,
    ∃ a b : OMA.S_mo_336573.R, OMA.S_mo_336573.h^(n-1)*OMA.S_mo_336573.topQuotient m d
      - OMA.S_mo_336573.h^(n-1)*OMA.S_mo_336573.k^m
      = OMA.S_mo_336573.h^(n+1)*a + OMA.S_mo_336573.k^(m+1)*b := by
  intro H
  obtain ⟨a, b, hab⟩ := H 1 1 one_pos one_pos 1
  simp only [OMA.S_mo_336573.topQuotient, Finset.sum_range_succ, Finset.sum_range_zero] at hab
  have := congrArg (Polynomial.eval (0 : Polynomial ℤ)) hab
  simp [OMA.S_mo_336573.h, OMA.S_mo_336573.k] at this
  have h2 := congrArg (fun p : Polynomial ℤ => p.coeff 1) this
  simp [pow_two, mul_assoc, Polynomial.coeff_X_mul] at h2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336573.main) := OMA.mo336573_aux
