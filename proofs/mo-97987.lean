import OMAStatements.S_mo_97987

namespace OMA.S_mo_97987.Sol4

theorem gcd2 (n : ℕ) : Nat.gcd 2 n = if n % 2 = 0 then 2 else 1 := by
  rw [Nat.gcd_rec]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

theorem p6 (K : Type*) [Field K] (k : ℕ) (hk : (k + 1 : K) ≠ 0) :
    Module.finrank K (Polynomial K ⧸ Ideal.span {Polynomial.C (-(k + 1 : K)) * Polynomial.X ^ k}) = k := by
  have hc : (-(k + 1 : K)) ≠ 0 := neg_ne_zero.mpr hk
  have hf : Polynomial.C (-(k + 1 : K)) * Polynomial.X ^ k ≠ 0 := by
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc) (pow_ne_zero _ Polynomial.X_ne_zero)
  have := (AdjoinRoot.powerBasis hf).finrank
  rw [AdjoinRoot.powerBasis_dim] at this
  rw [Polynomial.natDegree_C_mul_X_pow k _ hc] at this
  exact this

end OMA.S_mo_97987.Sol4

open OMA.S_mo_97987.Sol4 in
theorem OMA.solution : type_of% @OMA.S_mo_97987.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ δ r G₀ h1 h2 h3
    simp only
    constructor
    · push_cast [Nat.cast_sub h2]; omega
    · omega
  · intro μ δ r h1 h2 h3
    simp only
    push_cast [Nat.cast_sub h2]
    constructor
    · omega
    · constructor <;> intro h <;> omega
  · intro μ δ r h1 h3
    omega
  · simp only [OMA.S_mo_97987.akMu, OMA.S_mo_97987.akBranches, OMA.S_mo_97987.akDelta, OMA.S_mo_97987.akGenus]
    decide
  · intro k hk
    simp only [OMA.S_mo_97987.akMu, OMA.S_mo_97987.akBranches, OMA.S_mo_97987.akDelta, OMA.S_mo_97987.akGenus, gcd2]
    rcases Nat.mod_two_eq_zero_or_one (k + 1) with h | h
    · simp only [h, if_true]
      refine ⟨by omega, by omega, ?_, ?_⟩
      · have : ((k / 2 : ℕ) : ℤ) * 2 + 1 = k := by omega
        push_cast; omega
      · constructor <;> intro hh <;> push_cast at * <;> omega
    · simp only [h, one_ne_zero, if_false]
      refine ⟨by omega, by omega, ?_, ?_⟩
      · push_cast; omega
      · constructor <;> intro hh <;> push_cast at * <;> omega
  · intro K _ k hk
    exact p6 K k hk
