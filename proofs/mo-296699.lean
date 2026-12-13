import OMAStatements.S_mo_296699
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_296699.main := by
  intro p l _ hp hne
  rw [PadicInt.isUnit_iff]
  have : ((p : ℤ) : ℤ_[l]) = (p : ℤ_[l]) := by push_cast; rfl
  rw [← this, PadicInt.norm_intCast_eq_one_iff]
  rw [Int.isCoprime_iff_gcd_eq_one]
  simp only [Int.gcd_natCast_natCast]
  exact (Nat.coprime_primes hp (Fact.out)).2 hne
