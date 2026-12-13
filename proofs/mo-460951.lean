import OMAStatements.S_mo_460951
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_460951 in
theorem OMA.x202_torsion (p : ℕ) [Fact p.Prime] (x : Prufer p) : ∃ k : ℕ, (p ^ k) • x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H q =>
    by_cases hq : q = 0
    · exact ⟨0, by simp [hq]⟩
    · refine ⟨(-q.valuation).toNat, ?_⟩
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      show ‖(p ^ (-q.valuation).toNat) • q‖ ≤ 1
      rw [nsmul_eq_mul, norm_mul, Padic.norm_eq_zpow_neg_valuation hq]
      push_cast
      rw [norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)]
      apply zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
      omega

open OMA.S_mo_460951 in
theorem OMA.x202_div (p : ℕ) [Fact p.Prime] (x : Prufer p) : ∃ y : Prufer p, p • y = x := by
  induction x using QuotientAddGroup.induction_on with
  | H q =>
    refine ⟨((q / p : ℚ_[p]) : Prufer p), ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    congr 1
    have : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    field_simp

theorem OMA.solution : type_of% @OMA.S_mo_460951.main := by
  intro p _
  exact ⟨OMA.x202_torsion p, OMA.x202_div p⟩
