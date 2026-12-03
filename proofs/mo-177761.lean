import OMAStatements.S_mo_177761
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_177761.main := by
  intro K _ _ _ f
  have hsplit : Splits (X ^ Fintype.card K - X : K[X]) := by
    simpa [Nat.card_eq_fintype_card] using (Polynomial.splits_X_pow_nat_card_sub_X (K := K))
  have hne : (X ^ Fintype.card K - X : K[X]) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card
  constructor
  · rintro ⟨a, ha⟩
    have h1 : (X - C a) ∣ f := dvd_iff_isRoot.mpr ha
    have h2 : (X - C a) ∣ (X ^ Fintype.card K - X : K[X]) :=
      dvd_iff_isRoot.mpr (by simp [IsRoot, FiniteField.pow_card])
    have h3 := dvd_gcd h1 h2
    have hg : gcd f (X ^ Fintype.card K - X) ≠ 0 := by
      intro h
      rw [gcd_eq_zero_iff] at h
      exact hne h.2
    have := natDegree_le_of_dvd h3 hg
    rw [natDegree_X_sub_C] at this
    omega
  · intro h
    have hd : gcd f (X ^ Fintype.card K - X) ∣ (X ^ Fintype.card K - X) := gcd_dvd_right _ _
    have hs := hsplit.of_dvd hne hd
    obtain ⟨a, ha⟩ := hs.exists_eval_eq_zero (by
      intro h0
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
      rw [this] at h
      exact lt_irrefl 0 h)
    refine ⟨a, ?_⟩
    obtain ⟨g, hg⟩ := gcd_dvd_left f (X ^ Fintype.card K - X)
    rw [hg, eval_mul, ha, zero_mul]
