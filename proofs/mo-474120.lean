import OMAStatements.S_mo_474120
import Mathlib

-- Credit: @pankajarm


open Polynomial

theorem x216e_first (F : Type) [Field F] [Fintype F] [DecidableEq F] (f : Polynomial F)
    (hf : f ≠ 0) :
    (∃ a : F, f.eval a = 0) ↔
      1 ≤ (EuclideanDomain.gcd f (X ^ Fintype.card F - X)).natDegree := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hP0 : (X ^ Fintype.card F - X : F[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hq
  have hg0 : EuclideanDomain.gcd f (X ^ Fintype.card F - X) ≠ 0 := by
    intro h
    rw [EuclideanDomain.gcd_eq_zero_iff] at h
    exact hf h.1
  constructor
  · rintro ⟨a, ha⟩
    have h1 : (X - C a) ∣ f := dvd_iff_isRoot.2 ha
    have h2 : (X - C a) ∣ (X ^ Fintype.card F - X : F[X]) := by
      apply dvd_iff_isRoot.2
      simp [FiniteField.pow_card]
    have h3 := EuclideanDomain.dvd_gcd h1 h2
    have h4 := natDegree_le_of_dvd h3 hg0
    rw [natDegree_X_sub_C] at h4
    exact h4
  · intro hd
    have hs : Splits (X ^ Fintype.card F - X : F[X]) := by
      rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X, ← Finset.card_def,
        Finset.card_univ, FiniteField.X_pow_card_sub_X_natDegree_eq F hq]
    have hgs := Splits.of_dvd hs hP0 (EuclideanDomain.gcd_dvd_right f _)
    have hdeg : degree (EuclideanDomain.gcd f (X ^ Fintype.card F - X)) ≠ 0 := by
      rw [Ne, show (0 : WithBot ℕ) = ((0 : ℕ) : WithBot ℕ) from rfl,
        degree_eq_iff_natDegree_eq hg0]
      omega
    obtain ⟨a, ha⟩ := Splits.exists_eval_eq_zero hgs hdeg
    refine ⟨a, ?_⟩
    obtain ⟨r, hr⟩ := EuclideanDomain.gcd_dvd_left f (X ^ Fintype.card F - X)
    rw [hr, eval_mul, ha, zero_mul]

theorem OMA.solution : type_of% @OMA.S_mo_474120.main := by
  intro F _ _ _ f hf
  have h1 := x216e_first F f hf
  refine ⟨h1, ?_⟩
  rw [h1]
  have hg0 : EuclideanDomain.gcd f (X ^ Fintype.card F - X) ≠ 0 := by
    intro h
    rw [EuclideanDomain.gcd_eq_zero_iff] at h
    exact hf h.1
  rw [isUnit_iff_degree_eq_zero, show (0 : WithBot ℕ) = ((0 : ℕ) : WithBot ℕ) from rfl,
    degree_eq_iff_natDegree_eq hg0]
  omega
