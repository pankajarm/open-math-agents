import OMAStatements.S_mo_436975
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_436975.main := by
  intro n r A hA
  set m := A.charpoly.natTrailingDegree with hm
  have hp : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  have hmult : m = (Finset.univ.filter (fun i => hA.eigenvalues i = 0)).card := by
    rw [hm, ← rootMultiplicity_eq_natTrailingDegree', ← count_roots,
      hA.roots_charpoly_eq_eigenvalues, Multiset.count_map]
    rw [Finset.card_def, Finset.filter_val]
    congr 1
    apply Multiset.filter_congr
    intro x _
    simp only [Function.comp_apply, eq_comm (a := (0:ℂ)), RCLike.ofReal_eq_zero]
  have hrank : A.rank + m = n := by
    rw [hA.rank_eq_card_non_zero_eigs, hmult, Fintype.card_subtype, add_comm,
      Finset.card_filter_add_card_filter_not]
    simp
  have key : (∀ j < n - r, A.charpoly.coeff j = 0) ↔ n - r ≤ m := by
    constructor
    · intro h
      by_contra hc
      push Not at hc
      have := h m hc
      exact (mt trailingCoeff_eq_zero.1 hp) this
    · intro h j hj
      exact coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hj h)
  rw [key]
  omega
