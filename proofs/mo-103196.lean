import OMAStatements.S_mo_103196
import Mathlib

open Polynomial in
lemma OMA.S_mo_103196.aux_supp (s : Finset ℕ) :
    (∑ e ∈ s, (X : (ZMod 2)[X]) ^ e).support = s := by
  ext n
  simp [Polynomial.mem_support_iff, Polynomial.coeff_X_pow]

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_103196.main := by
  intro N hN
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    simpa using CharP.cast_eq_zero (ZMod 2)[X] 2
  have hw : ∀ (p : (ZMod 2)[X]) (s : Finset ℕ), p = ∑ e ∈ s, (X : (ZMod 2)[X]) ^ e →
      OMA.S_mo_103196.weight p = s.card := by
    intro p s hp
    rw [OMA.S_mo_103196.weight, hp, OMA.S_mo_103196.aux_supp]
  refine ⟨?_, ?_⟩
  · intro h
    have := congrArg (fun p => Polynomial.coeff p 0) h
    simp at this
  · rw [hw (OMA.S_mo_103196.f N * (X + 1)) {N + 1, N, 4, 0},
      hw (OMA.S_mo_103196.g N * (X + 1)) {N + 1, N, 5, 0},
      hw (OMA.S_mo_103196.f N) {N, 3, 2, 1, 0},
      hw (OMA.S_mo_103196.g N) {N, 4, 3, 2, 1, 0}]
    · rw [Finset.card_insert_of_notMem (by simp <;> omega),
        Finset.card_insert_of_notMem (by simp <;> omega),
        Finset.card_insert_of_notMem (by simp <;> omega),
        Finset.card_insert_of_notMem (by simp <;> omega),
        Finset.card_insert_of_notMem (by simp <;> omega),
        Finset.card_insert_of_notMem (by simp <;> omega),
        Finset.card_insert_of_notMem (by simp <;> omega),
        Finset.card_insert_of_notMem (by simp <;> omega),
        Finset.card_insert_of_notMem (by simp <;> omega),
        Finset.card_insert_of_notMem (by simp <;> omega),
        Finset.card_insert_of_notMem (by simp <;> omega),
        Finset.card_insert_of_notMem (by simp <;> omega),
        Finset.card_insert_of_notMem (by simp <;> omega),
        Finset.card_insert_of_notMem (by simp <;> omega),
        Finset.card_insert_of_notMem (by simp <;> omega)]
      simp
    · rw [Finset.sum_insert (by simp <;> omega), Finset.sum_insert (by simp <;> omega),
        Finset.sum_insert (by simp <;> omega), Finset.sum_insert (by simp <;> omega),
        Finset.sum_insert (by simp <;> omega), Finset.sum_singleton, OMA.S_mo_103196.g]
      simp only [pow_zero, pow_one]
      ring
    · rw [Finset.sum_insert (by simp <;> omega), Finset.sum_insert (by simp <;> omega),
        Finset.sum_insert (by simp <;> omega), Finset.sum_insert (by simp <;> omega),
        Finset.sum_singleton, OMA.S_mo_103196.f]
      simp only [pow_zero, pow_one]
      ring
    · rw [Finset.sum_insert (by simp <;> omega), Finset.sum_insert (by simp <;> omega),
        Finset.sum_insert (by simp <;> omega), Finset.sum_singleton, OMA.S_mo_103196.g]
      simp only [pow_zero]
      linear_combination ((X : (ZMod 2)[X]) ^ 4 + X ^ 3 + X ^ 2 + X) * h2
    · rw [Finset.sum_insert (by simp <;> omega), Finset.sum_insert (by simp <;> omega),
        Finset.sum_insert (by simp <;> omega), Finset.sum_singleton, OMA.S_mo_103196.f]
      simp only [pow_zero]
      linear_combination ((X : (ZMod 2)[X]) ^ 3 + X ^ 2 + X) * h2
