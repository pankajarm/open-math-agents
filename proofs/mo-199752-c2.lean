import OMAStatements.S_mo_199752_c2
import Mathlib

namespace P4Mo199752

open MvPolynomial OMA.S_mo_199752_c2

theorem indep (D : ℤ) (hD : ¬ IsSquare D) (s : ℂ) (hs : s ^ 2 = (D : ℂ)) :
    ∀ r t : ℚ, (r : ℂ) * 1 + (t : ℂ) * s = 0 → r = 0 ∧ t = 0 := by
  intro r t h
  by_cases ht : t = 0
  · subst ht; simp at h; exact ⟨h, rfl⟩
  · exfalso
    have hts : s = ((-r / t : ℚ) : ℂ) := by
      have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
      push_cast
      field_simp
      linear_combination h
    have hq : (-r / t) ^ 2 = (D : ℚ) := by
      have : (((-r / t) ^ 2 : ℚ) : ℂ) = ((D : ℚ) : ℂ) := by
        push_cast; rw [← hs, hts]; push_cast; ring
      exact_mod_cast this
    apply hD
    rw [← Rat.isSquare_intCast_iff]
    exact ⟨-r / t, by rw [← hq]; ring⟩

theorem height_G₀ (a b c : ℤ) :
    HeightLE (C (2 * a) * X 0 + C b * X 1 : MvPolynomial (Fin 2) ℤ) (2 * H3 a b c) := by
  intro m
  have ha : a.natAbs ≤ H3 a b c := le_max_left _ _
  have hb : b.natAbs ≤ H3 a b c := le_trans (le_max_left _ _) (le_max_right _ _)
  simp only [coeff_add, coeff_C_mul, coeff_X]
  by_cases h0 : Finsupp.single (0 : Fin 2) 1 = m
  · have h1 : ¬ Finsupp.single (1 : Fin 2) 1 = m := by
      rw [← h0]; intro h
      have := congrArg (fun f => f 1) h
      simp at this
    simp only [h0, h1, if_true, if_false, mul_one, mul_zero, add_zero]
    rw [Int.natAbs_mul]; simp; omega
  · simp only [h0, if_false, mul_zero, zero_add]
    split_ifs <;> simp; omega

theorem height_G₁ : HeightLE (-X 1 : MvPolynomial (Fin 2) ℤ) 1 := by
  intro m
  simp only [coeff_neg, coeff_X]
  split_ifs <;> simp

end P4Mo199752

theorem OMA.solution : type_of% @OMA.S_mo_199752_c2.main := by
  intro a b c ha hD s hs
  simp only
  refine ⟨?_, P4Mo199752.indep _ hD s hs, ?_, ?_, ?_, P4Mo199752.height_G₁,
    P4Mo199752.height_G₀ a b c⟩
  · have hC : (MvPolynomial.C s : MvPolynomial (Fin 2) ℂ) ^ 2 =
        (b : MvPolynomial (Fin 2) ℂ) ^ 2 - 4 * (a : MvPolynomial (Fin 2) ℂ) * (c : MvPolynomial (Fin 2) ℂ) := by
      rw [← map_pow, hs]; simp; left; left; exact map_ofNat _ 4
    simp [MvPolynomial.C_mul, MvPolynomial.C_add, MvPolynomial.C_sub]
    rw [show (MvPolynomial.C (4 : ℂ) : MvPolynomial (Fin 2) ℂ) = 4 from map_ofNat _ 4,
      show (MvPolynomial.C (2 : ℂ) : MvPolynomial (Fin 2) ℂ) = 2 from map_ofNat _ 2]
    linear_combination ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ^ 2) * hC
  · simp [MvPolynomial.C_mul, sub_eq_add_neg]
    rw [show (MvPolynomial.C (2 : ℂ) : MvPolynomial (Fin 2) ℂ) = 2 from map_ofNat _ 2]; ring
  · simp [MvPolynomial.C_mul, MvPolynomial.C_add]
    rw [show (MvPolynomial.C (2 : ℂ) : MvPolynomial (Fin 2) ℂ) = 2 from map_ofNat _ 2]; ring
  · intro h
    have := congrArg (MvPolynomial.coeff (Finsupp.single 1 1)) h
    simp at this
