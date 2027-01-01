import OMAStatements.S_mo_150708_c2
import Mathlib

open MvPolynomial OMA.S_mo_150708_c2

namespace P150708

theorem pd4 (i : Fin 4) : pderiv i (4 : MvPolynomial (Fin 4) ℂ) = 0 := by
  rw [show (4 : MvPolynomial (Fin 4) ℂ) = C 4 from (map_ofNat C 4).symm, pderiv_C]

theorem pd2 (i : Fin 4) : pderiv i (2 : MvPolynomial (Fin 4) ℂ) = 0 := by
  rw [show (2 : MvPolynomial (Fin 4) ℂ) = C 2 from (map_ofNat C 2).symm, pderiv_C]

theorem hess (m n x y z w : ℂ) : eval ![x, y, z, w] (hessian m n) = 144 ^ 2 * (P m x y * P n z w) := by
  simp [hessian, F, P, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Pi.single_apply, pderiv_X, pd4, pd2,
    Fin.succAbove]
  ring

theorem sq_iff (m : ℂ) : (∃ a b c : ℂ, ∀ x y : ℂ, P m x y = (a * x ^ 2 + b * x * y + c * y ^ 2) ^ 2) ↔
    m = 0 ∨ m = 1 ∨ m = -1 ∨ m = 1 / 3 ∨ m = -1 / 3 := by
  constructor
  · rintro ⟨a, b, c, h⟩
    have e1 := h 1 0
    have e2 := h 0 1
    have e3 := h 1 1
    have e4 := h 1 (-1)
    have e5 := h 1 2
    have e6 := h 1 (-2)
    simp only [P] at e1 e2 e3 e4 e5 e6
    have hb1 : b * (a + c) = 0 := by linear_combination (e4 - e3) / 4
    have hb2 : b * (a + 4 * c) = 0 := by linear_combination (e6 - e5) / 8
    have hbc : b * c = 0 := by linear_combination (hb2 - hb1) / 3
    have hab : b * a = 0 := by linear_combination hb1 - hbc
    have hk : 1 - 3 * m ^ 2 = b ^ 2 + 2 * a * c := by linear_combination e3 - e1 - e2 + 2 * hb1
    by_cases hb : b = 0
    · subst hb
      have h2 : (1 - 3 * m ^ 2) ^ 2 = 4 * m ^ 2 := by
        rw [hk]; linear_combination (-4 * c ^ 2) * e1 + (-4 * m) * e2
      have h3 : (1 - m) * (1 + m) * (1 - 3 * m) * (1 + 3 * m) = 0 := by linear_combination h2
      rcases mul_eq_zero.1 h3 with h4 | h4
      · rcases mul_eq_zero.1 h4 with h5 | h5
        · rcases mul_eq_zero.1 h5 with h6 | h6
          · right; left; linear_combination -h6
          · right; right; left; linear_combination h6
        · right; right; right; left; linear_combination -h5 / 3
      · right; right; right; right; linear_combination h4 / 3
    · have ha : a = 0 := by simpa [hb] using hab
      left
      rw [ha] at e1
      linear_combination e1
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, 1, 0, fun x y => by simp only [P]; ring⟩
    · exact ⟨1, 0, -1, fun x y => by simp only [P]; ring⟩
    · exact ⟨Complex.I, 0, Complex.I, fun x y => by
        simp only [P]; ring_nf; rw [Complex.I_sq]; ring⟩
    · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (1 / 3 : ℂ) (by norm_num : 0 < 2)
      exact ⟨s, 0, s, fun x y => by
        simp only [P]; ring_nf; rw [hs]; ring⟩
    · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-1 / 3 : ℂ) (by norm_num : 0 < 2)
      exact ⟨s, 0, -s, fun x y => by
        simp only [P]; ring_nf; rw [hs]; ring⟩

end P150708

theorem OMA.solution : type_of% @OMA.S_mo_150708_c2.main := by
  refine ⟨P150708.hess, P150708.sq_iff, fun x y => ⟨?_, ?_, ?_, ?_⟩⟩
  · simp only [f]; ring
  · simp only [f]; ring
  · simp only [f]; ring
  · simp only [f]; ring_nf; rw [Complex.I_sq, Complex.I_pow_four]; ring
