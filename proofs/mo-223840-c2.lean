import OMAStatements.S_mo_223840_c2
import Mathlib

namespace W3fMo223840

open Matrix OMA.S_mo_223840_c2

theorem reg {n : ℕ} (N : Fin n → Fin n → Fin n → ℤ)
    (ha : ∀ i j l m, (∑ k, N i j k * N k l m) = ∑ k, N j l k * N i k m) (i j : Fin n) :
    M N i * M N j = ∑ k, N i j k • M N k := by
  refine Matrix.ext fun row col => ?_
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, M,
    Matrix.of_apply]
  rw [ha i j col row]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem char_iff {n : ℕ} (N : Fin n → Fin n → Fin n → ℤ) (K : Type) [Field K] (φ : Fin n → K) :
    IsChar N K φ ↔ ∀ i, ((M N i).map (Int.cast : ℤ → K))ᵀ *ᵥ φ = φ i • φ := by
  have key : ∀ i l, (((M N i).map (Int.cast : ℤ → K))ᵀ *ᵥ φ) l = ∑ k, (N i l k : K) * φ k := by
    intro i l
    simp only [mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply, M, Matrix.of_apply]
  constructor
  · intro h i
    funext l
    rw [key i l, Pi.smul_apply, smul_eq_mul, ← h i l]
  · intro h i j
    have hj := congrFun (h i) j
    rw [key i j, Pi.smul_apply, smul_eq_mul] at hj
    exact hj.symm

theorem fib_eqs {K : Type} [Field K] (φ : Fin 2 → K) (h : IsChar Nfib K φ) :
    φ 0 * φ 0 = φ 0 ∧ φ 0 * φ 1 = φ 1 ∧ φ 1 * φ 1 = φ 0 + φ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have := h 0 0; simpa [Nfib, Fin.sum_univ_two] using this
  · have := h 0 1; simpa [Nfib, Fin.sum_univ_two] using this
  · have := h 1 1; simpa [Nfib, Fin.sum_univ_two, add_comm] using this

end W3fMo223840

open W3fMo223840 OMA.S_mo_223840_c2 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_223840_c2.main := by
  refine ⟨fun n N ha hc => ⟨reg N ha, fun i j => ?_⟩, fun n N K _ φ => char_iff N K φ, ?_, ?_⟩
  · rw [reg N ha i j, reg N ha j i]
    exact Finset.sum_congr rfl fun k _ => by rw [hc i j k]
  · rintro ⟨φ, hne, h⟩
    obtain ⟨h00, h01, h11⟩ := fib_eqs φ h
    have hfac : φ 0 * (φ 0 - 1) = 0 := by nlinarith [h00]
    have h0 : φ 0 = 1 := by
      rcases mul_eq_zero.mp hfac with h | h
      · exfalso
        apply hne
        funext i
        have h1 : φ 1 = 0 := by rw [← h01, h]; ring
        fin_cases i
        · exact h
        · exact h1
      · linarith [h]
    rw [h0] at h11
    have hq : (2 * φ 1 - 1) ^ 2 = 5 := by nlinarith [h11]
    have hirr : Irrational (Real.sqrt 5) := by
      have := Nat.Prime.irrational_sqrt (show Nat.Prime 5 by norm_num)
      simpa using this
    apply hirr
    refine ⟨|2 * φ 1 - 1|, ?_⟩
    have h5 : ((2 * φ 1 - 1 : ℚ) : ℝ) ^ 2 = 5 := by exact_mod_cast congrArg (fun x : ℚ => (x : ℝ)) hq
    rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, h5]
  · refine ⟨![1, (1 + Real.sqrt 5) / 2], ?_, ?_⟩
    · intro h
      have := congrFun h 0
      norm_num at this
    · have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp only [Nfib, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons] <;> norm_num <;> nlinarith [h5, Real.sqrt_nonneg 5]
