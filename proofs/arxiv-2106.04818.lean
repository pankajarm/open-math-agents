import OMAStatements.S_arxiv_2106_04818
import Mathlib

namespace OMA.W276b
open OMA.S_arxiv_2106_04818

lemma xm_eq {F : Type} [Field F] (ζ : F) : xm ζ = Matrix.diagonal ![ζ, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [xm]

lemma M_sq {F : Type} [Field F] (ζ : F) :
    (xm ζ * zm) ^ 2 = Matrix.diagonal (fun _ => ζ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [xm, zm, sq, Matrix.mul_apply, Fin.sum_univ_two]

lemma M_pow_even {F : Type} [Field F] (ζ : F) (k : ℕ) :
    (xm ζ * zm) ^ (2 * k) = Matrix.diagonal (fun _ => ζ ^ k) := by
  rw [pow_mul, M_sq, Matrix.diagonal_pow]; rfl

end OMA.W276b

open OMA.S_arxiv_2106_04818 OMA.W276b in
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_04818.main := by
  intro F _ _ n ζ hq hd hnd ho
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hn : 2 ≤ n := by
    by_contra h
    apply hnd
    have h4 : 4 ∣ Fintype.card F - 1 := by omega
    exact (Nat.pow_dvd_pow 2 (by omega : n + 1 ≤ 2)).trans h4
  have hz1 : ζ ^ (2 ^ n) = 1 := by rw [← ho]; exact pow_orderOf_eq_one ζ
  have hn' : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hy : ζ ^ (2 ^ (n - 1)) = -1 := by
    have hsq : ζ ^ (2 ^ (n - 1)) * ζ ^ (2 ^ (n - 1)) = 1 := by
      rw [← pow_add, ← two_mul, ← hn', hz1]
    have hne : ζ ^ (2 ^ (n - 1)) ≠ 1 := by
      intro h
      have := orderOf_dvd_of_pow_eq_one h
      rw [ho] at this
      have := Nat.le_of_dvd (by positivity) this
      have : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    rcases mul_self_eq_one_iff.mp hsq with h | h
    · exact absurd h hne
    · exact h
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have : (-1 : F) = 1 := by
      have : (1 : F) + 1 = 0 := by rw [← h]; norm_num
      linear_combination -this
    have hne : ζ ^ (2 ^ (n - 1)) ≠ 1 := by
      intro h'
      have := orderOf_dvd_of_pow_eq_one h'
      rw [ho] at this
      have := Nat.le_of_dvd (by positivity) this
      have : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    exact hne (hy.trans this)
  have hMn : (xm ζ * zm) ^ (2 ^ n) = -1 := by
    rw [hn', M_pow_even, hy]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [xm, ym, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · refine ⟨⟨!![1, -1; 1, 1], !![2⁻¹, 2⁻¹; -2⁻¹, 2⁻¹], ?_, ?_⟩, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
    · show !![1, -1; 1, 1] * zm * !![2⁻¹, 2⁻¹; -2⁻¹, 2⁻¹] = xm ζ ^ (2 ^ (n - 1))
      rw [xm_eq, Matrix.diagonal_pow]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [zm, Matrix.mul_apply, Fin.sum_univ_two, hy] <;> field_simp <;> ring
  · apply orderOf_eq_prime_pow
    · rw [hMn]; intro h
      have := congrFun (congrFun h 0) 0
      simp at this
      exact h2 (by linear_combination -this)
    · rw [pow_succ, pow_mul, hMn]; simp
  · rw [pow_succ, hMn]; simp
  · refine ⟨⟨!![1, 0; 0, -1], !![1, 0; 0, -1], ?_, ?_⟩, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · show !![1, 0; 0, -1] * (xm ζ * zm) * !![1, 0; 0, -1] = -(xm ζ * zm)
      ext i j; fin_cases i <;> fin_cases j <;> simp [xm, zm, Matrix.mul_apply, Fin.sum_univ_two]
