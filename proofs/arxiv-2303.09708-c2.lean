import OMAStatements.S_arxiv_2303_09708_c2
import Mathlib

namespace W5tri
open OMA.S_arxiv_2303_09708_c2

lemma M_sq (n : ℕ) : (A n * C') * (A n * C') =
    (2 * Real.cos (Real.pi / n)) • (A n * C') - 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [A, C', lam, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring

lemma M_pow (n : ℕ) (k : ℕ) : Real.sin (Real.pi / n) • (A n * C') ^ (k + 1) =
    Real.sin ((k + 1) * (Real.pi / n)) • (A n * C') - Real.sin (k * (Real.pi / n)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  set θ := Real.pi / n
  set M := A n * C'
  induction k with
  | zero => simp
  | succ k ih =>
    have trig : Real.sin ((((k + 1 : ℕ) : ℝ) + 1) * θ) = 2 * Real.cos θ * Real.sin ((k + 1) * θ) - Real.sin (k * θ) := by
      have e1 : (((k + 1 : ℕ) : ℝ) + 1) * θ = (k + 1) * θ + θ := by push_cast; ring
      have e2 : (k : ℝ) * θ = (k + 1) * θ - θ := by ring
      rw [e1, e2, Real.sin_add, Real.sin_sub]; ring
    rw [pow_succ, ← smul_mul_assoc, ih, sub_mul, smul_mul_assoc, M_sq, smul_mul_assoc, one_mul, trig]
    push_cast
    module

lemma A_pow (n k : ℕ) : (A n) ^ k = !![1, k * lam n; 0, 1] := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end W5tri

open OMA.S_arxiv_2303_09708_c2 W5tri in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_09708_c2.main := by
  refine ⟨?_, ?_, fun n hn => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [C, C', Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, pow_succ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hθ : 0 < Real.pi / n := div_pos Real.pi_pos hn0
  have hθ' : Real.pi / n < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < n))
  have hs : 0 < Real.sin (Real.pi / n) := Real.sin_pos_of_pos_of_lt_pi hθ hθ'
  have hlam : 0 < lam n := by
    unfold lam
    have := Real.cos_nonneg_of_mem_Icc (x := Real.pi / n) ⟨by linarith, by
      rw [div_le_div_iff₀ hn0 (by norm_num)]; nlinarith [mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : 2 ≤ n) : (2 : ℝ) ≤ n) Real.pi_pos.le]⟩
    linarith
  refine ⟨?_, fun k hk hkn => ?_, fun k hk => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := M_pow (m + 1) m
    have e1 : ((m : ℝ) + 1) * (Real.pi / ((m + 1 : ℕ) : ℝ)) = Real.pi := by
      push_cast; field_simp
    have e2 : Real.sin ((m : ℝ) * (Real.pi / ((m + 1 : ℕ) : ℝ))) = Real.sin (Real.pi / ((m + 1 : ℕ) : ℝ)) := by
      rw [← Real.sin_pi_sub]; congr 1; push_cast; field_simp; ring
    rw [e1, Real.sin_pi, zero_smul, zero_sub, e2, ← smul_neg] at h
    exact smul_right_injective _ hs.ne' h
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h := M_pow n m
    have hsk : 0 < Real.sin (((m : ℝ) + 1) * (Real.pi / n)) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      rw [mul_div_assoc']; rw [div_lt_iff₀ hn0]
      have : (m : ℝ) + 1 < n := by exact_mod_cast hkn
      nlinarith [Real.pi_pos]
    constructor <;> intro he <;> rw [he] at h
    · have := congrFun (congrFun h 1) 0
      simp [A, C', lam, Matrix.mul_apply, Fin.sum_univ_two] at this
      linarith
    · have := congrFun (congrFun h 1) 0
      simp [A, C', lam, Matrix.mul_apply, Fin.sum_univ_two] at this
      linarith
  · rw [A_pow]
    have hk' : (0 : ℝ) < k * lam n := mul_pos (by exact_mod_cast hk) hlam
    constructor <;> intro he
    · have := congrFun (congrFun he 0) 1
      simp at this; rcases this with h | h
      · omega
      · linarith
    · have := congrFun (congrFun he 0) 1
      simp at this; rcases this with h | h
      · omega
      · linarith
