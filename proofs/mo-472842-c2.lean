import OMAStatements.S_mo_472842_c2
import Mathlib

namespace W3_472842
open Matrix OMA.S_mo_472842_c2
open scoped Kronecker

theorem prod_closed (a b s t : ℕ) (hA : TraceValue a s) (hB : TraceValue b t) :
    TraceValue (a * b) (s * t) := by
  obtain ⟨ι, _, _, hι, A, ⟨hA1, hA2, hA3⟩, hAt⟩ := hA
  obtain ⟨κ, _, _, hκ, B, ⟨hB1, hB2, hB3⟩, hBt⟩ := hB
  refine ⟨ι × κ, inferInstance, inferInstance, by rw [Fintype.card_prod, hι, hκ], A ⊗ₖ B,
    ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨i, k⟩ ⟨j, l⟩
    rw [kronecker_apply]
    rcases hA1 i j with h | h <;> rcases hB1 k l with h' | h' <;> simp [h, h']
  · rw [← kroneckerMap_transpose, ← mul_kronecker_mul, hA2, hB2,
      smul_kronecker, kronecker_smul, one_kronecker_one, smul_smul]
    push_cast; ring_nf
  · rw [← kroneckerMap_transpose, hA3, hB3]
  · rw [trace_kronecker, abs_mul, hAt, hBt]; push_cast; rfl

def H1 : Matrix (Fin 1) (Fin 1) ℤ := !![1]
def H2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]
def H4 : Matrix (Fin 4) (Fin 4) ℤ := !![1, -1, -1, -1; -1, 1, -1, -1; -1, -1, 1, -1; -1, -1, -1, 1]

theorem tv1 : TraceValue 1 1 := by
  refine ⟨Fin 1, inferInstance, inferInstance, rfl, H1, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [H1]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [H1, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · simp [H1, Matrix.trace, Fin.sum_univ_succ]

theorem tv2 : TraceValue 2 0 := by
  refine ⟨Fin 2, inferInstance, inferInstance, rfl, H2, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [H2]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [H2, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · simp [H2, Matrix.trace, Fin.sum_univ_succ]

theorem tv4 : TraceValue 4 4 := by
  refine ⟨Fin 4, inferInstance, inferInstance, rfl, H4, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [H4]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [H4, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · simp [H4, Matrix.trace, Fin.sum_univ_succ]

end W3_472842

open W3_472842 in
theorem OMA.solution : type_of% @OMA.S_mo_472842_c2.main := by
  refine ⟨prod_closed, ⟨tv1, tv2, tv4, by simpa using prod_closed 2 2 0 0 tv2 tv2⟩, ?_, ?_⟩
  · intro m
    induction m with
    | zero => simpa using tv1
    | succ m ih => simpa [pow_succ] using prod_closed _ _ _ _ ih tv4
  · intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm'
      · simpa using tv2
      · simpa [pow_succ] using prod_closed _ _ _ _ (ih hm') tv2
