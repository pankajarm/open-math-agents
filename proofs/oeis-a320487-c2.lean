import OMAStatements.S_oeis_a320487_c2
import Mathlib

namespace OMA.P_oeis_a320487_c2
open OMA.S_oeis_a320487_c2

theorem s0 : step 1 = 2 := by decide
theorem s1 : step 2 = 4 := by decide
theorem s2 : step 4 = 8 := by decide
theorem s3 : step 8 = 16 := by decide
theorem s4 : step 16 = 32 := by decide
theorem s5 : step 32 = 64 := by decide
theorem s6 : step 64 = 128 := by decide
theorem s7 : step 128 = 256 := by decide
theorem s8 : step 256 = 512 := by decide
theorem s9 : step 512 = 1024 := by decide
theorem s10 : step 1024 = 2048 := by decide
theorem s11 : step 2048 = 4096 := by decide
theorem s12 : step 4096 = 8192 := by decide
theorem s13 : step 8192 = 16384 := by decide
theorem s14 : step 16384 = 32768 := by decide
theorem s15 : step 32768 = 3 := by decide
theorem s16 : step 3 = 6 := by decide
theorem s17 : step 6 = 12 := by decide
theorem s18 : step 12 = 24 := by decide
theorem s19 : step 24 = 48 := by decide
theorem s20 : step 48 = 96 := by decide
theorem s21 : step 96 = 192 := by decide
theorem s22 : step 192 = 384 := by decide
theorem s23 : step 384 = 768 := by decide
theorem s24 : step 768 = 1536 := by decide
theorem s25 : step 1536 = 3072 := by decide
theorem s26 : step 3072 = 61 := by decide
theorem s27 : step 61 = 1 := by decide

theorem back : step^[28] 1 = 1 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27]

theorem early (p : ℕ) (hp : 0 < p) (hp' : p < 28) : step^[p] 1 ≠ 1 := by
  interval_cases p <;>
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26] <;> decide

end OMA.P_oeis_a320487_c2

open OMA.S_oeis_a320487_c2 OMA.P_oeis_a320487_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a320487_c2.main := by
  refine ⟨fun n => ?_, fun p hp hp' => ⟨0, ?_⟩⟩
  · unfold a
    rw [Function.iterate_add_apply, back]
  · unfold a
    simpa using early p hp hp'
