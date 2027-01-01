import OMAStatements.S_arxiv_2202_13259_c2
import Mathlib

namespace WF03c

open scoped Matrix
open Complex

noncomputable def s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

lemma s_sq : s * s = 1 / 2 := by
  unfold s
  rw [← ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast; ring

lemma star_s : (starRingEnd ℂ) s = s := by
  unfold s; exact conj_ofReal _

lemma s_sq2 : s ^ 2 = 1 / 2 := by rw [sq, s_sq]

noncomputable def H : Matrix (Fin 2) (Fin 2) ℂ := !![s, s; s, -s]
noncomputable def C : Matrix (Fin 2) (Fin 2) ℂ := !![s, s; s * I, -(s * I)]

noncomputable def U : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![1, H, C]

lemma H_unit : H ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H, Matrix.mul_apply, Fin.sum_univ_two, star_s] <;> ring_nf <;>
    simp [s_sq2, I_sq] <;> ring_nf

lemma C_unit : C ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [C, Matrix.mul_apply, Fin.sum_univ_two, star_s] <;> ring_nf <;>
    simp [s_sq2, I_sq] <;> ring_nf

end WF03c

namespace WF03c
open scoped Matrix
open Complex

lemma norm_eq (z : ℂ) (h : normSq z = 1 / 2) : ‖z‖ = 1 / Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg z), Complex.sq_norm, h, Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 2),
    Real.sqrt_one]

lemma r_sq : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma s_re : s.re = (Real.sqrt 2)⁻¹ := by unfold s; exact ofReal_re _
lemma s_im : s.im = 0 := by unfold s; exact ofReal_im _

end WF03c

open WF03c in
theorem OMA.solution : type_of% @OMA.S_arxiv_2202_13259_c2.main := by
  refine ⟨U, ?_, ?_⟩
  · intro i
    fin_cases i
    · simp [U]
    · exact H_unit
    · exact C_unit
  · intro i j hij a b
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    apply norm_eq
    have r4 : (Real.sqrt 2)⁻¹ ^ 4 = 1 / 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, r_sq]; norm_num
    fin_cases i <;> fin_cases j <;> simp at hij <;> fin_cases a <;> fin_cases b <;>
      simp [U, H, C, Matrix.mul_apply, Fin.sum_univ_two, star_s, Matrix.conjTranspose_apply,
        Complex.normSq_apply, s_re, s_im] <;> ring_nf <;> simp [r4] <;> norm_num
