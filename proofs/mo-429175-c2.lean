import OMAStatements.S_mo_429175_c2
import Mathlib

namespace MO429175D

open OMA.S_mo_429175_c2

lemma qf_comb (u v : ℤ) (A B : Matrix (Fin 3) (Fin 3) ℤ) (x : Fin 3 → ℚ) :
    qf (u • A - v • B) x = u * qf A x - v * qf B x := by
  simp only [qf, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul,
    Fin.sum_univ_three]
  ring

def e0 : Fin 3 → ℚ := Pi.single 0 1

lemma e0_ne : e0 ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [e0] at this

lemma qf_e0 (M : Matrix (Fin 3) (Fin 3) ℤ) : qf M e0 = M 0 0 := by
  simp [qf, e0, Pi.single_apply]

lemma qf_one (x : Fin 3 → ℚ) : qf 1 x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  simp [qf, Fin.sum_univ_three, Matrix.one_apply]
  ring

lemma sq_pos (x : Fin 3 → ℚ) (hx : x ≠ 0) : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  by_contra h
  apply hx
  have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

end MO429175D

open OMA.S_mo_429175_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_429175_c2.main := by
  refine ⟨fun A B => ?_, fun A B hA hB u v huv hiso => ?_, fun u v => ?_⟩
  · by_cases h : A 0 0 = 0 ∧ B 0 0 = 0
    · refine ⟨1, 0, Or.inl one_ne_zero, le_max_right _ _, by simp, MO429175D.e0,
        MO429175D.e0_ne, ?_⟩
      rw [MO429175D.qf_comb, MO429175D.qf_e0, MO429175D.qf_e0, h.1]
      simp
    · refine ⟨B 0 0, A 0 0, ?_, le_max_left _ _, le_rfl, MO429175D.e0, MO429175D.e0_ne, ?_⟩
      · by_contra h'
        push Not at h'
        exact h ⟨h'.2, h'.1⟩
      · rw [MO429175D.qf_comb, MO429175D.qf_e0, MO429175D.qf_e0]
        ring
  · obtain ⟨x, hx, hq⟩ := hiso
    rw [MO429175D.qf_comb] at hq
    have ha := hA x hx
    have hb := hB x hx
    have hu : u ≠ 0 := by
      rintro rfl
      rcases huv with h | h
      · exact h rfl
      · simp at hq
        rcases hq with h1 | h1
        · exact h h1
        · linarith
    have key : ((u : ℚ) * v) * qf A x = (v : ℚ) ^ 2 * qf B x := by
      have : (u : ℚ) * qf A x = v * qf B x := by linarith
      calc ((u : ℚ) * v) * qf A x = v * ((u : ℚ) * qf A x) := by ring
        _ = v * (v * qf B x) := by rw [this]
        _ = (v : ℚ) ^ 2 * qf B x := by ring
    have hv : v ≠ 0 := by
      rintro rfl
      simp at hq
      rcases hq with h1 | h1
      · exact hu (by exact_mod_cast h1)
      · linarith
    have hv2 : (0 : ℚ) < (v : ℚ) ^ 2 := by
      have : (v : ℚ) ≠ 0 := by exact_mod_cast hv
      positivity
    have : (0 : ℚ) < (u : ℚ) * v := by
      by_contra hneg
      push Not at hneg
      have : ((u : ℚ) * v) * qf A x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg ha.le
      nlinarith [mul_pos hv2 hb]
    exact_mod_cast this
  · constructor
    · rintro ⟨x, hx, hq⟩
      rw [MO429175D.qf_comb, MO429175D.qf_one] at hq
      have hs := MO429175D.sq_pos x hx
      have : ((u : ℚ) - v) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact_mod_cast sub_eq_zero.1 h
      · linarith
    · rintro rfl
      refine ⟨MO429175D.e0, MO429175D.e0_ne, ?_⟩
      rw [MO429175D.qf_comb]
      ring
