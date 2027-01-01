import OMAStatements.S_mo_220359_c2
import Mathlib

namespace GLPlus
open Complex OMA.S_mo_220359_c2

private lemma det_mul (u τ : ℂ) : det u (u * τ) = (u.re ^ 2 + u.im ^ 2) * τ.im := by
  simp only [det, mul_re, mul_im]; ring

end GLPlus

open Complex GLPlus OMA.S_mo_220359_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_220359_c2.main := by
  refine ⟨fun z τ hτ => ?_, fun u v h => ?_, fun z τ z' τ' => ?_⟩
  · rw [det_mul]
    have hne : exp z ≠ 0 := exp_ne_zero z
    have : 0 < (exp z).re ^ 2 + (exp z).im ^ 2 := by
      by_contra hc
      apply hne
      apply Complex.ext <;> simp <;> nlinarith [sq_nonneg (exp z).re, sq_nonneg (exp z).im]
    positivity
  · have hu : u ≠ 0 := by
      rintro rfl; simp [det] at h
    refine ⟨log u, v / u, ?_, exp_log hu, by rw [exp_log hu]; field_simp⟩
    have e := det_mul u (v / u)
    rw [mul_div_cancel₀ _ hu] at e
    have hpos : 0 < u.re ^ 2 + u.im ^ 2 := by
      by_contra hc
      apply hu
      apply Complex.ext <;> simp <;> nlinarith [sq_nonneg u.re, sq_nonneg u.im]
    rw [e] at h
    exact pos_of_mul_pos_right h hpos.le
  · constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · rw [h1] at h2; exact mul_left_cancel₀ (exp_ne_zero z') h2
      · obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1.symm
        exact ⟨n, hn⟩
    · rintro ⟨rfl, n, rfl⟩
      have : exp z = exp (z + n * (2 * Real.pi * I)) :=
        Complex.exp_eq_exp_iff_exists_int.2 ⟨-n, by push_cast; ring⟩
      exact ⟨this, by rw [this]⟩
