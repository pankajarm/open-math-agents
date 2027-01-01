import OMAStatements.S_mo_452651_c2
import Mathlib

namespace W0_452651

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma sq_of_gt {r : ℝ} (h : 1 / Real.sqrt 2 < |r|) : 1 / 2 < r ^ 2 := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hs : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h0 : 0 ≤ 1 / Real.sqrt 2 := by positivity
  have := pow_lt_pow_left₀ h h0 (two_ne_zero)
  rw [hs, sq_abs] at this
  exact this

lemma gt_of_sq {r : ℝ} (h : 1 / 2 < r ^ 2) : 1 / Real.sqrt 2 < |r| := by
  have hr : 0 < |r| := by
    rcases eq_or_ne r 0 with h0 | h0
    · subst h0; norm_num at h
    · exact abs_pos.mpr h0
  rw [one_div, ← Real.sqrt_inv, Real.sqrt_lt' hr, sq_abs]
  linarith

lemma inner_self_one {x : E} (hx : ‖x‖ = 1) : inner ℝ x x = 1 := by
  rw [real_inner_self_eq_norm_sq, hx]; norm_num

lemma bessel2 {x y a : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ha : ‖a‖ = 1) (hxy : inner ℝ x y = 0) :
    (inner ℝ x a) ^ 2 + (inner ℝ y a) ^ 2 ≤ 1 := by
  set p := inner ℝ x a
  set q := inner ℝ y a
  have h0 := real_inner_self_nonneg (x := a - p • x - q • y)
  have hyx : inner ℝ y x = 0 := by rw [real_inner_comm]; exact hxy
  have hxx := inner_self_one hx
  have hyy := inner_self_one hy
  have haa := inner_self_one ha
  have hax : inner ℝ a x = p := real_inner_comm _ _
  have hay : inner ℝ a y = q := real_inner_comm _ _
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    hxx, hyy, haa, hax, hay, hxy, hyx] at h0
  nlinarith

lemma orth_not_both {x y a : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ha : ‖a‖ = 1)
    (hxy : inner ℝ x y = 0) :
    ¬ (1 / Real.sqrt 2 < |inner ℝ x a| ∧ 1 / Real.sqrt 2 < |inner ℝ y a|) := by
  rintro ⟨h1, h2⟩
  have := bessel2 hx hy ha hxy
  have := sq_of_gt h1
  have := sq_of_gt h2
  linarith

/-- One double cap covers two unit vectors with nonzero inner product. -/
lemma pair_cap {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ht : inner ℝ x y ≠ 0) :
    ∃ b : E, ‖b‖ = 1 ∧ 1 / Real.sqrt 2 < |inner ℝ x b| ∧ 1 / Real.sqrt 2 < |inner ℝ y b| := by
  set t := inner ℝ x y with htdef
  obtain ⟨s, hs2, hst⟩ : ∃ s : ℝ, s * s = 1 ∧ s * t = |t| := by
    rcases le_or_gt 0 t with h | h
    · exact ⟨1, by norm_num, by rw [abs_of_nonneg h]; ring⟩
    · exact ⟨-1, by norm_num, by rw [abs_of_neg h]; ring⟩
  have htpos : 0 < |t| := abs_pos.mpr ht
  set u := x + s • y with hu
  have hxx := inner_self_one hx
  have hyy := inner_self_one hy
  have hyx : inner ℝ y x = t := real_inner_comm _ _
  have hxu : inner ℝ x u = 1 + |t| := by
    rw [hu, inner_add_right, real_inner_smul_right, hxx, ← htdef, hst]
  have hyu : inner ℝ y u = s * (1 + |t|) := by
    rw [hu, inner_add_right, real_inner_smul_right, hyy, hyx, mul_add, mul_one]
    rw [← hst, ← mul_assoc, hs2, one_mul]; ring
  have huu : inner ℝ u u = 2 * (1 + |t|) := by
    rw [hu, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hxx, hyy, hyx, ← htdef]
    have : s * (s * 1) = 1 := by rw [mul_one, hs2]
    rw [this]; linarith [hst]
  have hnu2 : ‖u‖ ^ 2 = 2 * (1 + |t|) := by rw [← real_inner_self_eq_norm_sq, huu]
  have hnu : 0 < ‖u‖ := by
    rcases (norm_nonneg u).eq_or_lt with h | h
    · rw [← h] at hnu2; linarith
    · exact h
  refine ⟨‖u‖⁻¹ • u, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnu.ne']
  · apply gt_of_sq
    rw [real_inner_smul_right, hxu, mul_pow, inv_pow, hnu2]
    field_simp
    nlinarith
  · apply gt_of_sq
    rw [real_inner_smul_right, hyu, mul_pow, inv_pow, hnu2, mul_pow, show s ^ 2 = 1 by
      rw [sq, hs2]]
    field_simp
    nlinarith

end W0_452651

open W0_452651 in
theorem OMA.solution : type_of% @OMA.S_mo_452651_c2.main := by
  refine ⟨fun d x y a hx hy ha hxy => orth_not_both hx hy ha hxy, ?_⟩
  intro d x hx
  -- some pair is not orthogonal
  obtain ⟨i, j, hij, ht⟩ : ∃ i j : Fin (d + 2), i ≠ j ∧ inner ℝ (x i) (x j) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hz : ∀ i, x i ≠ 0 := fun i h => by
      have := hx i; rw [h, norm_zero] at this; norm_num at this
    have hli := linearIndependent_of_ne_zero_of_inner_eq_zero hz hcon
    have := hli.fintype_card_le_finrank
    simp at this
  obtain ⟨b, hb, hbi, hbj⟩ := pair_cap (hx i) (hx j) ht
  have hself : ∀ k, 1 / Real.sqrt 2 < |inner ℝ (x k) (x k)| := by
    intro k
    rw [inner_self_one (hx k)]
    apply gt_of_sq; norm_num
  classical
  let a' : Fin (d + 2) → EuclideanSpace ℝ (Fin (d + 1)) := fun k => if k = i then b else x k
  refine ⟨fun z => a' (j.succAbove z), ?_, ?_⟩
  · intro z
    simp only [a']
    split_ifs
    · exact hb
    · exact hx _
  · intro k
    by_cases hkj : k = j
    · subst hkj
      obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hij
      refine ⟨z, ?_⟩
      simp only [a', hz, if_pos rfl]
      exact hbj
    · obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hkj
      refine ⟨z, ?_⟩
      simp only [a', hz]
      split_ifs with hki
      · subst hki; exact hbi
      · exact hself k
