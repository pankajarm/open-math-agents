import OMAStatements.S_mo_383938_c2
import Mathlib

namespace W2Jones383938

open OMA.S_mo_383938_c2 Real

theorem integral (n : ℕ) : IsIntegral ℤ (jonesIndex n) := by
  have h := Real.isIntegral_two_mul_cos_rat_mul_pi ((1 : ℚ) / n)
  have e : jonesIndex n = (2 * cos (((1 : ℚ) / n : ℚ) * π)) ^ 2 := by
    unfold jonesIndex
    push_cast
    rw [one_div_mul_eq_div]; ring
  rw [e]; exact h.pow 2

theorem double (n : ℕ) : cos (2 * π / n) = jonesIndex n / 2 - 1 := by
  unfold jonesIndex
  have : 2 * π / n = 2 * (π / n) := by ring
  rw [this, cos_two_mul]; ring

theorem rat_imp (n : ℕ) (hn : 3 ≤ n) (h : ∃ q : ℚ, jonesIndex n = q) : n = 3 ∨ n = 4 ∨ n = 6 := by
  obtain ⟨q, hq⟩ := h
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  set θ := 2 * π / n with hθ
  have hθpos : 0 < θ := by positivity
  have hθle : θ ≤ 2 * π / 3 := by
    rw [hθ]; exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hnr
  have hθπ : θ ≤ π := by linarith [pi_pos]
  have hmem : θ ∈ Set.Icc 0 π := ⟨hθpos.le, hθπ⟩
  have hN := niven (θ := θ) ⟨2 / n, by rw [hθ]; push_cast; ring⟩
    ⟨q / 2 - 1, by rw [hθ, double, hq]; push_cast; ring⟩
  have hlt1 : cos θ < 1 := by
    rw [← cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi le_rfl hθπ hθpos
  have hge : cos (2 * π / 3) ≤ cos θ :=
    cos_le_cos_of_nonneg_of_le_pi hθpos.le (by linarith [pi_pos]) hθle
  have c23 : cos (2 * π / 3) = -1 / 2 := by
    have : 2 * π / 3 = π - π / 3 := by ring
    rw [this, cos_pi_sub, cos_pi_div_three]; ring
  rw [c23] at hge
  have key : ∀ m : ℝ, 0 < m → θ = π / m → (n : ℝ) = 2 * m := by
    intro m hm h
    rw [hθ] at h
    field_simp at h
    nlinarith [pi_pos]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hN
  rcases hN with h | h | h | h | h
  · linarith
  · left
    have hm : θ = 2 * π / 3 := by
      apply injOn_cos hmem ⟨by positivity, by linarith [pi_pos]⟩
      rw [h, c23]
    have : θ = π / (3 / 2) := by rw [hm]; ring
    have := key (3 / 2) (by norm_num) this
    exact_mod_cast (by linarith : (n : ℝ) = 3)
  · right; left
    have hm : θ = π / 2 := by
      apply injOn_cos hmem ⟨by positivity, by linarith [pi_pos]⟩
      rw [h, cos_pi_div_two]
    have := key 2 (by norm_num) hm
    exact_mod_cast (by linarith : (n : ℝ) = 4)
  · right; right
    have hm : θ = π / 3 := by
      apply injOn_cos hmem ⟨by positivity, by linarith [pi_pos]⟩
      rw [h, cos_pi_div_three]
    have := key 3 (by norm_num) hm
    exact_mod_cast (by linarith : (n : ℝ) = 6)
  · linarith

theorem val5 : jonesIndex 5 = (3 + √5) / 2 := by
  unfold jonesIndex
  push_cast
  rw [cos_pi_div_five]
  have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h5]

end W2Jones383938

open W2Jones383938 Real in
theorem OMA.solution : type_of% @OMA.S_mo_383938_c2.main := by
  refine ⟨integral, ?_, val5, ?_⟩
  · intro n hn
    refine ⟨rat_imp n hn, ?_⟩
    rintro (rfl | rfl | rfl)
    · refine ⟨1, ?_⟩
      unfold OMA.S_mo_383938_c2.jonesIndex
      push_cast
      rw [cos_pi_div_three]; norm_num
    · refine ⟨2, ?_⟩
      unfold OMA.S_mo_383938_c2.jonesIndex
      push_cast
      rw [cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    · refine ⟨3, ?_⟩
      unfold OMA.S_mo_383938_c2.jonesIndex
      push_cast
      rw [cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · intro k
    rw [val5]
    have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination (-(k : ℝ)) * h5
