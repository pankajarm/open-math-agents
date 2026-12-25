import OMAStatements.S_mo_137257

namespace OMA.S_mo_137257.Sol1
open Real OMA.S_mo_137257

theorem d1 (r : ℝ) : deriv h1 r = -(sin (2 * π * r)) * (2 * π) := by
  have := ((hasDerivAt_id r).const_mul (2*π)).cos
  simp only [id, mul_one] at this
  exact this.deriv

theorem d2 (r : ℝ) : deriv h2 r = sin (2 * π * r) + r * (cos (2 * π * r) * (2 * π)) := by
  have := (hasDerivAt_id r).mul ((((hasDerivAt_id r).const_mul (2*π))).sin)
  simp only [id, mul_one, one_mul] at this
  exact this.deriv

theorem p1 (r : ℝ) : W r = sin (2 * π * r) * cos (2 * π * r) + 2 * π * r := by
  unfold W
  rw [d1, d2]
  unfold h1 h2
  have := sin_sq_add_cos_sq (2 * π * r)
  linear_combination (2 * π * r) * this

theorem p2 (r : ℝ) (hr : 0 < r) : 0 < W r := by
  rw [p1]
  have e : sin (2 * π * r) * cos (2 * π * r) = sin (2 * (2 * π * r)) / 2 := by
    rw [sin_two_mul]; ring
  rw [e]
  set y := 2 * (2 * π * r) with hy
  have hy0 : 0 < y := by positivity
  have : -y < sin y := by
    rcases le_or_gt y 1 with h | h
    · have : 0 < sin y := sin_pos_of_pos_of_lt_pi hy0 (by linarith [pi_gt_three])
      linarith
    · linarith [neg_one_le_sin y]
  have : 2 * π * r = y / 2 := by rw [hy]; ring
  rw [this]
  linarith

theorem p3 : Filter.Tendsto (fun r => W r / r) (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * π)) := by
  have hW : W = fun r => sin (2 * π * r) * cos (2 * π * r) + 2 * π * r := funext p1
  have hd : HasDerivAt W (4 * π) 0 := by
    rw [hW]
    have a := ((hasDerivAt_id (0:ℝ)).const_mul (2*π)).sin
    have b := ((hasDerivAt_id (0:ℝ)).const_mul (2*π)).cos
    refine ((a.mul b).add ((hasDerivAt_id (0:ℝ)).const_mul (2*π))).congr_deriv ?_
    simp; ring
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have hd' := hd.mono_left (nhdsWithin_mono _ (fun x (hx : x ∈ Set.Ioi (0:ℝ)) => ne_of_gt hx))
  refine hd'.congr' ?_
  filter_upwards with r
  rw [slope_def_field]
  have : W 0 = 0 := by rw [p1]; simp
  rw [this]; simp

theorem p4 (s : ℝ) : form s 0 = (0, 0, (1 - s) + s) ∧ form s 1 = (0, 0, (1 - s) + s) := by
  unfold form h1 h2
  simp

theorem p5 (s r : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    form s r ≠ (0, 0, 0) := by
  unfold form h1 h2
  intro h
  simp only [Prod.mk.injEq] at h
  obtain ⟨ha, hb, hc⟩ := h
  rcases eq_or_lt_of_le hs1 with h1 | h1
  · subst h1; linarith
  rcases eq_or_lt_of_le hs0 with h0 | h0
  · subst h0
    simp at hb hc
    rcases hb with hb | hb
    · subst hb; simp at hc
    · have := sin_sq_add_cos_sq (2 * π * r)
      rw [hb, hc] at this; norm_num at this
  · have hsin : sin (π * r) = 0 := by
      have : s * (1 - s) ≠ 0 := by
        apply mul_ne_zero <;> [exact ne_of_gt h0; linarith]
      rcases mul_eq_zero.mp ha with h | h
      · exact absurd h this
      · exact h
    have key : r = 0 ∨ r = 1 := by
      rcases eq_or_lt_of_le hr0 with h | h
      · left; exact h.symm
      rcases eq_or_lt_of_le hr1 with h' | h'
      · right; exact h'
      exfalso
      have : 0 < sin (π * r) := sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
      linarith
    rcases key with h | h <;> subst h <;> simp at hc
end OMA.S_mo_137257.Sol1

open OMA.S_mo_137257.Sol1 in
theorem OMA.solution : type_of% @OMA.S_mo_137257.main :=
  ⟨p1, p2, p3, p4, p5⟩
