import OMAStatements.S_arxiv_2102_13422_c2
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2102_13422_c2

namespace KirchhoffScale

private theorem root (d : ℝ) (hd : 0 < d) : ∃ r : ℝ, 0 ≤ r ∧ r^2 = d := by
  let S := {x : ℝ | 0 ≤ x ∧ x^2 ≤ d}
  have zero : (0:ℝ) ∈ S := ⟨le_rfl, by simpa using hd.le⟩
  have bd : BddAbove S := by
    refine ⟨d+1, ?_⟩
    intro x hx
    nlinarith [hx.2, sq_nonneg (x-1)]
  let r := sSup S
  have hr : 0 ≤ r := le_csSup bd zero
  refine ⟨r,hr,le_antisymm ?_ ?_⟩
  · by_contra! bad
    have rp : 0 < r := lt_of_le_of_ne hr (by intro h; nlinarith)
    let δ := (r^2-d)/(2*r)
    have dp : 0 < δ := div_pos (sub_pos.mpr bad) (by linarith)
    have upper : r ≤ r-δ := by
      apply csSup_le ⟨0,zero⟩
      intro x hx
      rw [le_sub_comm]
      apply (div_le_iff₀ (show 0 < 2*r by linarith)).mpr
      nlinarith [hx.2, sq_nonneg (x-r)]
    linarith
  · by_contra! bad
    have pos : 0 < 2*r+1 := by linarith
    let δ := min 1 ((d-r^2)/(2*r+1))
    have dp : 0 < δ := lt_min zero_lt_one (div_pos (sub_pos.mpr bad) pos)
    have low : δ*(2*r+1) ≤ d-r^2 :=
      (le_div_iff₀ pos).mp (min_le_right _ _)
    have mem : r+δ ∈ S := by
      refine ⟨by linarith, ?_⟩
      have sm : δ ≤ 1 := min_le_left _ _
      nlinarith
    have up : r+δ ≤ r := le_csSup bd mem
    linarith

end KirchhoffScale

open KirchhoffScale

set_option maxHeartbeats 1100000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2102_13422_c2.main := by
  intro W L f a b V E M P ha hb _ he nz sem pois
  obtain ⟨r,hr,rs⟩ := root ((b*E)^2+4*a) (by nlinarith [sq_nonneg (b*E)])
  let s := (b*E+r)/2
  have hs : 0 < s := by unfold s; linarith [mul_pos hb he]
  have scale : s^2 = a+b*(s*E) := by unfold s; linear_combination rs/4
  have cost : 12*action a b V E M P s = 4*a*s*E+b*(s*E)^2 := by
    unfold action
    linear_combination -2*s*E*scale + 2*s^3*pois
  refine ⟨s,hs,?_,cost,?_⟩
  · intro t ht
    constructor
    · intro sol
      obtain ⟨y,hy⟩ := nz
      have id := sol (fun i => y i*t)
      simp only [mul_div_cancel_right₀ _ ht.ne', ← sem y] at id
      field_simp at id
      have st : t^2 = a+b*(t*E) := by
        apply mul_right_cancel₀ hy
        linear_combination id
      have pos : 0 < t+s-b*E := by
        have q : 0 < t-b*E := pos_of_mul_pos_right (by nlinarith : 0 < t*(t-b*E)) ht.le
        linarith
      apply mul_right_cancel₀ pos.ne'
      linear_combination st-scale
    · rintro rfl x
      dsimp
      rw [← sem, ← scale]
      field_simp
  · have e := mul_pos (mul_pos (mul_pos (show (0:ℝ) < 4 by linarith) ha) hs) he
    linarith [mul_nonneg hb.le (sq_nonneg (s*E))]
