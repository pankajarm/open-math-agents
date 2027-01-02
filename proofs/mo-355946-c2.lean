import OMAStatements.S_mo_355946_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_mo_355946_c2

private theorem reverseWeight (u d : Pt) : wt u (-d) = 1 - wt u d := by
  have e : dot u (-d) = -dot u d := by simp [dot]; ring
  have f : dot (-d) (-d) = dot d d := by simp [dot]
  unfold wt
  rw [e, f, neg_div]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_355946_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b u hu
    let d := b-a
    have hp : 0 < 1+dot d d := by
      unfold dot
      nlinarith [sq_nonneg d.1, sq_nonneg d.2]
    refine ⟨hp, ?_, ?_, ?_⟩
    · have lo : -(1:ℝ)/2 ≤ dot u d / (1+dot d d) := by
        apply (le_div_iff₀ hp).mpr
        unfold dot at *
        nlinarith [sq_nonneg (u.1+d.1), sq_nonneg (u.2+d.2)]
      change 0 ≤ 1/2 + dot u d / (1+dot d d)
      linarith
    · have hi : dot u d / (1+dot d d) ≤ (1:ℝ)/2 := by
        apply (div_le_iff₀ hp).mpr
        unfold dot at *
        nlinarith [sq_nonneg (u.1-d.1), sq_nonneg (u.2-d.2)]
      change 1/2 + dot u d / (1+dot d d) ≤ 1
      linarith
    · unfold curve
      rw [show a-b = -(b-a) by rw [neg_sub], reverseWeight]
      apply Prod.ext <;> simp <;> ring
  · intro a b h
    have w : wt (b-a) (b-a) = 1 := by unfold wt; rw [h]; norm_num
    have hm : dot (a-b) (b-a) = -1 := by
      rw [← h]
      simp [dot]
      ring
    have z : wt (a-b) (b-a) = 0 := by unfold wt; rw [hm, h]; norm_num
    simp [curve, w, z]
  · intro T Q onto orth affine a b y
    have move : T b - T a = Q (b-a) := by
      have h := affine a (b-a) 1
      simp at h
      rw [h, add_sub_cancel_left]
    have transport (u : Pt) : T (curve a b u) = curve (T a) (T b) (Q u) := by
      unfold curve wt
      rw [affine, move, orth, orth]
    constructor
    · rintro ⟨u,hu,he⟩
      exact ⟨Q u, (orth u u).trans hu, (transport u).symm.trans he⟩
    · rintro ⟨v,hv,he⟩
      obtain ⟨u,rfl⟩ := onto.2 v
      exact ⟨u, (orth u u).symm.trans hv, (transport u).trans he⟩
