import OMAStatements.S_mo_31315_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.Basic

open OMA.S_mo_31315_c2

theorem OMA.solution : type_of% @OMA.S_mo_31315_c2.main := by
  intro R field ord strict root S a b c circle ha hb hc hab hbc hca
  have he : distSq a b + distSq b c + distSq c a +
      (a.1+b.1+c.1)^2 + (a.2+b.2+c.2)^2 = 3*(rad a+rad b+rad c) := by
    unfold distSq rad
    ring
  have hp : ∃ p, S p ∧ 1 ≤ 3*rad p := by
    by_cases h1 : 1 ≤ 3*rad a
    · exact ⟨a,ha,h1⟩
    by_cases h2 : 1 ≤ 3*rad b
    · exact ⟨b,hb,h2⟩
    refine ⟨c,hc,?_⟩
    linarith [sq_nonneg (a.1+b.1+c.1),sq_nonneg (a.2+b.2+c.2)]
  obtain ⟨p,sp,hp⟩ := hp
  obtain ⟨r,hr,hr2⟩ := root (rad p) (by linarith)
  have hr0 : 2*r ≠ 0 := by
    intro hz
    have hz' : r = 0 := by linarith
    rw [hz'] at hr2
    linarith
  let u := (2*r)⁻¹
  have hu : u*(2*r) = 1 := inv_mul_cancel₀ hr0
  let q : R × R := (-u*p.1,-u*p.2)
  have sq : S q := by
    apply circle
    calc
      _ = 4*u^2*rad p := by simp only [rad,q]; ring
      _ = (u*(2*r))^2 := by rw [← hr2]; ring
      _ = 1 := by rw [hu]; ring
  refine ⟨p,q,sp,sq,(u+1)*r,?_,?_,?_⟩
  · calc
      _ = (u+1)^2*rad p := by simp only [distSq,q,rad]; ring
      _ = _ := by rw [← hr2]; ring
  · linarith
  · rw [show 2*((u+1)*r)-1 = 2*r by linarith]
    linarith
