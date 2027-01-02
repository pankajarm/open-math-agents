import OMAStatements.S_mo_143046_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_143046_c2

private theorem nonfold {x y z u v w : ℝ} (hx : 0 < x) (hu : 0 < u) (hw : 0 < w) :
    Function.Injective (draw x y z u v w) := by
  rintro ⟨a,b,c⟩ ⟨d,e,g⟩ h
  simp only [draw,Prod.mk.injEq] at h
  have hc : c = g := mul_left_cancel₀ hw.ne' h.2.2
  subst g
  have hb : b = e := mul_left_cancel₀ hu.ne' (add_right_cancel h.2.1)
  subst e
  have ha : a = d := mul_left_cancel₀ hx.ne' (add_right_cancel (add_right_cancel h.1))
  subst d
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_143046_c2.main := by
  intro r hr d ha x y z hb u v hc w f O A B C
  have hx : 0 < x := (hr _ ha).1
  have hu : 0 < u := (hr _ hb).1
  have hw : 0 < w := (hr _ hc).1
  have ax : x^2 = d.oa := (hr _ ha).2
  have bu : u^2 = d.ob-y^2 := (hr _ hb).2
  have cw : w^2 = d.oc-z^2-v^2 := (hr _ hc).2
  have ab : 2*x*y = d.oa+d.ob-d.ab := by
    dsimp only [y]
    exact mul_div_cancel₀ _ (mul_pos (by norm_num) hx).ne'
  have ac : 2*x*z = d.oa+d.oc-d.ac := by
    dsimp only [z]
    exact mul_div_cancel₀ _ (mul_pos (by norm_num) hx).ne'
  have bc : 2*u*v = d.ob+d.oc-d.bc-2*y*z := by
    dsimp only [v]
    exact mul_div_cancel₀ _ (mul_pos (by norm_num) hu).ne'
  have distance (p q : V) : sq (f p) (f q) = gram d p q := by
    dsimp only [f,draw,OMA.S_mo_143046_c2.sq,gram]
    linear_combination (p.1-q.1)^2*ax + (p.2.1-q.2.1)^2*bu + (p.2.2-q.2.2)^2*cw +
      (p.1-q.1)*(p.2.1-q.2.1)*ab + (p.1-q.1)*(p.2.2-q.2.2)*ac +
      (p.2.1-q.2.1)*(p.2.2-q.2.2)*bc
  refine ⟨nonfold hx hu hw, fun p q _ _ => distance p q, ?_,?_,?_,?_,?_,?_⟩
  all_goals
    dsimp only [O,A,B,C]
    rw [distance]
    dsimp only [gram]
    ring
