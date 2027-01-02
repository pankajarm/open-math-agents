import OMAStatements.S_mo_444122_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_444122_c2

private theorem jets {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : p + q = 1)
    (w : Point) (hw : valid p q w) (h : F p q w = 0) :
    0 < W w ∧ w.X^2 ≤ W w ∧ w.Y^2 ≤ W w ∧ w.Z^2 ≤ W w ∧
      ∀ r s t, jac p q w r s t = factor w * (r*w.X+s*w.Y+t*w.Z) := by
  obtain ⟨hc,hd,hx,hy,hz⟩ := hw
  have he : w.E = p*w.C-q*w.D := (sub_eq_zero.mp h).symm
  have eq : q = 1 - p := by linarith
  have hw' : W w = p*q*(w.C+w.D)^2 := by
    unfold W
    rw [hx,hy,hz,he,eq]
    ring
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hw']
    exact mul_pos (mul_pos hp hq) (sq_pos_of_pos (by linarith))
  · unfold W
    nlinarith [sq_nonneg w.Z, sq_nonneg w.Y]
  · unfold W
    nlinarith [sq_nonneg w.X, sq_nonneg w.Z]
  · unfold W
    nlinarith [sq_nonneg w.X, sq_nonneg w.Y]
  intro r s t
  unfold jac factor
  rw [hx,hy,hz]
  field_simp
  rw [he,eq]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_444122_c2.main := by
  intro a b ha hb hab p q
  have hp : 0 < p := sq_pos_of_pos ha
  have hq : 0 < q := sq_pos_of_pos hb
  have hsum : p+q = 1 := hab
  refine ⟨?_, jets hp hq hsum, ?_⟩
  · intro w hw
    obtain ⟨_,_,hx,hy,hz⟩ := hw
    unfold M W factor F
    rw [hx,hy,hz,show q = 1-p by linarith]
    ring
  intro x y hx hy r s t k h
  have side (c d : ℝ) (hc : 0 < c) (hcd : c^2+d^2=1) :
      (2*d/c)^2 = c^2*(((1+d^2)/c^2)^2-1) := by
    field_simp
    linear_combination (c^2-d^2+1)*hcd
  have hr := h ⟨(1+q)/p,1,1,2*b/a,0,0⟩
    ⟨(le_div_iff₀ hp).2 (by linarith),le_rfl,side a b ha hab,by simp,by simp⟩
    (by unfold F; dsimp only; rw [mul_div_cancel₀ _ hp.ne']; ring)
  have hs := h ⟨1,(1+p)/q,-1,0,2*a/b,0⟩
    ⟨le_rfl,(le_div_iff₀ hq).2 (by linarith),by simp,
      side b a hb (by linarith), by norm_num⟩
    (by unfold F; dsimp only; rw [mul_div_cancel₀ _ hq.ne']; ring)
  have ht := h ⟨1,1,p-q,0,0,2*a*b⟩
    ⟨le_rfl,le_rfl,by simp,by simp,by
      dsimp only [p,q]
      linear_combination (a^2+b^2+1)*hab⟩
    (by simp [F])
  simp [hx,hy,ha.ne',hb.ne'] at hr hs ht
  exact ⟨hr,hs,ht⟩
