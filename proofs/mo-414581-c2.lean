import OMAStatements.S_mo_414581_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open OMA.S_mo_414581_c2

private lemma bound {D : Type} [MetricSpace D] {e : D} {h : D × D → ℝ} {C : ℝ}
    (rep : Series e h C) (x u y v : D) :
    |(h (x,y) - h (u,y)) - (h (x,v) - h (u,v))| ≤ C * (dist x u * dist y v) := by
  obtain ⟨f,g,A,B,hl,hc,hs⟩ := rep
  have diff := ((hs x y).sub (hs u y)).sub ((hs x v).sub (hs u v))
  have top := hc.mul_right (dist x u * dist y v)
  have line (i : ℕ) :
      |(f i x * g i y - f i u * g i y) - (f i x * g i v - f i u * g i v)| ≤
      (A i : ℝ) * (B i : ℝ) * (dist x u * dist y v) := by
    have hf := (hl i).2.2.1.dist_le_mul x u
    have hg := (hl i).2.2.2.dist_le_mul y v
    rw [Real.dist_eq] at hf hg
    rw [← sub_mul,← sub_mul,← mul_sub,abs_mul,mul_mul_mul_comm (A i : ℝ)]
    exact mul_le_mul hf hg (abs_nonneg _) (le_trans (abs_nonneg _) hf)
  apply abs_le.mpr
  constructor
  · exact hasSum_le (fun i => (abs_le.mp (line i)).1) top.neg diff
  · exact hasSum_le (fun i => (abs_le.mp (line i)).2) diff top

theorem OMA.solution : type_of% @OMA.S_mo_414581_c2.main := by
  intro D _ e
  have axis (x : D) : tent e (e,x) = 0 ∧ tent e (x,e) = 0 := by
    simp [tent]
  refine ⟨fun _ _ h => bound h,?_,axis,?_⟩
  · have a : LipschitzWith 1 (fun p : D × D => dist p.1 e) := by
      simpa [Function.comp_def] using! (LipschitzWith.dist_left e).comp (LipschitzWith.prod_fst (β := D))
    have b : LipschitzWith 1 (fun p : D × D => dist p.2 e) := by
      simpa [Function.comp_def] using! (LipschitzWith.dist_left e).comp (LipschitzWith.prod_snd (α := D))
    unfold tent
    simpa using! a.min b
  intro h C rep
  have hpos : 0 < |C| + 1 := by linarith [abs_nonneg C]
  obtain ⟨x,dx,hx⟩ := h (1 / (|C| + 1)) (one_div_pos.mpr hpos)
  have hlt := (lt_div_iff₀ hpos).mp hx
  have lo := bound rep x e x e
  rw [(axis x).1,(axis x).2,(axis e).1,sub_zero,sub_zero,sub_zero,
    show tent e (x,x) = dist x e from min_self _,abs_of_pos dx,← mul_assoc] at lo
  have hle : 1 ≤ C * dist x e :=
    (mul_le_mul_iff_left₀ dx).mp (by simpa using lo)
  nlinarith [le_abs_self C]
