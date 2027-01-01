import OMAStatements.S_oeis_a389614_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_oeis_a389614_c2

private lemma skew (a b : TBar) (h : hits a b) : dot a.stem b.stem < 0 := by
  obtain ⟨gap,t,s,u,v,ht,hs,hu,hv,meet,left,right⟩ := h
  let e := b.centre - a.centre
  have p : dot e a.stem + u*dot a.stem b.stem = 0 := by
    simp only [dot,ray,onBar,e,Prod.fst_sub,Prod.snd_sub] at left ⊢
    linarith
  have q : dot e b.stem - v*dot a.stem b.stem = 0 := by
    simp only [dot,ray,onBar,e,Prod.fst_sub,Prod.snd_sub] at right ⊢
    linarith
  obtain ⟨x,y⟩ := Prod.mk.inj meet
  have mx : e.1 = t*a.stem.1 - s*b.stem.1 := by
    change b.centre.1 - a.centre.1 = _
    linarith
  have my : e.2 = t*a.stem.2 - s*b.stem.2 := by
    change b.centre.2 - a.centre.2 = _
    linarith
  have ident : dot e e = t*dot e a.stem - s*dot e b.stem := by
    unfold dot
    rw [mx,my]
    ring
  have law : dot e e = -(t*u+s*v)*dot a.stem b.stem := by
    linarith [congrArg (fun z => t*z) p, congrArg (fun z => s*z) q]
  apply lt_of_not_ge
  intro nonneg
  have pos := add_pos (mul_pos ht hu) (mul_pos hs hv)
  change 0 < dot e e at gap
  linarith [mul_nonneg pos.le nonneg]

private def area (x y : V) := x.1*y.2 - x.2*y.1

private lemma opposite (a b c : TBar) (ab : hits a b) (ac : hits a c) (bc : hits b c) :
    area a.stem b.stem * area a.stem c.stem < 0 := by
  have ident : dot a.stem a.stem * dot b.stem c.stem =
      dot a.stem b.stem * dot a.stem c.stem + area a.stem b.stem * area a.stem c.stem := by
    unfold dot area
    ring
  linarith [mul_neg_of_pos_of_neg a.realStem (skew _ _ bc),
    mul_pos_of_neg_of_neg (skew _ _ ab) (skew _ _ ac)]

private lemma impossible (x y z : ℝ) (a : x*y < 0) (b : x*z < 0) (c : y*z < 0) : False := by
  have prod := mul_pos_of_neg_of_neg a b
  have bad := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) c.le
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a389614_c2.main := by
  refine ⟨skew,?_⟩
  intro a b c d ab ac ad bc bd cd
  exact impossible _ _ _ (opposite a b c ab ac bc)
    (opposite a b d ab ad bd) (opposite a c d ac ad cd)
