import OMAStatements.S_arxiv_2107_10826_c2
import Mathlib.Tactic.Ring
open OMA.S_arxiv_2107_10826_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_10826_c2.main := by
  intro K _ a b c d e f g h hd he hf x y z w
  have h1 : (x+e*g)/d = h := by
    apply (div_eq_iff hd).mpr
    unfold x minor
    ring
  have t2 : (d*z+f*y)/e = minor a c d f := by
    apply (div_eq_iff he).mpr
    unfold z y minor
    ring
  have b3 : (e*c+z)/f = b := by
    apply (div_eq_iff hf).mpr
    unfold z minor
    ring
  have c12 : (x*z+h*f*y)/e = -det3 a b c d e f g h 0 := by
    apply (div_eq_iff he).mpr
    unfold x y z det3 minor
    ring
  have a23 : (d*c+minor a c d f)/f = a := by
    apply (div_eq_iff hf).mpr
    unfold minor
    ring
  have r123 : (c*x+ -det3 a b c d e f g h 0)/f = minor a b g h := by
    apply (div_eq_iff hf).mpr
    unfold x det3 minor
    ring
  have hw : w = ⟨h,minor a c d f,b,-det3 a b c d e f g h 0,a,minor a b g h⟩ := by
    simp only [w, mutations, h1,t2,b3,c12,a23,r123]
  refine ⟨hw,?_,?_⟩
  · rw [hw]
    simp only [flips,x,y,z,det3,minor]
    repeat' constructor
    all_goals ring
  · intro i hi hy
    rw [hw]
    have eq : det3 a b c d e f g h i = det3 a b c d e f g h 0 + y*i := by
      unfold y det3 minor
      ring
    change -det3 a b c d e f g h 0 ≠ -det3 a b c d e f g h i
    rw [eq, ne_eq, neg_inj]
    exact fun heq => mul_ne_zero hy hi (add_left_cancel (show
      det3 a b c d e f g h 0 + y*i = det3 a b c d e f g h 0 + 0 by
        rw [add_zero]; exact heq.symm))
