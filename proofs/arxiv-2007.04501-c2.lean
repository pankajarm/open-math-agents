import OMAStatements.S_arxiv_2007_04501_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2007_04501_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_04501_c2.main := by
  intro A _ R D P N S F C m pm _ pos tri neg scal quad packets t pt st small δ pδ
  have time := mul_pos pt pm
  obtain ⟨f,h,sf,sg,high,err⟩ := packets (min (δ/2) (t*m/4))
    (lt_min (by linarith) (by linarith))
  obtain ⟨ed,et⟩ := le_min_iff.mp err
  refine ⟨f+h,sg,f,sf,?_,?_⟩
  · rw [add_sub_cancel_left]
    linarith [pos (P (f+h)-P f),pos (2*f*h*D f),pos ((f+h)^2*D h)]
  let r := fun x => F t x - x - R t * vel D P x
  let a := P (f+h)-P f
  let b := 2*f*h*D f
  let c := (f+h)^2*D h
  have eq : R t*(h^2*D f) =
      -(F t (f+h) - F t f) + (r (f+h) + -r f) + h + R t*(a + -b + -c) := by
    unfold r vel a b c
    rw [map_add]
    ring
  have bound : N (R t*(h^2*D f)) ≤
      N (F t (f+h) - F t f) + (N (r (f+h)) + N (r f)) + N h +
      t*(N a + N b + N c) := by
    rw [eq]
    refine (tri _ _).trans (add_le_add ?_ ?_)
    · refine (tri _ _).trans (add_le_add ?_ le_rfl)
      apply (tri _ _).trans
      rw [neg]
      exact add_le_add le_rfl ((tri _ _).trans (by rw [neg]))
    · rw [scal _ pt.le]
      apply mul_le_mul_of_nonneg_left _ pt.le
      exact (tri _ _).trans (add_le_add ((tri _ _).trans (by rw [neg])) (by rw [neg]))
  rw [scal _ pt.le] at bound
  have u := mul_le_mul_of_nonneg_left high pt.le
  have v := mul_le_mul_of_nonneg_right st (add_nonneg (add_nonneg (pos a) (pos b)) (pos c))
  have w := mul_le_mul_of_nonneg_left small pt.le
  change N h + N a + N b + N c ≤ t*m/4 at et
  have k1 : N (r (f+h)) ≤ C*t^2 := quad t pt st _ sg
  have k2 : N (r f) ≤ C*t^2 := quad t pt st _ sf
  linarith only [time,u,v,w,et,bound,k1,k2]
