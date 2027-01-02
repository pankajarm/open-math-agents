import OMAStatements.S_mo_353723_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_353723_c2

private theorem cofactor (A B x y z : ℝ) :
    adj (A+x^2) (A+y^2) (B+z^2) (x*y) (x*z) (y*z)
      (A*x) (A*y) (B*z) =
    A^3*B*(x^2+y^2) + A^2*B^2*z^2 + A*(x^2+y^2)*z^2*(B-A)^2 := by
  unfold adj quad
  ring

private theorem restrict (R r x y z u v w t : ℝ) :
    let B := D R r x y z
    let A := B-R^2
    let Q := u^2+v^2+w^2
    F R r (x+t*u) (y+t*v) (z+t*w) =
      F R r x y z + 2*t*(A*x*u + A*y*v + B*z*w) +
      t^2 * quad (A+x^2) (A+y^2) (B+z^2) (x*y) (x*z) (y*z) u v w +
      t^3 * (x*u+y*v+z*w)*Q + t^4 * Q^2/4 := by
  dsimp [F,D,quad]
  ring

private theorem circle {R r x y z : ℝ} (hr : 0 < r) (hR : r < R)
    (e : F R r x y z = 0) :
    let B := D R r x y z
    let ρ := B/R
    0 < ρ ∧ x^2+y^2 = ρ^2 ∧ (ρ-R)^2+z^2 = r^2 ∧
      0 < normSq (B-R^2) B x y z ∧
      curv R r x y z = (ρ-R)/(ρ*r^2) := by
  let B := D R r x y z
  let ρ := B/R
  have rp := hr.trans hR
  have bpos : 0 < B := by
    dsimp [B,D]
    nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z]
  have pos : 0 < ρ := div_pos bpos rp
  have be : B = R*ρ := (mul_div_cancel₀ B rp.ne').symm
  have u : x^2+y^2 = ρ^2 := by
    change B^2 - R^2*(x^2+y^2) = 0 at e
    rw [be,mul_pow] at e
    exact mul_left_cancel₀ (pow_ne_zero 2 rp.ne') (sub_eq_zero.mp e).symm
  have shape : (ρ-R)^2+z^2 = r^2 := by
    have aux : (x^2+y^2+z^2+R^2-r^2)/2 = R*ρ := be
    nlinarith
  have n : normSq (B-R^2) B x y z = R^2*ρ^2*r^2 := by
    unfold normSq
    rw [be, ← shape]
    calc
      _ = (R*ρ-R^2)^2*(x^2+y^2)+(R*ρ*z)^2 := by ring
      _ = _ := by rw [u]; ring
  refine ⟨pos,u,shape,?_,?_⟩
  · change 0 < normSq (B-R^2) B x y z
    rw [n]
    positivity
  change adj (B-R^2+x^2) (B-R^2+y^2) (B+z^2) (x*y) (x*z) (y*z)
      ((B-R^2)*x) ((B-R^2)*y) (B*z) / normSq (B-R^2) B x y z ^ 2 = (ρ-R)/(ρ*r^2)
  rw [cofactor,n,u,be,div_eq_div_iff (by positivity) (by positivity),← shape]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_353723_c2.main := by
  intro R r hr hR
  have rp := hr.trans hR
  have fm : F R r (R-r) 0 0 = 0 := by unfold F D; ring
  have fo : F R r R 0 r = 0 := by unfold F D; ring
  have fp : F R r (R+r) 0 0 = 0 := by unfold F D; ring
  have pos : 0 < R-r := sub_pos.mpr hR
  refine ⟨restrict R r,fun x y z => circle hr hR,⟨fm,?_⟩,⟨fo,?_⟩,⟨fp,?_⟩⟩
  · have eq : D R r (R-r) 0 0 / R = R-r := by
      rw [div_eq_iff rp.ne']
      unfold D
      ring
    rw [(circle hr hR fm).2.2.2.2,eq]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  · have eq : D R r R 0 r / R = R := by
      rw [div_eq_iff rp.ne']
      unfold D
      ring
    rw [(circle hr hR fo).2.2.2.2,eq,sub_self,zero_div]
  · have eq : D R r (R+r) 0 0 / R = R+r := by
      rw [div_eq_iff rp.ne']
      unfold D
      ring
    rw [(circle hr hR fp).2.2.2.2,eq]
    exact div_pos (by linarith) (by positivity)

