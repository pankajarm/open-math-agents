import OMAStatements.S_mo_486875_c2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_486875_c2

noncomputable section

-- Coefficient of r with the other two derivatives fixed.
private def slope (X Y : Jet) (A p q : ℝ) :=
  let a := d1 X p
  let b := d1 Y p
  4*a^3*(Y.xy+p*Y.yy) - 4*a^2*b*(X.xy+p*X.yy)
   - 6*a^2*d2 X p q*Y.dy - 4*a^2*X.dy*d2 Y p q + 10*a*b*d2 X p q*X.dy
   + A*a^2*(a^2*Y.dy-a*b*X.dy)

private theorem slope_eq (X Y : Jet) (A B C D z p q : ℝ) :
    residual X Y A B C D z p q 1 - residual X Y A B C D z p q 0 = slope X Y A p q := by
  unfold residual slope d4 d3
  ring

private theorem mixed_eq (X Y : Jet) (A p : ℝ) :
    slope X Y A p 1 - slope X Y A p 0 =
      -10 * d1 X p * X.dy * (X.dx*Y.dy-X.dy*Y.dx) := by
  unfold slope d1 d2
  ring

private theorem qdiff (X Y : Jet) (A B C D z : ℝ) (h : X.dy = 0) :
    residual X Y A B C D z 0 1 0 + residual X Y A B C D z 0 (-1) 0 -
        2 * residual X Y A B C D z 0 0 0 =
    2 * (3*X.dx^3*Y.yy + 5*X.dx^3*z*Y.dy - 3*X.dx^2*Y.dx*X.yy
      - 12*X.dx^2*X.xy*Y.dy) := by
  simp only [residual,d1,d2,d3,d4,h,zero_mul,mul_zero,zero_add,add_zero]
  ring

private theorem pdiff (X Y : Jet) (A : ℝ) (h : X.dy = 0) :
    slope X Y A 1 0 - slope X Y A (-1) 0 =
    2 * (4*X.dx^3*Y.yy - 4*X.dx^2*Y.dx*X.yy - 16*X.dx^2*X.xy*Y.dy) := by
  simp only [slope,d1,d2,h,zero_mul,mul_zero,zero_add,add_zero]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_486875_c2.main := by
  intro X Y A B C D z hz hj
  by_contra h
  have he (p q r : ℝ) (hp : d1 X p ≠ 0) : residual X Y A B C D z p q r = 0 := by
    by_contra hr
    exact h ⟨p,q,r,hp,hr⟩
  have hs (p q : ℝ) (hp : d1 X p ≠ 0) : slope X Y A p q = 0 := by
    rw [← slope_eq X Y A B C D z, he p q 1 hp, he p q 0 hp, sub_self]
  have hex : ∃ p, d1 X p ≠ 0 := by
    by_cases hx : X.dx = 0
    · refine ⟨1, ?_⟩
      have hx' : X.dy ≠ 0 := fun hy => hj (by simp [hx, hy])
      simpa [d1,hx]
    · exact ⟨0,by simpa [d1]⟩
  obtain ⟨p,hp⟩ := hex
  have hxy : X.dy = 0 := by
    by_contra hne
    have hprod := mixed_eq X Y A p
    rw [hs p 1 hp, hs p 0 hp, sub_self] at hprod
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp) hne) hj hprod.symm
  rw [hxy, zero_mul, sub_zero] at hj
  have hx : X.dx ≠ 0 := left_ne_zero_of_mul hj
  have hy : Y.dy ≠ 0 := right_ne_zero_of_mul hj
  have ha (t : ℝ) : d1 X t ≠ 0 := by simpa [d1,hxy]
  have hq := qdiff X Y A B C D z hxy
  rw [he _ _ _ (ha 0), he _ _ _ (ha 0), he _ _ _ (ha 0)] at hq
  have hr := pdiff X Y A hxy
  rw [hs _ _ (ha 1), hs _ _ (ha (-1))] at hr
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hx) hz) hy (by linarith only [hq,hr])

end
