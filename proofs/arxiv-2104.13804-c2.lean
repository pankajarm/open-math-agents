import OMAStatements.S_arxiv_2104_13804_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2104_13804_c2

private theorem young (a b p : ℝ) (hp : 0 < p) :
    2*a*b ≤ p*b^2 + a^2/p := by
  have h : 2*a*b - p*b^2 ≤ a^2/p := by
    apply (le_div_iff₀ hp).mpr
    linarith only [sq_nonneg (p*b-a)]
  linarith only [h]

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_13804_c2.main := by
  intro W _ a J K E D R F err u w p q ε M N hp hq d r diff coerc gal jd jr res tri approx
  let e := u-w
  have liftD : J u e = D e ^ 2 := by
    have h := d.1 u w e
    rw [jd, sub_zero] at h
    exact h.symm.trans (d.2 e)
  have liftR : K u e = R e ^ 2 := by
    have h := r.1 u w e
    rw [jr, sub_zero] at h
    exact h.symm.trans (r.2 e)
  have eq := gal e
  rw [liftD,liftR] at eq
  have ae : a e e = a u e - a w e := diff u w e
  have control : E e ^ 2 + p * D e ^ 2 + q * R e ^ 2 ≤ ε^2 + M^2/p + N^2/q := by
    linarith only [ae, eq, coerc e, res e, sq_nonneg (E e-ε), young M (D e) p hp, young N (R e) q hq]
  have upper : err u ≤ ε + E e := le_trans (tri u).2 (add_le_add_left approx _)
  have square : err u ^ 2 ≤ (ε + E e)^2 := by
    rw [sq,sq]
    exact mul_self_le_mul_self (tri u).1 upper
  have total : err u ^ 2 ≤ 4*ε^2 + 2*(M^2/p + N^2/q) := by
    linarith only [square,control,sq_nonneg (E e-ε),mul_nonneg hp.le (sq_nonneg (D e)),
      mul_nonneg hq.le (sq_nonneg (R e))]
  refine ⟨control,total,?_⟩
  intro a₁ a₂
  linarith only [total,a₁,a₂]
