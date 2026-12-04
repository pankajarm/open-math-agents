import OMAStatements.S_mo_359735
import Mathlib

namespace OMA.P359
open MeasureTheory Set

theorem ell_iff (L hx hy u v : ℝ) (hL : 0 < L) (hH : hx^2+hy^2 < L^2) :
    Real.sqrt ((u+hx/2)^2+(v+hy/2)^2) + Real.sqrt ((u-hx/2)^2+(v-hy/2)^2) ≤ L ↔
    4*(L^2*(u^2+v^2) - (u*hx+v*hy)^2) ≤ L^2*(L^2-hx^2-hy^2) := by
  set P := (u+hx/2)^2+(v+hy/2)^2 with hP
  set Q := (u-hx/2)^2+(v-hy/2)^2 with hQ
  have hP0 : 0 ≤ P := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  set s := Real.sqrt P with hsd
  set t := Real.sqrt Q with htd
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hs : s^2 = P := Real.sq_sqrt hP0
  have ht : t^2 = Q := Real.sq_sqrt hQ0
  have h1 : (L^2-(s+t)^2)*(L^2-(s-t)^2) = L^4 - 2*L^2*(s^2+t^2) + (s^2-t^2)^2 := by ring
  rw [hs, ht] at h1
  have hid : L^2*(L^2-hx^2-hy^2) - 4*(L^2*(u^2+v^2) - (u*hx+v*hy)^2) =
      (L^2-(s+t)^2)*(L^2-(s-t)^2) := by
    rw [h1, hP, hQ]; ring
  have h0 : 0 ≤ s*t := mul_nonneg hs0 ht0
  constructor
  · intro h
    have e1 : (s+t)^2 ≤ L^2 := pow_le_pow_left₀ (by positivity) h 2
    have e2 : (s-t)^2 ≤ (s+t)^2 := by
      have : (s+t)^2 - (s-t)^2 = 4*(s*t) := by ring
      linarith
    have := mul_nonneg (sub_nonneg.mpr e1) (sub_nonneg.mpr (e2.trans e1))
    linarith
  · intro h
    have hprod : 0 ≤ (L^2-(s+t)^2)*(L^2-(s-t)^2) := by linarith
    have hst2 : (s*t)^2 = P*Q := by rw [mul_pow, hs, ht]
    have hPQ : P*Q - (u^2+v^2-(hx^2+hy^2)/4)^2 = (u*hy-v*hx)^2 := by rw [hP, hQ]; ring
    have hst : u^2+v^2-(hx^2+hy^2)/4 ≤ s*t := by
      by_contra hc
      rw [not_le] at hc
      have := pow_lt_pow_left₀ hc h0 two_ne_zero
      have := sq_nonneg (u*hy-v*hx)
      linarith
    have hd : (s-t)^2 ≤ hx^2+hy^2 := by
      have e3 : (s-t)^2 = P + Q - 2*(s*t) := by rw [← hs, ← ht]; ring
      have e4 : P + Q = 2*(u^2+v^2) + (hx^2+hy^2)/2 := by rw [hP, hQ]; ring
      linarith
    have hpos : 0 < L^2-(s-t)^2 := by linarith
    have e1 : 0 ≤ L^2-(s+t)^2 := by
      by_contra hc
      rw [not_le] at hc
      have := mul_neg_of_neg_of_pos hc hpos
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) hL.le two_ne_zero).mp (by linarith)

theorem quad_iff (L hx hy u v : ℝ) (hH : hx^2+hy^2 < L^2) :
    4*(L^2*(u^2+v^2) - (u*hx+v*hy)^2) ≤ L^2*(L^2-hx^2-hy^2) ↔
    ((L^2-hy^2)*v - hx*hy*u)^2 ≤ L^2*(L^2-hx^2-hy^2)*((L^2-hy^2)/4-u^2) := by
  have hA : 0 < L^2-hy^2 := by nlinarith [sq_nonneg hx]
  have hid : (L^2-hy^2)*(L^2*(L^2-hx^2-hy^2) - 4*(L^2*(u^2+v^2) - (u*hx+v*hy)^2)) =
      4*(L^2*(L^2-hx^2-hy^2)*((L^2-hy^2)/4-u^2) - ((L^2-hy^2)*v - hx*hy*u)^2) := by ring
  constructor
  · intro h
    have := mul_nonneg hA.le (sub_nonneg.mpr h)
    linarith
  · intro h
    have h2 : 0 ≤ (L^2-hy^2)*(L^2*(L^2-hx^2-hy^2) - 4*(L^2*(u^2+v^2) - (u*hx+v*hy)^2)) := by
      linarith
    have := (mul_nonneg_iff_of_pos_left hA).mp h2
    linarith

theorem sec (e : OMA.S_mo_359735.Oval) (hL : 0 < e.major)
    (hH : e.hx^2+e.hy^2 < e.major^2) (x y : ℝ) :
    OMA.S_mo_359735.filled e (x,y) ↔
      (OMA.S_mo_359735.bounds e x).1 ≤ y ∧ y ≤ (OMA.S_mo_359735.bounds e x).2 := by
  have hA : 0 < e.major^2 - e.hy^2 := by nlinarith [sq_nonneg e.hx]
  have h1 := ell_iff e.major e.hx e.hy (x - e.mx) (y - e.my) hL hH
  have h2 := quad_iff e.major e.hx e.hy (x - e.mx) (y - e.my) hH
  simp only [OMA.S_mo_359735.filled, OMA.S_mo_359735.bounds]
  rw [h1, h2]
  split_ifs with hD
  · constructor
    · intro h
      have := sq_nonneg ((e.major^2-e.hy^2)*(y-e.my) - e.hx*e.hy*(x-e.mx))
      linarith
    · intro h
      linarith [h.1, h.2]
  · rw [not_lt] at hD
    rw [Real.sq_le hD]
    simp only
    rw [← sub_le_iff_le_add', ← le_sub_iff_add_le', div_le_iff₀ hA, le_div_iff₀ hA]
    constructor
    · intro h; constructor <;> linarith [h.1, h.2]
    · intro h; constructor <;> linarith [h.1, h.2]

end OMA.P359

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_359735.main := by
  intro a b c ha hb hc hab hbc hca
  set X := OMA.S_mo_359735.apexX a b c with hX
  have hX2 : X * (2*c) = b^2+c^2-a^2 := by
    rw [hX, OMA.S_mo_359735.apexX]; field_simp
  have hY0 : 0 ≤ b^2 - X^2 := by
    have h4 : (2*c)^2*(b^2-X^2) = (a^2-(b-c)^2)*((b+c)^2-a^2) := by
      have : (2*c)^2*(b^2-X^2) = 4*c^2*b^2 - (X*(2*c))^2 := by ring
      rw [this, hX2]; ring
    have h5 : 0 ≤ (a^2-(b-c)^2)*((b+c)^2-a^2) := by
      apply mul_nonneg <;> nlinarith
    have h6 : 0 < (2*c)^2 := by positivity
    by_contra hneg
    rw [not_le] at hneg
    have := mul_neg_of_pos_of_neg h6 hneg
    linarith
  have hYsq : (OMA.S_mo_359735.apexY a b c)^2 = b^2 - X^2 := by
    rw [OMA.S_mo_359735.apexY, ← hX]; exact Real.sq_sqrt hY0
  have Hab : ∀ x y, OMA.S_mo_359735.filled (OMA.S_mo_359735.abOval a b c) (x,y) ↔
      (OMA.S_mo_359735.bounds (OMA.S_mo_359735.abOval a b c) x).1 ≤ y ∧
        y ≤ (OMA.S_mo_359735.bounds (OMA.S_mo_359735.abOval a b c) x).2 := fun x y =>
    OMA.P359.sec _ (by simp [OMA.S_mo_359735.abOval, OMA.S_mo_359735.oval]; linarith)
      (by simp [OMA.S_mo_359735.abOval, OMA.S_mo_359735.oval]; nlinarith) x y
  have Hbc : ∀ x y, OMA.S_mo_359735.filled (OMA.S_mo_359735.bcOval a b c) (x,y) ↔
      (OMA.S_mo_359735.bounds (OMA.S_mo_359735.bcOval a b c) x).1 ≤ y ∧
        y ≤ (OMA.S_mo_359735.bounds (OMA.S_mo_359735.bcOval a b c) x).2 := fun x y =>
    OMA.P359.sec _ (by simp [OMA.S_mo_359735.bcOval, OMA.S_mo_359735.oval]; linarith)
      (by
        simp only [OMA.S_mo_359735.bcOval, OMA.S_mo_359735.oval]
        rw [sub_zero, hYsq, ← hX]
        have : (X - c)^2 + (b^2 - X^2) = a^2 := by
          have : (X - c)^2 + (b^2 - X^2) = b^2 + c^2 - X*(2*c) := by ring
          rw [this, hX2]; ring
        rw [this]; nlinarith) x y
  have Hca : ∀ x y, OMA.S_mo_359735.filled (OMA.S_mo_359735.caOval a b c) (x,y) ↔
      (OMA.S_mo_359735.bounds (OMA.S_mo_359735.caOval a b c) x).1 ≤ y ∧
        y ≤ (OMA.S_mo_359735.bounds (OMA.S_mo_359735.caOval a b c) x).2 := fun x y =>
    OMA.P359.sec _ (by simp [OMA.S_mo_359735.caOval, OMA.S_mo_359735.oval]; linarith)
      (by
        simp only [OMA.S_mo_359735.caOval, OMA.S_mo_359735.oval]
        rw [zero_sub, zero_sub, neg_sq, neg_sq, hYsq, ← hX]
        nlinarith) x y
  have hmeas : ∀ e : OMA.S_mo_359735.Oval, MeasurableSet {p : ℝ × ℝ | OMA.S_mo_359735.filled e p} := by
    intro e
    refine (isClosed_le ?_ continuous_const).measurableSet
    fun_prop
  have hm : MeasurableSet (OMA.S_mo_359735.common (OMA.S_mo_359735.abOval a b c)
      (OMA.S_mo_359735.bcOval a b c) (OMA.S_mo_359735.caOval a b c)) :=
    (hmeas _).inter ((hmeas _).inter (hmeas _))
  rw [Measure.volume_eq_prod, Measure.prod_apply hm, OMA.S_mo_359735.areaFromSides]
  refine lintegral_congr fun x => ?_
  have hpre : Prod.mk x ⁻¹' (OMA.S_mo_359735.common (OMA.S_mo_359735.abOval a b c)
      (OMA.S_mo_359735.bcOval a b c) (OMA.S_mo_359735.caOval a b c)) =
      Icc (OMA.S_mo_359735.bounds (OMA.S_mo_359735.abOval a b c) x).1
          (OMA.S_mo_359735.bounds (OMA.S_mo_359735.abOval a b c) x).2 ∩
        (Icc (OMA.S_mo_359735.bounds (OMA.S_mo_359735.bcOval a b c) x).1
          (OMA.S_mo_359735.bounds (OMA.S_mo_359735.bcOval a b c) x).2 ∩
        Icc (OMA.S_mo_359735.bounds (OMA.S_mo_359735.caOval a b c) x).1
          (OMA.S_mo_359735.bounds (OMA.S_mo_359735.caOval a b c) x).2) := by
    ext y
    simp only [mem_preimage, OMA.S_mo_359735.common, mem_ofPred_eq, mem_inter_iff, mem_Icc]
    rw [Hab, Hbc, Hca]
  rw [hpre, Icc_inter_Icc, Icc_inter_Icc, Real.volume_Icc]
  rfl
