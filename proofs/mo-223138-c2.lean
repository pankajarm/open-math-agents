import OMAStatements.S_mo_223138_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith

open OMA.S_mo_223138_c2

theorem OMA.solution : type_of% @OMA.S_mo_223138_c2.main := by
  intro b d hb hd
  have pos (j : ℤ) (h : 0 ≤ j) : -d-b*j < 0 := by
    have := mul_nonneg hb.le h
    omega
  have gap (j : ℤ) (h : j < 0) : b ≤ b*(-j) :=
    le_mul_of_one_le_right hb.le (by omega)
  have small (j : ℤ) (h : j < 0) : -j ≤ b*(-j) :=
    le_mul_of_one_le_left (by omega) (by omega)
  have seg (f : Coeff) (hf : inside b d f) (j) (ne : f j ≠ 0) :
      j < 0 ∧ -d-b*j < 0 := by
    obtain ⟨lo,hi⟩ := hf j ne
    rw [mul_neg] at lo hi
    have neg : j < 0 := by
      by_contra! ge
      have := mul_nonneg hb.le ge
      omega
    omega
  have split (f : Coeff) (hf : finiteSum f) : ∃! v, splitData b d f v := by
    obtain ⟨N,hN⟩ := hf
    let x : Coeff := fun j => if 0 ≤ j then f j else 0
    let y : Coeff := fun j => if 0 ≤ -d-b*j then -f j else 0
    let z : Coeff := fun j => if j<0 ∧ -d-b*j<0 then f j else 0
    refine ⟨(x,y,z), ⟨⟨⟨N,?_⟩,?_⟩,⟨⟨N,?_⟩,?_⟩,?_,?_⟩,?_⟩
    · intro j h; simp [x,hN j h]
    · intro j h; exact if_neg (not_le.mpr h)
    · intro j h; simp [y,hN j h]
    · intro j h; exact if_neg (not_le.mpr h)
    · intro j h
      have jj : j < 0 ∧ -d-b*j < 0 := by
        by_contra m
        exact h (if_neg m)
      exact ⟨lt_of_lt_of_le hb (gap j jj.1),by rw [mul_neg]; omega⟩
    · intro j
      by_cases p : 0 ≤ j
      · simp only [x,y,z,p,not_lt.mpr p,not_le.mpr (pos j p),if_true,if_false,true_and,and_false,false_and] <;> simp
      by_cases q : 0 ≤ -d-b*j
      · simp only [x,y,z,p,q,not_lt.mpr q,if_true,if_false,true_and,and_false,false_and] <;> simp
      simp only [x,y,z,p,q,lt_of_not_ge p,lt_of_not_ge q,if_true,if_false,true_and,and_false,false_and] <;> simp
    rintro ⟨u,v,w⟩ ⟨hu,hv,hw,h⟩
    have eq (j : ℤ) : u j = x j ∧ v j = y j ∧ w j = z j := by
      have e : f j = u j - v j + w j := h j
      by_cases p : 0 ≤ j
      · have vw : w j = 0 := by
          by_contra ne; exact (not_lt.mpr p) (seg w hw j ne).1
        have vu : v j = 0 := hv.2 j (pos j p)
        simp only [x,y,z,p,not_lt.mpr p,not_le.mpr (pos j p),e,vw,vu,if_true,if_false,true_and,and_false,false_and] <;> simp
      have uu : u j = 0 := hu.2 j (lt_of_not_ge p)
      by_cases q : 0 ≤ -d-b*j
      · have vw : w j = 0 := by
          by_contra ne; exact (not_lt.mpr q) (seg w hw j ne).2
        simp only [x,y,z,p,q,not_lt.mpr q,e,vw,uu,if_true,if_false,true_and,and_false,false_and] <;> simp
      have vu : v j = 0 := hv.2 j (lt_of_not_ge q)
      simp only [x,y,z,p,q,lt_of_not_ge p,lt_of_not_ge q,e,uu,vu,if_true,if_false,true_and,and_false,false_and] <;> simp
    exact Prod.ext (funext fun j => (eq j).1)
      (Prod.ext (funext fun j => (eq j).2.1) (funext fun j => (eq j).2.2))
  refine ⟨?_,split,?_,?_⟩
  · intro f hx hy
    funext j
    rcases lt_or_ge j 0 with h|h
    · exact hx.2 j h
    exact hy.2 j (pos j h)
  · intro f hf
    refine ⟨d,?_⟩
    intro j h
    by_contra ne
    have n := (seg f hf j ne).1
    have := (small j n).trans_lt (hf j ne).2
    omega
  constructor
  · intro sur
    by_contra! bad
    let f : Coeff := fun j => if j = -1 then 1 else 0
    have hf : finiteSum f := ⟨1,fun j h => if_neg (by omega)⟩
    obtain ⟨x,y,hx,hy,eq⟩ := sur f hf
    have a := eq (-1)
    have b' := hy.2 (-1) (by rw [mul_neg_one];omega)
    simp [f,hx.2 (-1) (by decide),b'] at a
  intro le f hf
  obtain ⟨⟨x,y,z⟩,⟨hx,hy,hz,eq⟩,_⟩ := split f hf
  refine ⟨x,y,hx,hy,?_⟩
  intro j
  have zz : z j = 0 := by
    by_contra ne
    exact ((gap j (seg z hz j ne).1).trans_lt (hz j ne).2).not_ge le
  have e : f j = x j - y j + z j := eq j
  simpa [zz] using e
