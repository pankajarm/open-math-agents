import OMAStatements.S_arxiv_2303_02564_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2303_02564_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_02564_c2.main := by
  intro V _ A E test u U I P layer smooth m d L B D F G hm hd hl hb hr hf hg
    triangle nonneg lin coerc he gal resid corr layerEst smoothEst
  let e := P-U
  have mp : 0 ≤ m := le_trans zero_le_one hm
  have four := pow_nonneg mp 4
  have lp : 0 ≤ L := le_trans zero_le_one hl
  have dm := mul_nonneg hd mp
  have err : m^4 * E e ≤ (B + D*d*m)*L := by
    have h := resid e he
    have id : A (P-u) e = A e e := by
      rw [lin,gal e he]
      exact (lin P U e).symm
    rw [id] at h
    have bound := le_trans (mul_le_mul_of_nonneg_left (coerc e he) four) h
    rcases (nonneg e).eq_or_lt with z|p
    · rw [←z,mul_zero]
      exact mul_nonneg (add_nonneg hb (mul_nonneg (mul_nonneg hr hd) mp)) lp
    · apply le_of_mul_le_mul_right _ p
      rw [mul_assoc,←sq]
      exact bound
  have layerBound : m^4*E layer ≤ F*(1+d*m)*L := by
    have left := mul_nonneg four (nonneg layer)
    have right := mul_nonneg hf (add_nonneg zero_le_one dm)
    linarith only [layerEst,mul_nonneg (sub_nonneg.mpr hm) left,mul_nonneg (sub_nonneg.mpr hl) right]
  have dec : I-U = (layer+smooth) + e := by rw [←corr]; exact (sub_add_sub_cancel I P U).symm
  have total : m^4 * E (I-U) ≤ (B+D+F+G)*(1+d*m)*L := by
    rw [dec]
    have aux := mul_le_mul_of_nonneg_left (triangle (layer+smooth) e) four
    have aux' := mul_le_mul_of_nonneg_left (triangle layer smooth) four
    linarith only [aux,aux',err,layerBound,smoothEst,
      mul_nonneg (mul_nonneg hb dm) lp,mul_nonneg hr lp,mul_nonneg (mul_nonneg hg dm) lp]
  refine ⟨total,?_⟩
  intro small
  have cn : 0 ≤ B+D+F+G := by linarith
  linarith only [total,mul_nonneg (mul_nonneg cn (sub_nonneg.mpr small)) lp]
