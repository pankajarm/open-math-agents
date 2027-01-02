import OMAStatements.S_mo_138318_c2
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Abel

open OMA.S_mo_138318_c2

set_option maxHeartbeats 1100000 in
theorem OMA.solution : type_of% @OMA.S_mo_138318_c2.main := by
  intro A _ _ a b p u v sa sb sp su sv ha hb hp
  dsimp only
  refine ⟨by simp [adj,sa,sb],by simp [adj,sp,su,sv],?_⟩
  intro W wi wx wy add sub mul half third
  have e22 : W (0,0,0,1) := by
    apply third
    have h := sub _ _ (mul _ _ wx wx) wi
    simp [times,ha,hb,add_mul,mul_add,Prod.mk_add_mk,Prod.mk_sub_mk] at h ⊢
    convert h using 1
    <;> simp <;> abel
  have e11 : W (corner 1) := by
    simpa only [corner,Prod.mk_sub_mk,sub_zero,sub_self (1:A)] using sub _ _ wi e22
  have z : W (0,1+p,0,0) := by
    simpa [times,corner] using mul _ _ (mul _ _ e11 wy) e22
  have z' : W (0,0,1+p,0) := by
    simpa [times,corner] using mul _ _ (mul _ _ e22 wy) e11
  have cp : W (corner p) := by
    apply third
    have h := sub _ _ (mul _ _ z z') e11
    simp [times,corner,hp,add_mul,mul_add,Prod.mk_add_mk,Prod.mk_sub_mk] at h ⊢
    convert h using 1
    <;> simp <;> abel
  have e12 : W (0,1,0,0) := by
    have h : W (0,p,0,0) := by
      apply half
      simpa [times,corner,mul_add,hp,Prod.mk_add_mk] using mul _ _ cp z
    simpa only [Prod.mk_sub_mk,sub_zero,add_sub_cancel_right] using sub _ _ z h
  have e21 : W (0,0,1,0) := by
    have h : W (0,0,p,0) := by
      apply half
      simpa [times,corner,add_mul,hp,Prod.mk_add_mk] using mul _ _ z' cp
    simpa only [Prod.mk_sub_mk,sub_zero,add_sub_cancel_right] using sub _ _ z' h
  refine ⟨e11,e12,e21,e22,?_,?_,cp,?_,?_,?_⟩
  · simpa [times,corner] using mul _ _ e11 wx
  · apply half
    simpa [times,corner,Prod.mk_add_mk] using mul _ _ (mul _ _ e12 wx) e21
  · simpa [times,corner] using mul _ _ (mul _ _ e11 wy) e11
  · simpa [times,corner] using mul _ _ (mul _ _ e12 wy) e21
  · intro full M
    rcases M with ⟨s,t,r,q⟩
    have h := add _ _ (add _ _ (full s) (mul _ _ (full t) e12))
      (add _ _ (mul _ _ e21 (full r)) (mul _ _ (mul _ _ e21 (full q)) e12))
    simpa [times,corner,Prod.mk_add_mk] using h
