import OMAStatements.S_mo_252945_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_252945_c2

private theorem far (m : ℤ) (h : m ≠ 0) : 64 ≤ (4 + 12*(m:ℝ))^2 := by
  rcases lt_or_gt_of_ne h with h|h
  · have hm : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    nlinarith [sq_nonneg ((m:ℝ)+1)]
  · have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    nlinarith [sq_nonneg ((m:ℝ)-1)]

private theorem sep (m : ℤ) : 16 ≤ (4 + 12*(m:ℝ))^2 := by
  by_cases h : m = 0
  · subst m
    norm_num
  · linarith [far m h]

private theorem scalar (x : ℝ) (m r : ℤ) :
    32 ≤ 6*x^2 + (x-4-12*m)^2 + (-x-4-12*r)^2 := by
  by_cases h : m = 0
  · subst m
    by_cases h : r = 0
    · subst r
      norm_num
      nlinarith [sq_nonneg x]
    · nlinarith [far r h,sq_nonneg (x-4-12*(0:ℤ)),sq_nonneg (7*x+4+12*r)]
  · nlinarith [far m h,sq_nonneg (-x-4-12*r),sq_nonneg (7*x-4-12*m)]

private theorem diagSep (m n : ℤ) : 16 ≤ (8+12*(m:ℝ)-12*n)^2 := by
  have t := sep (n-m-1)
  push_cast at t
  linarith

private theorem diagLower (t : ℝ) (m n : ℤ) :
    8 ≤ (t-4-12*m)^2 + (t+4-12*n)^2 := by
  nlinarith [diagSep m n,sq_nonneg (2*t - 12*m - 12*n)]

private theorem axis (t : ℝ) (m : ℤ) (lo : -6 ≤ t) (hi : t ≤ 6)
    (h : (t-4-12*m)^2 ≤ 0) : t = 4 := by
  have e : t - 4 - 12*m = 0 := by nlinarith
  by_cases u : m=0
  · subst m
    push_cast at e
    linarith
  nlinarith [far m u,show (4 + 12*(m:ℝ))^2 = t^2 by rw [show (4+12*(m:ℝ))=t by linarith]]

private theorem xAxis (t : ℝ) (ht : nearest (1,0) t) : t = 4 := by
  obtain ⟨lo,hi,m,n,h⟩ := ht
  have e := h 4 0 0
  norm_num [loss] at e
  have hn := sep (-n)
  push_cast at hn
  apply axis t m lo hi
  linarith

private theorem yAxis (t : ℝ) (ht : nearest (0,1) t) : t = -4 := by
  obtain ⟨lo,hi,m,n,h⟩ := ht
  have e := h (-4) 0 0
  norm_num [loss] at e
  have h' : (-t-4-12*((-n:ℤ):ℝ))^2 ≤ 0 := by
    push_cast
    linarith [sep m]
  linarith [axis (-t) (-n) (by linarith) (by linarith) h']

private theorem diagAxis (t : ℝ) (ht : nearest (1,1) t) : t^2 = 36 := by
  obtain ⟨lo,hi,m,n,h⟩ := ht
  have e := h 6 0 1
  norm_num [loss] at e
  have hh : (2*t - 12*m - 12*n)^2 ≤ 0 := by linarith [diagSep m n]
  have eq : t = 6*((m+n:ℤ):ℝ) := by
    push_cast
    nlinarith
  have ne : m+n ≠ 0 := by
    intro hz
    rw [hz,Int.cast_zero,mul_zero] at eq
    subst t
    have z : n = -m := by omega
    subst n
    push_cast at e
    linarith [sep m]
  have h1 : (-1:ℤ) ≤ m+n := by
    exact_mod_cast (show (-1:ℝ) ≤ ((m+n:ℤ):ℝ) by linarith)
  have h2 : m+n ≤ (1:ℤ) := by
    exact_mod_cast (show ((m+n:ℤ):ℝ) ≤ (1:ℝ) by linarith)
  rcases (show m+n = -1 ∨ m+n = 1 by omega) with hm|hm <;>
    rw [eq,hm] <;> norm_num

theorem OMA.solution : type_of% @OMA.S_mo_252945_c2.main := by
  have uniq (x y z : ℝ) (hx : moment (1,0) x) (hy : moment (0,1) y)
      (hz : moment (1,1) z) : x = 4 ∧ y = 4 ∧ z = 36 := by
    rcases hx with ⟨a,b,ha,hb,rfl⟩
    rcases hy with ⟨c,d,hc,hd,rfl⟩
    rcases hz with ⟨e,f,he,hf,rfl⟩
    rw [xAxis _ ha,xAxis _ hb,yAxis _ hc,yAxis _ hd,diagAxis _ he,diagAxis _ hf]
    norm_num
  have nx : nearest (1,0) 4 := by
    refine ⟨by norm_num,by norm_num,0,0,?_⟩
    intro u a b
    norm_num [loss]
    have t := sep (-b)
    push_cast at t
    nlinarith [sq_nonneg (u-4-12*a)]
  have ny : nearest (0,1) (-4) := by
    refine ⟨by norm_num,by norm_num,0,0,?_⟩
    intro u a b
    norm_num [loss]
    nlinarith [sep a,sq_nonneg (u+4-12*b)]
  have nd : nearest (1,1) 6 := by
    refine ⟨by norm_num,by norm_num,0,1,?_⟩
    intro u a b
    norm_num [loss]
    linarith [diagLower u a b]
  have na : nearest (1,-1) 4 := by
    refine ⟨by norm_num,by norm_num,0,0,?_⟩
    intro u a b
    norm_num [loss]
    positivity
  refine ⟨by norm_num [energy,loss],?_,⟨4,4,nx,nx,by norm_num⟩,
    ⟨-4,-4,ny,ny,by norm_num⟩,⟨6,6,nd,nd,by norm_num⟩,⟨4,4,na,na,by norm_num⟩,uniq,?_⟩
  · rintro ⟨x,y⟩ m n r s
    have t := scalar (-y) (-n) (-s)
    push_cast at t
    simp [energy,loss]
    linarith [scalar x m r]
  · rintro ⟨B,h⟩
    obtain ⟨e,f,g⟩ := uniq _ _ _ (h (1,0) (by simp)) (h (0,1) (by simp))
      (h (1,1) (by simp))
    obtain ⟨t,u,_,_,a⟩ := h (1,-1) (by simp)
    have b : 0 ≤ B (1,-1) (1,-1) := by rw [a]; positivity
    rw [show ((1,1) : V) = (1,0) + ((0,1) : V) by simp [Prod.mk_add_mk]] at g
    rw [show ((1,-1) : V) = (1,0) - ((0,1) : V) by simp [Prod.mk_sub_mk]] at b
    simp only [map_add,LinearMap.add_apply,map_sub,LinearMap.sub_apply] at g b
    linarith
