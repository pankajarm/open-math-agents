import OMAStatements.S_mo_322474_c2
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Abel

open OMA.S_mo_322474_c2

theorem OMA.solution : type_of% @OMA.S_mo_322474_c2.main := by
  intro A _ a b c d aa bb cc ba ca cb da db dc dd S M H
  let p := fun x => a x + b x
  let q := fun x => x - p x
  have dp (x) : d (p x) = p (d x) := by simp [p,da,db]
  have dq (x) : d (q x) = q (d x) := by simp [q,dp]
  have project (x) (hx : M x) : S (p x) := by
    obtain ⟨h1,h2⟩ := hx
    simp [S,parts,two,p,aa,bb,ca,cb,ba,h1,h2]
  have rest (x) (hx : M x) : three a b c (q x) := by
    obtain ⟨h1,h2⟩ := hx
    simp [three,q,p,aa,bb,ca,cb,ba,h1,h2]
  have sub (x) (hx : three a b c x) : M x := ⟨by rw [hx.2.1,map_zero],hx.2.2⟩
  have fixed (x) (hx : three a b c x) : q x = x := by
    simp [p,q,hx.1,hx.2.1]
  have zero (x) (hx : S x) : q x = 0 := sub_eq_zero.mpr hx.2
  have add (x y) : q (x+y) = q x + q y := by
    simp only [q,p,map_add]
    abel
  constructor
  · constructor
    · intro iso x hx dx
      obtain ⟨s,y,hs,_,hy,e⟩ := iso.1 x (sub _ hx) dx
      refine ⟨q y,rest _ hy,?_⟩
      have h := congrArg q e
      rw [fixed _ hx,add,zero _ hs,zero_add] at h
      exact (dq y).trans h.symm
    · intro exact3
      constructor
      · intro x hx dx
        have hp : d (p x) = 0 := by rw [dp,dx]; simp [p]
        have hq : d (q x) = 0 := by rw [dq,dx]; simp [p,q]
        obtain ⟨y,hy,e⟩ := exact3 _ (rest _ hx) hq
        exact ⟨p x,y,project _ hx,hp,sub _ hy, by rw [e]; dsimp [q]; abel⟩
      · rintro x hx _ ⟨y,hy,rfl⟩
        exact ⟨p y,project _ hy,(dp y).trans hx.2.symm⟩
  · constructor
    · intro cone x hx dx
      have hs : S 0 := by simp [S,parts,two]
      obtain ⟨y,t,hy,ht,e,_⟩ := cone x 0 (sub _ hx) hs (by rw [dx,add_zero]) (map_zero d)
      refine ⟨q y,rest _ hy,?_⟩
      have h := congrArg q e
      rw [add,zero _ ht,add_zero,fixed _ hx] at h
      exact (dq y).trans h
    · intro exact3 x s hx hs he _
      have hq : d (q x) = 0 := by
        rw [dq,show d x = -s from eq_neg_of_add_eq_zero_left he]
        have h : p s = s := hs.2.symm
        simp [q,show p (-s) = -(p s) by simp [p,add_comm],h]
      obtain ⟨y,hy,e⟩ := exact3 _ (rest _ hx) hq
      refine ⟨y,p x,sub _ hy,project _ hx,by rw [e]; exact sub_add_cancel _ _,?_⟩
      have h : p s = s := hs.2.symm
      rw [dp,show d x = -s from eq_neg_of_add_eq_zero_left he,
        show p (-s) = -(p s) by simp [p,add_comm],h,neg_neg]
