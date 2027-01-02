import OMAStatements.S_mo_240336_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_240336_c2

private noncomputable def e : V := (1,0,0,0)
private noncomputable def f : V := (0,0,1,0)

private theorem noConj (a c : ℂ) (h : Pres (D a (-1) c) (-1)) :
    ¬ Intertwines A (D a (-1) c) := by
  rintro ⟨g,⟨hg,_,_,k,hk,hgk⟩,r,_,hi⟩
  obtain ⟨x,hx⟩ := hg.surjective e
  have hAA : A (A x) = x := by rcases x with ⟨p,q,s,t⟩; simp [A,D]
  have hr := hi (A x)
  rw [hAA, hi x, hx] at hr
  have hr2 : r*r = 1 := by simpa [scale,e,D] using (congrArg Prod.fst hr).symm
  have hsc (u v : V) : Ω (scale r u) (scale r v) = r*r*Ω u v := by
    rcases u with ⟨_,_,_,_⟩
    rcases v with ⟨_,_,_,_⟩
    simp only [scale,Ω]; ring
  have he := hgk (A e) (A f)
  rw [hi, hi, hsc, hr2, one_mul, h, hgk] at he
  have hkk : -k = k := by simpa [Ω,A,e,f,D] using he
  apply hk
  apply (mul_eq_zero.mp (show (2:ℂ)*k=0 by
    rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp hkk )).resolve_left two_ne_zero

private noncomputable def R : V → V
  | (x,y,z,w) => (x,w,z,-y)

private noncomputable def S : V → V
  | (x,y,z,w) => (x,-w,z,y)

private theorem sign (a : ℂ) (h : a*a=1) : a=1 ∨ a = -1 := by
  have eq : (a-1)*(a+1) = 0 := by
    calc
      _ = a*a-1 := by ring
      _ = _ := sub_eq_zero.mpr h
  simpa [sub_eq_zero, add_eq_zero_iff_eq_neg] using mul_eq_zero.mp eq

theorem OMA.solution : type_of% @OMA.S_mo_240336_c2.main := by
  constructor
  · intro a b c
    constructor
    · rintro ⟨ne,hs,_,_,_,k,_,hk⟩
      have hb : b = k := by simpa [D,e,f,Ω] using hk e f
      have hac : a*c=k := by simpa [D,Ω] using hk (0,1,0,0) (0,0,0,1)
      obtain ⟨ha,_,hc⟩ : a*a=1 ∧ b*b=1 ∧ c*c=1 := by
        simpa [D] using hs (1,1,1,1)
      rw [← hb] at hac
      subst k
      subst b
      rcases sign a ha with rfl|rfl <;> rcases sign c hc with rfl|rfl <;> simp
      exact (ne (by funext x; rcases x with ⟨_,_,_,_⟩; simp [D])).elim
    rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
    all_goals
      refine ⟨?_,?_,Function.Involutive.bijective ?_,?_,?_,?_⟩
      · intro h
        have hc := congrFun h (1,1,1,1)
        simp [D,neg_eq_iff_add_eq_zero,← two_mul] at hc
      · rintro ⟨p,q,r,s⟩; simp [D]
      · rintro ⟨p,q,r,s⟩; simp [D]
      · rintro ⟨p,q,r,s⟩ ⟨x,y,z,w⟩; simp [D,add_comm]
      · rintro t ⟨p,q,r,s⟩; simp [scale,D]
      · first
        | (refine ⟨1,one_ne_zero,?_⟩;rintro ⟨p,q,r,s⟩ ⟨x,y,z,w⟩; simp [Ω,D];done)
        | (refine ⟨-1,neg_ne_zero.mpr one_ne_zero,?_⟩;rintro ⟨p,q,r,s⟩ ⟨x,y,z,w⟩; simp only [Ω,D];ring)
  refine ⟨⟨R,⟨?_,?_,?_,?_⟩,1,one_ne_zero,?_⟩,noConj _ _ ?_,noConj _ _ ?_⟩
  · exact ⟨(show Function.LeftInverse S R by rintro ⟨_,_,_,_⟩;simp [S,R]).injective,
      (show Function.RightInverse S R by rintro ⟨_,_,_,_⟩;simp [S,R]).surjective⟩
  · rintro ⟨p,q,r,s⟩ ⟨x,y,z,w⟩; simp [R,add_comm]
  · rintro t ⟨p,q,r,s⟩; simp [scale,R]
  · exact ⟨1,one_ne_zero,by rintro ⟨p,q,r,s⟩ ⟨x,y,z,w⟩; simp only [Ω,R]; ring⟩
  · rintro ⟨p,q,r,s⟩; simp [R,B,C,D,scale]
  all_goals rintro ⟨p,q,r,s⟩ ⟨x,y,z,w⟩; simp only [Ω,D]; ring
