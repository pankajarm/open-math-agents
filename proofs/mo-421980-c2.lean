import OMAStatements.S_mo_421980_c2
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.NoncommRing

open OMA.S_mo_421980_c2

variable {R : Type} [Ring R] [StarRing R] {p u c : R}

private theorem cut (hp : Pr p) (hc : CP c) : Pr (p*c) := by
  constructor
  · rw [mul_assoc, ← mul_assoc c, hc.2 p, mul_assoc p, hc.1.1, ← mul_assoc, hp.1]
  · rw [star_mul,hp.2,hc.1.2,hc.2]

private theorem cutCP (hp : CP p) (hc : CP c) : CP (p*c) := by
  refine ⟨cut hp.1 hc,fun x => ?_⟩
  rw [mul_assoc,hc.2,← mul_assoc,hp.2 x,mul_assoc]

private theorem cutBelow (hp : Pr p) (hc : CP c) : p*c*p=p*c := by
  rw [mul_assoc,hc.2 p,← mul_assoc,hp.1]

private theorem transP {a b c : R} (h : a*b=a) (g : b*c=b) : a*c=a := by
  calc
    _ = a*b*c := by rw [h]
    _ = a := by rw [mul_assoc,g,h]

private def Det (u : R) (P : R → Prop) :=
  ∀ x, (∀ p, Pr p → p*u=p → P p → ∀ r, p*r*x=0) → u*x=0

private theorem separate (h : Baer R) (hu : CP u) (P : R → Prop) :
    ∃ a b, CP a ∧ CP b ∧ a+b=u ∧ a*b=0 ∧ a*u=a ∧ b*u=b ∧ Det a P ∧ NoPart b P := by
  let S : Set R := {x | ∃ p, Pr p ∧ p*u=p ∧ P p ∧ ∃ r, x=p*r}
  obtain ⟨q,hq,ann⟩ := h S
  have kill := (ann q).mpr hq.1
  have right (r : R) : q*(r*q)=r*q := by
    apply (ann _).mp
    rintro x ⟨p,hp,pu,pp,s,rfl⟩
    rw [← mul_assoc, mul_assoc p s]
    exact kill _ ⟨p,hp,pu,pp,s*r,rfl⟩
  have cq : CP q := by
    refine ⟨hq,fun r => ?_⟩
    have eq := congrArg star (right (star r))
    rw [star_mul,star_mul,hq.2,star_star,mul_assoc,right r] at eq
    exact eq.symm
  have cn : CP (1-q) := by
    refine ⟨⟨?_,by simp [hq.2]⟩,fun r => ?_⟩
    · rw [sub_mul,one_mul,mul_sub,mul_one,hq.1,sub_self,sub_zero]
    rw [sub_mul,mul_sub,mul_one,one_mul,cq.2]
  have pq (x : R) (hx : Pr x) (xu : x*u=x) (px : P x) : x*q=0 :=
    kill x ⟨x,hx,xu,px,1,(mul_one x).symm⟩
  refine ⟨u*(1-q),u*q,cutCP hu cn,cutCP hu cq,?_,?_,
    cutBelow hu.1 cn,cutBelow hu.1 cq,?_,?_⟩
  · rw [← mul_add,sub_add_cancel,mul_one]
  · rw [← mul_assoc,cutBelow hu.1 cn,mul_assoc,sub_mul,one_mul,hq.1,sub_self,mul_zero]
  · intro x k
    have eq : q*x=x := by
      apply (ann _).mp
      rintro y ⟨p,hp,pu,pp,s,rfl⟩
      apply k p hp _ pp s
      rw [← mul_assoc,pu,mul_sub,mul_one,pq _ hp pu pp,sub_zero]
    rw [mul_assoc,sub_mul,one_mul,eq,sub_self,mul_zero]
  · intro x hx xb px
    have xu := transP xb (cutBelow hu.1 cq)
    rw [← mul_assoc,xu,pq _ hx xu px] at xb
    exact xb.symm

private theorem richP {P : R → Prop} (det : Det u P)
    (sub : ∀ p c, Pr p → CP c → P p → P (p*c)) : Rich u P := by
  intro c hc cu nc
  by_contra no
  apply nc
  rw [← cu,hc.2]
  apply det
  intro p hp _ pp r
  rw [mul_assoc,← hc.2 r,← mul_assoc]
  have z : p*c=0 := by
    by_contra ne
    exact no ⟨p*c,cut hp hc,by rw [mul_assoc,hc.1.1],sub p c hp hc pp,ne⟩
  rw [z,zero_mul]

private theorem cutFin (hp : Pr p) (hc : CP c) (f : FinPr p) : FinPr (p*c) := by
  intro v left right sq
  have k : p*(p*c)=p*c := by rw [← mul_assoc,hp.1]
  have pv : p*v=v := by
    calc
      _ = p*(p*c)*v := by rw [mul_assoc,left]
      _ = v := by rw [k,left]
  have vp := transP right (cutBelow hp hc)
  let b := p-p*c
  have bv : b*v=0 := by rw [show b = p-p*c from rfl,sub_mul,pv,left,sub_self]
  have vb : v*b=0 := by rw [show b = p-p*c from rfl,mul_sub,vp,right,sub_self]
  have bb : b*b=b := by
    unfold b
    rw [mul_sub,sub_mul,sub_mul,hp.1,k,cutBelow hp hc,(cut hp hc).1,sub_self,sub_zero]
  have sb : star b=b := by rw [show b = p-p*c from rfl,star_sub,hp.2,(cut hp hc).2]
  have bsv : b*star v=0 := by simpa [sb] using congrArg star vb
  have svb : star v*b=0 := by simpa [sb] using congrArg star bv
  have pp : p*c+b=p := by unfold b; noncomm_ring
  have eq := f (v+b) (by rw [mul_add,pv]; unfold b; rw [mul_sub,hp.1,k])
    (by rw [add_mul,vp]; unfold b; rw [sub_mul,hp.1,cutBelow hp hc]) (by
      rw [star_add,sb,add_mul,mul_add,mul_add,sq,svb,bv,bb,add_zero,zero_add,pp])
  rw [star_add,sb,add_mul,mul_add,mul_add,vb,bsv,bb,add_zero,zero_add] at eq
  exact add_right_cancel (eq.trans pp.symm)

private theorem finiteAll (hu : CP u)
    (det : Det u (fun p => CP p ∧ FinPr p)) : FinPr u := by
  intro v hv vh sq
  have goal : u*(u-v*star v)=0 := by
    apply det
    rintro p hp pu ⟨cp,fp⟩ r
    have eq := fp (p*v) (by rw [← mul_assoc,hp.1])
      (by rw [mul_assoc,← cp.2 v,← mul_assoc,hp.1]) (by
        rw [star_mul,hp.2,← mul_assoc,mul_assoc (star v),hp.1,←cp.2 (star v),
          mul_assoc,sq,pu])
    rw [star_mul,hp.2,← mul_assoc, mul_assoc p v,
      mul_assoc p (v*star v), ← cp.2 (v*star v), ← mul_assoc, hp.1] at eq
    have t := eq
    rw [cp.2 r,mul_assoc,mul_sub,pu,t,sub_self,mul_zero]
  rw [mul_sub,hu.1.1,←mul_assoc,hv] at goal
  exact (sub_eq_zero.mp goal).symm

theorem OMA.solution : type_of% @OMA.S_mo_421980_c2.main := by
  intro R _ _ h
  have one : CP (1:R) := ⟨⟨one_mul _,star_one _⟩,fun x => by simp⟩
  obtain ⟨a,x,ca,cx,ax,az,_,_,da,nx⟩ := separate h one Ab
  obtain ⟨y,d,cy,cd,yd,yz,yx,dx,dy,nd⟩ := separate h cx FinPr
  obtain ⟨b,c,cb,cc,bc,bz,by',cy',db,nc⟩ :=
    separate h cy (fun p => CP p ∧ FinPr p)
  have cross {r s t : R} (h : r*s=0) (g : t*s=t) (cs : CP s) : r*t=0 := by
    calc
      _ = r*(t*s) := by rw [g]
      _ = 0 := by rw [← cs.2 t,← mul_assoc,h,zero_mul]
  have downward {u v : R} (g : v*u=v) (f : Rich u FinPr) : Rich v FinPr :=
    fun p hp pv => f p hp (transP pv g)
  have ya : Rich y FinPr := richP dy fun _ _ hp hc => cutFin hp hc
  refine ⟨a,b,c,d,ca,cb,cc,cd,?_,cross az (transP by' yx) cx,
    cross az (transP cy' yx) cx,cross az dx cx, bz,?_,?_,?_,?_,?_,
    downward by' ya,downward cy' ya,finiteAll cb db,nc,nd⟩
  · rw [add_assoc a b c,bc,add_assoc,yd,ax]
  · rw [cb.2]; exact cross ((cy.2 d).symm.trans yz) by' cy
  · rw [cc.2]; exact cross ((cy.2 d).symm.trans yz) cy' cy
  · apply richP da
    intro p t hp ht ab q hq qp v pv vp
    have pt := cutBelow hp ht
    exact ab q hq (transP qp pt) v (by
      calc
        _ = p*(p*t)*v := by rw [mul_assoc,pv]
        _ = v := by rw [← mul_assoc,hp.1,pv]) (transP vp pt)
  · exact fun p hp pb => nx p hp (transP pb (transP by' yx))
  · exact fun p hp pc => nx p hp (transP pc (transP cy' yx))
