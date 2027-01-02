import OMAStatements.S_mo_128476_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_128476_c2

variable {K : Type} [Field K] {n : ℕ}

private def invM (m : Mat K) : Mat K := ((m.2.2,-m.1.2),(-m.2.1,m.1.1))

private def comp (m l : Mat K) : Mat K :=
  ((m.1.1*l.1.1+m.1.2*l.2.1,m.1.1*l.1.2+m.1.2*l.2.2),
   (m.2.1*l.1.1+m.2.2*l.2.1,m.2.1*l.1.2+m.2.2*l.2.2))

private theorem opposite {a b : Pt K} (h : br a b ≠ 0) : br b a ≠ 0 := by
  rw [show br b a = - br a b by unfold br;ring]
  exact neg_ne_zero.mpr h

private def normal (X : Config K n) : Mat K :=
  ((X.b.2 * br X.c X.a, -X.b.1 * br X.c X.a),
   (X.a.2 * br X.c X.b, -X.a.1 * br X.c X.b))

private theorem normalizes (X : Config K n) (h : valid X) : orbit X (rep (coord X)) := by
  obtain ⟨ab,ca,cb,p,_⟩ := h
  have H (x : Pt K) : act (normal X) x = (br x X.b * br X.c X.a,br x X.a * br X.c X.b) := by
    apply Prod.ext <;> simp [act,br,normal] <;> ring
  have z (a : Pt K) : br a a = 0 := by unfold br;ring
  refine ⟨normal X,?_,?_,?_,?_,?_⟩
  · rw [show det (normal X) = br X.b X.a * br X.c X.a * br X.c X.b by
      simp [normal,det,br];ring]
    exact mul_ne_zero (mul_ne_zero (opposite ab) ca) cb
  · refine ⟨_,mul_ne_zero ab ca,?_⟩
    simp [H,rep,z]
  · refine ⟨_,mul_ne_zero (opposite ab) cb,?_⟩
    simp [H,rep,z]
  · refine ⟨_,mul_ne_zero cb ca,?_⟩
    simp [H,rep,mul_comm]
  · intro i
    have d := mul_ne_zero (p i).1 cb
    refine ⟨_,d,?_⟩
    rw [H]
    simp [rep,coord,mul_div_cancel₀ _ d]

private theorem transform {m : Mat K} {x y u v : Pt K} {s t : K}
    (hx : act m x = (s*u.1,s*u.2)) (hy : act m y = (t*v.1,t*v.2)) :
    det m * br x y = s*t*br u v := by
  calc
    _ = br (act m x) (act m y) := by simp [act,br,det];ring
    _ = _ := by rw [hx,hy];simp [br];ring

private theorem sep {m : Mat K} (hm : det m ≠ 0) {x y u v : Pt K}
    (hx : moves m x u) (hy : moves m y v) (d : br x y ≠ 0) : br u v ≠ 0 := by
  obtain ⟨s,_,hs⟩ := hx
  obtain ⟨t,_,ht⟩ := hy
  intro e
  apply mul_ne_zero hm d
  rw [transform (u:=u) (v:=v) hs ht,e,mul_zero]

private theorem params (X : Config K n) (h : valid X) : free (coord X) := by
  obtain ⟨m,hm,_,b,c,p⟩ := normalizes X h
  constructor
  · intro i
    have f := h.2.2.2.1 i
    have B := sep hm (p i) b f.2.1
    have C := sep hm (p i) c f.2.2
    simp [rep,br,sub_eq_zero] at B C
    exact ⟨B,C⟩
  · intro i j e
    by_contra ne
    have q := sep hm (p i) (p j) (h.2.2.2.2 i j ne)
    simp [rep,br,e] at q

private theorem matchRep {m l : Mat K} (hl : det l ≠ 0) {x y p : Pt K}
    (a : moves m x p) (b : moves l y p) : moves (comp (invM l) m) x y := by
  obtain ⟨s,hs,hx⟩ := a
  obtain ⟨t,ht,hy⟩ := b
  refine ⟨s/t*det l,mul_ne_zero (div_ne_zero hs ht) hl,?_⟩
  have u : act m x = (s/t*(act l y).1,s/t*(act l y).2) := by
    rw [hx,hy]
    apply Prod.ext <;> simp only <;> field_simp
  have compAct (a b : Mat K) : act (comp a b) x = act a (act b x) := by
    apply Prod.ext <;> simp [act,comp] <;> ring
  rw [compAct,u]
  apply Prod.ext <;> simp [act,invM,det,br] <;> ring

private theorem fromRep (X Y Z : Config K n) (a : orbit X Z) (b : orbit Y Z) :
    orbit X Y := by
  obtain ⟨m,hm,a,b',c,p⟩ := a
  obtain ⟨l,hl,u,v,w,q⟩ := b
  refine ⟨comp (invM l) m,?_,matchRep hl a u,matchRep hl b' v,
    matchRep hl c w,fun i => matchRep hl (p i) (q i)⟩
  rw [show det (comp (invM l) m) = det l * det m by simp [comp,invM,det,br];ring]
  exact mul_ne_zero hl hm

private theorem invariant {X Y : Config K n} (hX : valid X) (hY : valid Y)
    (o : orbit X Y) : coord X = coord Y := by
  obtain ⟨m,hm,⟨a,_,ha⟩,⟨b,_,hb⟩,⟨c,_,hc⟩,p⟩ := o
  funext i
  obtain ⟨t,_,hp⟩ := p i
  have d (Z : Config K n) (h : valid Z) : br (Z.p i) Z.a * br Z.c Z.b ≠ 0 :=
    mul_ne_zero (h.2.2.2.1 i).1 h.2.2.1
  unfold coord
  rw [div_eq_div_iff (d X hX) (d Y hY)]
  apply mul_left_cancel₀ (pow_ne_zero 2 hm)
  have pb := transform (u:=Y.p i) (v:=Y.b) hp hb
  have pa := transform (u:=Y.p i) (v:=Y.a) hp ha
  have ca := transform (u:=Y.c) (v:=Y.a) hc ha
  have cb := transform (u:=Y.c) (v:=Y.b) hc hb
  have r (x y z w : K) : (det m)^2 * (x*y*(z*w)) =
      det m * x * (det m * y) * z * w := by ring
  rw [r,mul_comm (br (Y.p i) Y.b * br Y.c Y.a),r,pb,ca,pa,cb]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_128476_c2.main := by
  intro K _ n
  refine ⟨fun X h => ⟨fun i => mul_ne_zero (h.2.2.2.1 i).1 h.2.2.1,
    params X h,normalizes X h⟩,?_,?_⟩
  · rintro u ⟨hu,inj⟩
    constructor
    · refine ⟨?_,?_,?_,?_,?_⟩
      · simp [br,rep]
      · simp [br,rep]
      · simp [br,rep]
      · intro i
        simp [rep,br,sub_eq_zero,(hu i).1,(hu i).2]
      · intro i j ne
        simp [rep,br,sub_eq_zero,show u i ≠ u j from fun e => ne (inj e)]
    · funext i
      simp [coord,rep,br]
  · intro X Y h k
    refine ⟨invariant h k,fun e => ?_⟩
    have f := normalizes X h
    rw [e] at f
    exact fromRep X Y _ f (normalizes Y k)

