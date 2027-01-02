import OMAStatements.S_mo_485000_c2
open OMA.S_mo_485000_c2 CategoryTheory
namespace DayHigher

variable {A G H K : Type} [AddCommGroup A] [AddCommGroup G] [AddCommGroup H]
  [AddCommGroup K] (f : A →+ G) (g : A →+ H)

private lemma mapcrit :
    (proj f g).IsEquivalence ↔ ∀ a, f a = 0 → g a = 0 → a = 0 := by
  constructor
  · intro E a ha hb
    let X : Arrow f g := ⟨0⟩
    let r : X ⟶ X := ⟨(a,-a), by simp [X, slide,ha,hb]⟩
    have e : r = 𝟙 X := (proj f g).map_injective (Subsingleton.elim _ _)
    exact congrArg (fun t : X ⟶ X => t.val.1) e
  · intro h
    have inj : Function.Injective (slide f g) := by
      apply (injective_iff_map_eq_zero _).mpr
      rintro ⟨a,b⟩ e
      have t : a+b = 0 := congrArg Prod.fst e
      have t₁ : -f a = 0 := congrArg (fun z => z.2.1) e
      have t₂ : -g b = 0 := congrArg (fun z => z.2.2) e
      have eb : b = -a := by rw [← zero_sub, ← t]; abel
      subst b
      have ea := h a (neg_eq_zero.mp t₁) (by simpa using t₂)
      simp [ea]
    refine ⟨⟨?_⟩,⟨?_⟩,⟨?_⟩⟩
    · intro x y u v _
      exact Subtype.ext (inj (u.property.trans v.property.symm))
    · intro x y i
      have hxy : q f g y.val = q f g x.val := (Discrete.eq_of_hom i).symm
      obtain ⟨t, ht⟩ := AddMonoidHom.mem_range.mp
        (QuotientAddGroup.eq_iff_sub_mem.mp hxy : y.val - x.val ∈ (slide f g).range)
      exact ⟨⟨t,ht⟩,Subsingleton.elim _ _⟩
    · intro Y
      obtain ⟨z,hz⟩ := QuotientAddGroup.mk'_surjective (slide f g).range Y.as
      exact ⟨⟨z⟩,⟨Discrete.eqToIso hz⟩⟩

private lemma inject (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (band f g) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro r hr
  obtain ⟨⟨a,b⟩, h⟩ := AddMonoidHom.mem_range.mp
    ((QuotientAddGroup.eq_zero_iff (N := (slide f g).range) (r,0,0)).mp hr)
  have t : a+b = r := congrArg Prod.fst h
  have t₁ : -f a = 0 := congrArg (fun z => z.2.1) h
  have t₂ : -g b = 0 := congrArg (fun z => z.2.2) h
  rw [← t, hf ((neg_eq_zero.mp t₁).trans (map_zero f).symm),
    hg ((neg_eq_zero.mp t₂).trans (map_zero g).symm), zero_add]

private def L : G →+ Day f g :=
  (q f g).comp ((AddMonoidHom.inr _ _).comp (AddMonoidHom.inl _ _))

private def R : H →+ Day f g :=
  (q f g).comp ((AddMonoidHom.inr _ _).comp (AddMonoidHom.inr _ _))

private lemma lband (a : A) : L f g (f a) = band f g a := by
  symm
  change q f g (a,0,0) = q f g (0,f a,0)
  exact QuotientAddGroup.eq_iff_sub_mem.mpr
    (AddMonoidHom.mem_range.mpr ⟨(a,0),by simp [slide]⟩)

private lemma rband (a : A) : R f g (g a) = band f g a := by
  symm
  change q f g (a,0,0) = q f g (0,0,g a)
  exact QuotientAddGroup.eq_iff_sub_mem.mpr
    (AddMonoidHom.mem_range.mpr ⟨(0,a),by simp [slide]⟩)

private lemma disp (a : A) (x : G) (y : H) :
    q f g (a,x,y) = band f g a + L f g x + R f g y := by
  change q f g (a,x,y) = q f g (a,0,0) + q f g (0,x,0) + q f g (0,0,y)
  rw [← map_add, ← map_add]
  simp

private lemma cover (w : Day f g) : ∃ a x y, q f g (a,x,y) = w := by
  obtain ⟨⟨a,x,y⟩,e⟩ := QuotientAddGroup.mk'_surjective (slide f g).range w
  exact ⟨a,x,y,e⟩

private lemma descend (h : A →+ K) (u : G →+ K) (v : H →+ K) :
    ((∀ a, u (f a) = h a) ∧ (∀ a, v (g a) = h a)) ↔
      ∃! t : Day f g →+ K, ∀ a x y, t (q f g (a,x,y)) = h a + u x + v y := by
  constructor
  · rintro ⟨hu,hv⟩
    let φ := (h.coprod (u.coprod v))
    have hn : (slide f g).range ≤ φ.ker := by
      rintro _ ⟨⟨a,b⟩,rfl⟩
      apply AddMonoidHom.mem_ker.mpr
      change h (a+b) + (u (-f a) + v (-g b)) = 0
      rw [map_add,map_neg,map_neg,hu,hv]
      abel
    let t := QuotientAddGroup.lift _ φ hn
    have ht (a : A) (x : G) (y : H) : t (q f g (a,x,y)) = h a + u x + v y := by
      change h a + (u x + v y) = _
      exact (add_assoc ..).symm
    refine ⟨t,ht,?_⟩
    intro t' ht'
    apply AddMonoidHom.ext
    intro w
    obtain ⟨a,x,y,rfl⟩ := cover f g w
    rw [ht',ht]
  · rintro ⟨t,ht,-⟩
    constructor
    · intro a
      have e : q f g (0,f a,0) = q f g (a,0,0) := lband f g a
      simpa only [ht,map_zero,add_zero,zero_add] using congrArg t e
    · intro a
      have e : q f g (0,0,g a) = q f g (a,0,0) := rband f g a
      simpa only [ht,map_zero,add_zero,zero_add] using congrArg t e

private lemma unitL :
    ∃ e : Day (rep A) g ≃+ H, ∀ r a y, e (q (rep A) g (r,a,y)) = g (r+a) + y := by
  obtain ⟨u,hu,_⟩ := (descend (rep A) g g g (rep H)).mp ⟨fun _ => rfl,fun _ => rfl⟩
  have li : Function.LeftInverse (R (rep A) g) u := by
    intro w
    obtain ⟨r,a,y,rfl⟩ := cover (rep A) g w
    have h : L (rep A) g a = band (rep A) g a := lband (rep A) g a
    rw [hu,disp,map_add,map_add,rband,rband,h]
    rfl
  have ri : Function.RightInverse (R (rep A) g) u := by
    intro y
    change u (q (rep A) g (0,0,y)) = y
    rw [hu,map_zero,zero_add,zero_add]
    rfl
  refine ⟨⟨⟨u,R (rep A) g,li,ri⟩,map_add u⟩,?_⟩
  intro r a y
  change u (q (rep A) g (r,a,y)) = _
  rw [hu,map_add]
  rfl

private lemma flip :
    ∃ e : Day f g ≃+ Day g f, ∀ a x y, e (q f g (a,x,y)) = q g f (a,y,x) := by
  have way {S T : Type} [AddCommGroup S] [AddCommGroup T] (u : A →+ S) (v : A →+ T) :
      ∃ t : Day u v →+ Day v u, ∀ a x y, t (q u v (a,x,y)) = q v u (a,y,x) := by
    obtain ⟨t,ht,_⟩ := (descend u v (band v u) (R v u) (L v u)).mp
      ⟨rband v u,lband v u⟩
    refine ⟨t,fun a x y => ?_⟩
    rw [ht,disp]
    abel
  obtain ⟨u,hu⟩ := way f g
  obtain ⟨v,hv⟩ := way g f
  refine ⟨⟨⟨u,v,?_,?_⟩,map_add u⟩,hu⟩
  · intro w
    obtain ⟨a,x,y,rfl⟩ := cover f g w
    rw [hu,hv]
  · intro w
    obtain ⟨a,y,x,rfl⟩ := cover g f w
    rw [hv,hu]

private lemma extend (h : A →+ K) (u : G →+ K) (v : H →+ K)
    (hu : ∀ a, u (f a) = h a) (hv : ∀ a, v (g a) = h a) :
    ∃ t : Day f g →+ K, (∀ a, t (band f g a) = h a) ∧
      (∀ x, t (L f g x) = u x) ∧ (∀ y, t (R f g y) = v y) := by
  obtain ⟨t,ht,_⟩ := (descend f g h u v).mp ⟨hu,hv⟩
  refine ⟨t,fun a => ?_,fun x => ?_,fun y => ?_⟩
  · change t (q f g (a,0,0)) = _
    simpa only [map_zero,add_zero] using ht a 0 0
  · change t (q f g (0,x,0)) = _
    simpa only [map_zero,add_zero,zero_add] using ht 0 x 0
  · change t (q f g (0,0,y)) = _
    simpa only [map_zero,add_zero,zero_add] using ht 0 0 y

set_option maxHeartbeats 800000 in
private lemma assocDay (h : A →+ K) :
    ∃ e : Day (band f g) h ≃+ Day f (band g h), ∀ r a x y z,
      e (q (band f g) h (r,q f g (a,x,y),z)) =
        q f (band g h) (r+a,x,q g h (0,y,z)) := by
  obtain ⟨u,ub,ul,ur⟩ := extend (K := Day f (band g h)) f g (band f (band g h)) (L f (band g h))
    ((R f (band g h)).comp (L g h)) (lband f (band g h)) (by
      intro a
      rw [AddMonoidHom.comp_apply,lband,rband])
  obtain ⟨t,tb,tl,tr⟩ := extend (K := Day f (band g h)) (band f g) h (band f (band g h)) u
    ((R f (band g h)).comp (R g h)) ub (by
      intro a
      rw [AddMonoidHom.comp_apply,rband,rband])
  obtain ⟨v,vb,vl,vr⟩ := extend (K := Day (band f g) h) g h (band (band f g) h)
    ((L (band f g) h).comp (R f g)) (R (band f g) h) (by
      intro a
      rw [AddMonoidHom.comp_apply,rband,lband]) (rband (band f g) h)
  obtain ⟨s,sb,sl,sr⟩ := extend (K := Day (band f g) h) f (band g h) (band (band f g) h)
    ((L (band f g) h).comp (L f g)) v (by
      intro a
      rw [AddMonoidHom.comp_apply,lband,lband]) vb
  have li : Function.LeftInverse s t := by
    intro w
    obtain ⟨r,d,z,rfl⟩ := cover (band f g) h w
    obtain ⟨a,x,y,rfl⟩ := cover f g d
    simp only [disp,map_add,tb,tl,tr,ul,ur,sb,sl,sr,vl,vr,AddMonoidHom.comp_apply,
      lband]
  have ri : Function.RightInverse s t := by
    intro w
    obtain ⟨r,x,d,rfl⟩ := cover f (band g h) w
    obtain ⟨a,y,z,rfl⟩ := cover g h d
    simp only [disp,map_add,tb,tl,tr,ul,ur,sb,sl,sr,vl,vr,AddMonoidHom.comp_apply,
      rband]
  refine ⟨⟨⟨t,s,li,ri⟩,map_add t⟩,?_⟩
  intro r a x y z
  change t (q (band f g) h (r,q f g (a,x,y),z)) = _
  simp only [disp,map_add,map_zero,tb,tl,tr,ul,ur,AddMonoidHom.comp_apply,lband]
  abel

end DayHigher

open DayHigher

theorem OMA.solution : type_of% @OMA.S_mo_485000_c2.main := by
  intro A G H _ _ _ f g
  refine ⟨mapcrit f g, inject f g, ?_, unitL g, ?_, unitL (rep A), DayHigher.flip f g, ?_⟩
  · intro K _ h u v
    exact descend f g h u v
  · obtain ⟨s,hs⟩ := DayHigher.flip f (rep A)
    obtain ⟨l,hl⟩ := unitL f
    refine ⟨s.trans l,fun r x b => ?_⟩
    rw [AddEquiv.trans_apply,hs,hl]
  · intro K _ h
    exact assocDay f g h
