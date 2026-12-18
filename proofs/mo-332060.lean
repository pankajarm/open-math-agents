import OMAStatements.S_mo_332060

namespace OMA.S_mo_332060

/-! ### Part 0: Basic `AbGrp` and `AbHom` Lemmas -/

private lemma add_zero (G : AbGrp) (x : G.Carrier) : G.add x G.zero = x := by
  rw [G.add_comm, G.zero_add]

private lemma neg_add (G : AbGrp) (x : G.Carrier) : G.add (G.neg x) x = G.zero := by
  rw [G.add_comm, G.add_neg]

private lemma add_left_cancel (G : AbGrp) {a b c : G.Carrier} (h : G.add a b = G.add a c) : b = c := by
  have h1 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, neg_add, G.zero_add, G.zero_add] at h1
  exact h1

private lemma add_right_cancel (G : AbGrp) {a b c : G.Carrier} (h : G.add a c = G.add b c) : a = b := by
  rw [G.add_comm a c, G.add_comm b c] at h
  exact add_left_cancel G h

private lemma neg_zero (G : AbGrp) : G.neg G.zero = G.zero := by
  have h : G.add G.zero (G.neg G.zero) = G.add G.zero G.zero := by
    rw [G.add_neg, G.zero_add]
  exact add_left_cancel G h

private lemma neg_neg (G : AbGrp) (x : G.Carrier) : G.neg (G.neg x) = x := by
  have h : G.add (G.neg x) (G.neg (G.neg x)) = G.add (G.neg x) x := by
    rw [G.add_neg, neg_add]
  exact add_left_cancel G h

private lemma neg_add_distrib (G : AbGrp) (x y : G.Carrier) :
    G.neg (G.add x y) = G.add (G.neg x) (G.neg y) := by
  have h : G.add (G.add x y) (G.neg (G.add x y)) = G.add (G.add x y) (G.add (G.neg x) (G.neg y)) := by
    rw [G.add_neg, G.add_assoc, ← G.add_assoc y, G.add_comm y (G.neg x), G.add_assoc (G.neg x),
      G.add_neg, add_zero, G.add_neg]
  exact add_left_cancel G h

private lemma sub_eq_zero_iff (G : AbGrp) (x y : G.Carrier) :
    G.add x (G.neg y) = G.zero ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (fun z => G.add z y) h
    rw [G.add_assoc, neg_add, add_zero, G.zero_add] at h1
    exact h1
  · intro h; subst h; exact G.add_neg x

private lemma hom_map_zero {A B : AbGrp} (f : AbHom A B) : f.fn A.zero = B.zero := by
  have h : B.add (f.fn A.zero) (f.fn A.zero) = B.add (f.fn A.zero) B.zero := by
    rw [← f.map_add, A.zero_add, add_zero]
  exact add_left_cancel B h

private lemma hom_map_neg {A B : AbGrp} (f : AbHom A B) (x : A.Carrier) :
    f.fn (A.neg x) = B.neg (f.fn x) := by
  have h : B.add (f.fn x) (f.fn (A.neg x)) = B.add (f.fn x) (B.neg (f.fn x)) := by
    rw [← f.map_add, A.add_neg, hom_map_zero, B.add_neg]
  exact add_left_cancel B h

private lemma quot_eq_iff {α : Type u} {r : α → α → Prop}
    (hrefl : ∀ x, r x x) (hsym : ∀ x y, r x y → r y x) (htrans : ∀ x y z, r x y → r y z → r x z)
    (a b : α) : Quot.mk r a = Quot.mk r b ↔ r a b := by
  constructor
  · intro h
    let hf : Quot r → Prop := Quot.lift (fun x => r a x) (fun x y hxy =>
      propext ⟨fun hax => htrans a x y hax hxy, fun hay => htrans a y x hay (hsym x y hxy)⟩)
    have ha : hf (Quot.mk r a) := hrefl a
    rw [h] at ha
    exact ha
  · exact Quot.sound

private def quotLift2 {α : Type u} {β : Type v} {γ : Type w}
    {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β → γ)
    (h1 : ∀ a b1 b2, s b1 b2 → f a b1 = f a b2)
    (h2 : ∀ a1 a2 b, r a1 a2 → f a1 b = f a2 b) :
    Quot r → Quot s → γ :=
  Quot.lift (fun a => Quot.lift (f a) (h1 a))
    (fun a1 a2 ha => funext fun qb => Quot.inductionOn qb (fun b => h2 a1 a2 b ha))


/-! ### Part 1: Short Five Lemma and Baer Sum on `Ext1 A G` -/

private lemma short_five {A G : AbGrp} (e1 e2 : AbExt A G) (φ : ExtHom e1 e2) :
    IsInj φ.hom ∧ IsSurj φ.hom := by
  constructor
  · intro x y hxy
    have hdiff : φ.hom.fn (e1.E.add x (e1.E.neg y)) = e2.E.zero := by
      rw [φ.hom.map_add, hom_map_neg, hxy, e2.E.add_neg]
    have hp : e1.p.fn (e1.E.add x (e1.E.neg y)) = A.zero := by
      rw [← φ.comm_p, hdiff, hom_map_zero]
    obtain ⟨g, hg⟩ := (e1.exact _).mp hp
    have hig : e2.i.fn g = e2.E.zero := by
      rw [← φ.comm_i, hg, hdiff]
    have hg0 : g = G.zero := e2.i_inj g G.zero (hig.trans (hom_map_zero e2.i).symm)
    rw [hg0, hom_map_zero] at hg
    exact (sub_eq_zero_iff e1.E x y).mp hg.symm
  · intro y
    obtain ⟨x, hx⟩ := e1.p_surj (e2.p.fn y)
    have hp : e2.p.fn (e2.E.add y (e2.E.neg (φ.hom.fn x))) = A.zero := by
      rw [e2.p.map_add, hom_map_neg, φ.comm_p, hx, A.add_neg]
    obtain ⟨g, hg⟩ := (e2.exact _).mp hp
    refine ⟨e1.E.add x (e1.i.fn g), ?_⟩
    rw [φ.hom.map_add, φ.comm_i, hg, e2.E.add_comm (φ.hom.fn x), e2.E.add_assoc,
      neg_add, add_zero]

private def extHomRefl {A G : AbGrp} (e : AbExt A G) : ExtHom e e where
  hom := { fn := id, map_add := fun _ _ => rfl }
  comm_i := fun _ => rfl
  comm_p := fun _ => rfl

private def extHomComp {A G : AbGrp} {e1 e2 e3 : AbExt A G}
    (f : ExtHom e1 e2) (g : ExtHom e2 e3) : ExtHom e1 e3 where
  hom := {
    fn := fun x => g.hom.fn (f.hom.fn x)
    map_add := fun x y => by rw [f.hom.map_add, g.hom.map_add]
  }
  comm_i := fun a => by dsimp only; rw [f.comm_i, g.comm_i]
  comm_p := fun x => by dsimp only; rw [g.comm_p, f.comm_p]

private noncomputable def extHomInv {A G : AbGrp} {e1 e2 : AbExt A G} (φ : ExtHom e1 e2) :
    ExtHom e2 e1 :=
  let hsf := short_five e1 e2 φ
  let invFn : e2.E.Carrier → e1.E.Carrier := fun y => Classical.choose (hsf.2 y)
  have hright : ∀ y, φ.hom.fn (invFn y) = y := fun y => Classical.choose_spec (hsf.2 y)
  { hom := {
      fn := invFn
      map_add := fun y1 y2 => hsf.1 _ _ (by rw [hright, φ.hom.map_add, hright, hright])
    }
    comm_i := fun g => hsf.1 _ _ (by rw [hright, φ.comm_i])
    comm_p := fun y => by rw [← φ.comm_p, hright] }

private lemma extEquiv_refl (A G : AbGrp) (e : AbExt A G) : ExtEquiv A G e e :=
  ⟨extHomRefl e⟩

private lemma extEquiv_symm (A G : AbGrp) (e1 e2 : AbExt A G) (h : ExtEquiv A G e1 e2) :
    ExtEquiv A G e2 e1 :=
  let ⟨φ⟩ := h; ⟨extHomInv φ⟩

private lemma extEquiv_trans (A G : AbGrp) (e1 e2 e3 : AbExt A G)
    (h1 : ExtEquiv A G e1 e2) (h2 : ExtEquiv A G e2 e3) : ExtEquiv A G e1 e3 :=
  let ⟨φ1⟩ := h1; let ⟨φ2⟩ := h2; ⟨extHomComp φ1 φ2⟩

private abbrev FiberProd {A G : AbGrp} (e1 e2 : AbExt A G) : Type :=
  { q : e1.E.Carrier × e2.E.Carrier // e1.p.fn q.1 = e2.p.fn q.2 }

private lemma baerRel_refl {A G : AbGrp} (e1 e2 : AbExt A G) (q : FiberProd e1 e2) :
    BaerRel e1 e2 q q :=
  ⟨G.zero, by rw [hom_map_zero, add_zero], by rw [hom_map_zero, neg_zero, add_zero]⟩

private lemma baerRel_symm {A G : AbGrp} (e1 e2 : AbExt A G) (q1 q2 : FiberProd e1 e2)
    (h : BaerRel e1 e2 q1 q2) : BaerRel e1 e2 q2 q1 := by
  obtain ⟨g, h1, h2⟩ := h
  refine ⟨G.neg g, ?_, ?_⟩
  · rw [h1, hom_map_neg, e1.E.add_assoc, e1.E.add_neg, add_zero]
  · rw [h2, hom_map_neg, neg_neg, e2.E.add_assoc, neg_add, add_zero]

private lemma baerRel_trans {A G : AbGrp} (e1 e2 : AbExt A G) (q1 q2 q3 : FiberProd e1 e2)
    (h12 : BaerRel e1 e2 q1 q2) (h23 : BaerRel e1 e2 q2 q3) : BaerRel e1 e2 q1 q3 := by
  obtain ⟨g1, ha1, hb1⟩ := h12
  obtain ⟨g2, ha2, hb2⟩ := h23
  refine ⟨G.add g1 g2, ?_, ?_⟩
  · rw [ha2, ha1, e1.i.map_add, e1.E.add_assoc]
  · rw [hb2, hb1, e2.i.map_add, neg_add_distrib, e2.E.add_assoc]

private def baerAddAux {A G : AbGrp} (e1 e2 : AbExt A G)
    (q1 q2 : FiberProd e1 e2) : FiberProd e1 e2 :=
  ⟨(e1.E.add q1.1.1 q2.1.1, e2.E.add q1.1.2 q2.1.2), by
    rw [e1.p.map_add, e2.p.map_add, q1.2, q2.2]⟩

private def baerNegAux {A G : AbGrp} (e1 e2 : AbExt A G)
    (q : FiberProd e1 e2) : FiberProd e1 e2 :=
  ⟨(e1.E.neg q.1.1, e2.E.neg q.1.2), by
    rw [hom_map_neg, hom_map_neg, q.2]⟩

private def baerZeroAux {A G : AbGrp} (e1 e2 : AbExt A G) : FiberProd e1 e2 :=
  ⟨(e1.E.zero, e2.E.zero), by rw [hom_map_zero, hom_map_zero]⟩

private def baerGrp {A G : AbGrp} (e1 e2 : AbExt A G) : AbGrp where
  Carrier := Quot (BaerRel e1 e2)
  zero := Quot.mk _ (baerZeroAux e1 e2)
  add := quotLift2
    (fun q1 q2 => Quot.mk _ (baerAddAux e1 e2 q1 q2))
    (fun q1 q2 q2' ⟨g, h1, h2⟩ => Quot.sound ⟨g,
      by dsimp only [baerAddAux]; rw [h1, e1.E.add_assoc],
      by dsimp only [baerAddAux]; rw [h2, e2.E.add_assoc]⟩)
    (fun q1 q1' q2 ⟨g, h1, h2⟩ => Quot.sound ⟨g,
      by dsimp only [baerAddAux]; rw [h1, e1.E.add_assoc, e1.E.add_comm (e1.i.fn g), ← e1.E.add_assoc],
      by dsimp only [baerAddAux]; rw [h2, e2.E.add_assoc, e2.E.add_comm (e2.E.neg (e2.i.fn g)), ← e2.E.add_assoc]⟩)
  neg := Quot.lift
    (fun q => Quot.mk _ (baerNegAux e1 e2 q))
    (fun q1 q2 ⟨g, h1, h2⟩ => Quot.sound ⟨G.neg g,
      by dsimp only [baerNegAux]; rw [h1, neg_add_distrib, hom_map_neg],
      by dsimp only [baerNegAux]; rw [h2, neg_add_distrib, hom_map_neg]⟩)
  add_assoc := fun x y z =>
    Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c =>
      congrArg (Quot.mk _) (Subtype.ext (Prod.ext (e1.E.add_assoc _ _ _) (e2.E.add_assoc _ _ _)))
  add_comm := fun x y =>
    Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
      congrArg (Quot.mk _) (Subtype.ext (Prod.ext (e1.E.add_comm _ _) (e2.E.add_comm _ _)))
  zero_add := fun x => Quot.inductionOn x fun a =>
    congrArg (Quot.mk _) (Subtype.ext (Prod.ext (e1.E.zero_add _) (e2.E.zero_add _)))
  add_neg := fun x => Quot.inductionOn x fun a =>
    congrArg (Quot.mk _) (Subtype.ext (Prod.ext (e1.E.add_neg _) (e2.E.add_neg _)))

private def baerExt {A G : AbGrp} (e1 e2 : AbExt A G) : AbExt A G where
  E := baerGrp e1 e2
  i := {
    fn := fun g => Quot.mk _ ⟨(e1.i.fn g, e2.E.zero), by
      rw [(e1.exact _).mpr ⟨g, rfl⟩, hom_map_zero]⟩
    map_add := fun g1 g2 => congrArg (Quot.mk _) (Subtype.ext (Prod.ext (e1.i.map_add g1 g2) (e2.E.zero_add _).symm))
  }
  p := {
    fn := Quot.lift (fun q => e1.p.fn q.1.1) (fun q1 q2 ⟨g, h1, _⟩ => by
      rw [h1, e1.p.map_add, (e1.exact _).mpr ⟨g, rfl⟩, add_zero])
    map_add := fun x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b => e1.p.map_add a.1.1 b.1.1
  }
  i_inj := fun g1 g2 h => by
    have hrel := (quot_eq_iff (baerRel_refl e1 e2) (baerRel_symm e1 e2) (baerRel_trans e1 e2) _ _).mp h
    obtain ⟨g, h1, h2⟩ := hrel
    dsimp only at h1 h2
    rw [e2.E.zero_add] at h2
    have hg0 : g = G.zero := e2.i_inj g G.zero (by
      have hneg := congrArg e2.E.neg h2
      rw [neg_zero, neg_neg] at hneg
      rw [← hneg, hom_map_zero])
    rw [hg0, hom_map_zero, add_zero] at h1
    exact e1.i_inj g1 g2 h1.symm
  p_surj := fun a => by
    obtain ⟨x1, hx1⟩ := e1.p_surj a
    obtain ⟨x2, hx2⟩ := e2.p_surj a
    exact ⟨Quot.mk _ ⟨(x1, x2), hx1.trans hx2.symm⟩, hx1⟩
  exact := fun x => Quot.inductionOn x fun q => by
    constructor
    · intro hq
      have hp1 : e1.p.fn q.1.1 = A.zero := hq
      have hp2 : e2.p.fn q.1.2 = A.zero := q.2.symm.trans hp1
      obtain ⟨g1, hg1⟩ := (e1.exact _).mp hp1
      obtain ⟨g2, hg2⟩ := (e2.exact _).mp hp2
      refine ⟨G.add g1 g2, ?_⟩
      apply Quot.sound
      refine ⟨G.neg g2, ?_, ?_⟩
      · dsimp only; rw [e1.i.map_add, hom_map_neg, e1.E.add_assoc, e1.E.add_neg, add_zero, hg1]
      · dsimp only; rw [e2.E.zero_add, hom_map_neg, neg_neg, hg2]
    · rintro ⟨g, hg⟩
      have hrel := (quot_eq_iff (baerRel_refl e1 e2) (baerRel_symm e1 e2) (baerRel_trans e1 e2) _ _).mp hg
      obtain ⟨g', h1, _⟩ := hrel
      dsimp only at h1
      change e1.p.fn q.1.1 = A.zero
      rw [h1, e1.p.map_add, (e1.exact _).mpr ⟨g, rfl⟩, (e1.exact _).mpr ⟨g', rfl⟩, A.zero_add]

private def baerExtMap {A G : AbGrp} {e1 e1' e2 e2' : AbExt A G}
    (φ1 : ExtHom e1 e1') (φ2 : ExtHom e2 e2') : ExtHom (baerExt e1 e2) (baerExt e1' e2') where
  hom := {
    fn := Quot.lift
      (fun q => Quot.mk _ ⟨(φ1.hom.fn q.1.1, φ2.hom.fn q.1.2), by
        rw [φ1.comm_p, φ2.comm_p, q.2]⟩)
      (fun q1 q2 ⟨g, h1, h2⟩ => Quot.sound ⟨g,
        by dsimp only; rw [h1, φ1.hom.map_add, φ1.comm_i],
        by dsimp only; rw [h2, φ2.hom.map_add, hom_map_neg, φ2.comm_i]⟩)
    map_add := fun x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
      congrArg (Quot.mk _) (Subtype.ext (Prod.ext (φ1.hom.map_add _ _) (φ2.hom.map_add _ _)))
  }
  comm_i := fun g => congrArg (Quot.mk _) (Subtype.ext (Prod.ext (φ1.comm_i g) (hom_map_zero φ2.hom)))
  comm_p := fun x => Quot.inductionOn x fun q => φ1.comm_p q.1.1

private def negExt {A G : AbGrp} (e : AbExt A G) : AbExt A G where
  E := e.E
  i := {
    fn := fun g => e.E.neg (e.i.fn g)
    map_add := fun g1 g2 => by rw [e.i.map_add, neg_add_distrib]
  }
  p := e.p
  i_inj := fun g1 g2 h => e.i_inj g1 g2 (by have := congrArg e.E.neg h; rwa [neg_neg, neg_neg] at this)
  p_surj := e.p_surj
  exact := fun x => by
    rw [e.exact x]
    constructor
    · rintro ⟨g, hg⟩; exact ⟨G.neg g, by dsimp only; rw [hom_map_neg, neg_neg, hg]⟩
    · rintro ⟨g, hg⟩; exact ⟨G.neg g, by dsimp only at hg; rw [hom_map_neg, hg]⟩

private def negExtMap {A G : AbGrp} {e1 e2 : AbExt A G} (φ : ExtHom e1 e2) :
    ExtHom (negExt e1) (negExt e2) where
  hom := φ.hom
  comm_i := fun g => by dsimp only [negExt]; rw [hom_map_neg, φ.comm_i]
  comm_p := φ.comm_p

private def addExt1 {A G : AbGrp} : Ext1 A G → Ext1 A G → Ext1 A G :=
  quotLift2 (fun e1 e2 => Quot.mk _ (baerExt e1 e2))
    (fun e1 e2 e2' ⟨φ2⟩ => Quot.sound ⟨baerExtMap (extHomRefl e1) φ2⟩)
    (fun e1 e1' e2 ⟨φ1⟩ => Quot.sound ⟨baerExtMap φ1 (extHomRefl e2)⟩)

private def negExt1 {A G : AbGrp} : Ext1 A G → Ext1 A G :=
  Quot.lift (fun e => Quot.mk _ (negExt e))
    (fun e1 e2 ⟨φ⟩ => Quot.sound ⟨negExtMap φ⟩)

private lemma addExt1_comm {A G : AbGrp} (x y : Ext1 A G) : addExt1 x y = addExt1 y x :=
  Quot.inductionOn x fun e1 => Quot.inductionOn y fun e2 => Quot.sound ⟨{
    hom := {
      fn := Quot.lift (fun q => Quot.mk _ ⟨(q.1.2, q.1.1), q.2.symm⟩)
        (fun q1 q2 ⟨g, h1, h2⟩ => Quot.sound ⟨G.neg g,
          by dsimp only; rw [h2, hom_map_neg],
          by dsimp only; rw [h1, hom_map_neg, neg_neg]⟩)
      map_add := fun a b => Quot.inductionOn a fun _ => Quot.inductionOn b fun _ => rfl
    }
    comm_i := fun g => Quot.sound ⟨g,
      by dsimp only; exact (e2.E.zero_add _).symm,
      by dsimp only; exact (e1.E.add_neg _).symm⟩
    comm_p := fun a => Quot.inductionOn a fun q => q.2.symm
  }⟩

private lemma addExt1_assoc {A G : AbGrp} (x y z : Ext1 A G) :
    addExt1 (addExt1 x y) z = addExt1 x (addExt1 y z) :=
  Quot.inductionOn x fun e1 => Quot.inductionOn y fun e2 => Quot.inductionOn z fun e3 => by
    let rep (u : (baerExt e1 e2).E.Carrier) : FiberProd e1 e2 := Classical.choose (Quot.exists_rep u)
    have hrep : ∀ u, Quot.mk (BaerRel e1 e2) (rep u) = u := fun u => Classical.choose_spec (Quot.exists_rep u)
    have hmk : ∀ (q12 : FiberProd e1 e2) (x3 : e3.E.Carrier) (hq : e1.p.fn q12.1.1 = e3.p.fn x3)
        (q12' : FiberProd e1 e2) (hq' : e1.p.fn q12'.1.1 = e3.p.fn x3),
        BaerRel e1 e2 q12 q12' →
        Quot.mk (BaerRel e1 (baerExt e2 e3))
          (⟨(q12.1.1, Quot.mk (BaerRel e2 e3) ⟨(q12.1.2, x3), q12.2.symm.trans hq⟩), q12.2⟩ : FiberProd e1 (baerExt e2 e3)) =
        Quot.mk (BaerRel e1 (baerExt e2 e3))
          (⟨(q12'.1.1, Quot.mk (BaerRel e2 e3) ⟨(q12'.1.2, x3), q12'.2.symm.trans hq'⟩), q12'.2⟩ : FiberProd e1 (baerExt e2 e3)) := by
      intro q12 x3 hq q12' hq' ⟨g, h1, h2⟩
      apply Quot.sound
      refine ⟨g, h1, ?_⟩
      apply Quot.sound
      refine ⟨G.zero, ?_, ?_⟩
      · dsimp only [baerAddAux, baerNegAux]; rw [hom_map_zero, add_zero, h2]
      · dsimp only [baerAddAux, baerNegAux]; rw [hom_map_zero, neg_zero, add_zero]
    have hq12 : ∀ (q : FiberProd (baerExt e1 e2) e3), e1.p.fn (rep q.1.1).1.1 = e3.p.fn q.1.2 := fun q => by
      have h := q.2; rw [← hrep q.1.1] at h; exact h
    let fnAux (q : FiberProd (baerExt e1 e2) e3) : (baerExt e1 (baerExt e2 e3)).E.Carrier :=
      Quot.mk (BaerRel e1 (baerExt e2 e3))
        ⟨((rep q.1.1).1.1, Quot.mk (BaerRel e2 e3) ⟨((rep q.1.1).1.2, q.1.2), (rep q.1.1).2.symm.trans (hq12 q)⟩),
          (rep q.1.1).2⟩
    exact Quot.sound ⟨{
      hom := {
        fn := Quot.lift fnAux (fun q1 q2 ⟨g, h1, h2⟩ => by
          dsimp only [fnAux]
          have h1' : Quot.mk (BaerRel e1 e2) (rep q2.1.1) =
              Quot.mk (BaerRel e1 e2) (baerAddAux e1 e2 (rep q1.1.1) ⟨(e1.i.fn g, e2.E.zero), by rw [(e1.exact _).mpr ⟨g, rfl⟩, hom_map_zero]⟩) := by
            rw [hrep q2.1.1, h1]
            exact congrArg (fun u => (baerExt e1 e2).E.add u ((baerExt e1 e2).i.fn g)) (hrep q1.1.1).symm
          have hrel := (quot_eq_iff (baerRel_refl e1 e2) (baerRel_symm e1 e2) (baerRel_trans e1 e2) _ _).mp h1'.symm
          obtain ⟨g', ha', hb'⟩ := hrel
          dsimp only [baerAddAux] at ha' hb'
          apply Quot.sound
          refine ⟨G.add g g', ?_, ?_⟩
          · dsimp only; rw [ha', e1.i.map_add, e1.E.add_assoc]
          · dsimp only
            apply Quot.sound
            refine ⟨G.neg g, ?_, ?_⟩
            · dsimp only [baerAddAux, baerNegAux]
              rw [hb', add_zero, e2.i.map_add, neg_add_distrib, hom_map_neg, e2.E.add_assoc,
                e2.E.add_comm (e2.E.neg (e2.i.fn g'))]
            · dsimp only [baerAddAux, baerNegAux]
              rw [h2, hom_map_neg, neg_neg, e3.E.add_assoc, neg_add, add_zero, neg_zero, add_zero])
        map_add := fun a b => Quot.inductionOn a fun q1 => Quot.inductionOn b fun q2 => by
          have hrel : BaerRel e1 e2 (rep (baerAddAux (baerExt e1 e2) e3 q1 q2).1.1)
              (baerAddAux e1 e2 (rep q1.1.1) (rep q2.1.1)) := by
            apply (quot_eq_iff (baerRel_refl e1 e2) (baerRel_symm e1 e2) (baerRel_trans e1 e2) _ _).mp
            rw [hrep]
            change (baerExt e1 e2).E.add q1.1.1 q2.1.1 =
              (baerExt e1 e2).E.add (Quot.mk (BaerRel e1 e2) (rep q1.1.1)) (Quot.mk (BaerRel e1 e2) (rep q2.1.1))
            rw [hrep q1.1.1, hrep q2.1.1]
          exact hmk _ _ (hq12 (baerAddAux (baerExt e1 e2) e3 q1 q2)) _
            (by dsimp only [baerAddAux]; rw [e1.p.map_add, e3.p.map_add, hq12 q1, hq12 q2]) hrel
      }
      comm_i := fun g => by
        have hrel : BaerRel e1 e2 (rep ((baerExt e1 e2).i.fn g))
            ⟨(e1.i.fn g, e2.E.zero), by rw [(e1.exact _).mpr ⟨g, rfl⟩, hom_map_zero]⟩ := by
          apply (quot_eq_iff (baerRel_refl e1 e2) (baerRel_symm e1 e2) (baerRel_trans e1 e2) _ _).mp
          rw [hrep]; rfl
        exact hmk _ e3.E.zero
          (hq12 ⟨((baerExt e1 e2).i.fn g, e3.E.zero), by rw [((baerExt e1 e2).exact _).mpr ⟨g, rfl⟩, hom_map_zero]⟩)
          ⟨(e1.i.fn g, e2.E.zero), by rw [(e1.exact _).mpr ⟨g, rfl⟩, hom_map_zero]⟩
          (by rw [(e1.exact _).mpr ⟨g, rfl⟩, hom_map_zero]) hrel
      comm_p := fun a => Quot.inductionOn a fun q =>
        congrArg (baerExt e1 e2).p.fn (hrep q.1.1)
    }⟩

private lemma addExt1_zero {A G : AbGrp} (x : Ext1 A G) :
    addExt1 (Quot.mk _ (splitExt A G)) x = x :=
  Quot.inductionOn x fun e => Quot.sound ⟨{
    hom := {
      fn := Quot.lift (fun q => e.E.add (e.i.fn q.1.1.1) q.1.2)
        (fun q1 q2 ⟨g, h1, h2⟩ => by
          dsimp only [splitExt] at h1 h2
          rw [h1, h2, e.i.map_add, e.E.add_assoc, e.E.add_comm (e.i.fn g), e.E.add_assoc,
            neg_add, add_zero])
      map_add := fun a b => Quot.inductionOn a fun q1 => Quot.inductionOn b fun q2 => by
        change e.E.add (e.i.fn (G.add q1.1.1.1 q2.1.1.1)) (e.E.add q1.1.2 q2.1.2) =
          e.E.add (e.E.add (e.i.fn q1.1.1.1) q1.1.2) (e.E.add (e.i.fn q2.1.1.1) q2.1.2)
        dsimp only [baerAddAux, splitExt]
        rw [e.i.map_add, e.E.add_assoc, ← e.E.add_assoc (e.i.fn q2.1.1.1),
          e.E.add_comm (e.i.fn q2.1.1.1), e.E.add_assoc, ← e.E.add_assoc]
    }
    comm_i := fun g => by dsimp only [baerExt, splitExt]; rw [add_zero]
    comm_p := fun a => Quot.inductionOn a fun q => by
      dsimp only [baerExt, splitExt]
      rw [e.p.map_add, (e.exact _).mpr ⟨q.1.1.1, rfl⟩, A.zero_add, ← q.2]
      rfl
  }⟩

private lemma addExt1_neg {A G : AbGrp} (x : Ext1 A G) :
    addExt1 x (negExt1 x) = Quot.mk _ (splitExt A G) :=
  Quot.inductionOn x fun e => by
    have hex : ∀ q : FiberProd e (negExt e), ∃ g : G.Carrier, e.i.fn g = e.E.add q.1.1 (e.E.neg q.1.2) :=
      fun q => (e.exact (e.E.add q.1.1 (e.E.neg q.1.2))).mp (by
        let y : e.E.Carrier := q.1.2
        have hq : e.p.fn q.1.1 = e.p.fn y := q.2
        change e.p.fn (e.E.add q.1.1 (e.E.neg y)) = A.zero
        rw [e.p.map_add, hom_map_neg, hq, A.add_neg])
    let diffG : FiberProd e (negExt e) → G.Carrier := fun q => Classical.choose (hex q)
    have hdiffG : ∀ q, e.i.fn (diffG q) = e.E.add q.1.1 (e.E.neg q.1.2) :=
      fun q => Classical.choose_spec (hex q)
    exact Quot.sound ⟨{
      hom := {
        fn := Quot.lift
          (fun q => (diffG q, e.p.fn q.1.1))
          (fun q1 q2 ⟨g, h1, h2⟩ => by
            dsimp only [negExt] at h1 h2
            apply Prod.ext
            · apply e.i_inj
              rw [hdiffG q1, hdiffG q2, h1, h2, neg_neg, neg_add_distrib, e.E.add_assoc,
                ← e.E.add_assoc (e.i.fn g), e.E.add_comm (e.i.fn g),
                e.E.add_assoc (e.E.neg q1.1.2), e.E.add_neg, add_zero]
            · dsimp only
              rw [h1, e.p.map_add, (e.exact _).mpr ⟨g, rfl⟩, add_zero])
        map_add := fun a b => Quot.inductionOn a fun q1 => Quot.inductionOn b fun q2 => by
          apply Prod.ext
          · apply e.i_inj
            change e.i.fn (diffG (baerAddAux e (negExt e) q1 q2)) = e.i.fn (G.add (diffG q1) (diffG q2))
            rw [e.i.map_add, hdiffG, hdiffG, hdiffG]
            dsimp only [baerAddAux, negExt]
            rw [neg_add_distrib, e.E.add_assoc, ← e.E.add_assoc q2.1.1, e.E.add_comm q2.1.1,
              e.E.add_assoc, ← e.E.add_assoc]
          · exact e.p.map_add q1.1.1 q2.1.1
      }
      comm_i := fun g => by
        apply Prod.ext
        · apply e.i_inj
          change e.i.fn (diffG _) = e.i.fn g
          rw [hdiffG]
          dsimp only [negExt]
          rw [neg_zero, add_zero]
        · exact (e.exact _).mpr ⟨g, rfl⟩
      comm_p := fun a => Quot.inductionOn a fun q => rfl
    }⟩

/-! ### Part 2: `R1Hom A res ≃ Ext1 A G` -/

private def addDerZ1 {A G : AbGrp} (res : InjResPrefix G) (f1 f2 : DerZ1 A res) : DerZ1 A res :=
  ⟨{ fn := fun a => res.I1.add (f1.1.fn a) (f2.1.fn a)
     map_add := fun a b => by
       rw [f1.1.map_add, f2.1.map_add, res.I1.add_assoc, ← res.I1.add_assoc (f1.1.fn b),
         res.I1.add_comm (f1.1.fn b), res.I1.add_assoc, ← res.I1.add_assoc] },
   fun a => by rw [res.d1.map_add, f1.2 a, f2.2 a, res.I2.zero_add]⟩

private lemma derB1Rel_refl {A G : AbGrp} (res : InjResPrefix G) (f : DerZ1 A res) :
    DerB1Rel A res f f :=
  ⟨AbHom.zero A res.I0, fun a => by rw [res.I1.add_neg]; exact (hom_map_zero res.d0).symm⟩

private lemma derB1Rel_symm {A G : AbGrp} (res : InjResPrefix G) (f1 f2 : DerZ1 A res)
    (h : DerB1Rel A res f1 f2) : DerB1Rel A res f2 f1 := by
  obtain ⟨k, hk⟩ := h
  refine ⟨{ fn := fun a => res.I0.neg (k.fn a)
            map_add := fun a b => by rw [k.map_add, neg_add_distrib] }, fun a => ?_⟩
  dsimp only
  rw [hom_map_neg, ← hk a, neg_add_distrib, neg_neg, res.I1.add_comm]

private lemma derB1Rel_trans {A G : AbGrp} (res : InjResPrefix G) (f1 f2 f3 : DerZ1 A res)
    (h12 : DerB1Rel A res f1 f2) (h23 : DerB1Rel A res f2 f3) : DerB1Rel A res f1 f3 := by
  obtain ⟨k1, hk1⟩ := h12
  obtain ⟨k2, hk2⟩ := h23
  refine ⟨{ fn := fun a => res.I0.add (k1.fn a) (k2.fn a)
            map_add := fun a b => by
              rw [k1.map_add, k2.map_add, res.I0.add_assoc, ← res.I0.add_assoc (k1.fn b),
                res.I0.add_comm (k1.fn b), res.I0.add_assoc, ← res.I0.add_assoc] }, fun a => ?_⟩
  dsimp only
  rw [res.d0.map_add, ← hk1 a, ← hk2 a, res.I1.add_assoc, ← res.I1.add_assoc (res.I1.neg (f2.1.fn a)),
    neg_add, res.I1.zero_add]

private def addR1 {A G : AbGrp} (res : InjResPrefix G) : R1Hom A res → R1Hom A res → R1Hom A res :=
  quotLift2 (fun f1 f2 => Quot.mk _ (addDerZ1 res f1 f2))
    (fun f1 f2 f2' ⟨k, hk⟩ => Quot.sound ⟨k, fun a => by
      dsimp only [addDerZ1]
      rw [neg_add_distrib, res.I1.add_assoc, ← res.I1.add_assoc (f2.1.fn a),
        res.I1.add_comm (f2.1.fn a), ← res.I1.add_assoc, ← res.I1.add_assoc, res.I1.add_neg,
        res.I1.zero_add, hk a]⟩)
    (fun f1 f1' f2 ⟨k, hk⟩ => Quot.sound ⟨k, fun a => by
      dsimp only [addDerZ1]
      rw [neg_add_distrib, res.I1.add_assoc, res.I1.add_comm (f2.1.fn a), res.I1.add_assoc,
        res.I1.add_comm (res.I1.neg (f2.1.fn a)), res.I1.add_neg, add_zero, hk a]⟩)

private def psiMap {A G : AbGrp} (res : InjResPrefix G) : R1Hom A res → Ext1 A G :=
  Quot.lift (fun f => Quot.mk _ (pullbackExt res f))
    (fun f1 f2 ⟨k, hk⟩ => Quot.sound ⟨{
      hom := {
        fn := fun q => ⟨(res.I0.add q.1.1 (res.I0.neg (k.fn q.1.2)), q.1.2), by
          rw [res.d0.map_add, hom_map_neg, ← hk q.1.2, q.2, neg_add_distrib, neg_neg,
            ← res.I1.add_assoc, res.I1.add_neg, res.I1.zero_add]⟩
        map_add := fun q1 q2 => Subtype.ext (Prod.ext (by
          dsimp only [pullbackExt, pullbackGrp]
          rw [k.map_add, neg_add_distrib, res.I0.add_assoc, ← res.I0.add_assoc q2.1.1,
            res.I0.add_comm q2.1.1, res.I0.add_assoc, ← res.I0.add_assoc]) rfl)
      }
      comm_i := fun g => Subtype.ext (Prod.ext (by
        dsimp only [pullbackExt]; rw [hom_map_zero, neg_zero, add_zero]) rfl)
      comm_p := fun _ => rfl
    }⟩)

private lemma part2_res {A G : AbGrp} (res : InjResPrefix G) :
    ∃ (addR : R1Hom A res → R1Hom A res → R1Hom A res)
      (Psi : R1Hom A res → Ext1 A G),
      (∀ f : DerZ1 A res, Psi (Quot.mk _ f) = Quot.mk _ (pullbackExt res f)) ∧
      Psi (r1Zero A res) = Quot.mk _ (splitExt A G) ∧
      (∀ x y : R1Hom A res, Psi (addR x y) = addExt1 (Psi x) (Psi y)) ∧
      (∀ x y : R1Hom A res, Psi x = Psi y → x = y) ∧
      (∀ e : Ext1 A G, ∃ x : R1Hom A res, Psi x = e) := by
  refine ⟨addR1 res, psiMap res, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · -- Psi (r1Zero) = splitExt
    apply (quot_eq_iff (extEquiv_refl A G) (extEquiv_symm A G) (extEquiv_trans A G) _ _).mpr
    apply extEquiv_symm
    refine ⟨{
      hom := {
        fn := fun q => ⟨(res.eps.fn q.1, q.2), (res.exact0 _).mpr ⟨q.1, rfl⟩⟩
        map_add := fun q1 q2 => Subtype.ext (Prod.ext (res.eps.map_add q1.1 q2.1) rfl)
      }
      comm_i := fun _ => rfl
      comm_p := fun _ => rfl
    }⟩
  · -- Psi (addR x y) = addExt1 (Psi x) (Psi y)
    intro x y
    refine Quot.inductionOn x fun f1 => Quot.inductionOn y fun f2 => ?_
    apply (quot_eq_iff (extEquiv_refl A G) (extEquiv_symm A G) (extEquiv_trans A G) _ _).mpr
    apply extEquiv_symm
    refine ⟨{
      hom := {
        fn := Quot.lift
          (fun q => ⟨(res.I0.add q.1.1.1.1 q.1.2.1.1, q.1.1.1.2), by
            dsimp only [addDerZ1]
            have hq : q.1.1.1.2 = q.1.2.1.2 := q.2
            rw [res.d0.map_add, q.1.1.2, q.1.2.2, hq]⟩)
          (fun q1 q2 ⟨g, h1, h2⟩ => Subtype.ext (Prod.ext (by
            dsimp only [pullbackExt, pullbackGrp] at h1 h2
            have ha := congrArg (fun z => z.1.1) h1
            have hb := congrArg (fun z => z.1.1) h2
            dsimp only at ha hb
            dsimp only
            rw [ha, hb, res.I0.add_assoc, ← res.I0.add_assoc (res.eps.fn g),
              res.I0.add_comm (res.eps.fn g), res.I0.add_assoc q1.1.2.1.1, res.I0.add_neg, add_zero])
            (by
            have ha := congrArg (fun z => z.1.2) h1
            dsimp only [pullbackExt, pullbackGrp] at ha
            dsimp only
            rw [ha, add_zero])))
        map_add := fun a b => Quot.inductionOn a fun q1 => Quot.inductionOn b fun q2 => Subtype.ext (Prod.ext (by
          change res.I0.add (res.I0.add q1.1.1.1.1 q2.1.1.1.1) (res.I0.add q1.1.2.1.1 q2.1.2.1.1) =
            res.I0.add (res.I0.add q1.1.1.1.1 q1.1.2.1.1) (res.I0.add q2.1.1.1.1 q2.1.2.1.1)
          rw [res.I0.add_assoc, ← res.I0.add_assoc q2.1.1.1.1, res.I0.add_comm q2.1.1.1.1,
            res.I0.add_assoc, ← res.I0.add_assoc]) rfl)
      }
      comm_i := fun g => Subtype.ext (Prod.ext (by dsimp only [baerExt, pullbackExt, pullbackGrp]; rw [add_zero]) rfl)
      comm_p := fun a => Quot.inductionOn a fun q => rfl
    }⟩
  · -- Injectivity of Psi
    intro x y hxy
    refine Quot.inductionOn x (fun f1 => Quot.inductionOn y (fun f2 => fun h => ?_)) hxy
    have heq := (quot_eq_iff (extEquiv_refl A G) (extEquiv_symm A G) (extEquiv_trans A G) _ _).mp h
    obtain ⟨φ⟩ := heq
    apply Quot.sound
    have hlift : ∀ a : A.Carrier, ∃ x1 : res.I0.Carrier, res.d0.fn x1 = f1.1.fn a :=
      fun a => (res.exact1 (f1.1.fn a)).mp (f1.2 a)
    let x1Of : A.Carrier → res.I0.Carrier := fun a => Classical.choose (hlift a)
    have hx1Of : ∀ a, res.d0.fn (x1Of a) = f1.1.fn a := fun a => Classical.choose_spec (hlift a)
    have hindep : ∀ (a : A.Carrier) (u v : res.I0.Carrier)
        (hu : res.d0.fn u = f1.1.fn a) (hv : res.d0.fn v = f1.1.fn a),
        res.I0.add u (res.I0.neg (φ.hom.fn ⟨(u, a), hu⟩).1.1) =
        res.I0.add v (res.I0.neg (φ.hom.fn ⟨(v, a), hv⟩).1.1) := by
      intro a u v hu hv
      have hd0 : res.d0.fn (res.I0.add u (res.I0.neg v)) = res.I1.zero := by
        rw [res.d0.map_add, hom_map_neg, hu, hv, res.I1.add_neg]
      obtain ⟨g, hg⟩ := (res.exact0 _).mp hd0
      have hpair : (⟨(u, a), hu⟩ : (pullbackExt res f1).E.Carrier) =
          (pullbackExt res f1).E.add ⟨(v, a), hv⟩ ((pullbackExt res f1).i.fn g) := by
        apply Subtype.ext; apply Prod.ext
        · dsimp only [pullbackExt, pullbackGrp]
          rw [hg, res.I0.add_comm v, res.I0.add_assoc, neg_add, add_zero]
        · dsimp only [pullbackExt, pullbackGrp]; rw [add_zero]
      have hφ := congrArg (fun z => z.1.1)
        ((congrArg φ.hom.fn hpair).trans ((φ.hom.map_add _ _).trans (by rw [φ.comm_i])))
      dsimp only [pullbackExt, pullbackGrp] at hφ
      rw [hφ, neg_add_distrib, hg, neg_add_distrib, neg_neg,
        res.I0.add_comm (res.I0.neg (φ.hom.fn ⟨(v, a), hv⟩).1.1), ← res.I0.add_assoc,
        ← res.I0.add_assoc, res.I0.add_neg, res.I0.zero_add]
    refine ⟨{
      fn := fun a => res.I0.add (x1Of a) (res.I0.neg (φ.hom.fn ⟨(x1Of a, a), hx1Of a⟩).1.1)
      map_add := fun a b => by
        have hab : res.d0.fn (res.I0.add (x1Of a) (x1Of b)) = f1.1.fn (A.add a b) := by
          rw [res.d0.map_add, hx1Of a, hx1Of b, f1.1.map_add]
        rw [hindep (A.add a b) (x1Of (A.add a b)) (res.I0.add (x1Of a) (x1Of b)) (hx1Of _) hab]
        have hsum : (⟨(res.I0.add (x1Of a) (x1Of b), A.add a b), hab⟩ : (pullbackExt res f1).E.Carrier) =
            (pullbackExt res f1).E.add ⟨(x1Of a, a), hx1Of a⟩ ⟨(x1Of b, b), hx1Of b⟩ := rfl
        have hφ := congrArg (fun z => z.1.1)
          ((congrArg φ.hom.fn hsum).trans (φ.hom.map_add _ _))
        dsimp only [pullbackExt, pullbackGrp] at hφ
        rw [hφ, neg_add_distrib, res.I0.add_assoc, ← res.I0.add_assoc (x1Of b),
          res.I0.add_comm (x1Of b), res.I0.add_assoc, ← res.I0.add_assoc]
    }, fun a => ?_⟩
    dsimp only
    have hp2 : (φ.hom.fn ⟨(x1Of a, a), hx1Of a⟩).1.2 = a := φ.comm_p ⟨(x1Of a, a), hx1Of a⟩
    rw [res.d0.map_add, hom_map_neg, hx1Of a, (φ.hom.fn ⟨(x1Of a, a), hx1Of a⟩).2, hp2]
  · -- Surjectivity of Psi
    intro e
    refine Quot.inductionOn e fun e0 => ?_
    obtain ⟨g, hg⟩ := res.I0_inj G e0.E e0.i e0.i_inj res.eps
    have hf_wd : ∀ (x y : e0.E.Carrier), e0.p.fn x = e0.p.fn y →
        res.d0.fn (g.fn x) = res.d0.fn (g.fn y) := by
      intro x y hxy
      have hp : e0.p.fn (e0.E.add x (e0.E.neg y)) = A.zero := by
        rw [e0.p.map_add, hom_map_neg, hxy, A.add_neg]
      obtain ⟨γ, hγ⟩ := (e0.exact _).mp hp
      have hdiff : res.I1.add (res.d0.fn (g.fn x)) (res.I1.neg (res.d0.fn (g.fn y))) = res.I1.zero := by
        rw [← hom_map_neg, ← res.d0.map_add, ← hom_map_neg, ← g.map_add, ← hγ, hg γ]
        exact (res.exact0 _).mpr ⟨γ, rfl⟩
      exact (sub_eq_zero_iff res.I1 _ _).mp hdiff
    let liftA : A.Carrier → e0.E.Carrier := fun a => Classical.choose (e0.p_surj a)
    have hliftA : ∀ a, e0.p.fn (liftA a) = a := fun a => Classical.choose_spec (e0.p_surj a)
    let f : DerZ1 A res :=
      ⟨{ fn := fun a => res.d0.fn (g.fn (liftA a))
         map_add := fun a b => by
           rw [← res.d0.map_add, ← g.map_add]
           exact hf_wd (liftA (A.add a b)) (e0.E.add (liftA a) (liftA b))
             (by rw [hliftA, e0.p.map_add, hliftA, hliftA]) },
       fun a => (res.exact1 _).mpr ⟨g.fn (liftA a), rfl⟩⟩
    refine ⟨Quot.mk _ f, ?_⟩
    apply (quot_eq_iff (extEquiv_refl A G) (extEquiv_symm A G) (extEquiv_trans A G) _ _).mpr
    apply extEquiv_symm
    refine ⟨{
      hom := {
        fn := fun x => ⟨(g.fn x, e0.p.fn x), hf_wd x (liftA (e0.p.fn x)) (hliftA _).symm⟩
        map_add := fun x y => Subtype.ext (Prod.ext (g.map_add x y) (e0.p.map_add x y))
      }
      comm_i := fun γ => Subtype.ext (Prod.ext (hg γ) ((e0.exact _).mpr ⟨γ, rfl⟩))
      comm_p := fun _ => rfl
    }⟩

/-! ### Part 3: Barsotti-Weil (`PicZero R ≃ Ext1 A G`) -/

private lemma picZero_unit_left {A G : AbGrp} {R : RigiditySystem A G} (P : PicZeroObj R) (x : P.Carrier) :
    P.mul P.rig x = x := by
  obtain ⟨u, hreg, hu⟩ := P.reg_unit_left
  have hu0 : u A.zero = G.zero := by
    have h1 := hu P.rig
    rw [P.mul_rig, P.proj_rig] at h1
    exact P.act_free (u A.zero) P.rig h1.symm
  rw [hu x, R.rigid1 u hreg hu0 (P.proj x), P.act_zero]

private lemma picZero_unit_right {A G : AbGrp} {R : RigiditySystem A G} (P : PicZeroObj R) (x : P.Carrier) :
    P.mul x P.rig = x := by
  obtain ⟨u, hreg, hu⟩ := P.reg_unit_right
  have hu0 : u A.zero = G.zero := by
    have h1 := hu P.rig
    rw [P.mul_rig, P.proj_rig] at h1
    exact P.act_free (u A.zero) P.rig h1.symm
  rw [hu x, R.rigid1 u hreg hu0 (P.proj x), P.act_zero]

private lemma picZero_comm {A G : AbGrp} {R : RigiditySystem A G} (P : PicZeroObj R) (x y : P.Carrier) :
    P.mul x y = P.mul y x := by
  obtain ⟨c, hreg, hc⟩ := P.reg_comm
  have hc0 : c A.zero A.zero = G.zero := by
    have h1 := hc P.rig P.rig
    rw [P.mul_rig, P.proj_rig] at h1
    exact P.act_free (c A.zero A.zero) P.rig h1.symm
  rw [hc x y, R.rigid2 c hreg hc0 (P.proj x) (P.proj y), P.act_zero]

private lemma picZero_assoc {A G : AbGrp} {R : RigiditySystem A G} (P : PicZeroObj R) (x y z : P.Carrier) :
    P.mul (P.mul x y) z = P.mul x (P.mul y z) := by
  obtain ⟨α, hreg, hα⟩ := P.reg_assoc
  have hα0 : α A.zero A.zero A.zero = G.zero := by
    have h1 := hα P.rig P.rig P.rig
    rw [P.mul_rig, P.mul_rig, P.proj_rig] at h1
    exact P.act_free (α A.zero A.zero A.zero) P.rig h1.symm
  rw [hα x y z, R.rigid3 α hreg hα0 (P.proj x) (P.proj y) (P.proj z), P.act_zero]

private lemma picZero_inv {A G : AbGrp} {R : RigiditySystem A G} (P : PicZeroObj R) (x : P.Carrier) :
    ∃ y, P.mul x y = P.rig := by
  obtain ⟨y0, hy0⟩ := P.proj_surj (A.neg (P.proj x))
  have hproj : P.proj (P.mul x y0) = P.proj P.rig := by
    rw [P.proj_mul, hy0, A.add_neg, P.proj_rig]
  obtain ⟨g, hg⟩ := P.act_trans (P.mul x y0) P.rig hproj
  exact ⟨P.act g y0, by rw [P.mul_act_right, hg]⟩

private lemma picZero_mul_uniq {A G : AbGrp} {R : RigiditySystem A G} (P : PicZeroObj R)
    (mul' : P.Carrier → P.Carrier → P.Carrier)
    (hreg : ∃ δ : A.Carrier → A.Carrier → G.Carrier, R.IsReg2 δ ∧
      ∀ x y, mul' x y = P.act (δ (P.proj x) (P.proj y)) (P.mul x y))
    (hrig : mul' P.rig P.rig = P.rig) (x y : P.Carrier) : mul' x y = P.mul x y := by
  obtain ⟨δ, hδ, hmul'⟩ := hreg
  have hδ0 : δ A.zero A.zero = G.zero := by
    have h1 := hmul' P.rig P.rig
    rw [hrig, P.mul_rig, P.proj_rig] at h1
    exact P.act_free (δ A.zero A.zero) P.rig h1.symm
  rw [hmul' x y, R.rigid2 δ hδ hδ0 (P.proj x) (P.proj y), P.act_zero]

private lemma picZero_iso_mul {A G : AbGrp} {R : RigiditySystem A G}
    (P1 P2 : PicZeroObj R) (φ : PicZeroIso P1 P2) (x y : P1.Carrier) :
    φ.fn (P1.mul x y) = P2.mul (φ.fn x) (φ.fn y) := by
  obtain ⟨δ, hδ, hmul⟩ := φ.reg_mul_diff
  have hδ0 : δ A.zero A.zero = G.zero := by
    have h1 := hmul P1.rig P1.rig
    rw [P1.mul_rig, φ.rig_eq, P2.mul_rig, P1.proj_rig] at h1
    exact P2.act_free (δ A.zero A.zero) P2.rig h1.symm
  rw [hmul x y, R.rigid2 δ hδ hδ0 (P1.proj x) (P1.proj y), P2.act_zero]

private noncomputable def extOfPicZero {A G : AbGrp} {R : RigiditySystem A G} (P : PicZeroObj R) :
    AbExt A G where
  E := {
    Carrier := P.Carrier
    zero := P.rig
    add := P.mul
    neg := fun x => Classical.choose (picZero_inv P x)
    add_assoc := picZero_assoc P
    add_comm := picZero_comm P
    zero_add := picZero_unit_left P
    add_neg := fun x => Classical.choose_spec (picZero_inv P x)
  }
  i := {
    fn := fun g => P.act g P.rig
    map_add := fun g1 g2 => by dsimp only; rw [P.mul_act_left, P.mul_act_right, P.mul_rig, P.act_add]
  }
  p := {
    fn := P.proj
    map_add := P.proj_mul
  }
  i_inj := fun g1 g2 h => by
    dsimp only at h
    have h1 : P.act (G.add g1 (G.neg g2)) P.rig = P.rig := by
      rw [G.add_comm, P.act_add, h, ← P.act_add, neg_add, P.act_zero]
    exact (sub_eq_zero_iff G g1 g2).mp (P.act_free _ P.rig h1)
  p_surj := P.proj_surj
  exact := fun x => by
    constructor
    · intro hx
      obtain ⟨g, hg⟩ := P.act_trans P.rig x (P.proj_rig.trans hx.symm)
      exact ⟨g, hg⟩
    · rintro ⟨g, hg⟩
      dsimp only at hg ⊢
      rw [← hg, P.proj_act, P.proj_rig]

private def picZeroOfExt {A G : AbGrp} (R : RigiditySystem A G) (e : AbExt A G) : PicZeroObj R where
  Carrier := e.E.Carrier
  proj := e.p.fn
  act := fun g x => e.E.add (e.i.fn g) x
  rig := e.E.zero
  proj_rig := hom_map_zero e.p
  proj_act := fun g x => by rw [e.p.map_add, (e.exact _).mpr ⟨g, rfl⟩, A.zero_add]
  act_zero := fun x => by rw [hom_map_zero, e.E.zero_add]
  act_add := fun g h x => by rw [e.i.map_add, e.E.add_assoc]
  proj_surj := e.p_surj
  act_free := fun g x h => by
    have h1 : e.i.fn g = e.E.zero := add_right_cancel e.E (h.trans (e.E.zero_add x).symm)
    exact e.i_inj g G.zero (h1.trans (hom_map_zero e.i).symm)
  act_trans := fun x y hxy => by
    have hp : e.p.fn (e.E.add y (e.E.neg x)) = A.zero := by
      rw [e.p.map_add, hom_map_neg, hxy, A.add_neg]
    obtain ⟨g, hg⟩ := (e.exact _).mp hp
    refine ⟨g, ?_⟩
    rw [hg, e.E.add_assoc, neg_add, add_zero]
  mul := e.E.add
  proj_mul := e.p.map_add
  mul_rig := e.E.zero_add e.E.zero
  mul_act_left := fun g x y => e.E.add_assoc (e.i.fn g) x y
  mul_act_right := fun g x y => by
    rw [← e.E.add_assoc, e.E.add_comm x (e.i.fn g), e.E.add_assoc]
  reg_unit_left := ⟨fun _ => G.zero, R.reg1_zero, fun x => by rw [hom_map_zero, e.E.zero_add]⟩
  reg_unit_right := ⟨fun _ => G.zero, R.reg1_zero, fun x => by rw [hom_map_zero, e.E.zero_add, add_zero]⟩
  reg_comm := ⟨fun _ _ => G.zero, R.reg2_zero, fun x y => by rw [hom_map_zero, e.E.zero_add, e.E.add_comm]⟩
  reg_assoc := ⟨fun _ _ _ => G.zero, R.reg3_zero, fun x y z => by rw [hom_map_zero, e.E.zero_add, e.E.add_assoc]⟩

private noncomputable def phiMap {A G : AbGrp} (R : RigiditySystem A G) : PicZero R → Ext1 A G :=
  Quot.lift (fun P => Quot.mk _ (extOfPicZero P))
    (fun P1 P2 ⟨φ⟩ => Quot.sound ⟨{
      hom := { fn := φ.fn, map_add := picZero_iso_mul P1 P2 φ }
      comm_i := fun g => by dsimp only [extOfPicZero]; rw [φ.act_eq, φ.rig_eq]
      comm_p := φ.proj_eq
    }⟩)

private def phiInvMap {A G : AbGrp} (R : RigiditySystem A G) : Ext1 A G → PicZero R :=
  Quot.lift (fun e => Quot.mk _ (picZeroOfExt R e))
    (fun e1 e2 ⟨φ⟩ => Quot.sound ⟨{
      fn := φ.hom.fn
      proj_eq := φ.comm_p
      act_eq := fun g x => by dsimp only [picZeroOfExt]; exact (φ.hom.map_add (e1.i.fn g) x).trans (by rw [φ.comm_i])
      rig_eq := hom_map_zero φ.hom
      reg_mul_diff := ⟨fun _ _ => G.zero, R.reg2_zero, fun x y => by
        dsimp only [picZeroOfExt]; rw [hom_map_zero, e2.E.zero_add]; exact φ.hom.map_add x y⟩
    }⟩)

private lemma part3_rig {A G : AbGrp} (R : RigiditySystem A G) :
    (∀ (P : PicZeroObj R),
      (∀ x, P.mul P.rig x = x) ∧
      (∀ x, P.mul x P.rig = x) ∧
      (∀ x y, P.mul x y = P.mul y x) ∧
      (∀ x y z, P.mul (P.mul x y) z = P.mul x (P.mul y z)) ∧
      (∀ x, ∃ y, P.mul x y = P.rig) ∧
      (∀ (mul' : P.Carrier → P.Carrier → P.Carrier),
        (∃ δ : A.Carrier → A.Carrier → G.Carrier, R.IsReg2 δ ∧
          ∀ x y, mul' x y = P.act (δ (P.proj x) (P.proj y)) (P.mul x y)) →
        mul' P.rig P.rig = P.rig →
        ∀ x y, mul' x y = P.mul x y)) ∧
    (∀ (P1 P2 : PicZeroObj R) (φ : PicZeroIso P1 P2),
      ∀ x y, φ.fn (P1.mul x y) = P2.mul (φ.fn x) (φ.fn y)) ∧
    (∃ (addP : PicZero R → PicZero R → PicZero R)
       (zeroP : PicZero R)
       (negP : PicZero R → PicZero R)
       (Phi : PicZero R → Ext1 A G),
      (∀ x y z : PicZero R, addP (addP x y) z = addP x (addP y z)) ∧
      (∀ x y : PicZero R, addP x y = addP y x) ∧
      (∀ x : PicZero R, addP zeroP x = x) ∧
      (∀ x : PicZero R, addP x (negP x) = zeroP) ∧
      Phi zeroP = Quot.mk _ (splitExt A G) ∧
      (∀ x y : PicZero R, Phi (addP x y) = addExt1 (Phi x) (Phi y)) ∧
      (∀ x y : PicZero R, Phi x = Phi y → x = y) ∧
      (∀ e : Ext1 A G, ∃ x : PicZero R, Phi x = e)) := by
  refine ⟨fun P => ⟨picZero_unit_left P, picZero_unit_right P, picZero_comm P, picZero_assoc P,
    picZero_inv P, picZero_mul_uniq P⟩, picZero_iso_mul, ?_⟩
  have hleft : ∀ x : PicZero R, phiInvMap R (phiMap R x) = x := fun x =>
    Quot.inductionOn x fun P => Quot.sound ⟨{
      fn := id
      proj_eq := fun _ => rfl
      act_eq := fun g y => by
        change P.mul (P.act g P.rig) y = P.act g y
        exact (P.mul_act_left g P.rig y).trans (congrArg (P.act g) (picZero_unit_left P y))
      rig_eq := rfl
      reg_mul_diff := ⟨fun _ _ => G.zero, R.reg2_zero, fun u v => by
        dsimp only [picZeroOfExt, extOfPicZero]; rw [P.act_zero]; rfl⟩
    }⟩
  have hright : ∀ e : Ext1 A G, phiMap R (phiInvMap R e) = e := fun e =>
    Quot.inductionOn e fun e0 => Quot.sound ⟨{
      hom := { fn := id, map_add := fun _ _ => rfl }
      comm_i := fun g => by dsimp only [extOfPicZero, picZeroOfExt]; rw [add_zero]; rfl
      comm_p := fun _ => rfl
    }⟩
  let addP : PicZero R → PicZero R → PicZero R := fun x y => phiInvMap R (addExt1 (phiMap R x) (phiMap R y))
  let zeroP : PicZero R := phiInvMap R (Quot.mk _ (splitExt A G))
  let negP : PicZero R → PicZero R := fun x => phiInvMap R (negExt1 (phiMap R x))
  refine ⟨addP, zeroP, negP, phiMap R, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z; dsimp only [addP]; rw [hright, hright, addExt1_assoc]
  · intro x y; dsimp only [addP]; rw [addExt1_comm]
  · intro x; dsimp only [addP, zeroP]; rw [hright (Quot.mk _ (splitExt A G)), addExt1_zero, hleft]
  · intro x; dsimp only [addP, negP, zeroP]; rw [hright, addExt1_neg]
  · exact hright _
  · intro x y; dsimp only [addP]; exact hright _
  · intro x y h; rw [← hleft x, ← hleft y, h]
  · intro e; exact ⟨phiInvMap R e, hright e⟩

/-! ### Part 4: Concrete Nontrivial Realization (`A = ℤ/2ℤ`, `G = ℤ`) -/

private def z2Grp : AbGrp where
  Carrier := Bool
  zero := false
  add := xor
  neg := id
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_neg := fun a => by cases a <;> rfl

private def intGrp : AbGrp where
  Carrier := Int
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := fun a b c => by omega
  add_comm := fun a b => by omega
  zero_add := fun a => by omega
  add_neg := fun a => by omega

private def constRig : RigiditySystem z2Grp intGrp where
  IsReg1 := fun f => ∀ a, f a = f false
  IsReg2 := fun f => ∀ a b, f a b = f false false
  IsReg3 := fun f => ∀ a b c, f a b c = f false false false
  reg1_zero := fun _ => rfl
  reg2_zero := fun _ _ => rfl
  reg3_zero := fun _ _ _ => rfl
  rigid1 := fun f hf h0 a => (hf a).trans h0
  rigid2 := fun f hf h0 a b => (hf a b).trans h0
  rigid3 := fun f hf h0 a b c => (hf a b c).trans h0

private def nontrivExt : AbExt z2Grp intGrp where
  E := intGrp
  i := {
    fn := fun (g : Int) => (2 : Int) * g
    map_add := fun (g1 g2 : Int) => Int.mul_add 2 g1 g2
  }
  p := {
    fn := fun (x : Int) => decide (x % 2 ≠ 0)
    map_add := fun (x y : Int) => by
      have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
      have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
      have hxy : (x + y) % 2 = (x % 2 + y % 2) % 2 := Int.add_emod x y 2
      change decide ((x + y) % 2 ≠ 0) = xor (decide (x % 2 ≠ 0)) (decide (y % 2 ≠ 0))
      rw [hxy]
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> decide
  }
  i_inj := fun (g1 g2 : Int) h => by
    change (2 : Int) * g1 = 2 * g2 at h; change g1 = g2; omega
  p_surj := fun b => by
    cases b
    · exact ⟨(0 : Int), rfl⟩
    · exact ⟨(1 : Int), rfl⟩
  exact := fun (x : Int) => by
    constructor
    · intro hx
      have h0 : x % 2 = 0 := Classical.byContradiction fun hne => by
        have : decide (x % 2 ≠ 0) = true := decide_eq_true hne
        change decide (x % 2 ≠ 0) = false at hx
        rw [this] at hx
        exact Bool.noConfusion hx
      exact ⟨x / 2, by change (2 : Int) * (x / 2) = x; omega⟩
    · rintro ⟨(g : Int), hg⟩
      change 2 * g = x at hg
      change decide (x % 2 ≠ 0) = false
      have : x % 2 = 0 := by omega
      rw [this]; decide

private lemma part4 :
    ∃ (A G : AbGrp) (R : RigiditySystem A G),
      (∀ f : AbHom A G, ∀ a : A.Carrier, f.fn a = G.zero) ∧
      (∃ (e : AbExt A G) (P : PicZeroObj R),
        ¬ ExtEquiv A G e (splitExt A G) ∧
        (∃ (e2 : AbExt A G),
          e2.E.Carrier = Quot (BaerRel e e) ∧
          ExtEquiv A G e2 (splitExt A G)) ∧
        (∃ (eP : AbExt A G),
          eP.E.Carrier = P.Carrier ∧
          ExtEquiv A G eP e)) := by
  refine ⟨z2Grp, intGrp, constRig, ?_, nontrivExt, picZeroOfExt constRig nontrivExt, ?_, ?_, ?_⟩
  · intro f a
    cases a
    · exact hom_map_zero f
    · have h := f.map_add true true
      let v0 : Int := f.fn false
      have h0 : v0 = 0 := hom_map_zero f
      let v : Int := f.fn true
      have hv : v0 = v + v := h
      change v = 0
      omega
  · rintro ⟨φ⟩
    let v2 : Int := (φ.hom.fn (2 : Int)).1
    let v1 : Int := (φ.hom.fn (1 : Int)).1
    have h2 : v2 = 1 := congrArg Prod.fst (φ.comm_i (1 : Int))
    have hadd : v2 = v1 + v1 := congrArg Prod.fst (φ.hom.map_add (1 : Int) (1 : Int))
    omega
  · refine ⟨baerExt nontrivExt nontrivExt, rfl, ⟨{
      hom := {
        fn := Quot.lift
          (fun (q : FiberProd nontrivExt nontrivExt) =>
            let a : Int := q.1.1
            let b : Int := q.1.2
            ((a + b) / 2, nontrivExt.p.fn q.1.1))
          (fun (q1 q2 : FiberProd nontrivExt nontrivExt) ⟨(g : Int), h1, h2⟩ => by
            let a1 : Int := q1.1.1; let b1 : Int := q1.1.2
            let a2 : Int := q2.1.1; let b2 : Int := q2.1.2
            change a2 = a1 + 2 * g at h1
            change b2 = b1 + -(2 * g) at h2
            apply Prod.ext
            · change (a1 + b1) / 2 = (a2 + b2) / 2; omega
            · change decide (a1 % 2 ≠ 0) = decide (a2 % 2 ≠ 0)
              have : a2 % 2 = a1 % 2 := by omega
              rw [this])
        map_add := fun a b =>
          Quot.inductionOn a fun q1 => Quot.inductionOn b fun q2 => by
            apply Prod.ext
            · let a1 : Int := q1.1.1; let b1 : Int := q1.1.2
              let a2 : Int := q2.1.1; let b2 : Int := q2.1.2
              change ((a1 + a2) + (b1 + b2)) / 2 = (a1 + b1) / 2 + (a2 + b2) / 2
              have hq1 : decide (a1 % 2 ≠ 0) = decide (b1 % 2 ≠ 0) := q1.2
              have hq2 : decide (a2 % 2 ≠ 0) = decide (b2 % 2 ≠ 0) := q2.2
              have h1 : (a1 + b1) % 2 = 0 := by
                have ha : a1 % 2 = 0 ∨ a1 % 2 = 1 := by omega
                have hb : b1 % 2 = 0 ∨ b1 % 2 = 1 := by omega
                rcases ha with ha | ha <;> rcases hb with hb | hb
                · omega
                · rw [ha, hb] at hq1; exact Bool.noConfusion hq1
                · rw [ha, hb] at hq1; exact Bool.noConfusion hq1
                · omega
              have h2 : (a2 + b2) % 2 = 0 := by
                have ha : a2 % 2 = 0 ∨ a2 % 2 = 1 := by omega
                have hb : b2 % 2 = 0 ∨ b2 % 2 = 1 := by omega
                rcases ha with ha | ha <;> rcases hb with hb | hb
                · omega
                · rw [ha, hb] at hq2; exact Bool.noConfusion hq2
                · rw [ha, hb] at hq2; exact Bool.noConfusion hq2
                · omega
              omega
            · exact nontrivExt.p.map_add q1.1.1 q2.1.1
      }
      comm_i := fun (g : Int) => by
        apply Prod.ext
        · change (2 * g + 0) / 2 = g; omega
        · change decide ((2 * g) % 2 ≠ 0) = false
          have : (2 * g) % 2 = 0 := by omega
          rw [this]; rfl
      comm_p := fun a => Quot.inductionOn a fun q => rfl
    }⟩⟩
  · exact ⟨nontrivExt, rfl, extEquiv_refl z2Grp intGrp nontrivExt⟩

end OMA.S_mo_332060

theorem OMA.solution : type_of% @OMA.S_mo_332060.main :=
  ⟨fun A G =>
    ⟨OMA.S_mo_332060.short_five,
     ⟨OMA.S_mo_332060.addExt1, OMA.S_mo_332060.negExt1,
      fun e1 e2 => ⟨OMA.S_mo_332060.baerExt e1 e2, rfl, rfl⟩,
      OMA.S_mo_332060.addExt1_assoc,
      OMA.S_mo_332060.addExt1_comm,
      OMA.S_mo_332060.addExt1_zero,
      OMA.S_mo_332060.addExt1_neg,
      OMA.S_mo_332060.part2_res,
      OMA.S_mo_332060.part3_rig⟩⟩,
   OMA.S_mo_332060.part4⟩
